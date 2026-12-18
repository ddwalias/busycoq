//! Exact accelerator for the charge-one part of the BB6-696 orbit.
//! Compile with rustc --edition=2021 -O -C overflow-checks=yes bb6_696_contacts.rs
//! and pass an active sweep count. Use a 64-bit build.
//! Alternatively, --rows T checks the diagonal equations through row T.
//! See BB6-696-rule-102.md §§13–15 for the gap theorem and the event formulas.
//! This finite calculation stops at a producer or first-block exhaustion.
//! Neither event would on its own constitute a Turing machine halt.

use std::env;
use std::time::Instant;

const SEED_STEPS: u64 = 13_824_152;
const SEED_TRIP: u64 = 5_000;
const SEED_CUT: i64 = 116;
const MACHINE: &str = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB";
const GUARD: &str = "111111111111111011111111100110101111";
// Five entries starting with frame 29.
const GUARD_MOVES: [u64; 5] = [93, 113, 109, 41, 81];
const GUARD_EXTRA: [i64; 5] = [0, 0, 2, 4, 4];

const fn make_pascal() -> [u64; 32] {
    let mut p = [1u64; 32];
    let mut i = 1;
    while i < 32 {
        p[i] = p[i - 1] ^ (p[i - 1] << 1);
        i += 1;
    }
    p
}

const PASCAL: [u64; 32] = make_pascal();

/// A sum of x^s y^t with x+y=1 and (s,t) in an aligned square of side 2^level.
/// Factor out the common corner x^base[0] y^base[1]. The residual degree is
/// less than twice the side. Keep its coefficients in both x and y.
struct Tile {
    level: u32,
    base: [usize; 2],
    bits: Box<[u64]>,
}

impl Tile {
    fn empty(level: u32, point: [usize; 2]) -> Self {
        let side = 1usize << level;
        Self {
            level,
            base: point.map(|p| p & !(side - 1)),
            bits: vec![0; side >> 4].into_boxed_slice(),
        }
    }

    fn includes(&self, point: [usize; 2]) -> bool {
        ((self.base[0] ^ point[0]) | (self.base[1] ^ point[1])) >> self.level == 0
    }

    fn insert_point(&mut self, point: [usize; 2]) {
        debug_assert_eq!(self.level, 5);
        debug_assert!(self.includes(point));
        self.bits[0] ^= PASCAL[point[1] & 31] << (point[0] & 31);
        self.bits[1] ^= PASCAL[point[0] & 31] << (point[1] & 31);
    }

    /// A coordinate high bit for the other variable multiplies by
    /// (1+x)^(2^k) = 1+x^(2^k), the sum of two shifted copies.
    fn add_child(&mut self, child: &Tile) {
        debug_assert_eq!(child.level + 1, self.level);
        debug_assert!(self.includes(child.base));
        let shift = 1usize << child.level;
        let half = self.bits.len() / 2;
        let count = child.bits.len() / 2;
        for axis in 0..2 {
            let offset = child.base[axis] - self.base[axis];
            let other = child.base[1 - axis] != self.base[1 - axis];
            let src = &child.bits[axis * count..(axis + 1) * count];
            let dst = &mut self.bits[axis * half..(axis + 1) * half];
            if shift == 32 {
                let mut v = (src[0] as u128) << offset;
                if other {
                    v ^= v << shift;
                }
                dst[0] ^= v as u64;
                dst[1] ^= (v >> 64) as u64;
                continue;
            }
            let first = offset >> 6;
            for (d, b) in dst[first..first + count].iter_mut().zip(src) {
                *d ^= b;
            }
            if other {
                let next = first + (shift >> 6);
                for (d, b) in dst[next..next + count].iter_mut().zip(src) {
                    *d ^= b;
                }
            }
        }
    }

    #[inline]
    fn coeff(&self, axis: usize, k: usize) -> u64 {
        if k < self.base[axis] {
            return 0;
        }
        let side = 1usize << self.level;
        let offset = k - self.base[axis];
        let power = self.base[1 - axis] >> self.level;
        let quotient = offset >> self.level;
        if quotient > power + 1 {
            return 0;
        }
        let r = offset & (side - 1);
        let base = axis * (self.bits.len() / 2);
        // Lucas parity leaves at most two contributions from this tile.
        let mut result = 0;
        if (quotient & !power) == 0 {
            result ^= self.bits[base + (r >> 6)] >> (r & 63);
        }
        if quotient != 0 && ((quotient - 1) & !power) == 0 {
            result ^= self.bits[base + ((r + side) >> 6)] >> ((r + side) & 63);
        }
        result & 1
    }
}

/// The two coordinates of each correction increase along a given boundary.
/// Only the squares on the path to the latest point need refinement.
#[derive(Default)]
struct History {
    tiles: Vec<Tile>,
}

impl History {
    fn append(&mut self, point: [usize; 2]) {
        if let Some(last) = self.tiles.last() {
            let prev = last.base;
            let different = (point[0] ^ prev[0]) | (point[1] ^ prev[1]);
            let common = usize::BITS - different.leading_zeros();
            if common <= 5 {
                self.tiles.last_mut().unwrap().insert_point(point);
                return;
            }
            for level in 6..common {
                let mut parent = Tile::empty(level, prev);
                while self
                    .tiles
                    .last()
                    .is_some_and(|c| c.level == level - 1 && parent.includes(c.base))
                {
                    parent.add_child(&self.tiles.pop().unwrap());
                }
                self.tiles.push(parent);
            }
        }
        let mut leaf = Tile::empty(5, point);
        leaf.insert_point(point);
        self.tiles.push(leaf);
    }

    #[inline]
    fn coeff(&self, axis: usize, k: usize) -> u64 {
        self.tiles
            .iter()
            .fold(0, |parity, t| parity ^ t.coeff(axis, k))
    }
}

struct Block {
    /// Physical position of its initial rightmost zero.
    origin: i64,
    seed: [Vec<u64>; 2],
    left: [usize; 2],
    right: [usize; 2],
    left_terms: History,
    right_terms: History,
}

impl Block {
    fn from_zeros(zeros: &[i64], left_wait: usize, right_wait: usize) -> Self {
        let origin = *zeros.last().unwrap();
        let n = ((origin - zeros[0]) / 3) as usize + 1;
        let mut seed = [vec![0; n.div_ceil(64)], vec![0; n.div_ceil(64)]];
        for &z in zeros {
            assert_eq!((origin - z) % 3, 0);
            let s = ((origin - z) / 3) as usize;
            for (axis, first) in [s, n - 1 - s].into_iter().enumerate() {
                let power = n - 1 - first;
                let mut bit = power;
                loop {
                    let index = first + bit;
                    seed[axis][index / 64] ^= 1u64 << (index % 64);
                    if bit == 0 {
                        break;
                    }
                    bit = (bit - 1) & power;
                }
            }
        }
        Self {
            origin,
            seed,
            left: [n - 1 + left_wait, 0],
            right: [0, n + right_wait],
            left_terms: History::default(),
            right_terms: History::default(),
        }
    }

    fn u(&self) -> usize {
        self.left[0] - self.right[0]
    }
    fn v(&self) -> usize {
        self.right[1] - self.left[1]
    }
    fn anchor(&self) -> i64 {
        self.origin - 3 * self.right[0] as i64
    }

    #[inline]
    fn coeff(&self, axis: usize, k: usize) -> u64 {
        let initial = self.seed[axis]
            .get(k >> 6)
            .map_or(0, |v| (v >> (k & 63)) & 1);
        initial ^ self.left_terms.coeff(axis, k) ^ self.right_terms.coeff(axis, k)
    }
    fn start_right_turn(&mut self) -> usize {
        assert!(self.u() >= self.v());
        let start = self.right[0];
        debug_assert_eq!(self.coeff(0, start), 1);
        self.right_terms.append(self.right);
        for j in 1..=self.v() {
            if self.coeff(0, start + j) == 1 {
                return j;
            }
        }
        panic!("right degree bound failed")
    }
    fn start_left_cut(&mut self) -> usize {
        assert!(self.u() > 0 && self.u() < self.v());
        let start = self.left[1];
        debug_assert_eq!(self.coeff(1, start), 1);
        self.left_terms.append(self.left);
        for m in 1..=self.u() {
            if self.coeff(1, start + m) == 1 {
                return m;
            }
        }
        panic!("left degree bound failed")
    }
    fn commit_left(&mut self, j: usize, m: usize) {
        self.left[0] += j;
        self.left[1] += m;
    }
    fn commit_right(&mut self, j: usize, m: usize) {
        self.right[0] += j;
        self.right[1] += m + 1;
    }
}

fn machine_table() -> [[(u8, i64, usize); 2]; 6] {
    let mut table = [[(0u8, 0i64, 0usize); 2]; 6];
    for (s, row) in MACHINE.split('_').enumerate() {
        for (b, item) in row.as_bytes().chunks_exact(3).enumerate() {
            if item[0] == b'-' {
                continue;
            }
            table[s][b] = (
                item[0] - b'0',
                if item[1] == b'R' { 1 } else { -1 },
                (item[2] - b'A') as usize,
            );
        }
    }
    table
}

/// Run the original transition table up to the checkpoint used in the Lean proof.
fn seed_blocks() -> (Vec<Block>, Vec<usize>) {
    let table = machine_table();
    let mut tape = [0u8; 5300];
    let mut head = SEED_TRIP as i64;
    let mut high = head;
    let mut state = 0;
    for _ in 0..SEED_STEPS {
        let old = &mut tape[head as usize];
        let (new, direction, after) = table[state][*old as usize];
        assert_ne!(direction, 0);
        *old = new;
        head += direction;
        high = high.max(head);
        state = after;
    }
    assert_eq!((head, state, high), (0, 0, 5151));
    let at_cut = SEED_CUT as usize + SEED_TRIP as usize;
    assert!(tape[at_cut..=high as usize]
        .iter()
        .copied()
        .eq(GUARD.bytes().map(|b| b - b'0')));
    let mut groups: Vec<Vec<i64>> = Vec::new();
    let mut waits = Vec::new();
    let mut previous = -(SEED_TRIP as i64);
    for (index, &symbol) in tape[1..at_cut].iter().enumerate() {
        if symbol == 1 {
            continue;
        }
        let pos = index as i64 + 1 - SEED_TRIP as i64;
        let distance = (pos - previous) as usize;
        if groups.is_empty() {
            assert!(distance >= 3);
            waits.push(distance - 2);
            groups.push(vec![pos]);
        } else if distance % 3 == 0 {
            groups.last_mut().unwrap().push(pos);
        } else {
            assert_eq!(distance % 3, 1);
            waits.push(distance / 3);
            groups.push(vec![pos]);
        }
        previous = pos;
    }
    assert_eq!(previous, SEED_CUT - 1);
    waits.push(5);
    let blocks = groups
        .iter()
        .enumerate()
        .map(|(i, group)| Block::from_zeros(group, waits[i], waits[i + 1]))
        .collect();
    (blocks, waits)
}

struct Run {
    blocks: Vec<Block>,
    waits: Vec<usize>,
    sweeps: u64,
    trip: u64,
    cut: i64,
    visits: u64,
    lower: u128,
    upper: u128,
    clips: u64,
    candidates: u64,
    hash: u64,
    max_j: usize,
    max_m: usize,
}

impl Run {
    fn from_checkpoint() -> Self {
        let (blocks, waits) = seed_blocks();
        Self {
            blocks,
            waits,
            sweeps: 0,
            trip: SEED_TRIP,
            cut: SEED_CUT,
            visits: 0,
            lower: SEED_STEPS as u128,
            upper: SEED_STEPS as u128,
            clips: 0,
            candidates: 0,
            hash: 0,
            max_j: 0,
            max_m: 0,
        }
    }

    // Diagnostic checksum only. Equality tests for the evolution use exact bits.
    fn record(&mut self, i: usize, j: usize, m: usize) {
        for v in [i, j, m] {
            self.hash = self.hash.wrapping_mul(1_000_003).wrapping_add(v as u64 + 1);
        }
        self.max_j = self.max_j.max(j);
        self.max_m = self.max_m.max(m);
    }

    fn enter_guard(&mut self) -> (i64, u64) {
        let end = self.cut - 1;
        let cost = GUARD_MOVES[(self.visits % 5) as usize] + 2;
        self.visits += 1;
        if self.visits % 5 == 0 {
            assert_eq!(*self.waits.last().unwrap(), 0);
            self.blocks
                .push(Block::from_zeros(&[self.cut, self.cut + 3], 0, 5));
            self.waits.push(5);
            self.cut += 4;
        }
        (end, cost)
    }

    fn advance(&mut self) -> Result<(), String> {
        // The left countdown hits zero AFTER the last pass of its cycle.
        // The last countdown creates a block as soon as it hits zero.
        debug_assert!(self.waits[0] > 0 && *self.waits.last().unwrap() > 0);
        let wall = self.waits.iter().position(|&w| w == 0);
        let before = wall.unwrap_or(self.waits.len());
        for k in &mut self.waits[..before] {
            *k -= 1;
        }
        let (end, fixed) = if let Some(i) = wall {
            assert!(i > 0 && i < self.blocks.len());
            let end = self.blocks[i - 1].anchor();
            let n = self.blocks[i - 1].v();
            let limit = self.blocks[i - 1].u();
            if i > 1 && n == limit {
                assert_eq!(self.waits[i - 1], 0);
                self.candidates += 1;
            }
            let j = self.blocks[i - 1].start_right_turn();
            if j == limit {
                let event = if i == 1 {
                    "first block exhausted"
                } else {
                    "producer"
                };
                return Err(format!(
                    "{event} at trip {}, position {end}, slots {n}, wall {i}",
                    self.trip
                ));
            }
            let m = self.blocks[i].start_left_cut();
            self.blocks[i - 1].commit_right(j, m);
            self.blocks[i].commit_left(j, m);
            self.waits[i] = j + m;
            self.record(i, j, m);
            (end, 3)
        } else {
            self.enter_guard()
        };
        let clip = self.waits[0] == 0;
        let bounce = if clip { 0 } else { 3 };
        if clip {
            let m = self.blocks[0].start_left_cut();
            let j = 2 * m - 1;
            self.blocks[0].commit_left(j, m);
            self.waits[0] = j + m;
            self.record(0, j, m);
            self.clips += 1;
        }
        let distance = end + self.trip as i64;
        assert!(distance >= 3);
        let d = distance as u128;
        // The exact variable part is 4*d - 6*r for r ordinary runs.
        // All r runs use at least three cells each.
        self.lower += 2 * d + (fixed + bounce) as u128;
        self.upper += 4 * d + (fixed + bounce) as u128;
        self.sweeps += 1;
        self.trip += if clip { 1 } else { 2 };
        Ok(())
    }

    fn status(&self) {
        let extra = GUARD_EXTRA[(self.visits % 5) as usize];
        let right = SEED_CUT + 4 * (self.visits / 5) as i64 + 35 + extra;
        println!("sweeps={} trip={} H={} cut={} blocks={} guard={} clips={} candidates={} max_j={} max_m={} digest={:016x} steps=[{},{}]",
            self.sweeps,self.trip,right,self.cut,self.blocks.len(),self.visits,
            self.clips,self.candidates,self.max_j,self.max_m,self.hash,self.lower,self.upper);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guard_cycle_from_machine() {
        let mut tape = [0u8; 80];
        let table = machine_table();
        for (i, b) in GUARD.bytes().enumerate() {
            tape[i] = b - b'0';
        }
        let mut high = 35;
        for (i, moves) in GUARD_MOVES.into_iter().enumerate() {
            assert_eq!(high, 35 + GUARD_EXTRA[i]);
            let (mut h, mut state) = (0i64, 1usize);
            for _ in 0..moves {
                assert!(h >= 0);
                let (b, delta, s) = table[state][tape[h as usize] as usize];
                assert_ne!(delta, 0);
                tape[h as usize] = b;
                h += delta;
                high = high.max(h);
                state = s;
            }
            assert_eq!((h, state), (-1, 4)); // E, one cell before the cut
        }
        assert_eq!(high, 39);
        assert_eq!(&tape[..4], &[0, 1, 1, 0]);
        assert!(tape[4..40]
            .iter()
            .copied()
            .eq(GUARD.bytes().map(|b| b - b'0')));
    }

    #[test]
    fn history_matches_direct_expansion() {
        let mut history = History::default();
        let mut reference = [[false; 10000]; 2];
        let mut p = [13, 327];
        for i in 0..1100 {
            p[0] += 1 + i % 4;
            p[1] += 1 + (7 * i) % 9;
            history.append(p);
            for axis in 0..2 {
                // Direct submask enumeration in the other variable.
                let power = p[1 - axis];
                let mut digit = power;
                loop {
                    reference[axis][p[axis] + digit] ^= true;
                    if digit == 0 {
                        break;
                    }
                    digit = (digit - 1) & power;
                }
                if i % 73 == 0 || i == 1099 {
                    for (k, &expected) in reference[axis].iter().enumerate() {
                        assert_eq!(history.coeff(axis, k), expected as u64);
                    }
                }
            }
        }
    }

    #[test]
    fn independent_tape_checkpoints() {
        let mut run = Run::from_checkpoint();
        for (sweeps, trip, cut, hash) in [
            (30_588, 60_001, 172, 0x51763613ce5f8614u64),
            (600_000, 1_085_166, 224, 0x8fc5d23f3bd4899b),
        ] {
            while run.sweeps < sweeps {
                run.advance().unwrap();
            }
            assert_eq!((run.trip, run.cut, run.hash), (trip, cut, hash));
        }
    }
}

/// Space-time diagonals of the intact-block equations, as in section 27.
/// A row bound measures contact exponents, not elapsed Turing machine steps.
mod rows {
    use super::{seed_blocks, Block};

    #[inline]
    fn prefix_xor(mut x: u64) -> u64 {
        x ^= x << 1;
        x ^= x << 2;
        x ^= x << 4;
        x ^= x << 8;
        x ^= x << 16;
        x ^ (x << 32)
    }

    #[derive(Clone)]
    struct Cell {
        start: usize,
        // The true length also includes the current deletion in the neighbor.
        base: usize,
        bits: Vec<u64>,
        prev: bool,
        population: usize,
    }

    impl Cell {
        fn new(b: &Block, start: usize) -> Self {
            let mut bits = b.seed[1].clone();
            bits.resize(b.v().div_ceil(64), 0);
            let population = bits.iter().map(|x| x.count_ones() as usize).sum();
            Self {
                start,
                base: b.v(),
                bits,
                prev: false,
                population,
            }
        }

        /// Called before changing any word in a row.
        #[inline]
        fn distance(&self, pulse: bool) -> Option<usize> {
            debug_assert_eq!(self.bits[0] & 1, 1);
            if !pulse {
                return Some(0);
            }
            if self.bits[0] != 1 {
                return Some((self.bits[0] ^ 1).trailing_zeros() as usize);
            }
            self.bits
                .iter()
                .enumerate()
                .skip(1)
                .find_map(|(i, &v)| (v != 0).then(|| i * 64 + v.trailing_zeros() as usize))
        }

        /// Remove the zero prefix of Q+a, compute the prefix XOR, and
        /// keep the extra trailing zero if the outgoing bit was one.
        fn update(&mut self, m: usize, next_m: usize) {
            debug_assert_eq!(self.prev, next_m != 0);
            let old_pop = self.population;
            let width = self.base + next_m - m;
            assert!(width != 0);
            let n = width.div_ceil(64);
            let k = m / 64;
            let r = m % 64;
            self.bits.resize(n + k + 1, 0);
            let mut carry = 0;
            let mut count = 0;
            for i in 0..n {
                let mut v = self.bits[i + k] >> r;
                if r != 0 {
                    v |= self.bits[i + k + 1] << (64 - r);
                }
                let word = prefix_xor(v) ^ carry;
                carry = 0u64.wrapping_sub(word >> 63);
                self.bits[i] = word;
                count += word.count_ones() as usize;
            }
            let used = 1 + (width - 1) % 64;
            let last = self.bits[n - 1];
            self.prev = ((last >> (used - 1)) & 1) != 0;
            assert_eq!(self.prev, (old_pop % 2 != 0) ^ (m != 0));
            if used < 64 {
                count -= (last >> used).count_ones() as usize;
                self.bits[n - 1] = last & ((1u64 << used) - 1);
            }
            self.base = width + usize::from(self.prev);
            self.bits.truncate(n);
            self.bits.resize(self.base.div_ceil(64), 0);
            self.population = count;
            debug_assert_eq!(self.bits[0] & 1, 1);
            debug_assert!(count > 0);
        }
    }

    struct Grid {
        cells: Vec<Cell>,
        first: usize,
        clip: usize,
        distances: Vec<usize>,
        t: usize,
    }

    impl Grid {
        fn new(seed: &[Block]) -> Self {
            let mut delay = 0;
            let mut cells = Vec::new();
            for (i, b) in seed.iter().enumerate().rev() {
                cells.push(Cell::new(b, delay));
                if i != 0 {
                    delay += b.u() - 1;
                }
            }
            cells.reverse();
            let clip = cells[0].start + seed[0].u();
            // All future blocks start with the same triple, at row zero.
            cells.push(Cell::new(&Block::from_zeros(&[0, 3], 0, 5), 0));
            Self {
                first: seed.len() - 1,
                cells,
                clip,
                distances: Vec::new(),
                t: 0,
            }
        }

        // The last two states agree at the start of a row. Hence the
        // last representative has the same update as the infinite tail.
        fn advance(&mut self) -> Result<(), usize> {
            self.cells.push(self.cells.last().unwrap().clone());
            let n = self.cells.len();
            self.distances.resize(n, 0);
            while self.first > 0 && self.cells[self.first - 1].start <= self.t {
                self.first -= 1;
            }
            for i in self.first..n {
                let a = if i == 0 {
                    self.t == self.clip
                } else {
                    self.cells[i - 1].prev
                };
                let m = self.cells[i].distance(a).ok_or(i)?;
                self.distances[i] = m;
                if i == 0 && a {
                    self.clip += 2 * m - 1;
                }
            }
            for i in self.first..n {
                let m = self.distances[i];
                let next_m = self.distances[(i + 1).min(n - 1)];
                self.cells[i].update(m, next_m);
            }
            self.t += 1;
            Ok(())
        }
    }

    // Contact times on the older side of each newborn wall.
    #[derive(Clone, Default)]
    struct Calendar {
        turns: Vec<u32>,
        deleted: usize,
    }

    impl Calendar {
        fn record(&mut self, t: usize, m: usize) {
            let time = 5 + (t - 1) + self.deleted + self.turns.len();
            self.turns.push(u32::try_from(time).unwrap());
            self.deleted += m;
        }

        fn next_clock(&self, passes: usize, last: usize) -> usize {
            // Stop before any unrecorded right turn, whose row exceeds last.
            let known = passes.min(5 + last + self.deleted + self.turns.len());
            let turns = self.turns.partition_point(|&x| (x as usize) < known);
            known.saturating_sub(5 + turns)
        }
    }

    fn depth_bound(history: &[Calendar], last: usize) -> (usize, usize, usize) {
        let mut best = (usize::MAX, 0, 0);
        let tail = history.len() - 1;
        for (i, wall) in history.iter().enumerate() {
            let required = last + wall.deleted;
            let mut spent = required;
            let mut depth = 0;
            while spent >= 5 {
                depth += 1;
                spent = history[(i + depth).min(tail)].next_clock(spent, last);
            }
            best = best.min((depth, i, required));
        }
        best
    }

    pub fn scan(last: usize) {
        let (seed, _) = seed_blocks();
        let mut grid = Grid::new(&seed);
        assert_eq!(grid.cells[0].start, 1081);
        let birth = seed.len() - 1;
        let mut history = vec![Calendar::default(); 2];
        let mut signals = 0u64;
        let mut positions = 0u64;
        let mut min_pop = (usize::MAX, 0, 0);
        let mut longest = (0, 0, 0);
        let mut hash = 0u64;
        for t in 0..=last {
            history.push(history.last().unwrap().clone());
            if let Err(i) = grid.advance() {
                panic!("empty diagonal word at t={t}, i={i}");
            }
            for i in grid.first..grid.cells.len() {
                positions += 1;
                let m = grid.distances[i];
                let q = &grid.cells[i];
                if m > 0 {
                    if i >= birth {
                        history[i - birth].record(t, m);
                    }
                    signals += 1;
                    longest = longest.max((m, t, i));
                    for x in [i, t, m] {
                        hash = hash.wrapping_mul(1_000_003).wrapping_add(x as u64 + 1);
                    }
                }
                min_pop = min_pop.min((q.population, t + 1, i));
            }
            if (t + 1).is_power_of_two() || t == last {
                println!("t={t} sites={positions} pulses={signals} longest={longest:?} min_output_population={min_pop:?} digest={hash:016x}");
                min_pop = (usize::MAX, 0, 0);
            }
        }
        let bound = depth_bound(&history, last);
        let minimum = history
            .iter()
            .map(|c| (c.turns.len(), c.deleted))
            .min()
            .unwrap();
        let fewest_deleted = history.iter().map(|c| c.deleted).min().unwrap();
        println!("depth, newborn, local passes = {bound:?}, min contacts = {}, min deletion sum = {fewest_deleted}",minimum.0);
    }

    #[cfg(test)]
    mod verify {
        use super::*;
        #[test]
        fn bit_slices() {
            let mut random = 99u64;
            for width in 1..=384usize {
                let mut q = Cell::new(&Block::from_zeros(&[0, 3], 0, 5), 0);
                q.base = width;
                q.bits.clear();
                q.bits.resize(width.div_ceil(64), 0);
                let m = (width * 13 / 17).min(width - 1);
                q.bits[0] = 1;
                for k in m..width {
                    random ^= random << 13;
                    random ^= random >> 7;
                    random ^= random << 17;
                    if k == m || random & 1 != 0 {
                        q.bits[k / 64] |= 1 << (k % 64);
                    }
                }
                q.population = q.bits.iter().map(|w| w.count_ones() as usize).sum();
                assert_eq!(q.distance(m > 0), Some(m));
                let source = q.bits.clone();
                let pad = width % 83;
                q.prev = pad > 0;
                q.update(m, pad);
                let mut accum = 0;
                let mut pop = 0;
                for k in m..(width + pad) {
                    if k < width {
                        accum ^= (source[k / 64] >> (k % 64)) & 1;
                    }
                    let got = (q.bits[(k - m) / 64] >> ((k - m) % 64)) & 1;
                    assert_eq!(got, accum);
                    pop += accum as usize;
                }
                assert_eq!(pop, q.population);
                assert_eq!(q.base, width + pad - m + accum as usize);
            }
        }

        #[test]
        fn compare_time_order() {
            let (mut seed, _) = seed_blocks();
            let mut grid = Grid::new(&seed);
            let last = 1100usize;
            let mut ref_rows = Vec::new();
            for _ in 0..=last {
                grid.advance().unwrap();
                ref_rows.push(grid.distances.clone());
            }
            let mut next = seed
                .iter()
                .enumerate()
                .map(|(i, b)| grid.cells[i].start + b.u())
                .collect::<Vec<_>>();
            let mut pos = 0;
            let mut tested = 0;
            for _ in 0..50_000usize {
                while seed[pos].u() >= seed[pos].v() {
                    pos += 1;
                    if pos == seed.len() {
                        seed.push(Block::from_zeros(&[0, 3], 0, 5));
                        next.push(1);
                    }
                }
                let m = seed[pos].start_left_cut();
                let j = if pos == 0 {
                    2 * m - 1
                } else {
                    let j = seed[pos - 1].start_right_turn();
                    assert!(j < seed[pos - 1].u());
                    seed[pos - 1].commit_right(j, m);
                    j
                };
                seed[pos].commit_left(j, m);
                if next[pos] <= last {
                    for t in next[pos]..=(next[pos] + j - 1).min(last) {
                        let got = ref_rows[t][pos.min(ref_rows[t].len() - 1)];
                        assert_eq!(got, if t == next[pos] { m } else { 0 });
                        tested += 1;
                    }
                }
                next[pos] += j;
                pos = pos.saturating_sub(1);
            }
            println!("Compared {tested} pulse positions with 50000 chronological contacts.");
            assert!(tested > 12_000);
        }

        #[test]
        fn synthetic_collision() {
            // Single initial block with U=1,V=7 and first left retreat 1.
            let b = Block::from_zeros(&[0, 3], 0, 5);
            let mut grid = Grid::new(&[b]);
            for _ in 0..120 {
                if let Err(i) = grid.advance() {
                    println!("collision in synthetic row {}, block {i}", grid.t);
                    assert_eq!((grid.t, i), (11, 4));
                    return;
                }
            }
            panic!("synthetic exhaustion missed");
        }
    }
}

fn main() {
    if env::args().nth(1).as_deref() == Some("--rows") {
        let clock = Instant::now();
        let last = env::args()
            .nth(2)
            .expect("Supply the last row")
            .parse()
            .unwrap();
        rows::scan(last);
        eprintln!("elapsed {:?}", clock.elapsed());
        return;
    }
    let target: u64 = env::args()
        .nth(1)
        .expect("Supply the number of active sweeps")
        .parse()
        .unwrap();
    let clock = Instant::now();
    let mut run = Run::from_checkpoint();
    while run.sweeps < target {
        if let Err(e) = run.advance() {
            run.status();
            panic!("{e}");
        }
        if run.sweeps % 1_000_000 == 0 && run.sweeps < target {
            run.status();
        }
    }
    run.status();
    eprintln!("elapsed {:?}", clock.elapsed());
}
