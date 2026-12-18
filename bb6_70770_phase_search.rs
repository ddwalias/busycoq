//! Adversarial 2-adic investigation of Universal Phase Safety from (X_0, n_1)
//! for BB(6) Machine 1 (#70770: 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD).
//!
//! Target hypothesis:
//!   For every n_1 >= 41 with n_1 ≡ 2 (mod 3), the X/Y phase starting at (X_0, n_1)
//!   never enters the bad-Z_k region (n < 12*k + 12).
//!
//! Zero external dependencies. Compile with:
//!   rustc -C opt-level=3 -C target-cpu=native bb6_70770_phase_search.rs -o bb6_70770_phase_search
//!
//! Subcommands:
//!   verify                                        Quick (<3s) self-test of all engines & witnesses
//!   dp      [m_bits=28] [max_t=170] [out_path]    Exact/sound mod-2^M DP upper bound & beam LB on max_k(T)
//!   scan    [horizon=50000000000] [threads=16]    Multi-threaded exhaustive forward scan of [41, horizon)
//!   bnb     [ub_path] [H=50000000000] [t0=96] [t1=112] [threads=16]  Exact 2-adic branch-and-bound
//!   density [max_t=52]                            Exact surviving-branch density & E(T) vs (31/36)^T
//!   beam    [H=50000000000] [threads=16]          Adversarial 2-adic beam search & T<=135 optimal-word inversion
//!   sweep   [H=50000000000] [threads=16]          24.5M-start high-k prefix rollout sweep (L=12..=18)

use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const INV3_U64: u64 = 0xaaaa_aaaa_aaaa_aaabu64; // 3 * INV3_U64 == 1 (mod 2^64)

// ============================================================================
// Exact Arbitrary-Precision Arithmetic (BigUint, BigInt, I256)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct BigUint {
    limbs: Vec<u64>, // little-endian base 2^64
}

impl BigUint {
    fn zero() -> Self { Self { limbs: vec![0] } }
    fn from_u64(v: u64) -> Self { Self { limbs: vec![v] } }
    fn from_u128(v: u128) -> Self {
        let lo = v as u64;
        let hi = (v >> 64) as u64;
        if hi == 0 { Self { limbs: vec![lo] } } else { Self { limbs: vec![lo, hi] } }
    }
    fn from_dec(s: &str) -> Self {
        let mut acc = Self::zero();
        for ch in s.bytes() {
            assert!(ch.is_ascii_digit());
            acc = acc.mul_u64(10);
            acc.add_assign(&Self::from_u64((ch - b'0') as u64));
        }
        acc
    }
    fn trim(&mut self) {
        while self.limbs.len() > 1 && *self.limbs.last().unwrap() == 0 {
            self.limbs.pop();
        }
    }
    fn is_zero(&self) -> bool { self.limbs.len() == 1 && self.limbs[0] == 0 }
    #[inline]
    fn mod8(&self) -> u8 { (self.limbs[0] & 7) as u8 }
    fn mod3(&self) -> u64 {
        let mut s = 0u64;
        for &l in &self.limbs { s = (s + (l % 3)) % 3; }
        s
    }
    fn add_assign(&mut self, o: &Self) {
        let n = self.limbs.len().max(o.limbs.len());
        self.limbs.resize(n, 0);
        let mut c = 0u128;
        for i in 0..n {
            let b = if i < o.limbs.len() { o.limbs[i] } else { 0 };
            let s = (self.limbs[i] as u128) + (b as u128) + c;
            self.limbs[i] = s as u64;
            c = s >> 64;
        }
        if c > 0 { self.limbs.push(c as u64); }
    }
    fn add_mul_u64(&mut self, o: &Self, m: u64) {
        if m == 0 { return; }
        let n = self.limbs.len().max(o.limbs.len());
        self.limbs.resize(n, 0);
        let mut c = 0u128;
        for i in 0..n {
            let b = if i < o.limbs.len() { o.limbs[i] } else { 0 };
            let s = (self.limbs[i] as u128) + (b as u128) * (m as u128) + c;
            self.limbs[i] = s as u64;
            c = s >> 64;
        }
        while c > 0 { self.limbs.push(c as u64); c >>= 64; }
    }
    fn mul_u64(&self, m: u64) -> Self {
        if m == 0 || self.is_zero() { return Self::zero(); }
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut c = 0u128;
        for &l in &self.limbs {
            let p = (l as u128) * (m as u128) + c;
            out.push(p as u64);
            c = p >> 64;
        }
        if c > 0 { out.push(c as u64); }
        Self { limbs: out }
    }
    fn shl_bits(&mut self, bits: usize) {
        let word_shift = bits / 64;
        let bit_shift = bits % 64;
        if bit_shift > 0 {
            let mut carry = 0u64;
            for l in &mut self.limbs {
                let nc = *l >> (64 - bit_shift);
                *l = (*l << bit_shift) | carry;
                carry = nc;
            }
            if carry > 0 { self.limbs.push(carry); }
        }
        if word_shift > 0 {
            let mut nl = vec![0u64; word_shift];
            nl.extend_from_slice(&self.limbs);
            self.limbs = nl;
        }
    }
    fn div_u64(&mut self, d: u64) {
        let mut rem: u128 = 0;
        for l in self.limbs.iter_mut().rev() {
            let cur = (rem << 64) | (*l as u128);
            *l = (cur / (d as u128)) as u64;
            rem = cur % (d as u128);
        }
        self.trim();
    }
    fn mul9_add_div8(&mut self, c: i64) {
        let mut carry: i128 = c as i128;
        for limb in &mut self.limbs {
            let v = 9i128 * (*limb as i128) + carry;
            let lo = v.rem_euclid(1i128 << 64) as u64;
            carry = v.div_euclid(1i128 << 64);
            *limb = lo;
        }
        while carry > 0 {
            self.limbs.push(carry as u64);
            carry >>= 64;
        }
        assert!(carry == 0 && (self.limbs[0] & 7) == 0);
        let n = self.limbs.len();
        for i in 0..n {
            let hi = if i + 1 < n { self.limbs[i + 1] << 61 } else { 0 };
            self.limbs[i] = (self.limbs[i] >> 3) | hi;
        }
        self.trim();
    }
    fn lt_u128(&self, rhs: u128) -> bool {
        if self.limbs.len() > 2 { return false; }
        let lo = self.limbs[0] as u128;
        let hi = if self.limbs.len() == 2 { self.limbs[1] as u128 } else { 0 };
        ((hi << 64) | lo) < rhs
    }
    fn to_u128(&self) -> u128 {
        assert!(self.limbs.len() <= 2, "BigUint overflowed u128");
        let lo = self.limbs[0] as u128;
        let hi = if self.limbs.len() == 2 { self.limbs[1] as u128 } else { 0 };
        (hi << 64) | lo
    }
    fn to_f64(&self) -> f64 {
        let mut acc = 0.0f64;
        for &l in self.limbs.iter().rev() {
            acc = acc * 18446744073709551616.0 + (l as f64);
        }
        acc
    }
    fn log10_approx(&self) -> f64 {
        let top = self.limbs.len();
        if top == 1 { return (self.limbs[0].max(1) as f64).log10(); }
        let mut v = self.limbs[top - 1] as f64;
        v = v * 18446744073709551616.0 + (self.limbs[top - 2] as f64);
        v.log10() + ((top - 2) as f64) * 64.0 * std::f64::consts::LOG10_2
    }
    fn to_dec_string(&self) -> String {
        if self.is_zero() { return "0".to_string(); }
        let mut tmp = self.limbs.clone();
        let mut chunks: Vec<u64> = Vec::new();
        const BASE: u128 = 1_000_000_000_000_000_000;
        while !(tmp.len() == 1 && tmp[0] == 0) {
            let mut rem = 0u128;
            for l in tmp.iter_mut().rev() {
                let cur = (rem << 64) | (*l as u128);
                *l = (cur / BASE) as u64;
                rem = cur % BASE;
            }
            chunks.push(rem as u64);
            while tmp.len() > 1 && *tmp.last().unwrap() == 0 { tmp.pop(); }
        }
        let mut s = format!("{}", chunks.pop().unwrap());
        for &c in chunks.iter().rev() { s.push_str(&format!("{:018}", c)); }
        s
    }
}

#[derive(Clone, Debug)]
struct BigInt {
    neg: bool,
    mag: BigUint,
}

impl BigInt {
    fn from_i64(v: i64) -> Self {
        if v < 0 { Self { neg: true, mag: BigUint::from_u64((-v) as u64) } }
        else { Self { neg: false, mag: BigUint::from_u64(v as u64) } }
    }
    fn cmp_mag(a: &BigUint, b: &BigUint) -> std::cmp::Ordering {
        a.limbs.len().cmp(&b.limbs.len()).then_with(|| {
            for i in (0..a.limbs.len()).rev() {
                let ord = a.limbs[i].cmp(&b.limbs[i]);
                if ord != std::cmp::Ordering::Equal { return ord; }
            }
            std::cmp::Ordering::Equal
        })
    }
    fn sub_mag(a: &BigUint, b: &BigUint) -> BigUint {
        let mut out = a.limbs.clone();
        let mut borrow = 0i128;
        for i in 0..out.len() {
            let bv = if i < b.limbs.len() { b.limbs[i] as i128 } else { 0 };
            let d = (out[i] as i128) - bv - borrow;
            if d < 0 { out[i] = (d + (1i128 << 64)) as u64; borrow = 1; }
            else { out[i] = d as u64; borrow = 0; }
        }
        assert!(borrow == 0);
        let mut res = BigUint { limbs: out };
        res.trim();
        res
    }
    fn add_big(&self, o: &Self) -> Self {
        if self.neg == o.neg {
            let mut m = self.mag.clone();
            m.add_assign(&o.mag);
            Self { neg: self.neg && !m.is_zero(), mag: m }
        } else {
            match Self::cmp_mag(&self.mag, &o.mag) {
                std::cmp::Ordering::Equal => Self::from_i64(0),
                std::cmp::Ordering::Greater => Self { neg: self.neg, mag: Self::sub_mag(&self.mag, &o.mag) },
                std::cmp::Ordering::Less => Self { neg: o.neg, mag: Self::sub_mag(&o.mag, &self.mag) },
            }
        }
    }
    fn mul_u64(&self, m: u64) -> Self {
        let mag = self.mag.mul_u64(m);
        Self { neg: self.neg && !mag.is_zero(), mag }
    }
    fn mod8(&self) -> u8 {
        let m = self.mag.mod8();
        if !self.neg || m == 0 { m } else { 8 - m }
    }
    fn div8_exact(&self) -> Self {
        assert_eq!(self.mag.mod8(), 0);
        let mut limbs = self.mag.limbs.clone();
        let n = limbs.len();
        for i in 0..n {
            let hi = if i + 1 < n { limbs[i + 1] << 61 } else { 0 };
            limbs[i] = (limbs[i] >> 3) | hi;
        }
        let mut mag = BigUint { limbs };
        mag.trim();
        Self { neg: self.neg && !mag.is_zero(), mag }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct I256 {
    w: [u64; 4],
}

impl I256 {
    const ZERO: Self = Self { w: [0; 4] };
    const ONE: Self = Self { w: [1, 0, 0, 0] };

    #[inline(always)]
    fn from_i64(v: i64) -> Self {
        let fill = if v < 0 { u64::MAX } else { 0 };
        Self { w: [v as u64, fill, fill, fill] }
    }
    #[inline(always)]
    fn from_u64(v: u64) -> Self { Self { w: [v, 0, 0, 0] } }
    #[inline(always)]
    fn is_neg(&self) -> bool { (self.w[3] >> 63) != 0 }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        let mut w = [0u64; 4];
        let mut c = 0u128;
        for i in 0..4 {
            let s = (self.w[i] as u128) + (o.w[i] as u128) + c;
            w[i] = s as u64;
            c = s >> 64;
        }
        Self { w }
    }
    #[inline(always)]
    fn mul_u64(self, m: u64) -> Self {
        let mut w = [0u64; 4];
        let mut c = 0u128;
        for i in 0..4 {
            let p = (self.w[i] as u128) * (m as u128) + c;
            w[i] = p as u64;
            c = p >> 64;
        }
        Self { w }
    }
    #[inline(always)]
    fn mod8(self) -> u8 { (self.w[0] & 7) as u8 }
    #[inline(always)]
    fn shr3_exact(self) -> Self {
        debug_assert!((self.w[0] & 7) == 0);
        Self {
            w: [
                (self.w[0] >> 3) | (self.w[1] << 61),
                (self.w[1] >> 3) | (self.w[2] << 61),
                (self.w[2] >> 3) | (self.w[3] << 61),
                ((self.w[3] as i64) >> 3) as u64,
            ],
        }
    }
    #[inline(always)]
    fn mod3_nonneg(self) -> u64 {
        ((self.w[0] % 3) + (self.w[1] % 3) + (self.w[2] % 3) + (self.w[3] % 3)) % 3
    }
    #[inline(always)]
    fn to_u128_if_fits(self) -> Option<u128> {
        if !self.is_neg() && self.w[3] == 0 && self.w[2] == 0 {
            Some(((self.w[1] as u128) << 64) | (self.w[0] as u128))
        } else {
            None
        }
    }
    #[inline(always)]
    fn to_f64_nonneg(self) -> f64 {
        if self.is_neg() { return -1.0; }
        let mut acc = 0.0f64;
        for i in (0..4).rev() {
            acc = acc * 18446744073709551616.0 + (self.w[i] as f64);
        }
        acc
    }
    fn to_biguint(self) -> BigUint {
        assert!(!self.is_neg());
        let mut limbs = self.w.to_vec();
        while limbs.len() > 1 && *limbs.last().unwrap() == 0 { limbs.pop(); }
        BigUint { limbs }
    }
}

// Exact integer upper bound: 5 + floor(8^r * (12*k + 6) / 9^r)
fn exact_n_upper_c5(r: usize, k: u128) -> u128 {
    let mut x = BigUint::from_u128(12 * k + 6);
    x.shl_bits(3 * r);
    let mut rem_p = r;
    const POW9_19: u64 = 1_350_851_717_672_992_089u64;
    while rem_p >= 19 {
        x.div_u64(POW9_19);
        rem_p -= 19;
    }
    if rem_p > 0 {
        let mut d = 1u64;
        for _ in 0..rem_p { d *= 9; }
        x.div_u64(d);
    }
    5 + x.to_u128()
}

// ============================================================================
// Exact emap_step Rules & Transition Table
// ============================================================================

#[inline(always)]
fn valid_xy_branches(is_x: bool, k: u128) -> ([(u8, bool, u128, i64); 8], usize) {
    let mut out = [(0u8, false, 0u128, 0i64); 8];
    let mut len = 0usize;
    if is_x {
        if k >= 1 { out[len] = (0, false, k - 1, 24); len += 1; }
        out[len] = (1, false, k, 15); len += 1;
        out[len] = (2, true, k + 1, -2); len += 1;
        if k >= 1 { out[len] = (3, true, k, 13); len += 1; }
        out[len] = (4, true, k + 1, 4); len += 1;
        if k >= 2 { out[len] = (5, false, k - 2, 27); len += 1; }
        if k >= 1 { out[len] = (6, false, k - 1, 18); len += 1; }
        if (k & 1) == 0 { out[len] = (7, true, 3 * (k >> 1) + 3, 1); len += 1; }
    } else {
        if k >= 2 { out[len] = (0, false, k - 2, 24); len += 1; }
        if k >= 1 { out[len] = (1, false, k - 1, 15); len += 1; }
        if (k & 1) == 0 { out[len] = (2, true, 3 * (k >> 1) + 3, -2); len += 1; }
        if k >= 1 { out[len] = (3, false, k - 1, 21); len += 1; }
        out[len] = (4, false, k, 12); len += 1;
        out[len] = (5, true, k + 1, -5); len += 1;
        if k >= 1 { out[len] = (6, true, k, 10); len += 1; }
        out[len] = (7, true, k + 1, 1); len += 1;
    }
    (out, len)
}

fn run_phase_big_from(mut is_x: bool, mut k: u128, mut n: BigUint, mut steps: u32) -> (bool, u128, f64, f64, bool, u32) {
    loop {
        let r = n.mod8();
        steps += 1;
        if is_x {
            match r {
                0 => { n.mul9_add_div8(24); if k == 0 { return (false, 0, 0.0, f64::INFINITY, false, steps); } k -= 1; is_x = false; }
                1 => { n.mul9_add_div8(15); is_x = false; }
                2 => { n.mul9_add_div8(-2); k += 1; }
                3 => { n.mul9_add_div8(13); }
                4 => { n.mul9_add_div8(4); k += 1; }
                5 => {
                    if k == 0 { n.mul9_add_div8(19); }
                    else if k == 1 { return (false, 0, 0.0, f64::INFINITY, false, steps); }
                    else { n.mul9_add_div8(27); k -= 2; is_x = false; }
                }
                6 => { n.mul9_add_div8(18); if k == 0 { return (false, 0, 0.0, f64::INFINITY, false, steps); } k -= 1; is_x = false; }
                _ => {
                    n.mul9_add_div8(1);
                    if (k & 1) == 0 { k = 3 * (k >> 1) + 3; }
                    else {
                        let kz = (3 * k + 1) >> 1;
                        let denom = 12 * kz + 12;
                        let is_bad = n.lt_u128(denom);
                        let log_n = n.log10_approx();
                        let log_d = (denom as f64).log10();
                        let log_ratio = log_n - log_d;
                        let ratio = if log_ratio < 100.0 { n.to_f64() / (denom as f64) } else { f64::INFINITY };
                        return (true, kz, log_ratio, ratio, is_bad, steps);
                    }
                }
            }
        } else {
            match r {
                0 => {
                    if k == 0 { n.mul9_add_div8(16); is_x = true; }
                    else if k == 1 { return (false, 0, 0.0, f64::INFINITY, false, steps); }
                    else { n.mul9_add_div8(24); k -= 2; }
                }
                1 => { n.mul9_add_div8(15); if k == 0 { return (false, 0, 0.0, f64::INFINITY, false, steps); } k -= 1; }
                2 => {
                    n.mul9_add_div8(-2);
                    if (k & 1) == 0 { k = 3 * (k >> 1) + 3; is_x = true; }
                    else {
                        let kz = (3 * k + 1) >> 1;
                        let denom = 12 * kz + 12;
                        let is_bad = n.lt_u128(denom);
                        let log_n = n.log10_approx();
                        let log_d = (denom as f64).log10();
                        let log_ratio = log_n - log_d;
                        let ratio = if log_ratio < 100.0 { n.to_f64() / (denom as f64) } else { f64::INFINITY };
                        return (true, kz, log_ratio, ratio, is_bad, steps);
                    }
                }
                3 => { n.mul9_add_div8(21); if k == 0 { return (false, 0, 0.0, f64::INFINITY, false, steps); } k -= 1; }
                4 => { n.mul9_add_div8(12); }
                5 => { n.mul9_add_div8(-5); k += 1; is_x = true; }
                6 => { n.mul9_add_div8(10); is_x = true; }
                _ => { n.mul9_add_div8(1); k += 1; is_x = true; }
            }
        }
    }
}

fn run_full_phase_big(n1: &BigUint) -> (bool, u128, f64, f64, bool, u32) {
    run_phase_big_from(true, 0, n1.clone(), 0)
}

#[inline(never)]
fn run_phase_u128_from(mut is_x: bool, mut k: u128, mut n: u128, mut steps: u32, promo_big: &mut u64) -> (bool, u128, f64, Option<u128>, bool, u32) {
    const LIMIT_U128: u128 = 30_000_000_000_000_000_000_000_000_000_000_000_000u128;
    loop {
        if n >= LIMIT_U128 {
            *promo_big += 1;
            let (iz, kz, _lr, ratio, bad, st) = run_phase_big_from(is_x, k, BigUint::from_u128(n), steps);
            let nf = ratio * (12.0 * (kz as f64) + 12.0);
            return (iz, kz, nf, None, bad, st);
        }
        let r = (n & 7) as u8;
        steps += 1;
        if is_x {
            match r {
                0 => { if k == 0 { return (false, 0, 0.0, None, false, steps); } n = (9 * n + 24) >> 3; k -= 1; is_x = false; }
                1 => { n = (9 * n + 15) >> 3; is_x = false; }
                2 => { n = (9 * n - 2) >> 3; k += 1; }
                3 => { n = (9 * n + 13) >> 3; }
                4 => { n = (9 * n + 4) >> 3; k += 1; }
                5 => {
                    if k == 0 { n = (9 * n + 19) >> 3; }
                    else if k == 1 { return (false, 0, 0.0, None, false, steps); }
                    else { n = (9 * n + 27) >> 3; k -= 2; is_x = false; }
                }
                6 => { if k == 0 { return (false, 0, 0.0, None, false, steps); } n = (9 * n + 18) >> 3; k -= 1; is_x = false; }
                _ => {
                    n = (9 * n + 1) >> 3;
                    if (k & 1) == 0 { k = 3 * (k >> 1) + 3; }
                    else {
                        let kz = (3 * k + 1) >> 1;
                        let denom = 12 * kz + 12;
                        return (true, kz, n as f64, Some(n), n < denom, steps);
                    }
                }
            }
        } else {
            match r {
                0 => {
                    if k == 0 { n = (9 * n + 16) >> 3; is_x = true; }
                    else if k == 1 { return (false, 0, 0.0, None, false, steps); }
                    else { n = (9 * n + 24) >> 3; k -= 2; }
                }
                1 => { if k == 0 { return (false, 0, 0.0, None, false, steps); } n = (9 * n + 15) >> 3; k -= 1; }
                2 => {
                    n = (9 * n - 2) >> 3;
                    if (k & 1) == 0 { k = 3 * (k >> 1) + 3; is_x = true; }
                    else {
                        let kz = (3 * k + 1) >> 1;
                        let denom = 12 * kz + 12;
                        return (true, kz, n as f64, Some(n), n < denom, steps);
                    }
                }
                3 => { if k == 0 { return (false, 0, 0.0, None, false, steps); } n = (9 * n + 21) >> 3; k -= 1; }
                4 => { n = (9 * n + 12) >> 3; }
                5 => { n = (9 * n - 5) >> 3; k += 1; is_x = true; }
                6 => { n = (9 * n + 10) >> 3; is_x = true; }
                _ => { n = (9 * n + 1) >> 3; k += 1; is_x = true; }
            }
        }
    }
}

// ============================================================================
// Step 1: Lock-Free Parallel Mod-2^M Sound Upper Bound & Lookahead Beam LB
// ============================================================================

fn mod2m_pull_parallel(max_t: usize, m_bits: usize, n_threads: usize) -> Vec<u128> {
    assert!(INV3_U64.wrapping_mul(3) == 1);
    let size: usize = 1 << m_bits;
    let mask: usize = size - 1;
    let step2m: u64 = 1u64 << m_bits;

    let mut cur = vec![0u64; size];
    let mut nxt = vec![0u64; size];
    cur[6 & mask] = 6;

    let mut upper_k = vec![0u128; max_t + 1];
    let mut ov_t: Option<usize> = None;

    for t in 1..=max_t {
        let chunk = (size + n_threads - 1) / n_threads;
        let best_u = thread::scope(|s| {
            let mut hs = Vec::with_capacity(n_threads);
            for ti in 0..n_threads {
                let lo = ti * chunk;
                let hi = (lo + chunk).min(size);
                let cur_ref = &cur;
                hs.push(s.spawn(move || {
                    let mut b = 0u64;
                    let mut r = lo | 1;
                    while r < hi {
                        let v = cur_ref[r];
                        if v > b { b = v; }
                        r += 2;
                    }
                    b
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).max().unwrap_or(0)
        });
        if best_u > 0 { upper_k[t] = (3u128 * (best_u as u128) - 17) / 2; }
        if t == max_t { break; }
        if best_u > 12_000_000_000_000_000_000u64 {
            ov_t = Some(t);
            break;
        }

        thread::scope(|s| {
            let cur_ref = &cur;
            let mut rest = nxt.as_mut_slice();
            let mut offset = 0usize;
            for _ in 0..n_threads {
                let len = chunk.min(rest.len());
                let (head, tail) = rest.split_at_mut(len);
                let lo = offset;
                offset += len;
                rest = tail;
                s.spawn(move || {
                    for (idx, slot) in head.iter_mut().enumerate() {
                        let y = lo + idx;
                        let mut best = 0u64;
                        let u_p2 = cur_ref[(y + 2) & mask];
                        if u_p2 >= 8 && u_p2 - 2 > best { best = u_p2 - 2; }
                        let u_p1 = cur_ref[(y + 1) & mask];
                        if u_p1 >= 7 && u_p1 - 1 > best { best = u_p1 - 1; }
                        let u_0 = cur_ref[y];
                        if u_0 >= 6 && u_0 > best { best = u_0; }
                        let u_m1 = cur_ref[y.wrapping_sub(1) & mask];
                        if u_m1 >= 6 && u_m1 + 1 > best { best = u_m1 + 1; }
                        let r_mul = (((y as u64).wrapping_mul(INV3_U64) << 1) as usize) & mask;
                        let u_m = cur_ref[r_mul];
                        if u_m >= 6 {
                            let mu = u_m + (u_m >> 1);
                            if ((mu as usize) & mask) == y {
                                if mu > best { best = mu; }
                            } else if u_m >= step2m + 6 {
                                let u2 = u_m - step2m;
                                let mu2 = u2 + (u2 >> 1);
                                if mu2 > best { best = mu2; }
                            }
                        }
                        *slot = best;
                    }
                });
            }
        });
        std::mem::swap(&mut cur, &mut nxt);
    }

    if let Some(t_ov) = ov_t {
        let m2 = m_bits.min(25);
        let size2: usize = 1 << m2;
        let mask2: usize = size2 - 1;
        let step2m2: u128 = 1u128 << m2;
        let mut cur128 = vec![0u128; size2];
        for (r, &u) in cur.iter().enumerate() {
            let r2 = r & mask2;
            let uv = u as u128;
            if uv > cur128[r2] { cur128[r2] = uv; }
        }
        drop(cur);
        drop(nxt);
        let mut nxt128 = vec![0u128; size2];
        let chunk2 = (size2 + n_threads - 1) / n_threads;

        for t in t_ov..=max_t {
            let mut best_u = 0u128;
            let mut r = 1;
            while r < size2 {
                if cur128[r] > best_u { best_u = cur128[r]; }
                r += 2;
            }
            if best_u > 0 { upper_k[t] = (3 * best_u - 17) / 2; }
            if t == max_t { break; }

            thread::scope(|s| {
                let cur_ref = &cur128;
                let mut rest = nxt128.as_mut_slice();
                let mut offset = 0usize;
                for _ in 0..n_threads {
                    let len = chunk2.min(rest.len());
                    let (head, tail) = rest.split_at_mut(len);
                    let lo = offset;
                    offset += len;
                    rest = tail;
                    s.spawn(move || {
                        for (idx, slot) in head.iter_mut().enumerate() {
                            let y = lo + idx;
                            let mut best = 0u128;
                            let u_p2 = cur_ref[(y + 2) & mask2];
                            if u_p2 >= 8 && u_p2 - 2 > best { best = u_p2 - 2; }
                            let u_p1 = cur_ref[(y + 1) & mask2];
                            if u_p1 >= 7 && u_p1 - 1 > best { best = u_p1 - 1; }
                            let u_0 = cur_ref[y];
                            if u_0 >= 6 && u_0 > best { best = u_0; }
                            let u_m1 = cur_ref[y.wrapping_sub(1) & mask2];
                            if u_m1 >= 6 && u_m1 + 1 > best { best = u_m1 + 1; }
                            let r_mul = (((y as u64).wrapping_mul(INV3_U64) << 1) as usize) & mask2;
                            let u_m = cur_ref[r_mul];
                            if u_m >= 6 {
                                let mu = u_m + (u_m >> 1);
                                if ((mu as usize) & mask2) == y {
                                    if mu > best { best = mu; }
                                } else if u_m >= step2m2 + 6 {
                                    let u2 = u_m - step2m2;
                                    let mu2 = u2 + (u2 >> 1);
                                    if mu2 > best { best = mu2; }
                                }
                            }
                            *slot = best;
                        }
                    });
                }
            });
            std::mem::swap(&mut cur128, &mut nxt128);
        }
    }
    upper_k
}

fn beam_lower_bound(max_t: usize, beam_width: usize) -> Vec<u128> {
    let mut reach: Vec<u128> = vec![6];
    let mut next: Vec<u128> = Vec::new();
    let mut best_k = vec![0u128; max_t + 1];
    for t in 1..=max_t {
        let mut best_u = 0u128;
        for &u in &reach {
            if (u & 1) == 1 && u > best_u { best_u = u; }
        }
        if best_u > 0 { best_k[t] = (3 * best_u - 17) / 2; }
        if t == max_t { break; }
        next.clear();
        for &u in &reach {
            if u == 6 { next.push(6); next.push(7); next.push(9); }
            else if u == 7 { next.push(6); next.push(7); next.push(8); }
            else {
                next.push(u - 2); next.push(u - 1); next.push(u); next.push(u + 1);
                if (u & 1) == 0 { next.push((3 * u) >> 1); }
            }
        }
        next.sort_unstable();
        next.dedup();
        if next.len() > beam_width {
            let rem = (max_t - t) as u32;
            let mut scored: Vec<(f64, u128)> = next.iter().map(|&u| {
                let v0 = u.trailing_zeros().min(rem);
                let mut best = (u as f64) * 1.5f64.powi(v0 as i32);
                if rem >= 1 {
                    let r1 = rem - 1;
                    for d in [-2i128, -1, 1] {
                        let u1 = (u as i128 + d) as u128;
                        if u1 >= 6 {
                            let v = u1.trailing_zeros().min(r1);
                            let sc = (u1 as f64) * 1.5f64.powi(v as i32);
                            if sc > best { best = sc; }
                        }
                    }
                }
                (best, u)
            }).collect();
            let third = beam_width / 3;
            let mut kept: Vec<u128> = Vec::with_capacity(beam_width);
            kept.extend_from_slice(&next[next.len() - third..]);
            let take = beam_width - third;
            scored.select_nth_unstable_by(next.len() - take, |a, b| a.0.total_cmp(&b.0));
            for &(_, u) in &scored[next.len() - take..] { kept.push(u); }
            kept.sort_unstable();
            kept.dedup();
            reach = kept;
        } else {
            std::mem::swap(&mut reach, &mut next);
        }
    }
    best_k
}

// ============================================================================
// Step 2.1: Multi-Threaded Exhaustive Forward Scan
// ============================================================================

#[derive(Clone, Debug)]
struct ZHit {
    n1: u64,
    k: u128,
    n_u128: Option<u128>,
    steps: u32,
    ratio: f64,
}

#[derive(Clone, Debug)]
struct ScanStats {
    starts: u64,
    z_hits: u64,
    bad_hits: Vec<ZHit>,
    min_ratio_all: Option<ZHit>,
    min_ratio_buckets: [Option<ZHit>; 5],
    max_k_hit: Option<ZHit>,
    max_z_steps_hit: Option<ZHit>,
    max_any_steps: u32,
    max_any_steps_n1: u64,
    promo_u128: u64,
    promo_big: u64,
}

fn bucket_idx(n1: u64) -> usize {
    if n1 < 2_000_000 { 0 }
    else if n1 < 100_000_000 { 1 }
    else if n1 < 1_000_000_000 { 2 }
    else if n1 < 10_000_000_000 { 3 }
    else { 4 }
}

fn update_min_hit(slot: &mut Option<ZHit>, cand: &ZHit) {
    if slot.as_ref().map_or(true, |c| cand.ratio < c.ratio || (cand.ratio == c.ratio && cand.n1 < c.n1)) {
        *slot = Some(cand.clone());
    }
}

impl ScanStats {
    fn new() -> Self {
        Self {
            starts: 0, z_hits: 0, bad_hits: Vec::new(),
            min_ratio_all: None, min_ratio_buckets: [None, None, None, None, None],
            max_k_hit: None, max_z_steps_hit: None,
            max_any_steps: 0, max_any_steps_n1: 0, promo_u128: 0, promo_big: 0,
        }
    }
    fn merge(&mut self, o: ScanStats) {
        self.starts += o.starts;
        self.z_hits += o.z_hits;
        self.bad_hits.extend(o.bad_hits);
        if let Some(h) = &o.min_ratio_all { update_min_hit(&mut self.min_ratio_all, h); }
        for i in 0..5 {
            if let Some(h) = &o.min_ratio_buckets[i] { update_min_hit(&mut self.min_ratio_buckets[i], h); }
        }
        if let Some(h) = o.max_k_hit {
            if self.max_k_hit.as_ref().map_or(true, |c| h.k > c.k) { self.max_k_hit = Some(h); }
        }
        if let Some(h) = o.max_z_steps_hit {
            if self.max_z_steps_hit.as_ref().map_or(true, |c| h.steps > c.steps) { self.max_z_steps_hit = Some(h); }
        }
        if o.max_any_steps > self.max_any_steps {
            self.max_any_steps = o.max_any_steps;
            self.max_any_steps_n1 = o.max_any_steps_n1;
        }
        self.promo_u128 += o.promo_u128;
        self.promo_big += o.promo_big;
    }
}

fn scan_range(n_start: u64, n_end: u64, st: &mut ScanStats) {
    const LIMIT_U64: u64 = 2_000_000_000_000_000_000u64;
    let mut bucket_min = [f64::INFINITY; 5];
    for i in 0..5 {
        if let Some(h) = &st.min_ratio_buckets[i] { bucket_min[i] = h.ratio; }
    }
    let mut max_k: u128 = st.max_k_hit.as_ref().map_or(0, |h| h.k);
    let mut max_z_steps: u32 = st.max_z_steps_hit.as_ref().map_or(0, |h| h.steps);
    let mut max_any: u32 = st.max_any_steps;

    let mut n1 = n_start;
    while n1 < n_end {
        st.starts += 1;
        let r0 = n1 & 7;
        if r0 == 0 || r0 == 6 {
            if 1 > max_any { max_any = 1; st.max_any_steps = 1; st.max_any_steps_n1 = n1; }
            n1 += 3;
            continue;
        }
        let (mut is_x, mut k, mut n): (bool, u64, u64) = match r0 {
            1 => (false, 0, (9 * n1 + 15) >> 3),
            2 => (true, 1, (9 * n1 - 2) >> 3),
            3 => (true, 0, (9 * n1 + 13) >> 3),
            4 => (true, 1, (9 * n1 + 4) >> 3),
            5 => (true, 0, (9 * n1 + 19) >> 3),
            _ => (true, 3, (9 * n1 + 1) >> 3),
        };
        let mut steps: u32 = 1;

        let z_res: Option<(u128, f64, Option<u128>, bool, u32)> = loop {
            if n >= LIMIT_U64 || k >= (1u64 << 60) {
                st.promo_u128 += 1;
                let (iz, kz, nf, nu, bad, tot_st) = run_phase_u128_from(is_x, k as u128, n as u128, steps, &mut st.promo_big);
                steps = tot_st;
                break if iz { Some((kz, nf, nu, bad, tot_st)) } else { None };
            }
            let r = n & 7;
            steps += 1;
            if is_x {
                match r {
                    0 => { if k == 0 { break None; } n = (9 * n + 24) >> 3; k -= 1; is_x = false; }
                    1 => { n = (9 * n + 15) >> 3; is_x = false; }
                    2 => { n = (9 * n - 2) >> 3; k += 1; }
                    3 => { n = (9 * n + 13) >> 3; }
                    4 => { n = (9 * n + 4) >> 3; k += 1; }
                    5 => {
                        if k == 0 { n = (9 * n + 19) >> 3; }
                        else if k == 1 { break None; }
                        else { n = (9 * n + 27) >> 3; k -= 2; is_x = false; }
                    }
                    6 => { if k == 0 { break None; } n = (9 * n + 18) >> 3; k -= 1; is_x = false; }
                    _ => {
                        n = (9 * n + 1) >> 3;
                        if (k & 1) == 0 { k = 3 * (k >> 1) + 3; }
                        else {
                            let kz = (3 * (k as u128) + 1) >> 1;
                            let denom = 12 * kz + 12;
                            break Some((kz, n as f64, Some(n as u128), (n as u128) < denom, steps));
                        }
                    }
                }
            } else {
                match r {
                    0 => {
                        if k == 0 { n = (9 * n + 16) >> 3; is_x = true; }
                        else if k == 1 { break None; }
                        else { n = (9 * n + 24) >> 3; k -= 2; }
                    }
                    1 => { if k == 0 { break None; } n = (9 * n + 15) >> 3; k -= 1; }
                    2 => {
                        n = (9 * n - 2) >> 3;
                        if (k & 1) == 0 { k = 3 * (k >> 1) + 3; is_x = true; }
                        else {
                            let kz = (3 * (k as u128) + 1) >> 1;
                            let denom = 12 * kz + 12;
                            break Some((kz, n as f64, Some(n as u128), (n as u128) < denom, steps));
                        }
                    }
                    3 => { if k == 0 { break None; } n = (9 * n + 21) >> 3; k -= 1; }
                    4 => { n = (9 * n + 12) >> 3; }
                    5 => { n = (9 * n - 5) >> 3; k += 1; is_x = true; }
                    6 => { n = (9 * n + 10) >> 3; is_x = true; }
                    _ => { n = (9 * n + 1) >> 3; k += 1; is_x = true; }
                }
            }
        };

        if steps > max_any { max_any = steps; st.max_any_steps = steps; st.max_any_steps_n1 = n1; }
        if let Some((kz, nf, nu, is_bad, z_steps)) = z_res {
            st.z_hits += 1;
            let bi = bucket_idx(n1);
            let denom_f = 12.0 * (kz as f64) + 12.0;
            if is_bad || nf <= bucket_min[bi] * denom_f || kz > max_k || z_steps > max_z_steps {
                let ratio = nf / denom_f;
                let hit = ZHit { n1, k: kz, n_u128: nu, steps: z_steps, ratio };
                if is_bad { st.bad_hits.push(hit.clone()); }
                if ratio < bucket_min[bi] {
                    bucket_min[bi] = ratio;
                    st.min_ratio_buckets[bi] = Some(hit.clone());
                    update_min_hit(&mut st.min_ratio_all, &hit);
                }
                if kz > max_k { max_k = kz; st.max_k_hit = Some(hit.clone()); }
                if z_steps > max_z_steps { max_z_steps = z_steps; st.max_z_steps_hit = Some(hit); }
            }
        }
        n1 += 3;
    }
}

fn run_parallel_scan(horizon: u64, n_threads: usize) -> ScanStats {
    let chunk_span: u64 = 60_000_000;
    let next_start = Arc::new(AtomicU64::new(41));
    let mut handles = Vec::new();
    for _ in 0..n_threads {
        let ns = Arc::clone(&next_start);
        handles.push(thread::spawn(move || {
            let mut local = ScanStats::new();
            loop {
                let s = ns.fetch_add(chunk_span, Ordering::Relaxed);
                if s >= horizon { break; }
                let e = (s + chunk_span).min(horizon);
                scan_range(s, e, &mut local);
            }
            local
        }));
    }
    let mut total = ScanStats::new();
    for h in handles { total.merge(h.join().unwrap()); }
    total
}

// ============================================================================
// Step 2.2: Exact 2-Adic Branch-and-Bound with Sound Backward UTable
// ============================================================================

fn compute_dist(u_cap_bfs: usize) -> Vec<usize> {
    let mut dist = vec![usize::MAX; u_cap_bfs + 1];
    let mut q = VecDeque::new();
    dist[6] = 0;
    q.push_back(6usize);
    while let Some(u) = q.pop_front() {
        let d = dist[u] + 1;
        let mut push = |v: usize| {
            if v <= u_cap_bfs && dist[v] == usize::MAX { dist[v] = d; q.push_back(v); }
        };
        if u == 6 { push(7); push(9); }
        else if u == 7 { push(6); push(8); }
        else {
            push(u - 2); push(u - 1); push(u + 1);
            if (u & 1) == 0 { push((3 * u) >> 1); }
        }
    }
    dist
}

#[inline(always)]
fn align_mod24(x: i128, target: i128) -> i128 {
    if x < target { return -1; }
    x - (x - target).rem_euclid(24)
}

#[inline(always)]
fn mod24_res(is_x: bool, r: u8) -> i128 {
    let m3 = if is_x { 2 } else { 0 };
    let mut v = r as i128;
    while v % 3 != m3 { v += 8; }
    v
}

struct UTable {
    u_cap: usize,
    data: Vec<i128>,
}

impl UTable {
    fn build(u_cap: usize, r_max: usize, ub_max_k: &[u128]) -> Self {
        let dist = compute_dist(u_cap * 2);
        let stride_tail = u_cap + 1;
        let stride_rem = 2 * stride_tail;
        let mut data = vec![-1i128; (r_max + 1) * stride_rem];

        let max_tot = ub_max_k.len();
        let mut fb = vec![vec![0u128; max_tot]; r_max + 1];
        for rem in 1..=r_max {
            for tot in 2..max_tot {
                if ub_max_k[tot] > 0 { fb[rem][tot] = exact_n_upper_c5(rem, ub_max_k[tot]); }
            }
        }

        for u in 6..=u_cap {
            let k = u - 6;
            if (k & 1) == 1 {
                let kz = (3 * (k as i128) + 1) / 2;
                let lim_z = 12 * kz + 11;
                data[1 * stride_rem + 0 * stride_tail + u] = align_mod24((8 * lim_z - 1).div_euclid(9), 23);
                data[1 * stride_rem + 1 * stride_tail + u] = align_mod24((8 * lim_z + 2).div_euclid(9), 18);
            }
        }

        for rem in 2..=r_max {
            for tail_idx in 0..2 {
                let is_x = tail_idx == 0;
                for u in 6..=u_cap {
                    let k = u - 6;
                    let (branches, len) = valid_xy_branches(is_x, k as u128);
                    let mut best = -1i128;
                    for bi in 0..len {
                        let (r, next_is_x, next_k, c_r) = branches[bi];
                        let next_u = (next_k as usize) + 6;
                        let child_u: i128 = if next_u <= u_cap {
                            let nt_idx = if next_is_x { 0 } else { 1 };
                            data[(rem - 1) * stride_rem + nt_idx * stride_tail + next_u]
                        } else {
                            let tot = dist[u] + rem;
                            assert!(tot < max_tot, "Need larger ub_max_k: tot={}", tot);
                            fb[rem - 1][tot] as i128
                        };
                        if child_u < 0 { continue; }
                        let raw = (8 * child_u - (c_r as i128)).div_euclid(9);
                        let aligned = align_mod24(raw, mod24_res(is_x, r));
                        if aligned > best { best = aligned; }
                    }
                    data[rem * stride_rem + tail_idx * stride_tail + u] = best;
                }
            }
        }
        Self { u_cap, data }
    }

    #[inline(always)]
    fn get(&self, is_x: bool, k: usize, rem: usize) -> i128 {
        let u = k + 6;
        assert!(u <= self.u_cap, "k={} exceeded u_cap={}", k, self.u_cap);
        let tail_idx = if is_x { 0 } else { 1 };
        self.data[rem * 2 * (self.u_cap + 1) + tail_idx * (self.u_cap + 1) + u]
    }
}

#[inline(always)]
fn sim_exact_rem(mut is_x: bool, mut k: u128, mut n: u128, rem: usize) -> Option<(u128, u128)> {
    const LIMIT_U128: u128 = 30_000_000_000_000_000_000_000_000_000_000_000_000u128;
    for step in 1..=rem {
        assert!(n >= 5 && n < LIMIT_U128);
        let r = (n & 7) as u8;
        if is_x {
            match r {
                0 => { if k == 0 { return None; } n = (9 * n + 24) >> 3; k -= 1; is_x = false; }
                1 => { n = (9 * n + 15) >> 3; is_x = false; }
                2 => { n = (9 * n - 2) >> 3; k += 1; }
                3 => { if k == 0 { return None; } n = (9 * n + 13) >> 3; }
                4 => { n = (9 * n + 4) >> 3; k += 1; }
                5 => { if k <= 1 { return None; } n = (9 * n + 27) >> 3; k -= 2; is_x = false; }
                6 => { if k == 0 { return None; } n = (9 * n + 18) >> 3; k -= 1; is_x = false; }
                _ => {
                    n = (9 * n + 1) >> 3;
                    if (k & 1) == 0 { k = 3 * (k >> 1) + 3; }
                    else {
                        if step == rem {
                            let kz = (3 * k + 1) >> 1;
                            if n < 12 * kz + 12 { return Some((kz, n)); }
                        }
                        return None;
                    }
                }
            }
        } else {
            match r {
                0 => { if k <= 1 { return None; } n = (9 * n + 24) >> 3; k -= 2; }
                1 => { if k == 0 { return None; } n = (9 * n + 15) >> 3; k -= 1; }
                2 => {
                    n = (9 * n - 2) >> 3;
                    if (k & 1) == 0 { k = 3 * (k >> 1) + 3; is_x = true; }
                    else {
                        if step == rem {
                            let kz = (3 * k + 1) >> 1;
                            if n < 12 * kz + 12 { return Some((kz, n)); }
                        }
                        return None;
                    }
                }
                3 => { if k == 0 { return None; } n = (9 * n + 21) >> 3; k -= 1; }
                4 => { n = (9 * n + 12) >> 3; }
                5 => { n = (9 * n - 5) >> 3; k += 1; is_x = true; }
                6 => { if k == 0 { return None; } n = (9 * n + 10) >> 3; is_x = true; }
                _ => { n = (9 * n + 1) >> 3; k += 1; is_x = true; }
            }
        }
    }
    None
}

#[derive(Default, Clone)]
struct BnbStats {
    nodes: u64,
    leaves_sim: u64,
    candidates_sim: u64,
    max_depth: usize,
    hits: Vec<(u128, u128, u128)>,
}

impl BnbStats {
    fn merge(&mut self, o: BnbStats) {
        self.nodes += o.nodes;
        self.leaves_sim += o.leaves_sim;
        self.candidates_sim += o.candidates_sim;
        if o.max_depth > self.max_depth { self.max_depth = o.max_depth; }
        self.hits.extend(o.hits);
    }
}

#[derive(Clone, Copy)]
struct WorkItem {
    depth: usize,
    is_x: bool,
    k: usize,
    a: i128,
    b: i128,
}

fn bnb_dfs(
    ut: &UTable, pow8: &[i128], pow9: &[i128], t_total: usize, h_min: i128,
    depth: usize, is_x: bool, k: usize, a: i128, b: i128,
    stop_depth: Option<usize>, frontier: &mut Vec<WorkItem>, st: &mut BnbStats,
) {
    st.nodes += 1;
    if depth > st.max_depth { st.max_depth = depth; }
    let rem = t_total - depth;
    let u_bound = ut.get(is_x, k, rem);
    if u_bound < 0 { return; }

    let p8 = pow8[depth];
    let p9 = pow9[depth];
    let rem3 = a % 3;
    let need = (2 - rem3 + 3) % 3;
    let m0 = if (depth & 1) == 0 { need } else { (need * 2) % 3 };
    let a_tilde = a + m0 * p8;
    let step3 = 3 * p8;
    let m = if a_tilde >= h_min { m0 } else { m0 + 3 * ((h_min - a_tilde + step3 - 1) / step3) };
    let n1_min = a + m * p8;
    let nt_min = b + m * p9;

    if nt_min > u_bound { return; }

    if rem == 1 || nt_min + 3 * p9 > u_bound {
        st.leaves_sim += 1;
        let mut cur_n1 = n1_min;
        let mut cur_nt = nt_min;
        while cur_nt <= u_bound {
            st.candidates_sim += 1;
            if let Some((kz, nz)) = sim_exact_rem(is_x, k as u128, cur_nt as u128, rem) {
                st.hits.push((cur_n1 as u128, kz, nz));
            }
            cur_n1 += step3;
            cur_nt += 3 * p9;
        }
        return;
    }

    if let Some(sd) = stop_depth {
        if depth == sd {
            frontier.push(WorkItem { depth, is_x, k, a, b });
            return;
        }
    }

    let (branches, len) = valid_xy_branches(is_x, k as u128);
    for bi in 0..len {
        let (r, next_is_x, next_k, c_r) = branches[bi];
        let d = ((r as i128) - b).rem_euclid(8);
        let a_next = a + d * p8;
        let b_next = (9 * (b + d * p9) + (c_r as i128)).div_euclid(8);
        bnb_dfs(ut, pow8, pow9, t_total, h_min, depth + 1, next_is_x, next_k as usize, a_next, b_next, stop_depth, frontier, st);
    }
}

fn bnb_parallel(ut: &Arc<UTable>, pow8: &Arc<Vec<i128>>, pow9: &Arc<Vec<i128>>, t_total: usize, h_min: i128, n_threads: usize) -> BnbStats {
    let mut top_stats = BnbStats::default();
    let mut frontier = Vec::new();
    let split_depth = 6.min(t_total.saturating_sub(1));
    bnb_dfs(ut, pow8, pow9, t_total, h_min, 0, true, 0, 0, 0, Some(split_depth), &mut frontier, &mut top_stats);
    if frontier.is_empty() { return top_stats; }

    let frontier = Arc::new(frontier);
    let next_idx = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::with_capacity(n_threads);
    for _ in 0..n_threads {
        let ut_c = Arc::clone(ut);
        let p8_c = Arc::clone(pow8);
        let p9_c = Arc::clone(pow9);
        let fr_c = Arc::clone(&frontier);
        let ni_c = Arc::clone(&next_idx);
        handles.push(thread::spawn(move || {
            let mut local = BnbStats::default();
            let mut dummy = Vec::new();
            loop {
                let idx = ni_c.fetch_add(1, Ordering::Relaxed);
                if idx >= fr_c.len() { break; }
                let w = fr_c[idx];
                let (branches, len) = valid_xy_branches(w.is_x, w.k as u128);
                let p8 = p8_c[w.depth];
                let p9 = p9_c[w.depth];
                for bi in 0..len {
                    let (r, next_is_x, next_k, c_r) = branches[bi];
                    let d = ((r as i128) - w.b).rem_euclid(8);
                    let a_next = w.a + d * p8;
                    let b_next = (9 * (w.b + d * p9) + (c_r as i128)).div_euclid(8);
                    bnb_dfs(&ut_c, &p8_c, &p9_c, t_total, h_min, w.depth + 1, next_is_x, next_k as usize, a_next, b_next, None, &mut dummy, &mut local);
                }
            }
            local
        }));
    }
    for h in handles { top_stats.merge(h.join().unwrap()); }
    top_stats
}

// ============================================================================
// Step 3: Exact Density Analysis, Adversarial 2-Adic Beam Search & Rollouts
// ============================================================================

fn run_density(max_t: usize) {
    println!("=== Exact Surviving-Branch & Expected-Counterexample Density (T = 2..={}) ===", max_t);
    let mut cur: HashMap<u64, f64> = HashMap::new();
    cur.insert(0, 1.0);
    let mut nxt: HashMap<u64, f64> = HashMap::new();
    let mut prev_e = 0.0f64;
    let mut prev_surv = 1.0f64;
    let base_31_36: f64 = 31.0 / 36.0;
    let mut e_last = 0.0f64;

    for t in 1..=max_t {
        let mut w_z = 0.0f64;
        let mut sum_kz1 = 0.0f64;
        let mut w_surv = 0.0f64;
        for (&k, &cnt) in &cur {
            w_surv += cnt;
            if (k & 1) == 1 {
                w_z += cnt;
                sum_kz1 += cnt * (((3 * k + 1) / 2 + 1) as f64);
            }
        }
        let pow8_tm1 = 8.0f64.powi((t - 1) as i32);
        let surv_frac = w_surv / pow8_tm1;
        let surv_step = if t > 1 { surv_frac / prev_surv } else { 1.0 };
        prev_surv = surv_frac;
        let e_t = 4.0 * sum_kz1 / 9.0f64.powi(t as i32);
        let ratio_e = if prev_e > 0.0 { e_t / prev_e } else { 0.0 };
        let c_eff = e_t / base_31_36.powi(t as i32);
        if t == max_t { e_last = e_t; }
        if t <= 10 || t % 5 == 0 || t == max_t {
            println!(
                "  T={:2} | surv={:.5e} (step={:.5}) | Z_frac={:.5e} | E(T)={:.5e} | E/E_prev={:.5} | E/(31/36)^T={:.5}",
                t, surv_frac, surv_step, w_z / (pow8_tm1 * 8.0), e_t, ratio_e, c_eff
            );
        }
        prev_e = e_t;
        if t == max_t { break; }
        nxt.clear();
        for (&k, &cnt) in &cur {
            if k == 0 {
                *nxt.entry(0).or_insert(0.0) += cnt;
                *nxt.entry(1).or_insert(0.0) += cnt * 2.0;
                *nxt.entry(3).or_insert(0.0) += cnt;
            } else if k == 1 {
                *nxt.entry(0).or_insert(0.0) += cnt * 2.0;
                *nxt.entry(1).or_insert(0.0) += cnt * 2.0;
                *nxt.entry(2).or_insert(0.0) += cnt * 2.0;
            } else {
                *nxt.entry(k - 2).or_insert(0.0) += cnt;
                *nxt.entry(k - 1).or_insert(0.0) += cnt * 2.0;
                *nxt.entry(k).or_insert(0.0) += cnt * 2.0;
                *nxt.entry(k + 1).or_insert(0.0) += cnt * 2.0;
                if (k & 1) == 0 { *nxt.entry(3 * (k >> 1) + 3).or_insert(0.0) += cnt; }
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }
    let c_tail = e_last / base_31_36.powi(max_t as i32);
    for &t_cut in &[95usize, 112, 120, 150] {
        let tail = c_tail * base_31_36.powi((t_cut + 1) as i32) / (5.0 / 36.0);
        println!("  Conservative tail sum E(T > {:3}) (C_{}={:.5}, rate 31/36): {:.4e}", t_cut, max_t, c_tail, tail);
    }
}

fn invert_word_exact(word: &[(u8, i64)], pow8: &[BigUint], pow9: &[BigUint]) -> BigUint {
    let mut a = BigUint::zero();
    let mut b = BigInt::from_i64(0);
    for (t, &(r, c)) in word.iter().enumerate() {
        let d = ((r as i64) - (b.mod8() as i64)).rem_euclid(8) as u64;
        a.add_mul_u64(&pow8[t], d);
        let b_shift = b.add_big(&BigInt { neg: false, mag: pow9[t].mul_u64(d) });
        b = b_shift.mul_u64(9).add_big(&BigInt::from_i64(c)).div8_exact();
    }
    let l = word.len();
    let rem3 = a.mod3();
    let need = (2 + 3 - rem3) % 3;
    let m0 = if (l & 1) == 0 { need } else { (need * 2) % 3 };
    let mut m = m0;
    let mut n1 = a.clone();
    n1.add_mul_u64(&pow8[l], m);
    while n1.lt_u128(41) {
        m += 3;
        n1 = a.clone();
        n1.add_mul_u64(&pow8[l], m);
    }
    n1
}

#[derive(Clone, Copy)]
struct PrefixNode {
    is_x: bool,
    k: u128,
    a: I256,
    b: I256,
    n1_min: I256,
    nt_f64: f64,
    log10_n1: f64,
}

#[inline(always)]
fn crt_lift_min_h(a: I256, b: I256, depth: usize, h_floor: u128, pow8: &[I256], pow9: &[I256]) -> (I256, f64) {
    let p8 = pow8[depth];
    let p9 = pow9[depth];
    let rem3 = a.mod3_nonneg();
    let need = (2 + 3 - rem3) % 3;
    let m0 = if (depth & 1) == 0 { need } else { (need * 2) % 3 };
    let a_tilde = a.add(p8.mul_u64(m0));
    if let Some(at_u128) = a_tilde.to_u128_if_fits() {
        if at_u128 < h_floor {
            let p8_u128 = p8.to_u128_if_fits().unwrap();
            let step3 = 3 * p8_u128;
            let q = (h_floor - at_u128 + step3 - 1) / step3;
            let m = m0 + 3 * (q as u64);
            let n1 = a.add(p8.mul_u64(m));
            let nt = b.add(p9.mul_u64(m));
            return (n1, nt.to_f64_nonneg());
        }
    }
    let nt = b.add(p9.mul_u64(m0));
    (a_tilde, nt.to_f64_nonneg())
}

fn run_beam(h_floor: u128, n_threads: usize) {
    let t0 = Instant::now();
    let mut pow8 = vec![I256::ONE; 60];
    let mut pow9 = vec![I256::ONE; 60];
    for i in 1..60 { pow8[i] = pow8[i - 1].mul_u64(8); pow9[i] = pow9[i - 1].mul_u64(9); }

    let beam_width = 120_000usize;
    let mut beam: Vec<PrefixNode> = vec![PrefixNode {
        is_x: true, k: 0, a: I256::ZERO, b: I256::ZERO,
        n1_min: I256::from_u64(h_floor as u64), nt_f64: h_floor as f64, log10_n1: (h_floor as f64).log10(),
    }];
    let mut next_beam: Vec<PrefixNode> = Vec::with_capacity(beam_width * 8);
    let mut seen: HashSet<I256> = HashSet::new();
    let mut to_eval: Vec<(I256, usize)> = Vec::new();

    println!("=== Adversarial 2-Adic Beam Search (n1 >= {}, L = 1..=50, width = {}) ===", h_floor, beam_width);
    for depth in 0..50usize {
        next_beam.clear();
        let p8 = pow8[depth];
        let p9 = pow9[depth];
        for node in &beam {
            if (node.k & 1) == 1 && depth >= 11 {
                let (r_z, c_z) = if node.is_x { (7u8, 1i64) } else { (2u8, -2i64) };
                let d = ((r_z as i64) - (node.b.mod8() as i64)).rem_euclid(8) as u64;
                if d == 0 || depth <= 20 {
                    let a_z = node.a.add(p8.mul_u64(d));
                    let b_z = node.b.add(p9.mul_u64(d)).mul_u64(9).add(I256::from_i64(c_z)).shr3_exact();
                    let (n1_z, nt_z) = crt_lift_min_h(a_z, b_z, depth + 1, h_floor, &pow8, &pow9);
                    let kz = (3 * node.k + 1) >> 1;
                    if nt_z / (12.0 * (kz as f64) + 12.0) < 1e9 || d == 0 {
                        if seen.insert(n1_z) { to_eval.push((n1_z, depth + 1)); }
                    }
                }
            }
            let (branches, len) = valid_xy_branches(node.is_x, node.k);
            for bi in 0..len {
                let (r, next_is_x, next_k, c_r) = branches[bi];
                let d = ((r as i64) - (node.b.mod8() as i64)).rem_euclid(8) as u64;
                let a_next = node.a.add(p8.mul_u64(d));
                let b_next = node.b.add(p9.mul_u64(d)).mul_u64(9).add(I256::from_i64(c_r)).shr3_exact();
                let (n1_min, nt_f64) = crt_lift_min_h(a_next, b_next, depth + 1, h_floor, &pow8, &pow9);
                let log10_n1 = n1_min.to_f64_nonneg().max(1.0).log10();
                next_beam.push(PrefixNode { is_x: next_is_x, k: next_k, a: a_next, b: b_next, n1_min, nt_f64, log10_n1 });
            }
        }
        let new_depth = depth + 1;
        if next_beam.len() > beam_width {
            let mut chosen: Vec<usize> = Vec::with_capacity(beam_width + 4000);
            let q = beam_width / 4;
            let mut idx_r: Vec<(f64, usize)> = next_beam.iter().enumerate()
                .map(|(i, p)| (p.nt_f64 / (12.0 * (p.k as f64) + 12.0), i)).collect();
            idx_r.select_nth_unstable_by(q, |a, b| a.0.total_cmp(&b.0));
            for &(_, i) in &idx_r[..q] { chosen.push(i); }

            let mut idx_la: Vec<(f64, usize)> = next_beam.iter().enumerate()
                .map(|(i, p)| {
                    let u = p.k + 6;
                    let v0 = u.trailing_zeros().min(15) as i32;
                    let mut proj = (u as f64) * 1.5f64.powi(v0);
                    let v1 = (u + 1).trailing_zeros().min(14) as i32;
                    let p1 = ((u + 1) as f64) * 1.5f64.powi(v1);
                    if p1 > proj { proj = p1; }
                    (p.nt_f64 / (12.0 * proj), i)
                }).collect();
            idx_la.select_nth_unstable_by(q, |a, b| a.0.total_cmp(&b.0));
            for &(_, i) in &idx_la[..q] { chosen.push(i); }

            let mut idx_k: Vec<(u128, f64, usize)> = next_beam.iter().enumerate()
                .map(|(i, p)| (p.k, p.nt_f64, i)).collect();
            idx_k.select_nth_unstable_by(q, |a, b| b.0.cmp(&a.0).then_with(|| a.1.total_cmp(&b.1)));
            for &(_, _, i) in &idx_k[..q] { chosen.push(i); }

            let mut by_dec: Vec<Vec<(f64, usize)>> = vec![Vec::new(); 55];
            for (i, p) in next_beam.iter().enumerate() {
                by_dec[(p.log10_n1.floor() as usize).min(54)].push((p.nt_f64 / (12.0 * (p.k as f64) + 12.0), i));
            }
            let non_empty = by_dec.iter().filter(|v| !v.is_empty()).count().max(1);
            let per_dec = (q / non_empty).max(400);
            for v in &mut by_dec {
                if v.is_empty() { continue; }
                let take = per_dec.min(v.len());
                if take < v.len() { v.select_nth_unstable_by(take, |a, b| a.0.total_cmp(&b.0)); }
                for &(_, i) in &v[..take] { chosen.push(i); }
            }
            chosen.sort_unstable();
            chosen.dedup();
            beam = chosen.into_iter().map(|i| next_beam[i]).collect();
        } else {
            std::mem::swap(&mut beam, &mut next_beam);
        }

        if new_depth >= 12 {
            let mut by_r: Vec<(f64, usize)> = beam.iter().enumerate()
                .map(|(i, p)| (p.nt_f64 / (12.0 * (p.k as f64) + 12.0), i)).collect();
            let take1 = 25_000.min(by_r.len());
            if take1 < by_r.len() { by_r.select_nth_unstable_by(take1, |a, b| a.0.total_cmp(&b.0)); }
            let step3 = pow8[new_depth].mul_u64(3);
            for (rank, &(_, i)) in by_r[..take1].iter().enumerate() {
                let mut cand = beam[i].n1_min;
                let shifts = if rank < 1000 && new_depth <= 35 { 4 } else { 1 };
                for _ in 0..shifts {
                    if seen.insert(cand) { to_eval.push((cand, new_depth)); }
                    cand = cand.add(step3);
                }
            }
            let mut by_k: Vec<(u128, usize)> = beam.iter().enumerate().map(|(i, p)| (p.k, i)).collect();
            let take2 = 15_000.min(by_k.len());
            if take2 < by_k.len() { by_k.select_nth_unstable_by(take2, |a, b| b.0.cmp(&a.0)); }
            for &(_, i) in &by_k[..take2] {
                if seen.insert(beam[i].n1_min) { to_eval.push((beam[i].n1_min, new_depth)); }
            }
        }
    }

    let cands = Arc::new(to_eval);
    let idx = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::new();
    for _ in 0..n_threads {
        let cc = Arc::clone(&cands);
        let ii = Arc::clone(&idx);
        handles.push(thread::spawn(move || {
            let mut bad = 0u64;
            let mut z_cnt = 0u64;
            let mut best = (f64::INFINITY, String::new(), 0u128, 0u32, 0usize);
            loop {
                let s = ii.fetch_add(1024, Ordering::Relaxed);
                if s >= cc.len() { break; }
                let e = (s + 1024).min(cc.len());
                for &(n1_256, pl) in &cc[s..e] {
                    let nb = n1_256.to_biguint();
                    let (hz, kz, lr, _r, is_bad, st) = run_full_phase_big(&nb);
                    if hz {
                        z_cnt += 1;
                        if is_bad { bad += 1; println!("!!! COUNTEREXAMPLE: n1={} kz={} st={} !!!", nb.to_dec_string(), kz, st); }
                        if lr < best.0 { best = (lr, nb.to_dec_string(), kz, st, pl); }
                    }
                }
            }
            (z_cnt, bad, best)
        }));
    }
    let (mut tot_z, mut tot_bad) = (0u64, 0u64);
    let mut best = (f64::INFINITY, String::new(), 0u128, 0u32, 0usize);
    for h in handles {
        let (z, b, bo) = h.join().unwrap();
        tot_z += z; tot_bad += b;
        if bo.0 < best.0 { best = bo; }
    }
    println!(
        "Beam complete ({:.2}s): simulated={} Z-exits={} bad={} tightest=10^{:.4} at n1={} -> Z_{} (T={}, L={})",
        t0.elapsed().as_secs_f64(), cands.len(), tot_z, tot_bad, best.0, best.1, best.2, best.3, best.4
    );

    // Exact BigInt optimal-word inversion for T = 40..=135
    let mut bp8 = vec![BigUint::from_u64(1); 140];
    let mut bp9 = vec![BigUint::from_u64(1); 140];
    for i in 1..140 { bp8[i] = bp8[i - 1].mul_u64(8); bp9[i] = bp9[i - 1].mul_u64(9); }
    #[derive(Clone)]
    struct WNode { is_x: bool, k: u128, word: Vec<(u8, i64)> }
    let mut wbeam = vec![WNode { is_x: true, k: 0, word: Vec::new() }];
    let mut w_tested = 0u64;
    let mut w_bad = 0u64;
    for t in 1..=135usize {
        if t >= 40 {
            let mut zc: Vec<(u128, usize)> = wbeam.iter().enumerate()
                .filter(|(_, n)| (n.k & 1) == 1).map(|(i, n)| ((3 * n.k + 1) >> 1, i)).collect();
            zc.sort_unstable_by(|a, b| b.0.cmp(&a.0));
            for &(kz, wi) in zc.iter().take(15) {
                let mut w = wbeam[wi].word.clone();
                w.push(if wbeam[wi].is_x { (7, 1) } else { (2, -2) });
                let n1 = invert_word_exact(&w, &bp8, &bp9);
                let (hz, ke, _lr, _r, ib, st) = run_full_phase_big(&n1);
                assert!(hz && ke == kz && st == t as u32);
                w_tested += 1;
                if ib { w_bad += 1; println!("!!! T={} OPT-WORD COUNTEREXAMPLE: {} !!!", t, n1.to_dec_string()); }
            }
        }
        if t == 135 { break; }
        let mut nxt: Vec<WNode> = Vec::with_capacity(wbeam.len() * 6);
        for node in &wbeam {
            let (br, len) = valid_xy_branches(node.is_x, node.k);
            for bi in 0..len {
                let (r, nx, nk, c) = br[bi];
                let mut w = node.word.clone();
                w.push((r, c));
                nxt.push(WNode { is_x: nx, k: nk, word: w });
            }
        }
        nxt.sort_unstable_by(|a, b| b.k.cmp(&a.k).then_with(|| a.is_x.cmp(&b.is_x)));
        nxt.dedup_by(|a, b| a.k == b.k && a.is_x == b.is_x);
        if nxt.len() > 1500 {
            let rem = (135 - t) as u32;
            let mut sc: Vec<(f64, usize)> = nxt.iter().enumerate().map(|(i, n)| {
                let u = n.k + 6;
                let v = u.trailing_zeros().min(rem) as i32;
                ((u as f64) * 1.5f64.powi(v), i)
            }).collect();
            let mut ch: Vec<usize> = (0..750).collect();
            sc.select_nth_unstable_by(750, |a, b| b.0.total_cmp(&a.0));
            for &(_, i) in &sc[..750] { ch.push(i); }
            ch.sort_unstable(); ch.dedup();
            wbeam = ch.into_iter().map(|i| nxt[i].clone()).collect();
        } else {
            wbeam = nxt;
        }
    }
    println!("Optimal-word inversion (T=40..=135) complete: {} exact inversions verified, bad={}", w_tested, w_bad);
}

fn run_sweep(h_floor: i128, n_threads: usize) {
    let t0 = Instant::now();
    let mut pow8 = vec![1i128; 25];
    let mut pow9 = vec![1i128; 25];
    for i in 1..25 { pow8[i] = pow8[i - 1] * 8; pow9[i] = pow9[i - 1] * 9; }

    #[derive(Clone, Copy)]
    struct PNode { is_x: bool, k: u64, a: i128, b: i128 }
    let mut beam = vec![PNode { is_x: true, k: 0, a: 0, b: 0 }];
    let mut next: Vec<PNode> = Vec::new();
    let mut seeds: Vec<(u128, u128, usize)> = Vec::new();

    for depth in 0..18usize {
        next.clear();
        let p8 = pow8[depth];
        let p9 = pow9[depth];
        for n in &beam {
            let (br, len) = valid_xy_branches(n.is_x, n.k as u128);
            for bi in 0..len {
                let (r, nx, nk, c) = br[bi];
                let d = ((r as i128) - n.b).rem_euclid(8);
                let a_n = n.a + d * p8;
                let b_n = (9 * (n.b + d * p9) + (c as i128)).div_euclid(8);
                next.push(PNode { is_x: nx, k: nk as u64, a: a_n, b: b_n });
            }
        }
        let nl = depth + 1;
        if next.len() > 40_000 {
            next.select_nth_unstable_by(40_000, |a, b| b.k.cmp(&a.k));
            next.truncate(40_000);
        }
        std::mem::swap(&mut beam, &mut next);
        if nl >= 12 {
            beam.sort_unstable_by(|a, b| b.k.cmp(&a.k));
            let take = 3_500.min(beam.len());
            let p8_l = pow8[nl];
            let step3 = 3 * p8_l;
            for node in &beam[..take] {
                let rem3 = node.a % 3;
                let need = (2 - rem3 + 3) % 3;
                let m0 = if (nl & 1) == 0 { need } else { (need * 2) % 3 };
                let a_tilde = node.a + m0 * p8_l;
                let n1_base = if a_tilde >= h_floor {
                    a_tilde
                } else {
                    let q = (h_floor - a_tilde + step3 - 1) / step3;
                    a_tilde + q * step3
                };
                seeds.push((n1_base as u128, step3 as u128, nl));
            }
        }
    }

    let shifts: u128 = 1_000;
    let total_starts = (seeds.len() as u64) * (shifts as u64);
    let seeds = Arc::new(seeds);
    let idx = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::with_capacity(n_threads);
    for _ in 0..n_threads {
        let sc = Arc::clone(&seeds);
        let ic = Arc::clone(&idx);
        handles.push(thread::spawn(move || {
            let mut z_cnt = 0u64;
            let mut bad_cnt = 0u64;
            let mut t113_cnt = 0u64;
            let mut max_k = 0u128;
            let mut max_st = 0u32;
            let mut promo_big = 0u64;
            let mut best_ov = (f64::INFINITY, 0u128, 0u128, 0u32, 0usize);
            let mut best_113 = (f64::INFINITY, 0u128, 0u128, 0u32, 0usize);
            loop {
                let i = ic.fetch_add(1, Ordering::Relaxed);
                if i >= sc.len() { break; }
                let (base, step3, l_pref) = sc[i];
                let mut n1 = base;
                for _ in 0..shifts {
                    let (hz, kz, nf, _nu, is_bad, st) = run_phase_u128_from(true, 0, n1, 0, &mut promo_big);
                    if st > max_st { max_st = st; }
                    if hz {
                        z_cnt += 1;
                        if kz > max_k { max_k = kz; }
                        if is_bad { bad_cnt += 1; eprintln!("!!! SWEEP COUNTEREXAMPLE: n1={} kz={} st={} !!!", n1, kz, st); }
                        let lr = nf.log10() - (12.0 * (kz as f64) + 12.0).log10();
                        if lr < best_ov.0 { best_ov = (lr, n1, kz, st, l_pref); }
                        if st >= 113 {
                            t113_cnt += 1;
                            if lr < best_113.0 { best_113 = (lr, n1, kz, st, l_pref); }
                        }
                    }
                    n1 += step3;
                }
            }
            (z_cnt, bad_cnt, t113_cnt, max_k, max_st, best_ov, best_113)
        }));
    }
    let (mut tz, mut tb, mut t113, mut mk, mut ms) = (0u64, 0u64, 0u64, 0u128, 0u32);
    let mut bo = (f64::INFINITY, 0u128, 0u128, 0u32, 0usize);
    let mut b113 = (f64::INFINITY, 0u128, 0u128, 0u32, 0usize);
    for h in handles {
        let (z, b, c113, k, s, o, o113) = h.join().unwrap();
        tz += z; tb += b; t113 += c113;
        if k > mk { mk = k; }
        if s > ms { ms = s; }
        if o.0 < bo.0 { bo = o; }
        if o113.0 < b113.0 { b113 = o113; }
    }
    println!(
        "Sweep complete ({:.2}s): starts={} z_exits={} bad={} t>=113={} max_k={} max_T={} tightest=10^{:.4} (n1={}) tightest_T>=113=10^{:.4} (n1={})",
        t0.elapsed().as_secs_f64(), total_starts, tz, tb, t113, mk, ms, bo.0, bo.1, b113.0, b113.1
    );
}

// ============================================================================
// Self-Verification & CLI
// ============================================================================

fn run_verify() {
    let t0 = Instant::now();
    // 1. Step 0 baseline check [41, 2_000_000)
    let base = run_parallel_scan(2_000_000, 4);
    assert_eq!(base.starts, 666_653);
    assert_eq!(base.z_hits, 218_508);
    assert_eq!(base.bad_hits.len(), 0);
    let mr = base.min_ratio_all.as_ref().unwrap();
    assert_eq!((mr.n1, mr.k, mr.n_u128, mr.steps), (44, 2, Some(74), 4));
    println!("[PASS] Step 0 baseline [41, 2_000_000): 666,653 starts, 218,508 Z-hits, 0 bad-Z, min ratio 74/36 at n1=44");

    // 2. Witness verification
    let witnesses: [(&str, u128, u32, bool); 8] = [
        ("17", 2, 3, true),
        ("20", 2, 2, true),
        ("23", 17, 9, true),
        ("167", 8, 4, false),
        ("10712032748", 452, 17, false),
        ("7973117447", 16888265, 279, false),
        ("47073752780", 37040, 332, false),
        ("10304220925425321293644593090043174017554", 62090015, 50, false),
    ];
    for (n1_s, exp_k, exp_t, exp_bad) in witnesses {
        let (hz, kz, _lr, _r, ib, st) = run_full_phase_big(&BigUint::from_dec(n1_s));
        assert!(hz && kz == exp_k && st == exp_t && ib == exp_bad, "Witness mismatch for {}", n1_s);
    }
    println!("[PASS] All 8 exact witness orbits (tiny bad-Z + 50B scan + 1e40 beam) verified");

    // 3. Mod-2^16 exact DP & BnB soundness recovery of tiny bad-Z hits (h_min=5, T=2..=20)
    let ub16 = mod2m_pull_parallel(60, 16, 4);
    assert_eq!(ub16[2], 5);
    assert_eq!(ub16[9], 113);
    assert_eq!(ub16[49], 41_207_447);
    assert_eq!(ub16[50], 92_716_763);
    let ut = Arc::new(UTable::build(5_000, 25, &ub16));
    let mut p8 = vec![1i128; 25];
    let mut p9 = vec![1i128; 25];
    for i in 1..25 { p8[i] = p8[i - 1] * 8; p9[i] = p9[i - 1] * 9; }
    let (p8, p9) = (Arc::new(p8), Arc::new(p9));
    let mut hits = Vec::new();
    for t in 2..=20 { hits.extend(bnb_parallel(&ut, &p8, &p9, t, 5, 4).hits); }
    hits.sort();
    assert_eq!(hits, vec![(17, 2, 26), (20, 2, 26), (23, 17, 80)]);
    println!("[PASS] Exact DP & 2-adic BnB soundness check (h_min=5, T=2..=20) recovered {:?}", hits);
    println!("All verifications passed in {:.2}s!", t0.elapsed().as_secs_f64());
}

fn load_ub(path: &str) -> Vec<u128> {
    let txt = fs::read_to_string(path).expect("failed to read UB table file");
    let mut ub = vec![0u128; 200];
    for line in txt.lines() {
        let p: Vec<&str> = line.split_whitespace().collect();
        if p.len() == 3 {
            let t: usize = p[0].parse().unwrap();
            let u: u128 = p[2].parse().unwrap();
            if t < ub.len() { ub[t] = u; }
        }
    }
    ub
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("verify");
    match cmd {
        "verify" => run_verify(),
        "dp" => {
            let m_bits: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(28);
            let max_t: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(170);
            let out_path = args.get(4).map(|s| s.as_str());
            let t0 = Instant::now();
            let ub = mod2m_pull_parallel(max_t, m_bits, 16);
            let lb = beam_lower_bound(max_t.min(120), 800_000);
            let mut exact_pref = 0usize;
            for t in 2..=max_t.min(120) {
                assert!(ub[t] >= lb[t]);
                if ub[t] == lb[t] && (exact_pref == t - 1 || (t == 2 && exact_pref == 0)) { exact_pref = t; }
            }
            println!("Mod-2^{} DP done in {:.2}s | exact prefix T=2..={}", m_bits, t0.elapsed().as_secs_f64(), exact_pref);
            for t in [2, 9, 49, 50, 70, 80, 90, 94, 95, 96, 100, 110, 112, 120] {
                if t <= max_t {
                    println!("  T={:3} | LB={:20} | UB={:20} | Nmax_UB={:15}", t, if t < lb.len() { lb[t] } else { 0 }, ub[t], exact_n_upper_c5(t, ub[t]));
                }
            }
            if let Some(p) = out_path {
                let mut s = String::new();
                for t in 1..=max_t { s.push_str(&format!("{} {} {}\n", t, if t < lb.len() { lb[t] } else { 0 }, ub[t])); }
                fs::write(p, s).unwrap();
                println!("Wrote UB table to {}", p);
            }
        }
        "scan" => {
            let horizon: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(50_000_000_000);
            let threads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(16);
            let t0 = Instant::now();
            let res = run_parallel_scan(horizon, threads);
            let dt = t0.elapsed().as_secs_f64();
            println!(
                "Scan [41, {}) done in {:.2}s ({:.2}M/s on {} threads): starts={} z_hits={} bad={} u128={} big={}",
                horizon, dt, (res.starts as f64) / dt / 1e6, threads, res.starts, res.z_hits, res.bad_hits.len(), res.promo_u128, res.promo_big
            );
            println!("  Global min ratio: {:?}", res.min_ratio_all);
            println!("  Bucket mins:      {:?}", res.min_ratio_buckets);
            println!("  Max k on Z-exit:  {:?}", res.max_k_hit);
            println!("  Max Z-steps:      {:?}", res.max_z_steps_hit);
        }
        "bnb" => {
            let ub_path = args.get(2).expect("usage: bnb <ub_table_path> [H] [t_start] [t_end] [threads]");
            let h_min: i128 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(50_000_000_000);
            let t_start: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(96);
            let t_end: usize = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(112);
            let threads: usize = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(16);
            let ub = load_ub(ub_path);
            let ut = Arc::new(UTable::build(60_000, t_end + 5, &ub));
            let mut p8 = vec![1i128; 36];
            let mut p9 = vec![1i128; 36];
            for i in 1..36 { p8[i] = p8[i - 1] * 8; p9[i] = p9[i - 1] * 9; }
            let (p8, p9) = (Arc::new(p8), Arc::new(p9));
            for t in t_start..=t_end {
                let ts = Instant::now();
                let st = bnb_parallel(&ut, &p8, &p9, t, h_min, threads);
                println!(
                    "  T={:3} | U(X,0,T)={:15} | nodes={:12} | leaves={:11} | max_d={:2} | hits={} | {:.3}s",
                    t, ut.get(true, 0, t), st.nodes, st.leaves_sim, st.max_depth, st.hits.len(), ts.elapsed().as_secs_f64()
                );
            }
        }
        "density" => {
            let max_t: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(52);
            run_density(max_t);
        }
        "beam" => {
            let h_floor: u128 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(50_000_000_000);
            let threads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(16);
            run_beam(h_floor, threads);
        }
        "sweep" => {
            let h_floor: i128 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(50_000_000_000);
            let threads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(16);
            run_sweep(h_floor, threads);
        }
        _ => eprintln!("Unknown subcommand: {}. Use verify | dp | scan | bnb | density | beam | sweep", cmd),
    }
}
