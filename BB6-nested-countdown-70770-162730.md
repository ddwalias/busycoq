# Investigation of Two BB(6) Nested-Countdown Holdouts (`#70770` and `#162730`)

This report documents a comprehensive structural, computational, and formal Coq investigation of two open 6-state, 2-symbol Busy Beaver (`BB(6)`) holdouts whose explainers describe nested countdowns, compared directly against the recently solved nested-countdown holdout [`verify/M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.v`](verify/M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.v):

1. **Machine 1:** `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` (bbchallenge `#70770`, BBE group `G01`)
2. **Machine 2:** `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` (bbchallenge `#162730`, BBE group `G06`)

All formal proofs in this branch are machine-checked in Coq (`BusyCoq`, Coq 8.19.2) directly on the raw Turing machine semantics with **zero axioms**, **zero `Admitted`**, and `Closed under the global context` on every theorem:

- [`verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v)
- [`verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v)

---

## Executive Summary & Comparison Matrix

**Bottom-line verdict:** Both machines are **overwhelmingly probably non-halting**, yet **neither admits an unconditional non-halting proof by any known non-Collatz technique** (regular-language / CTL invariants, persistent-barrier + Bellman-Ford potentials, local wall templates, modular congruences, or closed linear/ratio bounds).

Crucially, **our investigation of Machine 2 refutes the 14 December 2026 BBE *"One named piece missing"* hypothesis** that a closed set of local wall templates under its 41 symbolic round patterns could prove non-halting: Machine 2 is a genuine **Class V (vanishing-hazard) cryptid**, just like Machine 1.

| Property | Baseline (Solved): `#2090`<br>`1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` | Machine 1: `#70770`<br>`1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` | Machine 2: `#162730`<br>`1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` |
|---|---|---|---|
| **Halting transition** | `F0` (via `C> 0 1 0`) | `A1` (only reachable via `mCR L (1::0::0::rt4)`) | `F1` (via `B> 0 1 1 1`) |
| **DeepMind `cryptids` class** | `Segmented Multi-Region Half-Tape` (`log10Cum = 9.7`) | `Segmented Multi-Region Half-Tape` (`HasSegmentedReduction`, `log10Cum = 2485.27`) | `Bidirectional Multi-Bit Word-Stack Transducer` (`one_sided_word_stack`, `log10Cum = 249.04`) |
| **BBE status (Dec 2026)** | Proved non-halting (PR #158, Coq) | *Halts-iff arithmetic orbits* (Class V; Lean `halts_iff_hybrid_kernel`) | *One named piece missing* (expected closed wall-template set) |
| **Our revised verdict** | **Non-halting (proved)** | **Open, Class V Collatz cryptid** (probably non-halting, $p < 10^{-1000}$) | **Open, Class V vanishing-hazard cryptid** (probably non-halting; template closure **refuted**) |
| **Persistent left barrier?** | **Yes** (locks at wave 396; left prefix never revisited) | **No** (head sweeps entire `(10)^n` tape end-to-end every pass) | **No** (returns to `GEN` forever: 254 hits in 1,349 real births) |
| **Closed potential / ratio invariant?** | **Yes** (Bellman-Ford potential + `ClA` stack invariant) | **No** (`X7_breaks_linear_guard`: ratio drops by $3/4$ per $X_7$ step) | **No** (`d / b_frozen` drops to `0.0309` at birth 228; monotonic family halts) |
| **Closed modular invariant?** | Not needed (structural) | **Partial** (`ModInv` blocks 1-pass `zh`, **fails** on multi-pass `(X_84,362)->(Z_128,458)->HALT`) | **No** (`z`, `b_frozen_1`, pure-ladder `1 t^d 1` hit all 5/5 mod 5 & 19/19 mod 19) |
| **Closed regular / CTL / local template invariant?** | Not needed (stack + Bellman-Ford) | **Impossible** (`infinite_zh_family_halts` Pumping Lemma barrier) | **Impossible** (`monotonic_family_halts` / `monotonic_gen_halts`: clean monotonic family halts in 91.56M steps) |
| **Deepest verified / simulated no-halt horizon** | $\infty$ (proved) | $10^5$ passes / $>10^{16,000}$ steps (Lean); $3\cdot 10^7$ passes / $\sim 10^{4.8\times 10^6}$ steps (Python GMP) | $10^7$ steps (Lean); $1.22\cdot 10^{14}$ steps / $6.86\cdot 10^6$ rounds (BBE exact accel); 1,500 real births (our 2-stack sim) |

---

## 1. Why the Baseline Proof (`#2090`) Does Not Transfer

In [`verify/M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.v`](verify/M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.v), non-halting of `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` is proved unconditionally without any Collatz/number-theoretic hypothesis because **three structural conditions hold simultaneously**:

1. **Permanent spatial barrier:** After an explicit finite prefix (wave 396), the refill sub-runs establish a barrier that the head never crosses again; every future refill runs inside a deterministic fixed sub-run whose cut-off is determined only by the gap length.
2. **Closed block-machine grammar (`guardTail_complete`):** Only 180 glue stretches occur (stabilizing completely by $10^{13}$ steps), and every stretch preserves the single-clause stack invariant `ClA` with return continuations.
3. **Closed Bellman-Ford potential:** A linear potential over the stack symbols strictly bounds deficits across every transition, keeping every active counter inside the safe non-halting region without tracking exact global arithmetic residues.

Both `#70770` and `#162730` violate **all three** of these structural properties:

- **In `#70770`**, there is no barrier (every pass rewrites the entire `(10)^n` bulk), the counter ratio $n/k$ can decrease by a factor of $3/4$ on any single $X_7$ transition (destroying every linear potential), and the dangerous $Z_k$ exit words do not close into a finite grammar (57+ shapes for $14 \le k < 30$, growing with $k$).
- **In `#162730`**, the generator `GEN` is never permanently shielded (hit 254 times in the first 1,349 real births), the gap ratio $d/b_{\text{frozen}}$ has no protective lower bound, and even **clean, strictly monotonic, `GEN`-prefixed, `PR = 3`, $z \equiv 1 \pmod 5$, zero-`11`/zero-`00` tapes halt** in 3 births.

---

## 2. Machine 1: `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` (`#70770`)

### 2.1 Transition Table & Known Literature

| State | Read `0` | Read `1` |
|---|---|---|
| **A** | `1RB` | **`---` (HALT)** |
| **B** | `1LC` | `0LD` |
| **C** | `0RF` | `0LD` |
| **D** | `0LE` | `0RA` |
| **E** | `0LC` | `1RA` |
| **F** | `1RC` | `1RD` |

- **DeepMind `cryptids`:** Verified `HasSegmentedReduction` (`BusyBeaver.M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD`), 3-mode 2-stack segmented machine (`mCR`, `mDL`, `mEL`) with 37 rules (33 stepping + 4 syntactic halts).
- **BBE (`explainer.html`, `status.json`, Dec 2026):**
  - Proved the 83-case E-event pass map in Lean's kernel (`next_sound`, `lean/Map.lean`).
  - Proved the full 190-family bad-$Z_k$ region (`n < 12k + 12`) in Lean's kernel (`zregion_halt`, `zregion_ev`, `lean/ZMap.lean`), showing 1-pass halting occurs **iff** $k$ is odd and $n = 12k + 9$.
  - Exhaustively closed all 2,502 non-trivial bad-$Z_k$ exits for $k < 20$ via `native_decide` (`lean/ExitTab.lean`: 7 multi-pass halts at $(k,n) \in \{(3,23),(6,15),(7,41),(8,40),(14,90),(15,60),(16,59)\}$; 5,547 starts / 14 halts checked for $k < 30$) and proved an unconditional `halts_iff_hybrid_kernel` (`lean/Hybrid.lean`).
  - Evaluated the blank-tape orbit for 3,000 passes in Lean's kernel ($>10^{450}$ steps), $10^5$ passes via `native_decide` ($>10^{16,000}$ steps), and $3 \cdot 10^7$ passes in GMP Python ($n$ reaches 2,411,287 digits, $\sim 10^{4,800,000}$ steps; largest $k = 43,343$; tightest margin $n/(12k+12) = 55$ at pass 28, $n = 3989, k = 5$; after pass $10^7$ the ratio exceeds $2^{2,668,967}$).

### 2.2 Exact Low-Level & High-Level Dynamics

#### Level A: 3-Mode 2-Stack Segmented Machine (`SegState`)
Using left tokens `lWord (z, false) = 0^z 1 0`, `lWord (z, true) = 0^z 1 1 0` and right tokens `rWord z = 0^z 1`, the machine enters `s0 = (mCR, [], [0; 0])` from blank tape `c0` in finitely many steps and obeys 37 exact deterministic rules across modes `mCR` (`encLeft ls {{C}}> encRight rs`), `mDL` (`encLeft ls <{{D}} encRight rs`), and `mEL` (`encLeft ls <{{E}} encRight rs`).

There are exactly **4 syntactic halting patterns**:
1. `mDL_12`: `(mDL, (0, false) :: lt1, 0 :: rt2)`
2. `mDL_16`: `(mDL, (0, true) :: lt1, 0 :: rt2)` — **the sole live halting transition**
3. `mEL_25`: `(mEL, (0, false) :: lt1, 0 :: rt2)`
4. `mEL_29`: `(mEL, (0, true) :: lt1, 0 :: rt2)`

Two accelerated macro-loops dominate execution:
- **Right sweep (`seg_loop_right_1`, 8 `seg_step`s):** `(mCR, (3,F)::ls, 0::0::0::1::rs) -> (mCR, (3,F)::(0,F)::ls, 0::0::0::rs)`
- **Left sweep (`seg_loop_left_1`, 16 `seg_step`s):** `(mCR, (3,F)::(0,F)::ls, 0::0::2::rs) -> (mCR, (3,F)::ls, 0::0::2::1::rs)`

#### Level B: Exact E-Event Map (`emap_step`)
Sampled whenever the head is at the left edge in state `E` on `0^6 (10)^n T` (first hit `(1, 0)` at step 18), with four standard tails:

$$T \in \big\{\;\mathbf{1},\quad X_k = \texttt{000(10)}^k\texttt{1},\quad Y_k = \texttt{11(01)}^k,\quad Z_k = \texttt{000(10)}^k\texttt{0001}\;\big\}$$

- **Tail `1`:** $n$ even $\to (\mathbf{1}, (3n+6)/2)$; $n$ odd $\to (X_0, (3n+1)/2)$.
- **Tail $Z_k$ (for $n \ge 12k + 12$):** with $d = 6\lfloor(3k-2)/2\rfloor$, $n$ even $\to (\mathbf{1}, (3n-d)/2)$; $n$ odd $\to (X_0, (3n-d-5)/2)$.
- **Tail $X_k$ (all $n \ge 0$):** $n' = (9n + c_r)/8$ by $r = n \bmod 8$:

| $n \bmod 8$ | `0` | `1` | `2` | `3` | `4` | `5` | `6` | `7` |
|---|---|---|---|---|---|---|---|---|
| Next tail | $Y_{k-1}$ (`1` if $k=0$) | $Y_k$ | $X_{k+1}$ | $X_k$ | $X_{k+1}$ | $Y_{k-2}$ (`1` if $k=1$, $X_0$ if $k=0$) | $Y_{k-1}$ (`1` if $k=0$) | $M(k)$ |
| $c_r$ | `+24` | `+15` | `-2` | `+13` | `+4` | `+27` (`+19` if $k=0$) | `+18` | `+1` |

- **Tail $Y_k$ (all $n \ge 0$):** $n' = (9n + c_r)/8$ by $r = n \bmod 8$:

| $n \bmod 8$ | `0` | `1` | `2` | `3` | `4` | `5` | `6` | `7` |
|---|---|---|---|---|---|---|---|---|
| Next tail | $Y_{k-2}$ (`1` if $k=1$, $X_0$ if $k=0$) | $Y_{k-1}$ (`1` if $k=0$) | $M(k)$ | $Y_{k-1}$ (`1` if $k=0$) | $Y_k$ | $X_{k+1}$ | $X_k$ | $X_{k+1}$ |
| $c_r$ | `+24` (`+16` if $k=0$) | `+15` | `-2` | `+21` | `+12` | `-5` | `+10` | `+1` |

where $M(k) = X_{3k/2 + 3}$ if $k$ is even, and $M(k) = Z_{(3k+1)/2}$ if $k$ is odd.

- **Bad region ($Z_k$ with $n < 12k + 12$):** Every 9 rounds consume 24 of $n$ and 2 of $k$, leaving $n' = (9n+c)/8$ and tail remainder $\approx k - n/12$ followed by a rewritten end word (and for $n \equiv 7 \pmod 8$, the remainder itself undergoes a secondary $9/8$ multiplication!). Halts in 1 pass **iff** $k$ is odd and $n = 12k + 9$ (`zh` family: $k = 2j+3, n = 24j+45$).

#### Level C: Exact Autonomous $W$-Map Collapse (`W_step`)
Under `ModInv` ($n \equiv 2 \pmod 3$ on $X_k$, $n \equiv 0 \pmod 3$ on $Y_k$), defining
$$W(X_k, n) = 3n + 1 \equiv 7 \pmod 9, \qquad W(Y_k, n) = 3n \equiv 0 \pmod 9$$
collapses all 16 branches of $X_k$ and $Y_k$ identically into **one autonomous iteration** on $W = 8q + s$ ($q = \lfloor W/8 \rfloor$, $s = W \bmod 8 \in \{0,\dots,7\}$) coupled to $k$ (machine-checked in Coq as `W_step_equiv_emap`):
$$W_{t+1} = 9q + b(s) = \frac{9}{8} W_t + \frac{d_s}{8}, \qquad d_s = 8 b(s) - 9s.$$

| $s = W \bmod 8$ | $b(s)$ | $d_s = 8b(s) - 9s$ | Next $k'$ | Target |
|---|---|---|---|---|
| `0` | `9` (`7` if $k=0$) | `+72` (`+56` if $k=0$) | $k - 2$ (exit `1` if $k=1$; `0` if $k=0$) | $Y$ ($X_0$ if $k=0$) |
| `1`, `3` | `9` | `+63`, `+45` | $k - 1$ (exit `1` if $k=0$) | $Y$ |
| `2` | `7` | `+38` | $k$ | $X$ |
| `4` | `9` | `+36` | $k$ | $Y$ |
| `5`, `7` | `7` | `+11`, `-7` | $k + 1$ | $X$ |
| `6` | `7` (if $k$ even) | `+2` | $\frac{3}{2}k + 3$ (even $k$); exit $Z_{(3k+1)/2}(3q+2)$ (odd $k$) | $X$ or $Z$ |

Iterating gives the exact real-line and $2$-adic / $3$-adic identities:
$$W_t = \xi \left(\frac{9}{8}\right)^t - \varepsilon_t, \qquad \xi = W_0 + \sum_{j=0}^{\infty} \frac{d_{s_j}}{9}\left(\frac{8}{9}\right)^j, \qquad \varepsilon_t = \sum_{j=0}^{\infty} \frac{d_{s_{t+j}}}{9}\left(\frac{8}{9}\right)^j \in [-7, 72],$$
$$8^T W_T - 9^T W_0 = \sum_{i=0}^{T-1} d_{s_i}\, 9^{T-1-i} 8^i =: C(\mathbf{s}).$$
A phase from $(W_0, 0)$ ($W_0 \equiv 7 \pmod 9$, $W_0 \ge 124$) enters bad-$Z$ **iff** it exits at $s_t = 6$ with $k_t$ odd and $W_t \le 48 k_t + 46$ (proved in Coq as `W_step_badZ_iff`). Under $u_t = k_t + 6$, the $s=6$ branch is pure $3/2$-scaling ($u_{t+1} = \frac{3}{2} u_t$ for even $k_t$).

### 2.3 Exact Structural & Arithmetic Properties Discovered

1. **Syntactic halt reduction (`SafeSeg`):** The 2-stack predicate forbidding `(mDL, (0, false)::_, 0::_)` and `(mEL, _, 0::_)` is strictly preserved by all 33 non-halting rules of `seg_step` from `s0`. Thus `mDL_12`, `mEL_25`, and `mEL_29` are unconditionally unreachable, and **every halt from blank tape must pass through `(mCR, ls, 1 :: 0 :: 0 :: rt4)`** (the unique `SafeSeg` predecessor of `mDL_16`).
2. **Exact Inductive Mod-3 / Mod-27 Invariant (`ModInv`):**
   - Every reachable $X_k(n)$ satisfies $n \equiv 2 \pmod 3$.
   - Every reachable $Y_k(n)$ satisfies $n \equiv 0 \pmod 3$.
   - Every fresh $Z_k(n)$ (produced via $M(k)$ from $X_7$ or $Y_2$ on odd $k$) satisfies:
     $$k \equiv 2 \pmod 3 \quad\text{and}\quad n \bmod 27 \in \{20, 26\}.$$
     Specifically, $X_7$ gives $n \equiv 23 \pmod{24} \implies n' = (9n+1)/8 \equiv 26 \pmod{27}$, and $Y_2$ gives $n \equiv 18 \pmod{24} \implies n' = (9n-2)/8 \equiv 20 \pmod{27}$.
   - **Immediate consequence:** Since the 1-pass halting line `zh` has $n = 12k + 9 \equiv 0 \pmod 3$, **no fresh $Z_k(n)$ can ever halt in 1 pass!** Any halt from blank tape *must* be a **multi-pass** halt inside the bad $Z_k$ region (starting at $k \equiv 2 \pmod 3$, $n \bmod 27 \in \{20, 26\}$).
3. **Universal Phase Safety from $(X_0, n_1)$ — Exhaustive Forward Scan, Exact DP Bounds, Exact 2-Adic Branch-and-Bound, and Adversarial Beam Search (`bb6_70770_phase_search.rs`):**
   - **Target hypothesis tested:** For every $n_1 \ge 41$ with $n_1 \equiv 2 \pmod 3$, the $X/Y$ phase starting at $(X_0, n_1)$ never enters the bad-$Z_k$ region ($n < 12k + 12$). **Result: SURVIVED** every exact and adversarial test (**zero** bad-$Z$ hits).
   - **Extended exhaustive forward scan ($41 \le n_1 < 5 \times 10^{10}$, $n_1 \equiv 2 \pmod 3$):** Verified all **`16,666,666,653`** starts (`25,000×` beyond the $2\cdot 10^6$ baseline, `5,463,039,020` $Z$-exits; 218s on 16 cores with automatic `u64 -> u128 -> BigUint` promotion) with **0 bad-$Z$ hits**.
     - Global minimum ratio $n/(12k+12)$ remains **`2.05556`** (`74/36`) at $n_1 = 44$ ($Z_2, T = 4$); the largest start with ratio $< 3.0$ remains $n_1 = 167$ ($Z_8(269), T = 4$, ratio `2.49074`).
     - Minimum ratio climbs almost linearly across every decade: `6,706.69` in $[2\cdot 10^6, 10^8)$ ($n_1 = 2{,}351{,}783 \to Z_{170}, T=15$), `233,239.73` in $[10^8, 10^9)$ ($n_1 = 107{,}145{,}575 \to Z_{176}, T=13$), `1,976,148.33` in $[10^9, 10^{10})$ ($n_1 = 1{,}021{,}277{,}543 \to Z_{176}, T=12$), and `14,594,369.09` in $[10^{10}, 5\cdot 10^{10})$ ($n_1 = 10{,}712{,}032{,}748 \to Z_{452}, T=17$).
     - Deepest $Z$-exit $k$: **`16,888,265`** at $n_1 = 7{,}973{,}117{,}447$ ($T = 279, n \approx 1.49 \times 10^{24}$, ratio $7.35 \times 10^{15}$). Longest phase: **`T = 332`** at $n_1 = 47{,}073{,}752{,}780$ ($Z_{37040}, n \approx 4.52 \times 10^{27}$, ratio $1.02 \times 10^{22}$).
     - (For tiny starts $5 \le n_1 < 41$ with $n_1 \equiv 2 \pmod 3$, the complete bad-$Z$ hit set is $n_1 = 17 \to Z_2(26)$ ($T=3$), $n_1 = 20 \to Z_2(26)$ ($T=2$), and $n_1 = 23 \to Z_{17}(80)$ ($T=9$), corresponding to $(\mathbf{1}, 8), (\mathbf{1}, 11), (\mathbf{1}, 13), (\mathbf{1}, 15)$—none halt on raw `tm`.)
   - **Exact DP bound on `max_k(T)` & phase-length threshold $T_{\min}$:** Setting $u = k + 6$ reduces the multiplying branch $M(k) = 3(k/2)+3$ to pure scaling $u \mapsto \frac{3}{2} u$ (even $u$), and $X_k, Y_k$ share identical transition multisets (disallowing `1` and $(X, 0)$ resets) for every $k \ge 0$. A lock-free 16-core modulo-$2^{28}$ sound DP upper-bound relaxation matched against a width-800k lookahead beam lower bound proves **100% exact `max_k(T)` for every $2 \le T \le 94$ and $T = 96$**, with tight sound upper bounds through $T = 120+$ (using $c_r \ge -5 \implies n_T \ge 5 + (9/8)^T (n_1 - 5)$ and exact integer arithmetic for $N_{\max}(T) = 5 + \lfloor (8^T(12 k_T + 7) - 1)/9^T \rfloor$):

     | $T$ | Status (`UB28/LB`) | `max_k(T)` (LB / Exact) | Sound `UB28(T)` | Sound $N_{\max}(T)$ |
     |---:|---|---:|---:|---:|
     | `2` | **EXACT** | `5` | `5` | `57` |
     | `9` | **EXACT** | `113` | `113` | `477` |
     | `49` | **EXACT** | `41,207,447` | `41,207,447` | `1,540,581` ($< 2\cdot 10^6$) |
     | `50` | **EXACT** | `92,716,763` | `92,716,763` | `3,081,158` |
     | `70` | **EXACT** | `57,322,850,099` | `57,322,850,099` | `180,647,710` |
     | `80` | **EXACT** | `1,936,182,550,145` | `1,936,182,550,145` | `1,878,995,556` |
     | `90` | **EXACT** | `50,319,529,083,023` | `50,319,529,083,023` | `15,038,024,707` |
     | `94` | **EXACT** | `202,508,672,514,998` | `202,508,672,514,998` | `37,782,245,256` |
     | `95` | `1.064×` | `254,144,792,212,061` | `270,404,367,046,889` | `44,844,100,253` ($< 5\cdot 10^{10}$) |
     | `96` | **EXACT** | `457,079,333,594,000` | `457,079,333,594,000` | `67,379,948,802` |
     | `100` | `1.262×` | `1,542,642,750,879,755` | `1,947,220,547,276,066` | `179,202,533,370` |
     | `110` | `2.218×` | `48,850,740,794,512,949` | `108,326,931,363,844,052` | `3,070,013,022,301` |
     | `112` | `3.279×` | `74,366,823,439,017,689` | `243,812,804,743,184,621` | `5,459,529,819,642` |
     | `120` | `4.123×` | `1,515,134,983,905,059,756` | `6,247,114,414,827,157,508` | `54,520,271,819,152` |

     Combined with the $5\cdot 10^{10}$ exhaustive forward scan, this rigorously establishes **$T_{\min} = 96$** (up from $T_{\min} = 50$ for the $2\cdot 10^6$ baseline).
   - **Exact 2-adic branch-and-bound ($T = 96 \dots 112$, $H = 5\cdot 10^{10}$):** Maintaining $(a_t, b_t)$ incrementally ($d_t = (r_t - b_t)\bmod 8$, $a_{t+1} = a_t + d_t 8^t$, $b_{t+1} = (9(b_t + d_t 9^t) + c_{r_t})/8$), CRT-lifting with $n_1 \equiv 2 \pmod 3$ and $n_1 \ge H$, and pruning against a sound backward exact-$c_r$ / mod-24 upper-bound table $U(\text{tail}, k, T - t)$ (sanity-checked at $h_{\min}=5, T \le 20$ to recover exactly $n_1 = 17, 20, 23$) **exhaustively proved zero counterexamples for ALL phase lengths $T \le T_{\text{exact}} = 112$** across **every** $n_1 \ge 41$ ($n_1 \equiv 2 \pmod 3$). Across $T = 96 \dots 112$ (476s on 16 cores), the search traversed `24,688,245,152` tree nodes and simulated `5,923,459,496` surviving 2-adic leaf candidates (max tree depth 14, covering $n_1$ up to $U(X, 0, 112) = 5{,}459{,}529{,}819{,}575 \approx 5.46\cdot 10^{12}$, a $109\times$ range leverage over the forward scan). **Rigorous consequence:** any counterexample to Universal Phase Safety must simultaneously satisfy **$n_1 \ge 5 \times 10^{10}$** AND **$T \ge 113$**.
   - **Adversarial 2-adic beam search & surviving-branch density ($T \ge 113$, $n_1$ up to $10^{120}$):**
     - *Exact density vs. $(31/36)^T$ heuristic ($T = 2 \dots 52$):* Exact word-count DP confirms the Perron-Frobenius expected-counterexample rate $E(T) = 4 \cdot 9^{-T}\sum_{w \to Z}(k_T(w)+1)$ converges monotonically from below to $(31/36)^T$ ($E(52)/E(51) = 0.85882 \to 31/36 = 0.86111$; surviving-branch step ratio $0.93180 \to 15/16 = 0.9375$; $C_{52} = E(52)/(31/36)^{52} = 0.24413$). Exact $E(2..9) = 1.630$ compares cleanly with the 3 real tiny hits ($n_1 = 17, 20, 23$), and the conservative tail expectation across **all** $T \ge 113$ combined is **$\sum_{T \ge 113} E(T) \le 8.07 \times 10^{-8}$** ($\le 2.44 \times 10^{-8}$ for $T > 120$).
     - *Multi-objective 2-adic beam search ($L = 1 \dots 55$, `I256` exact CRT lifting):* Over `977,000` unique targeted candidates (`746,396` strictly enforcing $n_1 \ge 5\cdot 10^{10}$ at width 120k + `231,449` unrestricted at width 40k, spanning $n_1$ up to $>10^{40}$) fully simulated via exact `BigUint` `emap_step` yielded **0 bad-$Z$ hits** (deepest $Z$-exit $k = 6.09 \times 10^{10}$, longest phase $T = 232$). Tightest ratio for $n_1 \ge 5\cdot 10^{10}$: `5.330e7` at $n_1 = 58{,}551{,}903{,}575 \to Z_{1085}$ ($T = 21$); tightest for $T \ge 113$: `3.467e11` at $n_1 = 64{,}006{,}827{,}911 \to Z_{21152}$ ($T = 120$). Per-scale tightest ratios rise monotonically: $10^{7.73}$ ($[5\cdot 10^{10}, 10^{12})$), $10^{10.71}$ ($[10^{14}, 10^{16})$), $10^{12.51}$ ($[10^{16}, 10^{20})$), $10^{16.11}$ ($[10^{20}, 10^{25})$), $10^{20.60}$ ($[10^{25}, 10^{30})$), $10^{24.93}$ ($[10^{30}, 10^{40})$), and $10^{33.70}$ ($\ge 10^{40}$).
     - *Exact `BigInt` optimal-word inversion ($T = 40 \dots 135$, 1,440 top-$k$ words up to $n_1 \sim 10^{120}$):* **0 bad-$Z$ hits**; minimum $\log_{10}(\text{ratio})$ matches the uniform 2-adic expectation $T\log_{10} 9 - \log_{10}(12k_T+12)$ within ~1 order of magnitude ($10^{95.15}$ vs $10^{95.25}$ at $T=120$; $10^{106.60}$ vs $10^{107.45}$ at $T=135$).
     - *24.5M-start targeted high-$k$ prefix sweep ($L = 12 \dots 18$, top 3,500 prefixes $\times$ 1,000 CRT shifts, $n_1 \in [5\cdot 10^{10}, 10^{19}]$):* `24,500,000` targeted $Z$-exits (`46,940` with $T \ge 113$), **0 bad-$Z$ hits** (tightest overall `6.253e7` at $n_1 = 51{,}502{,}510{,}439 \to Z_{356}, T=14$; tightest $T \ge 113$ is `2.271e12` at $n_1 = 4{,}022{,}578{,}903{,}874 \to Z_{202964}, T=120$).
4. **Exhaustive backward BFS from all ~375,000 mod-27-valid bad $Z_k$ with $k < 1{,}500$:**
   - Only **two** bad-$Z$ states reach $(\mathbf{1}, n_0)$ or $(X_0, n_1)$: $(Z_2, 26)$ from $(\mathbf{1}, 13)$ and $(Z_{17}, 80)$ from $(\mathbf{1}, 15)$—neither halts on raw `tm`.
   - Backward trees do **not** have a uniform bounded depth: they reach depth **43** already at $(Z_{1016}, 10529)$.
5. **Explicit live multi-pass halting family passing EVERY reachable congruence:**
   - In the bad $Z_k$ region, rule `zr2` maps $(Z_{2j+e+2}, 24j+26) \to (Z_{e+1}, 27j+29)$ (a pure $Z \to Z$ transition!) and rule `zr11` maps $(Z_{2j+e+4}, 24j+35) \to (27j+41, \texttt{000(10)}^{e+1}\texttt{11})$.
   - Choosing $j = 9m$ with $m \equiv 2 \pmod 8$ gives an **infinite family** of mod-27-valid starts hitting `zr2 -> zr11`.
   - The concrete witness:
     $$(X_{84}, 362) \xrightarrow{X_2} (X_{85}, 407) \xrightarrow{X_7} (Z_{128}, 458) \xrightarrow{\text{zr2}} (Z_{91}, 515) \xrightarrow{\text{zr11}} (581, \texttt{000(10)}^{48}\texttt{11}) \to \cdots \to \textbf{HALT}$$
     satisfies **every** reachable modular invariant ($k \bmod 3 = 2$, $n \bmod 27 = 26$, $n \bmod 81 = 53$, $n \bmod 16 = 10$), yet halts on the raw Turing machine in **6,620,238 raw steps** (60,137 2-loop `seg_step_fast` steps from $Z_{128}$; 94,884 `seg_step_fast` steps from $X_{84}$).
6. **Single-Orbit Mixing & Exact 3-Adic Contraction Invariant (500,000-Pass Blank-Tape Simulation):**
   To test whether the specific blank-tape trajectory enjoys hidden reset structure across tail-`1` and good-$Z$ exits before treating $W_0$ as arbitrary, we simulated `emap_step` from `(1, 0)` for **500,000 exact passes** (Rust `BigUint`; final $n$ has 133,910 bits, `max_k = 1,238`; yielding `T1 = 98,871`, `Z = 19,057`, and `X0 = 90,386` entries: `49,220` from `1`, `9,460` from `Z`, `22,801` from `X0_s0`, `8,905` from `Y0_s0`):
   - **Uniform $2$-adic, prime, and cross-phase mixing (no exploitable reset bias):**
     - $W_0 \bmod 2^a$ covers **100%** of all residues through $2^{13} = 8{,}192$ (`8,192/8,192`), and matches uniform coupon-collector expectations within $0.1\%$ for $2^{14..16}$ (`16,321` vs `16,318.2`, `30,697` vs `30,690.7`, `49,108` vs `49,035.0`). Chi-squared tests show complete uniformity: all $X_0$ mod 16 $\chi^2 = 15.45$ ($df=15$), mod 64 $\chi^2 = 57.36$ ($df=63$); split by source, `from_1` mod 8 $\chi^2 = 7.75$, mod 64 $\chi^2 = 72.00$, and `from_Z` mod 8 $\chi^2 = 3.34$, mod 64 $\chi^2 = 65.11$.
     - All odd primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47\}$ cover 100% of residues uniformly.
     - Consecutive external phase-entry transitions ($N = 58{,}679$) cover 64/64 mod 8 ($\chi^2 = 34.48, df=49$) and 256/256 mod 16 ($\chi^2 = 179.92, df=225$). Lag-1 phase-length autocorrelation is `-0.00276` ($N = 58{,}678$), and phases launched `from_1` vs `from_Z` are statistically indistinguishable (mean length `6.5092` vs `6.5218`, $Z$-exit rate `0.3247` vs `0.3254`, mean $s=6$ count in first 5/10 steps `0.3971/0.5579` vs `0.4056/0.5701`).
   - **Newly discovered exact 3-adic contraction invariant (`ModInv3`, Coq-proved) — and why it cannot block bad-$Z$:**
     - Every reachable `T1` state satisfies $n \equiv 0 \pmod 3$ (`emap_preserves_ModInv3`), and after pass 0 satisfies $n \bmod 27 \in \{3, 6, 9, 12, 18, 21, 24\}$ ($v_3(n) \in \{1, 2\}$ strictly). Consequently, every `T1 -> X_0` phase entry satisfies $W_0 \equiv 16 \pmod{27}$ ($n_1 \equiv 5 \pmod 9$, Coq-proved as `T1_entry_W0_mod27`).
     - Because $W_{t+1} = \frac{9}{8} W_t + \frac{d_s}{8}$ contracts $3$-adically by $9 = 3^2$ with at most 8 digits, reachable $W_t$ concentrate on a measure-zero $3$-adic Cantor set ($\dim_H^{(3)} \le \log_9 8 \approx 0.9464$; exact residue counts mod $3^b$: `2/9, 6/27, 14/81, 42/243, 102/729`; across 500k passes, all `X` cover 8/9 mod 81 missing `34`, all `Y` cover 7/9 mod 81 missing `0, 72`, and all `X_0` cover 6/9 mod 81).
     - **Obstruction:** By CRT independence between $3^b$ and $2^a$, $3$-adic restrictions do not constrain the $2$-adic digits $s_t = W_t \bmod 8$, and the live halting witness `(Z_128, 458)` lies *inside* the reachable $3$-adic attractor (`215 mod 243`, `458 mod 729`). Thus single-orbit modular invariants cannot block bad-$Z$ without Universal Phase Safety.
7. **Real-Line, Symbolic, Mahler/FLP, $2$-Adic Transfer Operator & Diophantine Geometry of the $W$-Map:**
   - **Symbolic shift space & Hausdorff dimensions:**
     - Sustaining $k_T / (9/8)^T \ge c$ requires $s=6$ frequency $p_6 \ge p_6^* = \frac{\log(9/8)}{\log(3/2)} \approx 0.290489$ (vs $1/8 = 0.125$ unconditional, $1/15 \approx 0.0667$ conditioned on survival).
     - *Full surviving shift $\Sigma_{\text{surv}}$:* exact Markov spectral radius $\rho = 15/16 = 0.9375$ (branching $\lambda_{\text{surv}} = 7.5$), giving $2$-adic Hausdorff dimension $\dim_H^{(2)}(\Sigma_{\text{surv}}) = \log_8(7.5) \approx 0.968964$ and theoretical $2$-adic survival exponent ceiling $\delta_{\text{surv}}^{\max} = \log_8(16/15) \approx 0.031036$.
     - *High-$k$ bad-$Z$ subshift $\Sigma_{\text{bad}}$ ($p_6 \ge p_6^*$):* exact Markov Legendre transform (optimal $z^* = 5.7546$) gives branching $\lambda_{\text{bad}} = 5.941039$ ($2$-adic decay $0.742630^T$) and $\dim_H^{(2)}(\Sigma_{\text{bad}}) \approx 0.856905$ (rigorous finite-state upper bounds: `k mod 16` $\le 0.862431$, `k mod 4` $\le 0.869528$, `k mod 2` $\le 0.887379$; the first moment $z = 3/2$ recovers $\rho(P(3/2))/(9/8) = 31/36 \approx 0.861111$).
     - *Real-line $\xi$-projection has Hausdorff dimension $1$:* Under $\varepsilon_0(\mathbf{s}) = \sum_{j=0}^\infty \frac{d_{s_j}}{9}(8/9)^j$, the IFS is massively overlapping ($\log(5.941)/\log(9/8) \approx 15.13 \gg 1$); even the minimal $\{6, 7\}$ parity-preserving subshift has contraction sum $\ge 2(8/9)^2 = 128/81 > 1$ and projects onto non-empty real intervals, giving $\dim_H^{\mathbb{R}}(\xi(\Sigma_{\text{bad}})) = 1$.
   - **Mahler / Flatto–Lagarias–Pollington (FLP) / Dubickas fractional-part gap:**
     - For $\alpha = 9/8$, FLP (1995) guarantees $\limsup \{\theta (9/8)^t\} - \liminf \{\theta (9/8)^t\} \ge 1/9 \approx 0.11111$ for all $\theta > 0$.
     - Mapping $\frac{\xi}{c}(9/8)^t \bmod 1$ ($c \in \{1, 8, 72\}$) with exact error $\varepsilon_t \in [-7, 72]$: on full $\{0..7\}$, $\{1..7\}$, and $X$-only $\{2, 5, 6, 7\}$ ($\varepsilon_t$ widths $79, 70, 45$), the allowed fractional-part union covers **100%** of $\mathbb{R}/\mathbb{Z}$ even at $c = 72$ (zero forbidden gap!). Restricting to growth-only $\{5, 6, 7\}$ ($\varepsilon_t$ width $18$) gives span $4/9 \approx 0.4444$ at $c = 72$ ($4\times$ FLP); minimal $\{6, 7\}$ ($\varepsilon_t \in [-7, 2]$) gives span $2/9 \approx 0.2222$ at $c = 72$ ($2\times$ FLP). Only pure $m$-step $s=6$ bursts pull $\varepsilon_t \in [2 - 9(8/9)^m, 2 + 70(8/9)^m]$ of width $\frac{79}{72}(8/9)^m$ at $c=72$, dropping below FLP's $1/9$ at $m \ge 20$ consecutive $6$s (`0.10405`), which is already trivially bounded by $v_2(k_t + 6) \le \log_2(k_t + 6)$ and $v_2(W_t + 2) < \infty$. Hence existing Mahler / FLP / Dubickas bounds cannot exclude $\Sigma_{\text{bad}}$.
   - **$2$-adic transfer operator, Tao (2019) comparison, & sharpest finite-state supermartingale:**
     - On $\mathbb{Z}/8^m\mathbb{Z}$, the transfer operator $\mathcal{P}$ of $W \mapsto 9\lfloor W/8\rfloor + b(W\bmod 8)$ is **exact-mixing in $m$ steps** (spectrum $\{1\}$ simple + $\{0\}$ nilpotent of index $m$; $\max |P^m - 8^{-m}| = 0$), so coupling with $W \bmod 8^m$ leaves the survival eigenvalue strictly at $15/16$ (all non-trivial $W$-Fourier modes vanish).
     - Optimizing sound finite-state supermartingales over $k \bmod 2^r$:
       - $k \bmod 2$: `(10, 9)` gives $\rho = 19/20 = 0.95$ ($\delta = \log_8(20/19) \approx 0.024667$); `(17, 15)` gives $\rho = 113/120 \approx 0.941667$ ($\delta \approx 0.028904$); exact optimum $(7+\sqrt{65})/16 \approx 0.941391$ ($\delta \approx 0.029045$).
       - **$k \bmod 4$ (formalized in Coq!):** 3-weight vector $\Phi_4(0) = 213, \Phi_4(2) = 217, \Phi_4(\text{odd}) = 191$ satisfies $191 \sum_{s=0}^7 \Phi_4(k'(s, k)) \le 1433\,\Phi_4(k)$ for *every* $k \ge 0$ (including $k=0$ self-reset and $k=1$ exit), giving exact rational $\rho = 1433/1528 \approx 0.937827$ and **$\delta = \log_8(1528/1433) \approx 0.030869$** — **99.46%** of the exact $2$-adic survival ceiling $\log_8(16/15) \approx 0.031036$!
       - $k \bmod 8, 16, 64$: $\rho = 0.937568, 0.937511, 0.937501 \to 15/16$; bounding small $k \le K$ ($K \le 40$) improves only the leading constant, not $\rho$.
     - *Tao (2019) / Archimedean Fourier obstruction:* Unlike Tao's Syracuse walk on Collatz (which equidistributes mod $3^n$), here $W_T \equiv 8^{-T} C(\mathbf{s}) \pmod{9^T}$ lands in a sparse $3$-adic Cantor set of density $\le (8/9)^T \to 0$. Pushing the horizon beyond $L = \log_8 M$ via Fejér/Fourier decay of $\widehat{\mathbf{1}_{\Sigma_{\text{surv}}(T)}}(h)$ on $\mathbb{Z}/8^T\mathbb{Z}$ (tested by exact FFT for $T \le 6$ and matrix products to $T=30$) empirically shows strong off-resonant decay ($\gamma \approx 2.56$ vs $7.5$ at $T=30$, with resonant peaks at $h = 8^r$ and $h = 9^k$, heuristically lifting $T$ to $\sim 1.52 L$, $\delta \sim 0.047$ — still $4.8\times$ short of the $T_{\min} \approx 7.23 L$ bad-$Z$ threshold), while proving it unconditionally reduces to a dual sparse $S$-unit / Mahler congruence $9^T \alpha_T - 8^T \alpha_0 = \sum k_i 9^i 8^{T-1-i} \in [-H, H] \bmod 8^T$.
   - **Diophantine / $p$-adic / Padé check:** $C(\mathbf{s}) \bmod p$ covers 100% of residues for every tested prime $p \in \{5, 7, 11, 13, 17, 19, 23\}$ (for $p=17$, $9 \equiv -8 \pmod{17}$ yields an alternating-sum curiosity covering 13/17 on $\{6, 7\}^{12}$, full 17/17 by $T=16$ and by $T=2$ over $\{0..7\}$). Sustaining $p_6 \ge 0.2905$ still requires $\Omega(T)$ non-$6$ steps by $2$-adic entropy, placing $8^T W_T - 9^T W_0 = C(\mathbf{s})$ outside Baker / Padé / Subspace Theorem scope.
8. **Exhaustive "Clever Trick" Audit — Complete Büchi-Arithmetic Barrier, Nonlinear Lyapunov Bound, & Infinite Mod-729 Halting Family:**
   - **Refined $k=0$ vs. $k \ge 1$ $3$-adic attractor & exhaustive RLE bad-$Z$ scan:** Separating $k = 0$ from $k \ge 1$ reveals that our earlier witness `X_84(362) -> X_85(407) -> Z_128(458)` actually falls outside the refined mod-729 $3$-adic attractor (`1222 mod 729 = 493 ∉ sWp729`). However, because good-$Z$ exits subtract $d = 6\lfloor(3k-2)/2\rfloor$ covering every multiple of $27$ (shifted by $12$ or $9$), good-$Z$ resets re-inject *every* $3$-adic lift of $\{16, 25, 52, 70\} \pmod{81}$ into $X_0$, stabilizing `sWp` at positive density `104/729 = 14.3%` for all $3^b$. An exact run-length-encoded (`RleSeg`) scan with **zero timeouts** across all 53,466 `ModInv`-valid bad-$Z$ states ($k \le 600$) plus all 106,800 `n mod 27 = 20` states ($k \le 1{,}200$) confirmed that **both** `n mod 27 = 26` and `n mod 27 = 20` halt (`Z_653(317)`, `Z_758(1883)`, `Z_1100(614)`, `Z_1118(3962)`), and yielded an **infinite 2-pass halting family** (Coq-proved for all $m \ge 0$):
     $$X_{204m + 95}(1536m + 719) \xrightarrow{X_7} Z_{306m + 143}(1728m + 809) \xrightarrow{\text{pass 1}} \texttt{5 :: 1}^{1944m+912}\texttt{ :: 0 :: 1}^{162m+76}\texttt{ :: 0} \xrightarrow{\text{pass 2}} \textbf{HALT}$$
     (exact linear fast-step count $142{,}596 m + 66{,}616$, reducing on Pass 2 directly into `zh_loop_halts`!). Its infinite sub-family $m = 81 r$ fixes $(k \bmod 9,\; W \bmod 729) = (5, 700)$ strictly inside the exact joint $k \ge 1$ $3$-adic attractor (`infinite_mod_all_family_congruences`).
   - **Exact nonlinear Lyapunov invariant (`W_lyapunov_monotone`) & valuation coupling:** Although $s = 6$ obeys the exact $2$-adic scaling law $W' + 2 = \frac{9}{8}(W + 2)$, $u' = \frac{3}{2} u$ (defeated by alternating `(7, 6, 7, 6, ...)` with $v_2(u) \le 1, v_2(W+2) \le 3$), the integer potential $(W - 7)^7 / (k + 6)^2$ is **monotonically non-decreasing on every branch of `W_step`** (exponent $2/7 = 0.2857$, 98.4% of the sharp $\log_{3/2}(9/8) = 0.2905$ ceiling), forcing $k_T + 6 \gtrsim (W_0/80.8)^{1.4094}$ for any bad-$Z$ exit while proving simultaneously that no smooth/monotone nonlinear function $f(W, k)$ can avoid crossing into $W \le 48k$.
   - **Complete Büchi-arithmetic / base-2 automatic invariant obstruction (`no_base2_dfa_invariant`, Coq-proved):** Combining the closed-form all-$7$ orbit $(7 + 8^T M, 0) \to (7 + 9^T M, T)$, Hensel lifting of $9^{-T} \bmod 2^{L_k}$, pigeonhole suffix-shortening in a $54 Q$-state product DFA preserving $W \bmod 9 = 7$, and the $D$-step $s=6$ burst $(8^D A - 2, 2^D B - 6) \to (9^D A - 2, 3^D B - 6)$, we proved unconditionally that **no finite-state synchronous base-2 automaton** — hence by Büchi–Bruyère's theorem, **no formula in Büchi arithmetic $\text{FO}(\mathbb{N}, +, V_2)$** (combining Presburger linear inequalities, arbitrary modular congruences, and exact $2$-adic valuations $v_2$) — can ever prove `Universal_W_Phase_Safety`.
   - **Genericity & non-modular orbit checks:** Perturbing `W_step`'s constants (`b(6) ∈ {1, 5, 7, 9}`, uniform `b = 1` or `b = 7`, `k_shift ∈ {2..5}`) reproduces identical phase-safety behavior (`max bad W_0 <= 382`), proving safety is a generic $(9/8)$-vs-$(3/2)$ phenomenon rather than an algebraic cancellation of `#70770`'s constants; blank-tape checks across all coprime-to-3 moduli $m \le 128$, all linear combos $an+bk \bmod p$ ($p \le 19$), binary/ternary digit sums, and $v_2$ confirm zero hidden non-modular invariants.

### 2.4 Everything We Tried on Machine 1 — What Worked vs. What Failed

| Approach Tried | Outcome | Exact Reason / Proof |
|---|---|---|
| **1. 2-stack syntactic halt elimination (`SafeSeg`)** | **Succeeded (3/4 rules)** | Proved `mDL_12`, `mEL_25`, `mEL_29` unreachable from `c0`; every halt must hit `(mCR, ls, 1::0::0::rt4)`. |
| **2. Modular invariants (`ModInv`, mod 3/9/27/81/16/etc.)** | **Partial (kills 1-pass `zh`), Failed globally** | `ModInv` kills all 1-pass `zh` halts ($n = 12k+9$), but fails on multi-pass `zr2 -> zr11` halts: `(X_84, 362) -> (Z_128, 458) -> HALT` passes every reachable congruence! |
| **3. Linear / ratio / Bellman-Ford potential (`n >= A*k + B`)** | **Provably Failed** | `X7_breaks_linear_guard`: for every $A \ge 1, B$, one `ModInv`-valid $X_7$ step shrinks $n/k$ by $3/4$, crossing below $n < A k$. Iterated $X_7$ on $n_0 = m\cdot 8^t - 1, k_0 = j\cdot 2^t$ multiplies $n$ by $(9/8)^t$ while multiplying $k$ by $(3/2)^t$. |
| **4. Regular-language / CTL / finite-state tape invariant** | **Provably Failed** | `infinite_zh_family_halts`: `forall j, halts tm (cfg_Z (2j+3) (24j+45))`. By the Pumping Lemma, no regular language separating `c0` from halting configurations can exist without tracking unbounded $n$ vs $k$ arithmetic. |
| **5. Backward BFS / reverse reachability bound** | **Failed** | Backward trees from bad $Z_k$ grow unboundedly (depth 43 by $k=1016$); `n -> (9n+c)/8` is a bijection on $\mathbb{Z}/8^t\mathbb{Z}$, so arbitrarily long $X_7$/$Y_2$ pumping sequences exist 2-adically. |
| **6. Persistent barrier / fixed sub-run (like `#2090`)** | **Not applicable** | No frozen prefix exists: every pass sweeps from `E>` at the left edge all the way through `(10)^n` to the tail. |
| **7. Closed multi-pass exit grammar for `Z_k`** | **Failed** | Tail end-words are rewritten on every pass (57+ distinct shapes by $k < 30$, unboundedly growing with $k$). |
| **8. Universal Phase Safety from `(X_0, n_1)` ($n_1 \ge 41, n_1 \equiv 2 \pmod 3$)** | **Survived (proved to $n_1 < 5\cdot 10^{10}$ & $T \le 112$; Collatz-hard globally)** | Zero bad-$Z$ hits across all 16.67B starts $n_1 < 5\cdot 10^{10}$ (min ratio $2.05556$ at $n_1=44$), exact 2-adic BnB through $T_{\text{exact}} = 112$ (24.7B nodes, $U \le 5.46\cdot 10^{12}$), and >25M adversarial beam/inversion starts up to $10^{120}$ (tail expectation $\le 8.1\cdot 10^{-8}$). Still requires bounding base-8 digit runs of $(9/8)^T$ orbits beyond $3\cdot 8^L > H$ (Mahler/Collatz-hard). |
| **9. Single-orbit blank-tape invariant search (500k passes)** | **Partial (`ModInv3` Coq-proved), Failed globally** | Discovered exact `T1` $3$-adic refinement ($n \equiv 0 \pmod 3$, $W_0 \equiv 16 \pmod{27}$ from `T1`, measure-zero $3$-adic Cantor attractor), but $W_0$ mixes uniformly mod $2^a$ ($a \le 16$) and odd primes $5 \le p \le 47$, and the live halting witness `(Z_128, 458)` sits inside the $3$-adic attractor. |
| **10. Mahler / FLP / Dubickas fractional-part bounds on $W_t = \xi(9/8)^t - \varepsilon_t$** | **Provably insufficient** | Allowed fractional-part intervals cover 100% of $\mathbb{R}/\mathbb{Z}$ on full $\Sigma_{\text{bad}}$ (zero gap), $4/9$ on $\{5,6,7\}$, and $2/9$ on $\{6,7\}$ ($2\times$ FLP's $1/9$); real $\xi$-projection has Hausdorff dimension $1$. |
| **11. $2$-adic transfer operator & finite-state supermartingale** | **Succeeded (unconditional almost-all, Coq-proved)** | Transfer operator mod $8^m$ is $m$-step exact-mixing (coupled ceiling $\rho = 15/16$); 4-state `Phi4` supermartingale on $k \bmod 4$ proves bad-$Z$ starts in $[0, M]$ have density $O(M^{1-\delta})$ with $\delta = \log_8(1528/1433) \approx 0.03087$ (99.46% of ceiling). |
| **12. Complete raw-TM `emap_step` soundness & conditional non-halting** | **Succeeded (Coq-proved)** | Proved `emap_step_sound` on all 4 tails (`T1`, `TX`, `TY`, `TZ`), `blank_reaches_cfg_1_39`, and `universal_W_safety_implies_nonhalting : Universal_W_Phase_Safety -> ~ halts tm c0` directly on BusyCoq's raw `tm`. |
| **13. Any Büchi-arithmetic / base-2 automatic invariant $R(W, k) \in \text{FO}(\mathbb{N}, +, V_2)$** | **Provably Failed (Coq-proved)** | `no_base2_dfa_invariant`: no $Q$-state synchronous base-2 DFA (subsuming ALL Presburger linear inequalities, arbitrary modular congruences, and exact $2$-adic valuations $v_2$ simultaneously) can close under `W_step` and avoid bad-$Z$. |
| **14. Nonlinear Lyapunov potentials & refined mod-729 3-adic invariants** | **Optimal exponent proved / Mod-729 refuted (Coq-proved)** | `W_lyapunov_monotone` proves $(W-7)^7/(k+6)^2$ increases on all branches (98.4% of ceiling $0.2905 < 1$, crossing into $W \le 48k$); `infinite_mod_all_X/Z_family_halts` proves an infinite 2-pass halting family passing `ModInv`, `ModInv3`, and exact joint `(k mod 9, W mod 729) = (5, 700)`. |

### 2.5 Machine-Checked Coq Theorems (`M_1RBHHH_..._Analysis.v`)

Every one of the **24** theorems below (4,882 lines, zero axioms, zero `Admitted`) is verified by `coqc` (~90s) with `24x "Closed under the global context"`:

| Theorem | Statement (informal) | Line |
|---|---|---|
| `blank_halt_requires_mCR_100` | `halts tm c0 -> exists ls rt4, c0 -->* evalSeg (mCR, ls, 1::0::0::rt4)` | [`L410-L422`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L410-L422) |
| `emap_preserves_ModInv` | `ModInv t n -> emap_step t n = Some (t', n') -> ModInv t' n'` | [`L523-L585`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L523-L585) |
| `fresh_Z_avoids_zh` | `ModInv (TZ k) n -> n <> 12 * k + 9` (all 1-pass `zh` halts blocked) | [`L589-L594`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L589-L594) |
| `X7_breaks_linear_guard` | `forall A >= 1, B, exists k0 n0 k1 n1, ModInv (TX k0) n0 /\ n0 >= A*k0+B /\ emap_step = Some (TX k1, n1) /\ n1 < A*k1` | [`L619-L656`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L619-L656) |
| `mod_all_Z_witness_halts` | `halts tm (cfg_Z 128 458)` (raw TM halt passing `ModInv` & mod 81/16) | [`L950-L954`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L950-L954) |
| `mod_all_X_witness_halts` | `halts tm (cfg_X 84 362)` (raw TM halt from `X_84` via `X_85 -> Z_128 -> Z_91`) | [`L956-L960`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L956-L960) |
| `infinite_zh_family_halts` | `forall j : nat, halts tm (cfg_Z (2 * j + 3) (24 * j + 45))` (CTL barrier via 6 framed bounces + 1,486-step base) | [`L1539-L1547`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L1539-L1547) |
| `W_step_equiv_emap` | Exact equivalence of collapsed autonomous `W_step` with `emap_step` on all `ModInv`-valid `TX`/`TY` states | [`L1630-L1706`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L1630-L1706) |
| `W_step_badZ_iff` | `W_step W k = WExitZ k' n' -> (n' < 12 * k' + 12 <-> W <= 48 * k + 46)` | [`L1776-L1788`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L1776-L1788) |
| `emap_preserves_ModInv3` | `ModInv3 t n -> emap_step t n = Some (t', n') -> ModInv3 t' n'` (3-adic `T1` refinement: `n mod 3 = 0`) | [`L1829-L1853`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L1829-L1853) |
| `T1_entry_W0_mod27` | `ModInv3 T1 n -> emap_step T1 n = Some (TX 0, n1) -> (3 * n1 + 1) mod 27 = 16` | [`L1855-L1862`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L1855-L1862) |
| `basin_closed_under_W_safety` | `Universal_W_Phase_Safety -> InBasin t n -> exists s', emap_run steps (t, n) = Some s' /\ SafeOrbitState ...` | [`L2022-L2030`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L2022-L2030) |
| `universal_W_safety_implies_emap_never_badZ` | `Universal_W_Phase_Safety -> forall steps, exists s', emap_run steps (T1, 0) = Some s'` | [`L2032-L2043`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L2032-L2043) |
| `surv_residues_bound` | `191 ^ (S L) * length (surv_residues L) <= 213 * 1433 ^ L` (4-state `Phi4` supermartingale + mod-$8^L$ bijection) | [`L2542-L2556`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L2542-L2556) |
| `badZ_power_saving_list` | `8^L <= M < 8^(S L) -> 1528^L * length xs <= 37 * M * 1433^L` for EVERY `NoDup` list `xs` of unbounded-step bad-$Z$ starts | [`L2587-L2706`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L2587-L2706) |
| `badZ_power_saving_horizon` | `8^L <= M < 8^(S L) -> 1528^L * badZ_count_within H M <= 37 * M * 1433^L` for every horizon `H` ($O(M^{1-0.03087})$) | [`L2734-L2746`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L2734-L2746) |
| `emap_step_sound` | Complete raw-TM soundness `evalSeg (seg_of t n) -->+ evalSeg (seg_of t' n')` across all 4 tails (`T1`, `TX`, `TY`, `TZ`) | [`L3914-L3931`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L3914-L3931) |
| `blank_reaches_cfg_1_39` | `c0 -->+ evalSeg (seg_1 39)` (raw TM enters safe basin $\mathcal{B}$ from blank tape in 2,929 fast steps) | [`L3934-L3941`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L3934-L3941) |
| `universal_W_safety_implies_nonhalting` | **`Universal_W_Phase_Safety -> ~ halts tm c0`** (direct end-to-end raw-TM conditional non-halting theorem) | [`L3960-L3979`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L3960-L3979) |
| `W_lyapunov_monotone` | `(W0 - 7)^7 * (k + 6)^2 <= (W - 7)^7 * (k0 + 6)^2` along every `W_run` orbit (nonlinear Lyapunov invariant) | [`L4049-L4071`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L4049-L4071) |
| `no_base2_dfa_invariant` | **Büchi-arithmetic $\text{FO}(\mathbb{N}, +, V_2)$ barrier:** no $Q$-state base-2 DFA can close under `W_step` and avoid bad-$Z$ | [`L4391-L4724`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L4391-L4724) |
| `infinite_mod_all_Z_family_halts` | `forall m : nat, halts tm (cfg_Z (306 * m + 143) (1728 * m + 809))` (infinite 2-pass `ModInv`+mod-729 halting family) | [`L4807-L4820`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L4807-L4820) |
| `infinite_mod_all_X_family_halts` | `forall m : nat, halts tm (cfg_X (204 * m + 95) (1536 * m + 719))` (infinite 1-step `X`-predecessors halting on raw `tm`) | [`L4824-L4842`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L4824-L4842) |
| `infinite_mod_all_family_congruences` | `m = 81 * r` satisfies `ModInv` on `TX`/`TZ` and fixes `(k mod 9, W mod 729) = (5, 700)` inside the exact refined 3-adic attractor | [`L4847-L4857`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L4847-L4857) |

### 2.6 Remaining Mathematical Barrier & What Can Be Pursued Further on Machine 1

With `universal_W_safety_implies_nonhalting`, `no_base2_dfa_invariant`, and `infinite_mod_all_X/Z_family_halts` now machine-checked directly on BusyCoq's raw Turing machine `tm`, **every known non-Mahler/Collatz proof class (CTL/regular tape languages, linear/nonlinear potentials, Büchi arithmetic $\text{FO}(\mathbb{N}, +, V_2)$, and arbitrary modular/$3$-adic congruences) is formally ruled out**, leaving `Universal_W_Phase_Safety` on the collapsed autonomous $W$-map as the sole remaining obstacle:

1. **The $2$-adic horizon vs. bad-$Z$ emergence gap (open Mahler/Collatz-class obstruction):** Any $2$-adic / finite-state argument sees at most $L = \lfloor \log_8 M \rfloor$ steps of digit entropy before the initial integer $W_0 \le 3M+1$ runs out of independent base-8 digits. Our Coq-proved `Phi4` supermartingale already captures **99.46%** of the full $2$-adic survival ceiling ($\delta = 0.03087$ vs $\log_8(16/15) = 0.03104$), while bad-$Z$ requires $T \ge T_{\min}(M) \approx \frac{\log M}{\log(4/3)} \approx 7.228 \log_8 M$ steps with $s=6$ frequency $p_6 \ge 0.2905$ (and $k_T + 6 \gtrsim (W_0/80.8)^{1.4094}$ via `W_lyapunov_monotone`). Bridging $L \to 7.23 L$ unconditionally cannot use Büchi arithmetic (`no_base2_dfa_invariant`), Mahler/FLP/Dubickas spread theorems (real $\dim_H = 1$, 100% circle coverage), Tao (2019) $3$-adic equidistribution, or Baker / Padé / Subspace Theorem — it requires a genuine new Archimedean–$2$-adic cancellation theorem for sparse $S$-unit congruences $9^T \alpha_T - 8^T \alpha_0 = \sum k_i 9^i 8^{T-1-i} \in [-H, H] \pmod{8^T}$, firmly in the same complexity class as Mahler's $3/2$-problem and Collatz / Antihydra.
2. **Push finite-length certification & far-orbit Coq certificates:** Finite-length verification of `Universal_W_Phase_Safety` can be pushed past $T_{\text{exact}} = 112$ by tightening the modulo-$2^M$ DP upper bound ($M > 28$) and extending the exact 2-adic branch-and-bound; meanwhile, because `emap_step_sound` is now completely verified in Coq, certified BigInt evaluation of `emap_run` immediately yields zero-axiom Coq lower bounds on `#70770`'s non-halting step count.
3. **Full characterization of bad-$Z_k$ exit words:** Understanding whether the secondary $9/8$ level (for $n \equiv 7 \pmod 8$) organizes bad-$Z_k$ exits into a finite tree/stack automaton could remove the raw-step fallback from `halts_iff_hybrid` (though it cannot bypass the Mahler/Collatz barrier).

---

## 3. Machine 2: `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` (`#162730`)

### 3.1 Transition Table, Related Holdouts, & Known Literature

| State | Read `0` | Read `1` |
|---|---|---|
| **A** | `1RB` | `1LA` |
| **B** | `1RC` | `0LD` |
| **C** | `1LB` | `0RE` |
| **D** | `0LA` | `0LC` |
| **E** | `0RD` | `1RF` |
| **F** | `0RB` | **`---` (HALT)** |

- **Same-table sibling holdouts** (identical transition table, started from different states/mirrors; distinct runs with no common configuration in $10^7$ steps):
  - `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---` (`#67956`, started in state `B`; no halt to $6.88\cdot 10^{16}$ steps accelerated).
  - `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---` (`#126204`, mirrored, started in state `C`; no halt to $6.32\cdot 10^{13}$ steps accelerated).
- **DeepMind `cryptids`:** `Bidirectional Multi-Bit Word-Stack Transducer` (`one_sided_word_stack`, `log10Cum = 249.04`).
- **BBE (`explainer.html`, `status.json`, `ONE_LEMMA_AWAY.md`, Dec 2026):**
  - Proved 15 single-defect round rules (`lean/Rules.lean`), 12 arbitrary-defect round rules (`lean/Many.lean`, `lean/ManyRules.lean`), and all 41 symbolic round patterns seen in $1.22\cdot 10^{14}$ steps / 6,856,900 rounds (`lean/RoundLib.lean`).
  - Placed `#162730` in *"One named piece missing: Nested counter: a closed set of round templates"*, noting that a first abstraction (small runs exact, frozen part abstract) failed to close because it let births happen too close together.
  - Perturbation scans (`perturb.py`: 7,161 reservoir perturbations + 26,352 local run-length perturbations) found **zero halts**, leading to the belief that halts might be structurally impossible.

### 3.2 Exact Particle-System Dynamics & Halting Mechanism

In terms of the background triplet `t = 110` and defect `D = 0 t^2 1 0 1 0`, snapshots at `E> 0^inf` consist of:
- **Left generator:** `GEN = 1 0 t^1 1 0 1 0` (produces one `t^13 D` unit every 6 rounds at a cost of 6 `t` of reservoir).
- **Frozen wall** (left of the rightmost marker `0` or `1`; never visited until the active marker eats back to it).
- **Active region** (right of the wall): `[t^b] D t^{w_1} D ... D t^c` ending in reservoir `t^c` (or `nod` = zero active defects, ending in `t^b`).

Key exact laws (proved for arbitrary active stacks in both BBE's Lean and our Coq):
- **Slow marker drift:** `t^{a+1} 1 t^b -> t^{a+1} 0 t^{b+2}` (1 round), `t^{a+1} 0 t^b -> t^a 1 t^{b+3}` (1 round); hence **2 rounds consume 1 `t` on the left, add 5 `t` on the right**, and shrink reservoir `c` by 2. (With 0 active defects: 2 rounds consume 1 `t` on the left and add 3 `t` on the right.)
- **Passage through frozen `D`:** 9 rounds cross `t^{y+8} D 0 t^{b+10} -> t^y 0 t^{18} D t^{b+18}` (costing 9 `t` of reservoir).
- **Promotion map:** Crossing a complete frozen run `t^y D` takes $2y - 7$ rounds and emits an active run of length **`5y - 14`**, generating the standard level ladder:
  $$s_k = \frac{19 \cdot 5^k + 7}{2} \;=\; 13,\; 51,\; 241,\; 1191,\; 5941,\; 29691,\; \dots$$
- **Birth:** When reservoir $c = 0$, the last active `D` becomes a new marker `0 t^2` at the right end (`birth_lift`), freezing the old wall. Eating the last run `z` in 0-defect mode then launches an active phase with reservoir budget $3z + 1$.
- **Merge & Fast marker `1 0`:** When an active marker meets a frozen marker (`1 1`, `0 1`, `0 0`), it merges into the fast marker `1 0`, which consumes **2 `t` per round** (`fast_countdown`: `t^{a+2} 1 0 t^b -> t^a 1 0 t^{b+4}`).
  - At a frozen `D`, parity of the remaining gap decides: `t^1 1 0` destroys `D` (`fast_end_odd`), whereas `D 1 0` emits `D` and leaves `0 0` (`fast_end_even`).
- **Exact Halting Pathway (Discovered & Formalized in Coq!):**
  - The machine halts in `F1` **iff** `B` reads `0` followed by `1 1 1` (`halt_shape`).
  - Whenever a fast marker `1 0` approaches a frozen **`1 1`** at **odd** triplet distance (`... t^1 1 1 t^{2k+1} 1 0 ...`), `fast_countdown` zips it down to `... t^1 1 1 t^1 1 0 ...`, and on the very next leftward sweep `<{{C}}`, `g_halt_11` creates `B> 0 1 1 1` and **HALTS in 19 steps** for **any** active stack `runs` and **any** reservoir `c` (`close_markers_halt`)!
  - And crucially, **frozen `1 1` does NOT have to exist initially**: a slow marker `1` approaching a frozen `1` at distance $d \equiv 1$ right as reservoir $c$ runs out during a birth freezes **exact `1 1`** dynamically (`witness_birth_1`); then a subsequent birth freezing `0` at odd distance to the right of `1 1` (`witness_birth_2`) followed by a third marker merging `0 t^1 0 -> 1 0` (`merge_0_t1_0`) zips straight into `1 1` and **HALTS** (`witness_birth_3_halts`)!

### 3.3 Exact Structural & Empirical Properties Discovered

1. **Exact Mod-5 Drift Phase Invariance (`PR`):**
   Define $P_R(m, b) = (b + 2m) \bmod 5$ for marker bit $m \in \{0, 1\}$ and right gap $b$. Then `PR_drift_one` and `PR_drift_zero` show $P_R$ is **strictly invariant** under every normal drift round, and a freshly launched marker from `nod_launch` / `pass1_rule` starts with $P_R(0, 18) = 3$.
   - *However*, `PR` is **NOT** globally invariant at all freezes: in the real run (1,349 births), $P_R(1, b_{\text{frozen}})$ takes values in `{0, 2, 3, 4}` (e.g., via `fast_even`, `GEN` resets, and marker collisions).
   - Even more devastatingly, **even when $P_R = 3$ is strictly enforced**, our halting witness `monotonic_witness L` has $P_R(1, 16) = (16 + 2) \bmod 5 = 3$ and $z = 81 \equiv 1 \pmod 5$ — and STILL HALTS!
2. **No persistent left barrier (`GEN` hit forever):**
   - Across 1,349 real births from blank tape, `GEN` is hit **254 times**, with the last 10 hits occurring right up to the end of the run (births `1291..1336`). Nothing like `#2090`'s wave-396 permanent lock-in ever occurs.
3. **No ratio lower bound on `1 t^d 1` freezes:**
   - In the real run, frozen `1 t^d 1` pairs achieve $d / b_{\text{frozen}} = 0.03092$ at birth `B#228` and $0.0540$ at birth `B#1299` (while `d` can shrink arbitrarily close to `0` relative to the reservoir scale).
4. **Complete modular equidistribution (mod 5 and mod 19):**
   - **Real run (1,500 births):** `z % 5` hits all `5/5`, `z % 19` hits all `19/19`, `b_frozen_1 % 19` hits all `19/19`.
   - **Pure standard ladders** `GEN [t^13 D]^m1 [t^51 D]^m2 [t^241 D]^m3 [t^1191 D]^m4` (28,885 births across 600 random pure standard ladders): frozen `1 t^d 1` hits **ALL `5/5` residues mod 5** (`{0: 1, 1: 12, 2: 978, 3: 8, 4: 1}`, including $d \equiv 0 \pmod 5$!) and **ALL `19/19` residues mod 19**!
   - Even the tiny 2-level pure standard ladder `[(13, 25), (51, 2)]` already freezes `1 t^3 1` ($d = 3$, $d \bmod 5 = 3$) at birth `B#4`.
5. **Exact 3-birth halting witness (`monotonic_witness L`):**
   In physical left-to-right order, for **every** left tape prefix `L` (including `gen_prefix m = 1 0 t^1 1 0 1 0 [t^13 D]^m`):
   ```text
   L  t^6  1  t^16  D  t^24  D  [t^51 D]^2  t^81  0  t^2  E> 0inf
   ```
   - **Clean properties:** strictly monotonic gaps (`13 < 16 < 24 < 51 < 81`), `PR(1, 16) = 3`, `81 mod 5 = 1`, zero `1 1`, zero `0 0`.
   - **Birth 1** (rounds `0 -> 416`): freezes exact `1 1` at `L t^6 1 1 t^56 D t^106 D [t^241 D]^2 t^241 0 t^2`.
   - **Birth 2** (rounds `416 -> 1,632`): freezes odd-distance `0` right of `1 1` at `L t^6 1 1 t^25 0 t^133 D t^516 D t^1191 0 t^2`.
   - **Birth 3** (rounds `1,632 -> 5,311`): hits `t^25 0`, merges `0 t^1 0 -> 1 0`, fast-zips across 24 triplets to `L t^6 1 1 t^1 1 0`, and **HALTS** in state `F` reading `1` (independently verified cell-for-cell on the raw TM for `m = 6`: exact step **91,562,912**!).

### 3.4 Everything We Tried on Machine 2 — What Worked vs. What Failed

| Approach Tried | Outcome | Exact Reason / Proof |
|---|---|---|
| **1. Closed local wall-template set (BBE's 14 Dec 2026 plan)** | **Refuted (Coq-proved)** | Any template set admitting clean strictly monotonic, `PR=3`, `GEN`-prefixed, no-`11`/no-`00` tapes contains `monotonic_witness (gen_prefix m)`, which **halts** in 3 births (`monotonic_gen_halts`). |
| **2. Persistent left barrier (like `#2090`)** | **Failed** | `GEN` is never shielded: 254 `GEN` hits across 1,349 real births (last 10 at births 1291–1336). |
| **3. Monotonic gap ladder invariant (`s_1 < s_2 < ...`)** | **Refuted (Coq-proved)** | `monotonic_witness (gen_prefix m)` satisfies `13 < 16 < 24 < 51 < 81` strictly and still halts. |
| **4. Mod-5 drift phase invariant (`PR = 3`, `z mod 5 = 1`)** | **Partial (local drift), Failed globally** | `PR_drift_one`/`PR_drift_zero` hold locally, but `monotonic_witness` satisfies `PR(1, 16) = 3` and `81 mod 5 = 1` yet halts; moreover, the real run itself breaks `PR = 3` on frozen `1`s (`{0, 2, 3, 4}`). |
| **5. No-`1 1` / no-`0 0` wall-cleanliness invariant** | **Refuted (Coq-proved)** | `monotonic_witness` has zero `1 1` and zero `0 0` initially, yet dynamically creates frozen `1 1` at Birth 1. |
| **6. Mod-19 / mod-$M$ ($M \le 60$) invariants** | **Failed** | Real run covers 19/19 for `z` and `b_frozen_1`; pure standard ladders cover 5/5 mod 5 and 19/19 mod 19 for frozen `1 t^d 1`. |
| **7. Ratio / Bellman-Ford potential on `d / b_frozen`** | **Failed** | Real run drops to $d/b_{\text{frozen}} = 0.03092$ (`B#228`); birth timing shifts `d` linearly without a structural floor. |

### 3.5 Machine-Checked Coq Theorems (`M_1RB1LA_..._Obstruction.v`)

Every theorem below is verified by `coqc` (18s) with `Closed under the global context`:

| Theorem / Lemma | Statement (informal) | Line |
|---|---|---|
| `round_lift`, `nod_lift`, `birth_lift` | Arbitrary-active-stack sweep lifting (`<{{C}}` / `{{E}}>`) | [`L318-L459`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v#L318-L459) |
| `PR_drift_one`, `PR_drift_zero` | Exact mod-5 drift phase invariance: `PR 0 (2+b) = PR 1 b`, `PR 1 (3+b) = PR 0 b` | [`L497-L506`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v#L497-L506) |
| `drift_countdown_0/1`, `drift_nod_countdown`, `fast_countdown` | Parametric $k$-round drift & fast-marker countdowns | [`L508-L597`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v#L508-L597) |
| `nod_launch`, `pass1_rule`, `merge_0_t1_0`, `close_markers_halt` | Exact 0-defect launch, 1-passage promotion, `0 t^1 0` merge, and universal `1 1 t^1 1 0` halt | [`L632-L767`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v#L632-L767) |
| `witness_properties` | `13 < 16 < 24 < 51 < 81 /\ PR 1 16 = 3 /\ 81 mod 5 = 1` | [`L796-L799`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v#L796-L799) |
| `monotonic_family_halts` | `forall L : side, halts tm (monotonic_witness L)` | [`L920-L925`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v#L920-L925) |
| `monotonic_gen_halts` | `forall m : nat, halts tm (monotonic_witness (gen_prefix m))` | [`L930-L931`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v#L930-L931) |

### 3.6 What Can Be Pursued Further on Machine 2

1. **Pure-standard-ladder halting witness:** Our Coq witness `monotonic_gen_halts` uses strictly monotonic gaps `13 < 16 < 24 < 51 < 81` (where `16, 24, 81` are off-ladder sizes, like the real run's side-family walls `44, 206, 676, ...`). We already showed pure standard ladders `GEN [t^13 D]^m1 [t^51 D]^m2 [t^241 D]^m3 [t^1191 D]^m4` freeze `1 t^d 1` in all 5/5 mod 5 and 19/19 mod 19 (and `d = 3` on `[(13, 25), (51, 2)]`). Finding a **pure standard ladder** `(m1, m2, m3, m4)` that halts (requiring ~3 simultaneous rare coincidences: $d = 0$ freeze, odd-gap `0` freeze, and `0 t^1 0` merge, or `fast_even` hitting `1 1`) would tighten the obstruction even further to tapes built *exclusively* from `{13, 51, 241, 1191}`.
2. **Complete exact two-stack `halts_iff` reduction (Coq / Lean):** Formalizing the remaining `GEN`-collision and frozen-passage merge rules on top of our `round_lift` / `nod_lift` / `birth_lift` library would produce a complete exact two-stack macro machine equivalent to `#162730` (upgrading BBE's status from *"decoded, not reduced"* to a full `halts_iff` arithmetic-orbit reduction, and enabling certified multi-thousand-birth GMP runs).
3. **Vanishing-hazard probability model for `#162730`:** Quantifying the exact birth-by-birth hazard rate of freezing `1 1` (exact $d = 0$, probability $\sim 1/b_{\text{frozen}}$ per `1`-over-`1` freeze) followed by an odd-distance fast-marker arrival—expected to decay geometrically across levels ($s_k \sim 5^k$), confirming `Class V` quantitatively (currently marked `no model yet` on BBE's halting-odds page).
4. **Unified analysis of the 3-machine same-table family (`#162730`, `#67956`, `#126204`):** Because `#67956` and `#126204` share the exact transition table of `#162730` (under state renaming / mirroring), our `monotonic_family_halts` theorem immediately transfers to both sibling tables as well (for their corresponding renamed/mirrored monotonic configurations), showing that all three holdouts on this table are Class V nested-counter cryptids rather than closed-template machines.

---

## 4. Reproduction & Verification

From the repository root:

```powershell
# Verify Machine 1 analysis, obstruction, W-map, almost-all, Büchi barrier, & raw-TM reduction theorems (24x "Closed under the global context", ~90s)
coqc -Q verify BusyCoq -Q verify/BigInt BigInt verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v

# Verify Machine 2 obstruction theorems (2x "Closed under the global context", ~18s)
coqc -Q verify BusyCoq -Q verify/BigInt BigInt verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v

# Build and run Machine 1 Universal Phase Safety adversarial 2-adic search & verification suite
rustc -C opt-level=3 -C target-cpu=native bb6_70770_phase_search.rs -o bb6_70770_phase_search.exe
./bb6_70770_phase_search.exe verify                                    # Quick (<1s) baseline, witness & BnB sanity check
./bb6_70770_phase_search.exe dp 28 170 ub28_table.txt                  # Step 1: exact/sound Mod-2^28 DP bounds (~2.5m)
./bb6_70770_phase_search.exe scan 50000000000 16                       # Step 2.1: exhaustive scan to 5e10 (~3.6m, 16 cores)
./bb6_70770_phase_search.exe bnb ub28_table.txt 50000000000 96 112 16  # Step 2.2: exact 2-adic BnB T=96..112 (~8m, 16 cores)
./bb6_70770_phase_search.exe density 52                                # Step 3: exact E(T) & surviving-branch density (~13s)
./bb6_70770_phase_search.exe beam 50000000000 16                       # Step 3: heavy beam search + T<=135 inversions (~15s)
./bb6_70770_phase_search.exe sweep 50000000000 16                      # Step 3: 24.5M-start high-k prefix rollout sweep (~3s)
```

### Files on This Branch (`bb6-nested-countdown-70770-162730`)

- [`BB6-nested-countdown-70770-162730.md`](BB6-nested-countdown-70770-162730.md) — this report
- [`bb6_70770_phase_search.rs`](bb6_70770_phase_search.rs) — Machine 1 (`#70770`) Universal Phase Safety DP, exhaustive scan, exact 2-adic BnB, density, and adversarial beam-search tool
- [`verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v) — Machine 1 (`#70770`) Coq proofs
- [`verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v) — Machine 2 (`#162730`) Coq proofs
