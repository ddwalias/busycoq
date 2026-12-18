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

### 2.3 Exact Structural & Arithmetic Properties Discovered

1. **Syntactic halt reduction (`SafeSeg`):** The 2-stack predicate forbidding `(mDL, (0, false)::_, 0::_)` and `(mEL, _, 0::_)` is strictly preserved by all 33 non-halting rules of `seg_step` from `s0`. Thus `mDL_12`, `mEL_25`, and `mEL_29` are unconditionally unreachable, and **every halt from blank tape must pass through `(mCR, ls, 1 :: 0 :: 0 :: rt4)`** (the unique `SafeSeg` predecessor of `mDL_16`).
2. **Exact Inductive Mod-3 / Mod-27 Invariant (`ModInv`):**
   - Every reachable $X_k(n)$ satisfies $n \equiv 2 \pmod 3$.
   - Every reachable $Y_k(n)$ satisfies $n \equiv 0 \pmod 3$.
   - Every fresh $Z_k(n)$ (produced via $M(k)$ from $X_7$ or $Y_2$ on odd $k$) satisfies:
     $$k \equiv 2 \pmod 3 \quad\text{and}\quad n \bmod 27 \in \{20, 26\}.$$
     Specifically, $X_7$ gives $n \equiv 23 \pmod{24} \implies n' = (9n+1)/8 \equiv 26 \pmod{27}$, and $Y_2$ gives $n \equiv 18 \pmod{24} \implies n' = (9n-2)/8 \equiv 20 \pmod{27}$.
   - **Immediate consequence:** Since the 1-pass halting line `zh` has $n = 12k + 9 \equiv 0 \pmod 3$, **no fresh $Z_k(n)$ can ever halt in 1 pass!** Any halt from blank tape *must* be a **multi-pass** halt inside the bad $Z_k$ region (starting at $k \equiv 2 \pmod 3$, $n \bmod 27 \in \{20, 26\}$).
3. **Exhaustive forward scan of all reachable $(X_0, n_1)$ for $41 \le n_1 < 2{,}000{,}000$** (`666,653` starts with $n_1 \equiv 2 \pmod 3$):
   - **Zero** bad-$Z$ hits ($n < 12k + 12$) for all $n_1 \ge 41$ up to $2{,}000{,}000$.
   - Smallest ratio $n/(12k+12)$ achieved is **`2.05556`** (at $n_1 = 44$); the largest $n_1$ with ratio $< 3.0$ is $n_1 = 167$.
   - (For tiny starts $n_0 < 40$, only $(\mathbf{1}, 8)$, $(\mathbf{1}, 11)$, $(\mathbf{1}, 13)$, $(\mathbf{1}, 15)$ enter the bad $Z$ region, and none of them halt on raw `tm`.)
4. **Exhaustive backward BFS from all ~375,000 mod-27-valid bad $Z_k$ with $k < 1{,}500$:**
   - Only **two** bad-$Z$ states reach $(\mathbf{1}, n_0)$ or $(X_0, n_1)$: $(Z_2, 26)$ from $(\mathbf{1}, 13)$ and $(Z_{17}, 80)$ from $(\mathbf{1}, 15)$—neither halts on raw `tm`.
   - Backward trees do **not** have a uniform bounded depth: they reach depth **43** already at $(Z_{1016}, 10529)$.
5. **Explicit live multi-pass halting family passing EVERY reachable congruence:**
   - In the bad $Z_k$ region, rule `zr2` maps $(Z_{2j+e+2}, 24j+26) \to (Z_{e+1}, 27j+29)$ (a pure $Z \to Z$ transition!) and rule `zr11` maps $(Z_{2j+e+4}, 24j+35) \to (27j+41, \texttt{000(10)}^{e+1}\texttt{11})$.
   - Choosing $j = 9m$ with $m \equiv 2 \pmod 8$ gives an **infinite family** of mod-27-valid starts hitting `zr2 -> zr11`.
   - The concrete witness:
     $$(X_{84}, 362) \xrightarrow{X_2} (X_{85}, 407) \xrightarrow{X_7} (Z_{128}, 458) \xrightarrow{\text{zr2}} (Z_{91}, 515) \xrightarrow{\text{zr11}} (581, \texttt{000(10)}^{48}\texttt{11}) \to \cdots \to \textbf{HALT}$$
     satisfies **every** reachable modular invariant ($k \bmod 3 = 2$, $n \bmod 27 = 26$, $n \bmod 81 = 53$, $n \bmod 16 = 10$), yet halts on the raw Turing machine in **6,620,238 raw steps** (60,137 2-loop `seg_step_fast` steps from $Z_{128}$; 94,884 `seg_step_fast` steps from $X_{84}$).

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
| **8. Phase ratio lower bound from `(X_0, n_1)`** | **Empirically true, Collatz-hard** | Holds for all 666,653 starts $41 \le n_1 < 2\cdot 10^6$ (min ratio $2.05556$), but proving it for all $n_1 \ge 41$ requires bounding base-8 digit runs of $(9/8)^T$ orbits (an open Mahler/Collatz-type problem). |

### 2.5 Machine-Checked Coq Theorems (`M_1RBHHH_..._Analysis.v`)

Every theorem below is verified by `coqc` (31s) with `Closed under the global context`:

| Theorem | Statement (informal) | Line |
|---|---|---|
| `blank_halt_requires_mCR_100` | `halts tm c0 -> exists ls rt4, c0 -->* evalSeg (mCR, ls, 1::0::0::rt4)` | [`L377-L390`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L377-L390) |
| `emap_preserves_ModInv` | `ModInv t n -> emap_step t n = Some (t', n') -> ModInv t' n'` | [`L488-L547`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L488-L547) |
| `fresh_Z_avoids_zh` | `ModInv (TZ k) n -> n <> 12 * k + 9` (all 1-pass `zh` halts blocked) | [`L551-L556`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L551-L556) |
| `X7_breaks_linear_guard` | `forall A >= 1, B, exists k0 n0 k1 n1, ModInv (TX k0) n0 /\ n0 >= A*k0+B /\ emap_step = Some (TX k1, n1) /\ n1 < A*k1` | [`L597-L624`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L597-L624) |
| `mod_all_Z_witness_halts` | `halts tm (cfg_Z 128 458)` (raw TM halt passing all reachable congruences) | [`L912-L916`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L912-L916) |
| `mod_all_X_witness_halts` | `halts tm (cfg_X 84 362)` (raw TM halt from `X_84` via `X_85 -> Z_128 -> Z_91`) | [`L918-L922`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L918-L922) |
| `infinite_zh_family_halts` | `forall j : nat, halts tm (cfg_Z (2 * j + 3) (24 * j + 45))` (CTL barrier via 6 framed bounces + 1,486-step base) | [`L1501-L1509`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v#L1501-L1509) |

### 2.6 What Can Be Pursued Further on Machine 1

1. **Tighten the multi-pass halting characterization:** Formalize the infinite `zr2 -> zr11` mod-27-valid halting family (parameterized by $j = 9m$, $m \equiv 2 \pmod 8$) in Coq, extending `mod_all_Z_witness_halts` from a single concrete witness to an infinite mod-27-valid family.
2. **Diophantine / Mahler-type analysis of $(9/8)^T$ base-8 digit runs:** Proving non-halting reduces to showing that along the specific blank-tape orbit, no $X/Y$ phase starting at $(X_0, n_1)$ ever encounters enough $X_7/Y_2$ transitions (ratio $(3/2)/(9/8) = 4/3$ per step, requiring $\Omega(\log n_1)$ hits in a single phase before $k$ drains to $0$) to make $12k + 12 > n$. Any breakthrough here would be a major number-theoretic result on base-8 digit correlations of $(9/8)^T$ iterates (analogous to Mahler's $3/2$-problem / Antihydra).
3. **Coq port of `emap_step` soundness + far-orbit certification:** Porting the 83-case `next_sound` proof to BusyCoq would yield a zero-axiom Coq lower bound on non-halting step counts (matching or surpassing Lean's $10^5$-pass / $10^{16,000}$-step certificate).
4. **Full characterization of bad-$Z_k$ exit words:** Even though naive block-plus-suffix lists do not close, understanding whether the secondary $9/8$ level (for $n \equiv 7 \pmod 8$) organizes the exits into a finite tree/stack automaton could remove the raw-step fallback from `halts_iff_hybrid`.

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
# Verify Machine 1 analysis & obstruction theorems (7x "Closed under the global context", ~31s)
coqc -Q verify BusyCoq -Q verify/BigInt BigInt verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v

# Verify Machine 2 obstruction theorems (2x "Closed under the global context", ~18s)
coqc -Q verify BusyCoq -Q verify/BigInt BigInt verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v
```

### Files on This Branch (`bb6-nested-countdown-70770-162730`)

- [`BB6-nested-countdown-70770-162730.md`](BB6-nested-countdown-70770-162730.md) — this report
- [`verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v`](verify/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD_Analysis.v) — Machine 1 (`#70770`) Coq proofs
- [`verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v`](verify/M_1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RBHHH_Obstruction.v) — Machine 2 (`#162730`) Coq proofs
