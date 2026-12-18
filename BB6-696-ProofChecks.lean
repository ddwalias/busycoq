import Trip
import Token
import XorLucas

/-!
Supporting checks for BB6-696-rule-102.md.

Build the Explorer machine modules at the revision pinned in the report, and
put their compiled modules and shared library on LEAN_PATH before running Lean
4.35.0-rc4 on this file. Native evaluation checks the bounded blank checkpoints for
the right suffix and the active-state reduction. The frame checks use kernel evaluation.
-/

namespace H696.WallGapPreimage

def out (z : Nat → Bool) (i : Nat) : Bool := bne (z i) (z (i + 3))

def separated (z : Nat → Bool) : Prop :=
  ∀ i j, i < j → j < i + 3 → ¬ (z i = true ∧ z j = true)

theorem even_xor {a b : Bool} (h : bne a b = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem odd_xor {a b : Bool} (h : bne a b = true) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem periodic_inside (z : Nat → Bool) (d : Nat)
    (mid : ∀ i, 0 < i → i < d → out z i = false) :
    ∀ k, 0 < k → k < d + 3 → z k = z (1 + (k - 1) % 3) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h0 hd
    by_cases h : k ≤ 3
    · congr 1
      omega
    · have eq : k - 3 + 3 = k := by omega
      have before := even_xor (mid (k - 3) (by omega) (by omega))
      rw [eq] at before
      rw [← before, ih (k - 3) (by omega) (by omega) (by omega)]
      congr 1
      omega

theorem all_gaps (z : Nat → Bool) (d : Nat) (hd : 0 < d)
    (hsep : separated z) (hl : out z 0 = true) (hr : out z d = true)
    (mid : ∀ i, 0 < i → i < d → out z i = false) :
    (∀ k, k ≤ d + 3 → z k = (k == 0 || k == d + 3)) ∨
    (d % 3 = 0 ∧ ∀ k, k ≤ d + 3 →
      z k = (decide (0 < k ∧ k ≤ d) && (k % 3 == 0))) := by
  have h3 : z 3 = !(z 0) := odd_xor hl
  have edge : z (d + 3) = !(z d) := odd_xor hr
  have period := periodic_inside z d mid
  cases h0 : z 0 with
  | true =>
    have no1 : z 1 = false := by
      cases h1 : z 1
      · rfl
      · exact False.elim (hsep 0 1 (by decide) (by decide) ⟨h0,h1⟩)
    have no2 : z 2 = false := by
      cases h2 : z 2
      · rfl
      · exact False.elim (hsep 0 2 (by decide) (by decide) ⟨h0,h2⟩)
    have no3 : z 3 = false := by simpa [h0] using h3
    have none : ∀ k, 0 < k → k < d + 3 → z k = false := by
      intro k hk hd'
      rw [period k hk hd']
      have cases' : 1 + (k - 1) % 3 = 1 ∨ 1 + (k - 1) % 3 = 2 ∨
          1 + (k - 1) % 3 = 3 := by omega
      rcases cases' with h | h | h <;> rw [h] <;> assumption
    have yesEnd : z (d + 3) = true := by simpa [none d hd (by omega)] using edge
    left
    intro k hk
    by_cases h : k = 0
    · subst k
      simp [h0]
    · by_cases he : k = d + 3
      · subst k
        simp [yesEnd]
      · have no : z k = false := none k (by omega) (by omega)
        simp [no, h, he]
  | false =>
    have yes3 : z 3 = true := by simpa [h0] using h3
    have no1 : z 1 = false := by
      cases h1 : z 1
      · rfl
      · exact False.elim (hsep 1 3 (by decide) (by decide) ⟨h1,yes3⟩)
    have no2 : z 2 = false := by
      cases h2 : z 2
      · rfl
      · exact False.elim (hsep 2 3 (by decide) (by decide) ⟨h2,yes3⟩)
    have lane : ∀ k, 0 < k → k < d + 3 → z k = (k % 3 == 0) := by
      intro k hk hd'
      rw [period k hk hd']
      have cases' : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases cases' with h | h | h
      · have h' : 1 + (k - 1) % 3 = 3 := by omega
        simp [h, h', yes3]
      · have h' : 1 + (k - 1) % 3 = 1 := by omega
        simp [h, h', no1]
      · have h' : 1 + (k - 1) % 3 = 2 := by omega
        simp [h, h', no2]
    have dmod : d % 3 = 0 := by
      by_cases h : d % 3 = 0
      · exact h
      · have notD : z d = false := by simp [lane d hd (by omega), h]
        have yesEnd : z (d + 3) = true := by simpa [notD] using edge
        let m := d + 3 - d % 3
        have mmod : m % 3 = 0 := by dsimp [m]; omega
        have hm : 0 < m ∧ m < d + 3 ∧ d + 3 < m + 3 := by dsimp [m]; omega
        have yesM : z m = true := by simp [lane m hm.1 hm.2.1, mmod]
        exact False.elim (hsep m (d + 3) hm.2.1 hm.2.2 ⟨yesM,yesEnd⟩)
    have end0 : z (d + 3) = false := by simpa [lane d hd (by omega), dmod] using edge
    right
    refine ⟨dmod, ?_⟩
    intro k hk
    by_cases h : k = 0
    · subst k
      simp [h0]
    · by_cases he : k = d + 3
      · subst k
        simp [end0, show ¬ d + 3 ≤ d by omega]
      · rw [lane k (by omega) (by omega)]
        by_cases hle : k ≤ d
        · simp [show 0 < k by omega, hle]
        · have hm : k % 3 ≠ 0 := by omega
          simp [hle, hm]

#print axioms all_gaps

end H696.WallGapPreimage

namespace H696.WallCertificates

def mz (t : Nat → Bool) : Nat → Bool
  | 0 => t 0
  | k + 1 => bne (t (k + 1)) (t k)

def integrate (u : Nat → Bool) : Nat → Bool
  | 0 => u 0
  | k + 1 => bne (u (k + 1)) (integrate u k)

theorem mz_integrate (u : Nat → Bool) : mz (integrate u) = u := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    change bne (bne (u (k + 1)) (integrate u k)) (integrate u k) = u (k + 1)
    cases u (k + 1) <;> cases integrate u k <;> rfl

def delayed (j : Nat) (c : Nat → Bool) (k : Nat) : Bool :=
  if k = 0 then true else if j ≤ k then c (k - j) else false

theorem reset_surjective (j : Nat) (hj : 0 < j) (c : Nat → Bool) :
    (fun k => mz (integrate (delayed j c)) (j + k)) = c := by
  funext k
  rw [mz_integrate]
  unfold delayed
  split
  · omega
  · split
    · rw [show j + k - j = k by omega]
    · omega

/-- The four coefficients of a power of 1+u, taken modulo u^4. -/
def power4 : Nat → Bool × Bool × Bool × Bool
  | 0 => (true, false, false, false)
  | k + 1 =>
    let (a, b, c, d) := power4 k
    (a, bne b a, bne c b, bne d c)

theorem power4_cases (n : Nat) :
    power4 n = (true, false, false, false) ∨
    power4 n = (true, true, false, false) ∨
    power4 n = (true, false, true, false) ∨
    power4 n = (true, true, true, true) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    simp only [power4]
    rcases ih with h | h | h | h
    · exact Or.inr (Or.inl (by rw [h] <;> decide))
    · exact Or.inr (Or.inr (Or.inl (by rw [h] <;> decide)))
    · exact Or.inr (Or.inr (Or.inr (by rw [h] <;> decide)))
    · exact Or.inl (by rw [h] <;> decide)

def read4 (p : Nat → Bool) : Bool × Bool × Bool × Bool :=
  (p 0, p 1, p 2, p 3)

/-- The first three coefficients agree with power 3. Agreement fails at degree 3
for every power, so the depth is exactly three for every length of at least four. -/
theorem input_depth_three (c : Nat → Bool) (hc : c 0 = true) :
    read4 (integrate (delayed 3 c)) = (true, true, true, false) ∧
    power4 3 = (true, true, true, true) ∧
    ∀ n, read4 (integrate (delayed 3 c)) ≠ power4 n := by
  have h : read4 (integrate (delayed 3 c)) = (true, true, true, false) := by
    simp [read4, integrate, delayed, hc]
  refine ⟨h, rfl, ?_⟩
  intro n
  rw [h]
  rcases power4_cases n with h' | h' | h' | h' <;> rw [h'] <;> decide

theorem terminal_singleton_iff (t : Nat → Bool) (N : Nat) (h0 : t 0 = true) :
    (∀ k, 0 < k → k < N → mz t k = false) ↔ (∀ k, k < N → t k = true) := by
  constructor
  · intro h k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hnow := h (k + 1) (by omega) hk
      simpa [mz, hprev] using hnow
  · intro h k hk hn
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    simp [mz, h j (by omega), h (j + 1) hn]

def cellDerivative (z : Int → Bool) (p : Int) : Bool := bne (z p) (z (p + 3))

theorem block_extrema (z : Int → Bool) (L R : Int)
    (hl : z L = true) (hr : z R = true)
    (outside : ∀ p, p < L ∨ R < p → z p = false) :
    cellDerivative z (L - 3) = true ∧ cellDerivative z R = true ∧
      ∀ p, cellDerivative z p = true → L - 3 ≤ p ∧ p ≤ R := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cellDerivative, outside (L - 3) (Or.inl (by omega)),
          show L - 3 + 3 = L by omega, hl]
  · simp [cellDerivative, hr, outside (R + 3) (Or.inr (by omega))]
  · intro p hp
    by_cases hn : L - 3 ≤ p ∧ p ≤ R
    · exact hn
    · have h1 : p < L ∨ R < p := by omega
      have h2 : p + 3 < L ∨ R < p + 3 := by omega
      simp [cellDerivative, outside p h1, outside (p + 3) h2] at hp

#print axioms reset_surjective
#print axioms input_depth_three
#print axioms terminal_singleton_iff
#print axioms block_extrema

end H696.WallCertificates

namespace H696.RightGuard

open TM

def guard (R : Tape) : Tape := cons true (cons true (cons true R))

theorem guard_A (L R : Tape) :
    steps 1 ⟨L, guard R, .A⟩ = some ⟨tail L, cons (L 0) (guard R), .B⟩ := rfl

theorem guard_D (L R : Tape) :
    steps 2 ⟨L, guard R, .D⟩ = some ⟨L, guard R, .B⟩ := rfl

theorem guard_F (L R : Tape) :
    steps 1 ⟨L, guard R, .F⟩ = steps 3 ⟨L, guard R, .B⟩ := rfl

/-- The suffix begins at cell 0. Width includes the historical maximum head position. -/
structure Exit where
  cells : List Bool
  state : St
  moves : Nat
  width : Nat

def addMove (e : Exit) : Exit := {e with moves := e.moves + 1}

def runToExit : Nat → FCfg St → Nat → Option Exit
  | 0, _, _ => none
  | fuel + 1, ⟨l, r, q⟩, width =>
    match trans q (r.headD false) with
    | none => none
    | some (w, .R, s) =>
      (runToExit fuel ⟨w :: l, r.tail, s⟩ (max width (l.length + 2))).map addMove
    | some (w, .L, s) =>
      match l with
      | [] => some ⟨w :: r.tail, s, 1, width⟩
      | a :: rest =>
        (runToExit fuel ⟨rest, a :: w :: r.tail, s⟩ width).map addMove

def withLeft (L : Tape) (c : FCfg St) : Config :=
  ⟨app c.l L, app c.r blank, c.st⟩

def exitCfg (L : Tape) (e : Exit) : Config :=
  ⟨tail L, cons (L 0) (app e.cells blank), e.state⟩

theorem runToExit_sound {fuel width : Nat} {c : FCfg St} {exit : Exit}
    (checked : runToExit fuel c width = some exit) (L : Tape) :
    steps exit.moves (withLeft L c) = some (exitCfg L exit) := by
  induction fuel generalizing c width exit with
  | zero => simp [runToExit] at checked
  | succ fuel ih =>
    have prepend {c c' : FCfg St} {width' : Nat}
        (step_eq : step (withLeft L c) = some (withLeft L c'))
        (h : (runToExit fuel c' width').map addMove = some exit) :
        steps exit.moves (withLeft L c) = some (exitCfg L exit) := by
      cases hrun : runToExit fuel c' width' with
      | none => simp [hrun] at h
      | some e =>
        simp only [hrun, Option.map_some, Option.some.injEq] at h
        rw [← h]
        change steps (e.moves + 1) (withLeft L c) = some (exitCfg L (addMove e))
        exact (TM.steps_succ_of_step trans e.moves step_eq).trans (ih hrun)
    obtain ⟨l,r,q⟩ := c
    cases ht : trans q (r.headD false) with
    | none =>
      simp only [runToExit, ht] at checked
      contradiction
    | some t =>
      obtain ⟨w,d,s⟩ := t
      cases d with
      | R =>
        apply prepend (c' := ⟨w :: l, r.tail, s⟩) (width' := max width (l.length + 2))
        · simp only [withLeft, TM.step, app_head, app_tail, ht, app_cons]
        · simpa only [runToExit, ht] using checked
      | L =>
        cases l with
        | nil =>
          simp only [runToExit, ht, Option.some.injEq] at checked
          rw [← checked]
          simp only [withLeft, exitCfg, TM.steps, TM.step, app_head, app_tail, ht, app_cons]
          rfl
        | cons a l =>
          apply prepend (c' := ⟨l, a :: w :: r.tail, s⟩) (width' := width)
          · simp only [withLeft, TM.step, app_head, app_tail, ht, app_cons, TM.tail_cons]
            rfl
          · simpa only [runToExit, ht] using checked

#print axioms guard_F
#print axioms runToExit_sound

end H696.RightGuard

namespace H696.LeftPort

open TM

def expansionMask : Nat :=
  0x5150500051004000505040000100000051005000010000004050000000000041

def wordBits (w : Nat) : List Bool := (List.range 8).map w.testBit

def encode : List Bool → Nat
  | [] => 0
  | a :: rest => (if a then 1 else 0) + 2 * encode rest

def localConfig (w head : Nat) (s : St) : FCfg St :=
  let bs := wordBits w
  ⟨(bs.take head).reverse, bs.drop head, s⟩

def leftDiverges (s : St) : Bool :=
  decide (s = .B ∨ s = .C ∨ s = .E)

/-- Run inside the eight-cell window until leaving it. At the right port every
conceivable left-moving return state is checked on every word separately. -/
def checkExit : Nat → FCfg St → Bool
  | 0, _ => false
  | fuel + 1, ⟨l, r, q⟩ =>
    match trans q (r.headD false) with
    | none => false
    | some (w, .R, s) =>
      if l.length = 7 then true else checkExit fuel ⟨w :: l, r.tail, s⟩
    | some (w, .L, s) =>
      match l with
      | [] =>
        if s = .A then
          expansionMask.testBit (encode ((false :: w :: r.tail).take 8))
        else
          leftDiverges s
      | a :: rest => checkExit fuel ⟨rest, a :: w :: r.tail, s⟩

def checkWord (w : Nat) : Bool :=
  ([St.A, .B, .C, .E].all fun s => checkExit 33 (localConfig w 7 s)) &&
  (!expansionMask.testBit w || checkExit 33 (localConfig w 0 .A))

theorem left_eight_check : (List.range 256).all checkWord = true := by
  decide +kernel

theorem blank_expansion_included : expansionMask.testBit 0 = true := rfl

def freshLeft (r : Tape) (s : St) : Config := ⟨blank, cons false r, s⟩

theorem enter_E (r : Tape) (s : St) (hs : leftDiverges s = true) :
    ∃ n tailR, steps n (freshLeft r s) = some (freshLeft tailR .E) := by
  cases s <;> simp [leftDiverges] at hs
  · exact ⟨2, cons false (cons true r), rfl⟩
  · exact ⟨1, cons false r, rfl⟩
  · exact ⟨0, r, rfl⟩

theorem E_runs_left (r : Tape) (n : Nat) :
    ∃ c, steps n (freshLeft r .E) = some c := by
  induction n generalizing r with
  | zero => exact ⟨freshLeft r .E, rfl⟩
  | succ n ih =>
    change ∃ c, steps n (freshLeft (cons true r) .E) = some c
    exact ih (cons true r)

#print axioms left_eight_check
#print axioms E_runs_left

end H696.LeftPort

namespace H696.RightGuard

open TM

def bits (s : String) : List Bool := s.toList.map (· == '1')

structure Frame where
  input : String
  moves : Nat
  growth : Nat
  drop : Nat

def frames : List Frame := [
  ⟨"1111111111101111101110111111111110011111011011111001101101101111110110110110011111001111100110101111", 113, 0, 0⟩,
  ⟨"1111111101101101100110111111110111111111011011111001101101101111110110110110011111001111100110101111", 49, 0, 0⟩,
  ⟨"1111101111111111111110111111110111111111011011111001101101101111110110110110011111001111100110101111", 165, 0, 6⟩,
  ⟨"1111111111110110111110110111111011111011011111101101101111110110110110011111001111100110101111", 197, 0, 0⟩,
  ⟨"1111111110111110110111110111011011011111011101111111101110111111111111111111001111100110101111", 237, 0, 0⟩,
  ⟨"1111110110110111110110110011111111011011001101111101100110111111111111111011111111100110101111", 65, 0, 0⟩,
  ⟨"1110111111110110111111111111111111011011001101111101100110111111111111111011111111100110101111", 129, 0, 4⟩,
  ⟨"111110111110111111111111111011111111111101111101100110111111111111111011111111100110101111", 165, 0, 12⟩,
  ⟨"111111111111011011111111101101101111111110111111111111111011111111100110101111", 225, 0, 0⟩,
  ⟨"111111111011111011111101111111101111110110111111111111011011111101111110101111", 245, 2, 0⟩,
  ⟨"11111101101101101110110111110110111011111011111111101111101110110111011011101111", 217, 2, 0⟩,
  ⟨"1110111111111110011111011011111001101101101111110110110110011111001111100110101111", 53, 0, 4⟩,
  ⟨"111111110111111111011011111001101101101111110110110110011111001111100110101111", 89, 0, 0⟩,
  ⟨"111110110111111011111011011111101101101111110110110110011111001111100110101111", 145, 0, 3⟩,
  ⟨"111110111011011011111011101111111101110111111111111111111001111100110101111", 179, 0, 7⟩,
  ⟨"11111111011011001101111101100110111111111111111011111111100110101111", 43, 0, 0⟩,
  ⟨"11111011111111111101111101100110111111111111111011111111100110101111", 89, 0, 6⟩,
  ⟨"11111111101101101111111110111111111111111011111111100110101111", 173, 0, 0⟩,
  ⟨"11111101111111101111110110111111111111011011111101111110101111", 193, 2, 0⟩,
  ⟨"1110110111110110111011111011111111101111101110110111011011101111", 177, 2, 1⟩,
  ⟨"11111011011111001101101101111110110110110011111001111100110101111", 43, 0, 3⟩,
  ⟨"11111011011111101101101111110110110110011111001111100110101111", 99, 0, 3⟩,
  ⟨"11111011101111111101110111111111111111111001111100110101111", 139, 0, 10⟩,
  ⟨"1111101100110111111111111111011111111100110101111", 25, 0, 3⟩,
  ⟨"1111111110111111111111111011111111100110101111", 127, 0, 0⟩,
  ⟨"1111110110111111111111011011111101111110101111", 141, 2, 0⟩,
  ⟨"111011111011111111101111101110110111011011101111", 137, 2, 10⟩,
  ⟨"1111110110110110011111001111100110101111", 41, 0, 0⟩,
  ⟨"1110111111111111111111001111100110101111", 81, 0, 4⟩,
  ⟨"111111111111111011111111100110101111", 93, 0, 0⟩,
  ⟨"111111111111011011111101111110101111", 113, 2, 0⟩,
  ⟨"11111111101111101110110111011011101111", 109, 2, 0⟩
]

def verifyFrame (row next : Frame) : Bool :=
  let input := bits row.input
  let output := bits next.input
  input.take 3 == [true, true, true] &&
  decide (36 ≤ input.length ∧ input.length ≤ 100) &&
  match runToExit row.moves ⟨[], input, .B⟩ input.length with
  | none => false
  | some e =>
    e.moves == row.moves && e.width == input.length + row.growth &&
    e.cells.length == e.width && e.cells.drop row.drop == output

def nextIndex (i : Nat) : Nat := if i < 31 then i + 1 else 27

def checkAt (i : Nat) : Bool :=
  match frames[i]?, frames[nextIndex i]? with
  | some row, some next => verifyFrame row next
  | _, _ => false

theorem checked_frames : (List.range 32).all checkAt = true := by
  decide +kernel

def checkSteady (i : Nat) : Bool :=
  match frames[i]? with
  | none => false
  | some row =>
    let input := bits row.input
    match runToExit row.moves ⟨[], input, .B⟩ input.length with
    | none => false
    | some e =>
      decide (e.state = .E) &&
      e.cells.take row.drop == (if i = 28 then bits "0110" else [])

theorem steady_return : [27, 28, 29, 30, 31].all checkSteady = true := by
  decide +kernel

def seedWindow (c : FCfg St) : Bool :=
  c.l.isEmpty && decide (c.st = .A) && c.r.length == 2230 &&
  c.r.drop 2130 == bits (frames[0]?.map Frame.input |>.getD "")

theorem seed_window :
    ((TM.fsteps trans 2594120 (FCfg.blank .A)).map seedWindow) = some true := by
  native_decide

def steadySeedWindow (c : FCfg St) : Bool :=
  c.l.length == 3071 && decide (c.st = .E) && c.r.length == 51 &&
  c.r.drop 11 == bits (frames[27]?.map Frame.input |>.getD "")

theorem steady_seed_window :
    ((TM.fsteps trans 5109129 (FCfg.blank .A)).map steadySeedWindow) = some true := by
  native_decide

#print axioms checked_frames
#print axioms steady_return
#print axioms seed_window
#print axioms steady_seed_window

end H696.RightGuard

/-!
The initial fresh head has at least two ones before the next zero.
Internal counts of ones between zeros are either 0 or 2 modulo 3.
Every normal advance is one or two actual trips. A halt from blank
forces an earlier eligible all-occupied collapse in this gap system.
See §13 of the report for the tape interpretation of the hypotheses.
-/
namespace H696.Active

open TM RightGuard

/-- The five phases of the moving suffix after the transient. -/
inductive Phase where
  | f27 | f28 | f29 | f30 | f31
  deriving DecidableEq, Repr

def Phase.next : Phase → Phase
  | .f27 => .f28
  | .f28 => .f29
  | .f29 => .f30
  | .f30 => .f31
  | .f31 => .f27

def Phase.index : Phase → Nat
  | .f27 => 27
  | .f28 => 28
  | .f29 => 29
  | .f30 => 30
  | .f31 => 31

def Phase.cells (p : Phase) : List Bool :=
  bits ((frames[p.index]?.map Frame.input).getD "")

def Phase.moves (p : Phase) : Nat :=
  (frames[p.index]?.map Frame.moves).getD 0

def Phase.emit : Phase → List Nat
  | .f28 => [0, 2]
  | _ => []

/-- Each entry counts the ones up to the next zero. -/
def pack : List Nat → List Bool
  | [] => []
  | n :: ns => List.replicate n true ++ false :: pack ns

def body (gs : List Nat) (p : Phase) : Tape :=
  app (pack gs) (app p.cells blank)

def Phase.exit (p : Phase) : Exit :=
  let cells := pack p.emit ++ p.next.cells
  ⟨cells, .E, p.moves, cells.length⟩

deriving instance DecidableEq for H696.RightGuard.Exit

theorem phase_table (p : Phase) :
    runToExit p.moves ⟨[], p.cells, .B⟩ p.cells.length = some p.exit := by
  cases p <;> decide +kernel

theorem phase_rule (p : Phase) (L : Tape) :
    steps p.moves ⟨L, app p.cells blank, .B⟩ =
      some (onL L (body p.emit p.next) .E) := by
  have h := runToExit_sound (phase_table p) L
  simp only [Phase.exit, withLeft, app_nil, exitCfg, ← app_app] at h
  exact h

/-- A response includes the cell just to the left of the scan.
    Its leading run of ones is counted by `lead`. -/
structure Response where
  lead : Nat
  rest : List Nat
  phase : Phase
  deriving DecidableEq, Repr

def Response.pre (r : Response) : Bool := r.lead == 0

def Response.after (r : Response) : Tape :=
  tail (body (r.lead :: r.rest) r.phase)

def Response.wrap (k : Nat) (r : Response) : Response :=
  match k with
  | 0 => ⟨r.lead + 3, r.rest, r.phase⟩
  | l+1 => ⟨0, l :: (r.lead+2) :: r.rest, r.phase⟩

def scan (p : Phase) : List Nat → Option Response
  | [] => some ⟨0, p.emit, p.next⟩
  | 0 :: [] => none
  | 0 :: e :: es => if e % 3 = 2 then some ⟨e+2, es, p⟩ else none
  | 1 :: _ => none
  | (k+2) :: ks => (scan p ks).map (Response.wrap k)

theorem body_cons (g : Nat) (gs : List Nat) (p : Phase) :
    body (g :: gs) p = app (List.replicate g true) (cons false (body gs p)) := by
  simp only [body, pack, ← app_app, app_cons]

theorem body_zero (gs : List Nat) (p : Phase) :
    body (0 :: gs) p = cons false (body gs p) := rfl

theorem body_succ (g : Nat) (gs : List Nat) (p : Phase) :
    body ((g+1) :: gs) p = cons true (body (g :: gs) p) := by
  rw [body_cons, body_cons, List.replicate_succ]
  rfl

theorem body_run (k : Nat) (ks : List Nat) (p : Phase) :
    body ((k+2) :: ks) p = app (run k) (body ks p) := by
  rw [body_cons, run, ← app_app]
  rfl

theorem Response.head_tail (r : Response) :
    cons (!r.pre) r.after = body (r.lead :: r.rest) r.phase := by
  obtain ⟨a,xs,p⟩ := r
  cases a with
  | zero => rfl
  | succ n =>
    simp [Response.after, body_succ, pre]

theorem wrap_pre (k : Nat) (r : Response) : (r.wrap k).pre = lng k := by
  cases k <;> rfl

theorem wrap_after (k : Nat) (r : Response) :
    app (blockOut k r.pre) r.after = (r.wrap k).after := by
  cases k with
  | zero =>
    simp only [blockOut, app_cons, app_nil, Response.head_tail]
    simp only [Response.wrap, Response.after, body_succ, tail_cons]
  | succ l =>
    rw [blockOut, ← app_app]
    simp only [app_cons, app_nil, Response.head_tail]
    simp only [Response.wrap, Response.after, body_zero, tail_cons, body_cons l, body_succ]

/-- The scan is a real machine excursion for any exterior on the left. -/
theorem scan_sound (p : Phase) (gs : List Nat) (r : Response)
    (checked : scan p gs = some r) (L : Tape) :
    ∃ n, steps n ⟨L, body gs p, .B⟩ =
      some (onL L r.after (sg true true r.pre)) := by
  induction gs generalizing L r with
  | nil =>
    simp only [scan, Option.some.injEq] at checked
    subst r
    exact ⟨p.moves, phase_rule p L⟩
  | cons g gs ih =>
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at checked
        split at checked
        · simp only [Option.some.injEq] at checked
          subst r
          refine ⟨1, ?_⟩
          simp only [Response.after, body_succ, body_zero, tail_cons]
          rfl
        · contradiction
    | 1 => contradiction
    | k+2 =>
      cases hs : scan p gs with
      | none => simp [scan, hs] at checked
      | some u =>
        simp only [scan, hs, Option.map_some, Option.some.injEq] at checked
        subst r
        obtain ⟨n,hn⟩ := ih u hs (cons true (cons true (rep (k+1) [false] L)))
        have h1 := rrun k L (body gs p)
        have h2 := lblock k u.pre L u.after
        rw [wrap_after] at h2
        rw [body_run, wrap_pre]
        exact ⟨_, steps_seq trans (steps_seq trans h1 hn) h2⟩

/-- First field is two less than the number of ones in the initial run. -/
structure State where
  first : Nat
  gaps : List Nat
  phase : Phase
  deriving DecidableEq, Repr

def State.cells (s : State) : List Bool :=
  false :: (pack ((s.first+2) :: s.gaps) ++ s.phase.cells)

def State.cfg (s : State) : Config :=
  ⟨blank, cons false (body ((s.first+2) :: s.gaps) s.phase), .A⟩

def restart : Nat → Response → State
  | 0, r => ⟨r.lead+1, r.rest, r.phase⟩
  | k+1, r => ⟨k, (r.lead+2) :: r.rest, r.phase⟩

def advance (s : State) : Option State :=
  (scan s.phase s.gaps).map (restart s.first)

theorem fresh_return (r : Response) :
    steps 1 (onL (cons true blank) r.after (sg true true r.pre)) =
      some (⟨blank, cons false (body (r.lead :: r.rest) r.phase), .A⟩ : Config) := by
  rw [← r.head_tail]
  cases r.pre <;> rfl

theorem restart_sound (k : Nat) (r : Response) :
    ∃ n, steps n ⟨blank, cons false
      (body ((r.wrap k).lead :: (r.wrap k).rest) (r.wrap k).phase), .A⟩ =
      some (restart k r).cfg := by
  cases k with
  | zero => exact ⟨0,rfl⟩
  | succ k =>
    refine ⟨3, ?_⟩
    simp only [Response.wrap, body_zero, restart, State.cfg, body_succ]
    rfl

/-- A successful macro step is one real trip, plus the forced bounce if needed. -/
theorem advance_sound (s t : State) (h : advance s = some t) :
    ∃ n, 0 < n ∧ steps n s.cfg = some t.cfg := by
  cases hs : scan s.phase s.gaps with
  | none => simp [advance,hs] at h
  | some r =>
    simp only [advance, hs, Option.map_some, Option.some.injEq] at h
    subst t
    have pre : scan s.phase ((s.first+2) :: s.gaps) = some (r.wrap s.first) := by
      simp only [scan, hs, Option.map_some]
    obtain ⟨n,hn⟩ := scan_sound _ _ _ pre (cons true blank)
    have h0 : steps 1 s.cfg =
        some ⟨cons true blank, body ((s.first+2)::s.gaps) s.phase, .B⟩ := rfl
    obtain ⟨m,hm⟩ := restart_sound s.first r
    have ret := fresh_return (r.wrap s.first)
    exact ⟨1+n+1+m, by omega,
      steps_seq trans (steps_seq trans (steps_seq trans h0 hn) ret) hm⟩

/-- Only gaps after the initial run are constrained. A wall may not end the prefix. -/
def legal : List Nat → Prop
  | [] => True
  | g::gs => g%3 ≠ 1 ∧ (g=0 → gs ≠ []) ∧ legal gs

def Response.valid (r : Response) : Prop := r.lead%3 ≠ 2 ∧ legal r.rest

theorem emit_legal (p : Phase) : legal p.emit := by
  cases p <;> simp [Phase.emit, legal]

theorem scan_valid (p : Phase) (gs : List Nat) (r : Response)
    (ok : legal gs) (checked : scan p gs = some r) : r.valid := by
  induction gs generalizing r with
  | nil =>
    simp only [scan, Option.some.injEq] at checked
    subst r
    exact ⟨show 0%3 ≠ 2 by decide, emit_legal p⟩
  | cons g gs ih =>
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at checked
        split at checked
        · simp only [Option.some.injEq] at checked
          subst r
          exact ⟨show (e+2)%3 ≠ 2 by omega,ok.2.2.2.2⟩
        · contradiction
    | 1 => contradiction
    | k+2 =>
      obtain ⟨hg,_,hgs⟩ := ok
      cases hs : scan p gs with
      | none => simp [scan,hs] at checked
      | some u =>
        simp only [scan,hs,Option.map_some,Option.some.injEq] at checked
        subst r
        obtain ⟨hu,hrest⟩ := ih u hgs hs
        cases k with
        | zero => exact ⟨show (u.lead+3)%3 ≠ 2 by omega,hrest⟩
        | succ k =>
          simp only [Response.valid, Response.wrap, legal]
          exact ⟨by decide, by omega, by simp, by omega, by omega, hrest⟩

theorem advance_legal (s t : State) (ok : legal s.gaps) (h : advance s = some t) :
    legal t.gaps := by
  cases hs : scan s.phase s.gaps with
  | none => simp [advance,hs] at h
  | some r =>
    simp only [advance,hs,Option.map_some,Option.some.injEq] at h
    subst t
    obtain ⟨ha,hb⟩ := scan_valid _ _ _ ok hs
    cases s.first with
    | zero => exact hb
    | succ k =>
      simp only [restart,legal]
      exact ⟨by omega,by omega,hb⟩

/-- The first adjacent pair of zeros is followed by a change of phase. -/
inductive Loss : List Nat → Prop
  | here (g : Nat) (gs : List Nat) (charge : g%3 = 0) : Loss (0 :: g :: gs)
  | later (k : Nat) {gs : List Nat} (further : Loss gs) : Loss ((k+2) :: gs)

theorem scan_failure (p : Phase) (gs : List Nat) (ok : legal gs)
    (h : scan p gs = none) : Loss gs := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    match g with
    | 0 =>
      cases gs with
      | nil => exact False.elim (ok.2.1 rfl rfl)
      | cons e es =>
        have hg : e%3 ≠ 1 := ok.2.2.1
        simp only [scan] at h
        split at h
        · contradiction
        · exact .here e es (by omega)
    | 1 => exact False.elim (ok.1 rfl)
    | k+2 =>
      simp only [scan, Option.map_eq_none_iff] at h
      exact .later k (ih ok.2.2 h)

#print axioms advance_sound
#print axioms advance_legal
#print axioms scan_failure

/-- Recover the proposed run lengths from the bounded checkpoint. Their
    correctness is certified by comparison with the entire decoded tape. -/
def counts (w : List Bool) : List Nat :=
  w.foldr (fun b r => if b then (r.headD 0 + 1) :: r.tail else 0 :: r) []

def stateAtSeed (c : FCfg St) : State :=
  let ns := counts (c.r.tail.take 5115)
  ⟨ns.headD 0 - 2, ns.tail, .f29⟩

def legalCheck : List Nat → Bool
  | [] => true
  | g :: gs => g%3 != 1 && (g != 0 || !gs.isEmpty) && legalCheck gs

theorem legalCheck_iff (gs : List Nat) : legalCheck gs = true ↔ legal gs := by
  induction gs with
  | nil => simp [legalCheck,legal]
  | cons g gs ih =>
    by_cases he : g = 0
    · simp [legalCheck,legal,ih,he]
    · simp [legalCheck,legal,ih,he]

/-- Each adjacent pair has another zero of the same phase immediately
    following its right-hand zero, at a positive distance divisible by three. -/
def covered : List Nat → Bool
  | [] => true
  | g :: gs => (g != 0 || gs.headD 0 % 3 == 2) && covered gs

def matchesSeed (c : FCfg St) : Bool :=
  let s := stateAtSeed c
  decide (c = ⟨[],s.cells,.A⟩) && legalCheck s.gaps && covered s.gaps

theorem extract_checkpoint (o : Option (FCfg St)) (h : o.map matchesSeed = some true) :
    ∃ c, o = some c ∧ c.toCfg = (stateAtSeed (o.getD (FCfg.blank .A))).cfg ∧
      legal (stateAtSeed (o.getD (FCfg.blank .A))).gaps ∧
      covered (stateAtSeed (o.getD (FCfg.blank .A))).gaps = true := by
  cases o with
  | none => contradiction
  | some c =>
    simp only [Option.map_some, Option.some.injEq, matchesSeed, Bool.and_eq_true,
      decide_eq_true_eq,legalCheck_iff] at h
    refine ⟨c,rfl,?_,h.1.2,h.2⟩
    change c.toCfg = (stateAtSeed c).cfg
    calc c.toCfg = (FCfg.mk [] (stateAtSeed c).cells St.A).toCfg := congrArg FCfg.toCfg h.1.1
         _ = (stateAtSeed c).cfg := by
           simp only [FCfg.toCfg, State.cells, app_nil, app_cons, ← app_app]
           rfl

theorem seed_sound (n : Nat) (o : Option (FCfg St)) (s : State)
    (ho : fsteps n (FCfg.blank .A) = o)
    (hs : stateAtSeed (o.getD (FCfg.blank .A)) = s)
    (h : o.map matchesSeed = some true) :
    steps n init = some s.cfg ∧ legal s.gaps ∧ covered s.gaps = true := by
  obtain ⟨c,hc,he,hl⟩ := extract_checkpoint _ h
  rw [hs] at he hl
  exact ⟨(TM.blank_reaches trans (q := .A) (n := n) (ho.trans hc)).trans (congrArg some he),hl⟩

def initialAt (n : Nat) : State :=
  stateAtSeed ((fsteps n (FCfg.blank .A)).getD (FCfg.blank .A))

def seedValid (n : Nat) : Prop :=
  (fsteps n (FCfg.blank .A)).map matchesSeed = some true

instance (n : Nat) : Decidable (seedValid n) := by
  unfold seedValid
  infer_instance

theorem checkpoint_ok : seedValid 13824152 := by
  native_decide

theorem reachedAt (n : Nat) (ok : seedValid n) :
    steps n init = some (initialAt n).cfg ∧ legal (initialAt n).gaps ∧
      covered (initialAt n).gaps = true :=
  seed_sound n (fsteps n (FCfg.blank .A)) (initialAt n) rfl rfl ok

inductive Reachable (start : State) : State → Prop
  | seed : Reachable start start
  | next {s t} : Reachable start s → advance s = some t → Reachable start t

theorem unbounded_of_no_loss (start : State) (ok : legal start.gaps)
    (safe : ∀ s, Reachable start s → ¬ Loss s.gaps) (n : Nat) :
    ∃ s k, Reachable start s ∧ legal s.gaps ∧ n ≤ k ∧ steps k start.cfg = some s.cfg := by
  induction n with
  | zero => exact ⟨start,0,.seed,ok,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨s,k,hs,hl,hk,hr⟩ := ih
    cases he : advance s with
    | none =>
      simp only [advance, Option.map_eq_none_iff] at he
      exact False.elim (safe s hs (scan_failure _ _ hl he))
    | some t =>
      obtain ⟨a,ha,hh⟩ := advance_sound s t he
      exact ⟨t,k+a,.next hs he,advance_legal _ _ hl he,by omega,steps_seq trans hr hh⟩

theorem halt_after_seed (a : State) (w : Nat) (ha : steps w init = some a.cfg)
    (ok : legal a.gaps) (h : HaltsFromBlank) :
    ∃ s, Reachable a s ∧ Loss s.gaps := by
  apply Classical.byContradiction
  intro no
  refine (TM.not_halts_of_forall trans (c := init) ?_) h
  intro n
  have safe : ∀ s, Reachable a s → ¬ Loss s.gaps :=
    fun s hs bad => no ⟨s,hs,bad⟩
  obtain ⟨s,k,_,_,hk,hk'⟩ := unbounded_of_no_loss a ok safe n
  have run := steps_seq trans ha hk'
  have dur : w+k = n+(w+k-n) := by omega
  rw [dur] at run
  exact TM.steps_le trans run

theorem halt_at_seed (n : Nat) (ok : seedValid n) (h : HaltsFromBlank) :
    ∃ s, Reachable (initialAt n) s ∧ Loss s.gaps :=
  halt_after_seed (initialAt n) n (reachedAt n ok).1 (reachedAt n ok).2.1 h

theorem halt_implies_loss (h : HaltsFromBlank) :
    ∃ s, Reachable (initialAt 13824152) s ∧ Loss s.gaps :=
  halt_at_seed 13824152 checkpoint_ok h

#print axioms halt_implies_loss

theorem covered_cons (g : Nat) (gs : List Nat) :
    covered (g::gs) = true ↔ (g=0 → gs.headD 0 % 3 = 2) ∧ covered gs = true := by
  by_cases he : g=0
  · simp [he,covered]
  · simp [he,covered]

theorem loss_uncovered {gs : List Nat} (h : Loss gs) : covered gs ≠ true := by
  induction h with
  | here g gs hg =>
    intro hc
    have ht := ((covered_cons _ _).mp hc).1 rfl
    change g % 3 = 2 at ht
    omega
  | later k _ ih =>
    intro hc
    exact ih ((covered_cons _ _).mp hc).2

inductive Solid : List Nat → Prop
  | turn (e : Nat) (es : List Nat) (same : e%3=2) : Solid (0 :: e :: es)
  | slot {gs : List Nat} (tail : Solid gs) : Solid (2 :: gs)

/-- A gap of four cells starts an all-occupied block that ends at the
    first turn. A leading gap from the fresh head itself is excluded. -/
inductive Producer : List Nat → Prop
  | here {gs : List Nat} (solid : Solid gs) : Producer (3 :: gs)
  | later (k : Nat) {gs : List Nat} (tail : Producer gs) : Producer ((k+2) :: gs)

theorem solid_of_lead (p : Phase) (gs : List Nat) (r : Response)
    (h : scan p gs = some r) (hlead : r.lead % 3 = 1) : Solid gs := by
  induction gs generalizing r with
  | nil =>
    simp only [scan, Option.some.injEq] at h
    subst r
    contradiction
  | cons g gs ih =>
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at h
        split at h
        · exact .turn e es (by assumption)
        · contradiction
    | 1 => contradiction
    | k+2 =>
      cases hs : scan p gs with
      | none => simp [scan,hs] at h
      | some u =>
        simp only [scan,hs,Option.map_some,Option.some.injEq] at h
        subst r
        cases k with
        | zero =>
          change (u.lead+3)%3 = 1 at hlead
          exact .slot (ih _ hs (by omega))
        | succ k => contradiction

theorem scan_covered (p : Phase) (gs : List Nat) (r : Response)
    (ok : legal gs) (hc : covered gs = true) (h : scan p gs = some r)
    (hp : ¬ Producer gs) : covered r.rest = true := by
  induction gs generalizing r with
  | nil =>
    simp only [scan, Option.some.injEq] at h
    subst r
    cases p <;> rfl
  | cons g gs ih =>
    have tail := ((covered_cons _ _).mp hc).2
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst r
          exact ((covered_cons _ _).mp tail).2
        · contradiction
    | 1 => contradiction
    | k+2 =>
      cases hs : scan p gs with
      | none => simp [scan,hs] at h
      | some u =>
        simp only [scan,hs,Option.map_some,Option.some.injEq] at h
        subst r
        have rest := ih _ ok.2.2 tail hs (fun e => hp (.later k e))
        cases k with
        | zero => exact rest
        | succ k =>
          apply (covered_cons _ _).mpr
          refine ⟨?_,(covered_cons _ _).mpr ⟨by omega,rest⟩⟩
          intro hk
          subst k
          change (u.lead+2)%3 = 2
          have a := ((scan_valid p gs u ok.2.2 hs).1)
          have b : u.lead%3 ≠ 1 := fun v => hp (.here (solid_of_lead p gs _ hs v))
          omega

theorem advance_covered (s t : State) (ok : legal s.gaps) (hc : covered s.gaps = true)
    (h : advance s = some t) (hp : ¬ Producer s.gaps) : covered t.gaps = true := by
  cases hs : scan s.phase s.gaps with
  | none => simp [advance,hs] at h
  | some r =>
    simp only [advance, hs, Option.map_some, Option.some.injEq] at h
    subst t
    have tail := scan_covered s.phase s.gaps r ok hc hs hp
    cases s.first with
    | zero => exact tail
    | succ k => exact (covered_cons _ _).mpr ⟨by omega, tail⟩

theorem producer_of_loss (start : State) (legal0 : legal start.gaps)
    (cover0 : covered start.gaps = true) (loss : ∃ s, Reachable start s ∧ Loss s.gaps) :
    ∃ s, Reachable start s ∧ legal s.gaps ∧ covered s.gaps = true ∧ Producer s.gaps := by
  apply Classical.byContradiction
  intro no
  have invariant : ∀ s, Reachable start s → legal s.gaps ∧ covered s.gaps = true := by
    intro s reach
    induction reach with
    | seed => exact ⟨legal0,cover0⟩
    | @next s t reach h ih =>
      have hp : ¬ Producer s.gaps := fun prod => no ⟨s,reach,ih.1,ih.2,prod⟩
      exact ⟨advance_legal _ _ ih.1 h,advance_covered _ _ ih.1 ih.2 h hp⟩
  obtain ⟨s,reach,bad⟩ := loss
  exact loss_uncovered bad (invariant s reach).2

theorem halt_producer_at (n : Nat) (valid : seedValid n)
    (h : HaltsFromBlank) :
    ∃ s, Reachable (initialAt n) s ∧ legal s.gaps ∧ covered s.gaps = true ∧ Producer s.gaps :=
  producer_of_loss (initialAt n) (reachedAt n valid).2.1 (reachedAt n valid).2.2 (halt_at_seed n valid h)

theorem halt_implies_producer (h : HaltsFromBlank) :
    ∃ s, Reachable (initialAt 13824152) s ∧ legal s.gaps ∧
      covered s.gaps = true ∧ Producer s.gaps :=
  halt_producer_at 13824152 checkpoint_ok h

#print axioms scan_covered
#print axioms producer_of_loss
#print axioms halt_implies_producer

def weight (g : Nat) (w : Nat) : Nat :=
  if g%3=0 then 2*w + (if g=0 then 1 else 0) else w

def score : List Nat → Nat
  | [] => 0
  | g :: gs => weight g (score gs)

def Response.scoreWithCarry (r : Response) : Nat :=
  score ((r.lead+2) :: r.rest)

theorem weight_strict (g x y : Nat) (h : x < y) : weight g x < weight (g+3) y := by
  unfold weight
  repeat' split
  all_goals omega

theorem score_carry (r : Response) (k : Nat) :
    score (restart k r).gaps ≤ r.scoreWithCarry := by
  cases k with
  | zero =>
    change score r.rest ≤ weight (r.lead+2) (score r.rest)
    unfold weight
    split <;> omega
  | succ k => exact Nat.le_refl _

theorem score_wrap_zero (r : Response) : (r.wrap 0).scoreWithCarry = r.scoreWithCarry := by
  change weight (r.lead+3+2) (score r.rest) = weight (r.lead+2) (score r.rest)
  unfold weight
  repeat' split
  all_goals omega

theorem score_wrap_succ (r : Response) (k : Nat) :
    (r.wrap (k+1)).scoreWithCarry = weight k r.scoreWithCarry := by
  change weight 2 (weight k r.scoreWithCarry) = weight k r.scoreWithCarry
  rfl

theorem decrease_on_turn (p : Phase) (gs : List Nat) (r : Response)
    (h : scan p gs = some r) (turn : 0 ∈ gs) :
    r.scoreWithCarry < score gs := by
  induction gs generalizing r with
  | nil => contradiction
  | cons g gs ih =>
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst r
          change weight (e+2+2) (score es) < weight 0 (weight e (score es))
          unfold weight
          simp only [Nat.zero_mod, ite_true]
          repeat' split
          all_goals omega
        · contradiction
    | 1 => contradiction
    | k+2 =>
      cases hs : scan p gs with
      | none => simp [scan,hs] at h
      | some u =>
        simp only [scan,hs,Option.map_some,Option.some.injEq] at h
        subst r
        have lower := ih u hs (by simpa using turn)
        cases k with
        | zero =>
          rw [score_wrap_zero]
          exact lower
        | succ k =>
          rw [score_wrap_succ]
          exact weight_strict k _ _ lower

theorem uncovered_persists (p : Phase) (gs : List Nat) (r : Response)
    (h : scan p gs = some r) (un : covered gs ≠ true) :
    0 ∈ gs ∧ covered r.rest ≠ true := by
  induction gs generalizing r with
  | nil => exact False.elim (un rfl)
  | cons g gs ih =>
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst r
          refine ⟨by simp, ?_⟩
          intro hc
          apply un
          rw [covered_cons, covered_cons]
          exact ⟨fun _ => by assumption,by omega,hc⟩
        · contradiction
    | 1 => contradiction
    | k+2 =>
      cases hs : scan p gs with
      | none => simp [scan,hs] at h
      | some u =>
        simp only [scan,hs,Option.map_some,Option.some.injEq] at h
        subst r
        have un' : covered gs ≠ true := by
          intro c
          exact un ((covered_cons _ _).mpr ⟨by omega,c⟩)
        obtain ⟨a,b⟩ := ih _ hs un'
        refine ⟨List.mem_cons_of_mem _ a, ?_⟩
        cases k with
        | zero => exact b
        | succ k =>
          intro good
          exact b ((covered_cons _ _).mp ((covered_cons _ _).mp good).2).2

theorem solid_lead {gs : List Nat} (solid : Solid gs) (p : Phase) (r : Response)
    (h : scan p gs = some r) : r.lead%3=1 := by
  induction solid generalizing r with
  | turn e es he =>
    simp only [scan, he, ite_true, Option.some.injEq] at h
    subst r
    change (e+2)%3=1
    omega
  | @slot gs _ ih =>
    cases hs : scan p gs with
    | none => simp [scan,hs] at h
    | some u =>
      simp only [scan,hs,Option.map_some,Option.some.injEq] at h
      subst r
      have hl := ih u hs
      change (u.lead+3)%3=1
      omega

theorem producer_uncovered {gs : List Nat} (prod : Producer gs) (p : Phase) (r : Response)
    (h : scan p gs = some r) : covered r.rest ≠ true := by
  induction prod generalizing r with
  | @here gs solid =>
    cases hs : scan p gs with
    | none => simp [scan,hs] at h
    | some u =>
      simp only [scan,hs,Option.map_some,Option.some.injEq] at h
      subst r
      have hl := solid_lead solid p _ hs
      intro hc
      have e := ((covered_cons _ _).mp hc).1 rfl
      change (u.lead+2)%3=2 at e
      omega
  | @later k gs _ ih =>
    cases hs : scan p gs with
    | none => simp [scan,hs] at h
    | some u =>
      simp only [scan,hs,Option.map_some,Option.some.injEq] at h
      subst r
      intro hc
      apply ih u hs
      cases k with
      | zero => exact hc
      | succ k => exact ((covered_cons _ _).mp ((covered_cons _ _).mp hc).2).2

theorem restart_uncovered (k : Nat) (r : Response) (bad : covered r.rest ≠ true) :
    covered (restart k r).gaps ≠ true := by
  cases k with
  | zero => exact bad
  | succ k =>
    intro h
    exact bad ((covered_cons _ _).mp h).2

theorem advance_decrease (s t : State) (h : advance s = some t)
    (hazard : Producer s.gaps ∨ covered s.gaps ≠ true) :
    covered t.gaps ≠ true ∧ score t.gaps < score s.gaps := by
  cases hs : scan s.phase s.gaps with
  | none => simp [advance,hs] at h
  | some r =>
    simp only [advance,hs,Option.map_some,Option.some.injEq] at h
    subst t
    suffices z : 0 ∈ s.gaps ∧ covered r.rest ≠ true from
      ⟨restart_uncovered _ r z.2,Nat.lt_of_le_of_lt (score_carry _ _)
        (decrease_on_turn _ _ _ hs z.1)⟩
    rcases hazard with prod | un
    · refine ⟨?_,producer_uncovered prod _ _ hs⟩
      suffices all : ∀ gs, Producer gs → 0 ∈ gs from all _ prod
      intro gs hg
      induction hg with
      | here so =>
        apply List.mem_cons_of_mem
        induction so with
        | turn => simp
        | slot _ ih => exact List.mem_cons_of_mem _ ih
      | later _ _ ih => exact List.mem_cons_of_mem _ ih
    · exact uncovered_persists _ _ _ hs un

def iter : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (advance s).bind (iter n)

/-- Either hazard forces a loss after at most `score` further successful advances. -/
theorem bounded_loss (s : State) (ok : legal s.gaps)
    (hazard : Producer s.gaps ∨ covered s.gaps ≠ true) :
    ∃ n t, n ≤ score s.gaps ∧ iter n s = some t ∧ Loss t.gaps := by
  generalize sc : score s.gaps = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    subst n
    cases h : advance s with
    | none =>
      simp only [advance, Option.map_eq_none_iff] at h
      exact ⟨0,s,Nat.zero_le _,rfl,scan_failure _ _ ok h⟩
    | some t =>
      obtain ⟨hu,lt⟩ := advance_decrease _ _ h hazard
      obtain ⟨k,w,hk,hw,hl⟩ := ih (score t.gaps) lt t (advance_legal _ _ ok h) (.inr hu) rfl
      exact ⟨k+1,w,by omega,by simp [iter,h,hw],hl⟩

#print axioms advance_decrease
#print axioms bounded_loss

/-- A run of n counts equal to two and then a zero count. -/
inductive TailTwo : List Nat → Nat → Prop
  | endRun (es : List Nat) : TailTwo (0::es) 0
  | add {gs : List Nat} {n : Nat} (tail : TailTwo gs n) : TailTwo (2::gs) (n+1)

/-- The block can still be screened by earlier turns. -/
inductive Latent : List Nat → Nat → Prop
  | here {gs : List Nat} {n : Nat} (tail : TailTwo gs n) : Latent (3::gs) n
  | later (g : Nat) {gs : List Nat} {n : Nat} (tail : Latent gs n) : Latent (g::gs) n

/-- A run of n counts equal to five ending at count three or the emitting guard. -/
inductive TailFive (p : Phase) : List Nat → Nat → Prop
  | gap (gs : List Nat) : TailFive p (3::gs) 0
  | emit (he : p = .f28) : TailFive p [] 0
  | add {gs : List Nat} {n : Nat} (tail : TailFive p gs n) : TailFive p (5::gs) (n+1)

/-- Only ordinary runs may precede the seven-cell gap. -/
inductive Alternating (p : Phase) : List Nat → Nat → Prop
  | here {gs : List Nat} {n : Nat} (tail : TailFive p gs n) : Alternating p (6::gs) n
  | later (k : Nat) {gs : List Nat} {n : Nat} (tail : Alternating p gs n) :
      Alternating p ((k+2)::gs) n

theorem lead_ne_one {p : Phase} {gs : List Nat} {r : Response}
    (h : scan p gs = some r) : r.lead ≠ 1 := by
  cases gs with
  | nil =>
    simp only [scan, Option.some.injEq] at h
    subst r
    exact (show 0 ≠ 1 by decide)
  | cons g gs =>
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst r
          change e+2 ≠ 1
          omega
        · contradiction
    | 1 => contradiction
    | k+2 =>
      cases hs : scan p gs with
      | none => simp [scan,hs] at h
      | some u =>
        simp only [scan,hs,Option.map_some,Option.some.injEq] at h
        subst r
        cases k with
        | zero => exact (show u.lead+3 ≠ 1 by omega)
        | succ k => exact (show 0 ≠ 1 by decide)

theorem old_fives (p : Phase) (gs : List Nat) (r : Response) (k : Nat)
    (h : scan p gs = some r) (tail : TailTwo ((r.lead+2)::r.rest) k) :
    ∃ n, TailFive p gs n ∧ k = 2*n+1 := by
  induction gs generalizing r k with
  | nil =>
    simp only [scan,Option.some.injEq] at h
    subst r
    cases p <;> simp only [Phase.emit] at tail <;> cases tail with
    | add tl => cases tl <;> exact ⟨0,.emit rfl,rfl⟩
  | cons g gs ih =>
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst r
          cases tail
        · contradiction
    | 1 => contradiction
    | j+2 =>
      cases hs : scan p gs with
      | none => simp [scan,hs] at h
      | some u =>
        simp only [scan,hs,Option.map_some,Option.some.injEq] at h
        subst r
        cases j with
        | zero =>
          simp only [Response.wrap] at tail
          cases tail
        | succ j =>
          simp only [Response.wrap] at tail
          cases tail with
          | add tl =>
            cases tl with
            | endRun => exact ⟨0,.gap _,rfl⟩
            | add th =>
              obtain ⟨n,hn,hk⟩ := ih u _ hs th
              exact ⟨n+1,.add hn,by omega⟩

theorem remove_other {g k : Nat} {gs : List Nat} (hg : g ≠ 3)
    (h : Latent (g::gs) k) : Latent gs k := by
  cases h with
  | here => contradiction
  | later _ tail => exact tail

theorem scan_latent (p : Phase) (gs : List Nat) (r : Response) (k : Nat)
    (h : scan p gs = some r) (latent : Latent r.rest k) :
    Latent gs k ∨ ∃ n, Alternating p gs n ∧ k = 2*n+1 := by
  induction gs generalizing r with
  | nil =>
    simp only [scan,Option.some.injEq] at h
    subst r
    cases p <;> simp only [Phase.emit] at latent
    all_goals first
      | cases latent
        done
      | have nil : Latent [] k := remove_other (by decide : 2 ≠ 3)
            (remove_other (by decide : 0 ≠ 3) latent)
        cases nil
  | cons g gs ih =>
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst r
          exact .inl (.later _ (.later _ latent))
        · contradiction
    | 1 => contradiction
    | j+2 =>
      cases hs : scan p gs with
      | none => simp [scan,hs] at h
      | some u =>
        simp only [scan,hs,Option.map_some,Option.some.injEq] at h
        subst r
        have lift : Latent u.rest k →
            Latent ((j+2)::gs) k ∨ ∃ n, Alternating p ((j+2)::gs) n ∧ k=2*n+1 := by
          intro hu
          rcases ih u hs hu with old | ⟨n,hn,hk⟩
          · exact .inl (.later _ old)
          · exact .inr ⟨n,.later j hn,hk⟩
        cases j with
        | zero => exact lift latent
        | succ j =>
          simp only [Response.wrap] at latent
          cases latent with
          | here tl =>
            obtain ⟨n,hn,hk⟩ := old_fives p gs u k hs tl
            exact .inr ⟨n,.here hn,hk⟩
          | later _ tl =>
            have one := lead_ne_one hs
            exact lift (remove_other (by omega) tl)

theorem advance_latent {s t : State} {k : Nat} (h : advance s = some t)
    (latent : Latent t.gaps k) :
    Latent s.gaps k ∨ ∃ n, Alternating s.phase s.gaps n ∧ k=2*n+1 := by
  cases hs : scan s.phase s.gaps with
  | none => simp [advance,hs] at h
  | some r =>
    simp only [advance,hs,Option.map_some,Option.some.injEq] at h
    subst t
    apply scan_latent s.phase s.gaps r k hs
    cases hf : s.first with
    | zero =>
      rw [hf] at latent
      exact latent
    | succ j =>
      rw [hf] at latent
      have one := lead_ne_one hs
      exact remove_other (show r.lead+2 ≠ 3 by omega) latent


def twoThenZero : List Nat → Bool
  | [] => false
  | g::gs => g == 0 || (g == 2 && twoThenZero gs)

def hasLatent : List Nat → Bool
  | [] => false
  | g::gs => (g == 3 && twoThenZero gs) || hasLatent gs

theorem tailTwo_test {gs : List Nat} {n : Nat} (h : TailTwo gs n) :
    twoThenZero gs = true := by
  induction h with
  | endRun => rfl
  | add _ ih => exact ih

theorem latent_test {gs : List Nat} {n : Nat} (h : Latent gs n) :
    hasLatent gs = true := by
  induction h with
  | here tl => simp [hasLatent,tailTwo_test tl]
  | later _ _ ih => simp [hasLatent,ih]

theorem no_latent_checkpoint : hasLatent (initialAt 13824152).gaps = false := by
  native_decide

/-- The number of internal stride-three intervals before the first turn. -/
inductive AtTurn : List Nat → Nat → Prop
  | here {gs : List Nat} {n : Nat} (tail : TailTwo gs n) : AtTurn (3::gs) n
  | later (k : Nat) {gs : List Nat} {n : Nat} (tail : AtTurn gs n) :
      AtTurn ((k+2)::gs) n

theorem atTurn_latent {gs : List Nat} {n : Nat} (h : AtTurn gs n) : Latent gs n := by
  induction h with
  | here tl => exact .here tl
  | later _ _ ih => exact .later _ ih

theorem producer_position {gs : List Nat} (h : Producer gs) : ∃ k, AtTurn gs k := by
  induction h with
  | @here gs solid =>
    suffices t : ∃ k, TailTwo gs k by
      obtain ⟨k,hk⟩ := t
      exact ⟨k,.here hk⟩
    induction solid with
    | turn => exact ⟨0,.endRun _⟩
    | slot _ ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,.add hk⟩
  | later k _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,.later k hn⟩

theorem alternating_ancestor {a s : State} {k : Nat}
    (absent : hasLatent a.gaps = false) (path : Reachable a s) (latent : Latent s.gaps k) :
    ∃ u v n, Reachable a u ∧ advance u = some v ∧ Reachable v s ∧
      Alternating u.phase u.gaps n ∧ Latent v.gaps k ∧ k = 2*n+1 := by
  induction path with
  | seed =>
    have bad := latent_test latent
    rw [absent] at bad
    contradiction
  | @next u v path h ih =>
    rcases advance_latent h latent with old | ⟨n,hn,hk⟩
    · obtain ⟨w,z,n,hw,hz,hzu,hn,ht,hk⟩ := ih old
      exact ⟨w,z,n,hw,hz,.next hzu h,hn,ht,hk⟩
    · exact ⟨u,v,n,path,h,.seed,hn,latent,hk⟩

theorem alternating_of_halt_at {N : Nat} (valid : seedValid N)
    (absent : hasLatent (initialAt N).gaps = false) (h : HaltsFromBlank) :
    ∃ u v s n, Reachable (initialAt N) u ∧ advance u = some v ∧ Reachable v s ∧
        Alternating u.phase u.gaps n ∧ Latent v.gaps (2*n+1) ∧
        legal s.gaps ∧ covered s.gaps = true ∧ Producer s.gaps ∧ AtTurn s.gaps (2*n+1) := by
  obtain ⟨s,hs,hl,hc,hp⟩ := halt_producer_at N valid h
  obtain ⟨k,hk⟩ := producer_position hp
  obtain ⟨u,v,n,hu,hv,hvs,hn,ht,he⟩ := alternating_ancestor absent hs (atTurn_latent hk)
  subst k
  exact ⟨u,v,s,n,hu,hv,hvs,hn,ht,hl,hc,hp,hk⟩

theorem halt_implies_alternating (h : HaltsFromBlank) :
    ∃ u v s n, Reachable (initialAt 13824152) u ∧ advance u = some v ∧ Reachable v s ∧
        Alternating u.phase u.gaps n ∧ Latent v.gaps (2*n+1) ∧
        legal s.gaps ∧ covered s.gaps = true ∧ Producer s.gaps ∧ AtTurn s.gaps (2*n+1) :=
  alternating_of_halt_at checkpoint_ok no_latent_checkpoint h

#print axioms advance_latent
#print axioms halt_implies_alternating

theorem fives_make_twos {p : Phase} {gs : List Nat} {n : Nat} {r : Response}
    (five : TailFive p gs n) (h : scan p gs = some r) :
    TailTwo ((r.lead+2)::r.rest) (2*n+1) := by
  induction five generalizing r with
  | gap gs =>
    cases hs : scan p gs with
    | none => simp [scan,hs] at h
    | some u =>
      simp only [scan,hs,Option.map_some,Option.some.injEq] at h
      subst r
      exact .add (.endRun _)
  | emit he =>
    subst p
    simp only [scan,Option.some.injEq] at h
    subst r
    exact .add (.endRun _)
  | @add gs n _ ih =>
    cases hs : scan p gs with
    | none => simp [scan,hs] at h
    | some u =>
      simp only [scan,hs,Option.map_some,Option.some.injEq] at h
      subst r
      rw [show 2*(n+1)+1=2*n+1+1+1 by omega]
      exact .add (.add (ih hs))

theorem latent_wrap {u : Response} {n : Nat} (k : Nat) (ht : Latent u.rest n) :
    Latent (u.wrap k).rest n := by
  cases k with
  | zero => exact ht
  | succ k => exact .later _ (.later _ ht)

theorem latent_restart {r : Response} {n : Nat} (k : Nat) (ht : Latent r.rest n) :
    Latent (restart k r).gaps n := by
  cases k with
  | zero => exact ht
  | succ k => exact .later _ ht

theorem scan_alternating {p : Phase} {gs : List Nat} {n : Nat} {r : Response}
    (alt : Alternating p gs n) (h : scan p gs = some r) :
    Latent r.rest (2*n+1) := by
  induction alt generalizing r with
  | @here gs n tl =>
    cases hs : scan p gs with
    | none => simp [scan,hs] at h
    | some u =>
      simp only [scan,hs,Option.map_some,Option.some.injEq] at h
      subst r
      exact .here (fives_make_twos tl hs)
  | @later k gs n _ ih =>
    cases hs : scan p gs with
    | none => simp [scan,hs] at h
    | some u =>
      simp only [scan,hs,Option.map_some,Option.some.injEq] at h
      subst r
      exact latent_wrap k (ih hs)

theorem alternating_creates {s t : State} {n : Nat}
    (alt : Alternating s.phase s.gaps n) (h : advance s = some t) :
    Latent t.gaps (2*n+1) := by
  cases hs : scan s.phase s.gaps with
  | none => simp [advance,hs] at h
  | some r =>
    simp only [advance,hs,Option.map_some,Option.some.injEq] at h
    subst t
    exact latent_restart _ (scan_alternating alt hs)

theorem solid_of_two {p : Phase} {gs : List Nat} {n : Nat} {r : Response}
    (tl : TailTwo gs n) (h : scan p gs = some r) : 0 ∈ gs ∧ Solid gs := by
  induction tl generalizing r with
  | endRun es =>
    cases es with
    | nil => contradiction
    | cons e es =>
      simp only [scan] at h
      split at h
      · exact ⟨.head _,.turn e es (by assumption)⟩
      · contradiction
  | @add gs n _ ih =>
    cases hs : scan p gs with
    | none => simp [scan,hs] at h
    | some u =>
      obtain ⟨hm,hg⟩ := ih hs
      exact ⟨.tail _ hm,.slot hg⟩

theorem latent_scan_persists {p : Phase} {gs : List Nat} {n : Nat} {r : Response}
    (latent : Latent gs n) (h : scan p gs = some r) :
    0 ∈ gs ∧ (Producer gs ∨ Latent r.rest n) := by
  induction latent generalizing r with
  | @here gs n tl =>
    cases hs : scan p gs with
    | none => simp [scan,hs] at h
    | some u =>
      obtain ⟨hm,hg⟩ := solid_of_two tl hs
      exact ⟨.tail _ hm,.inl (.here hg)⟩
  | @later g gs n tl ih =>
    match g with
    | 0 =>
      cases gs with
      | nil => contradiction
      | cons e es =>
        simp only [scan] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst r
          exact ⟨.head _,.inr (remove_other (by omega) tl)⟩
        · contradiction
    | 1 => contradiction
    | k+2 =>
      cases hs : scan p gs with
      | none => simp [scan,hs] at h
      | some u =>
        simp only [scan,hs,Option.map_some,Option.some.injEq] at h
        subst r
        obtain ⟨hm,ha⟩ := ih hs
        exact ⟨.tail _ hm, ha.imp (Producer.later k) (latent_wrap k)⟩

theorem latent_decrease {s t : State} {n : Nat} (h : advance s = some t)
    (latent : Latent s.gaps n) :
    (covered t.gaps ≠ true ∨ Latent t.gaps n) ∧ score t.gaps < score s.gaps := by
  cases hs : scan s.phase s.gaps with
  | none => simp [advance,hs] at h
  | some r =>
    obtain ⟨hm,ha⟩ := latent_scan_persists latent hs
    rcases ha with producer | keep
    · obtain ⟨hu,lt⟩ := advance_decrease _ _ h (.inl producer)
      exact ⟨.inl hu,lt⟩
    · simp only [advance,hs,Option.map_some,Option.some.injEq] at h
      subst t
      exact ⟨.inr (latent_restart _ keep),Nat.lt_of_le_of_lt (score_carry _ _)
        (decrease_on_turn _ _ _ hs hm)⟩

theorem bounded_latent {s : State} {n : Nat} (ok : legal s.gaps) (latent : Latent s.gaps n) :
    ∃ k t, k ≤ score s.gaps ∧ iter k s = some t ∧ Loss t.gaps := by
  generalize sc : score s.gaps = m
  induction m using Nat.strongRecOn generalizing s with
  | ind m ih =>
    subst m
    cases h : advance s with
    | none =>
      simp only [advance, Option.map_eq_none_iff] at h
      exact ⟨0,s,Nat.zero_le _,rfl,scan_failure _ _ ok h⟩
    | some t =>
      obtain ⟨ha,lt⟩ := latent_decrease h latent
      have valid := advance_legal _ _ ok h
      have next : ∃ k u, k ≤ score t.gaps ∧ iter k t = some u ∧ Loss u.gaps := by
        rcases ha with un | keep
        · exact bounded_loss t valid (.inr un)
        · exact ih (score t.gaps) lt valid keep rfl
      obtain ⟨k,u,hk,hu,hl⟩ := next
      exact ⟨k+1,u,by omega,by simp [iter,h,hu],hl⟩

theorem alternating_forces_loss {s : State} {n : Nat} (ok : legal s.gaps)
    (alt : Alternating s.phase s.gaps n) :
    Loss s.gaps ∨ ∃ t k u, advance s = some t ∧ k ≤ score t.gaps ∧
      iter k t = some u ∧ Loss u.gaps := by
  cases h : advance s with
  | none =>
    simp only [advance, Option.map_eq_none_iff] at h
    exact .inl (scan_failure _ _ ok h)
  | some t =>
    obtain ⟨k,u,hk,hu,hl⟩ :=
      bounded_latent (advance_legal _ _ ok h) (alternating_creates alt h)
    exact .inr ⟨t,k,u,rfl,hk,hu,hl⟩

#print axioms alternating_forces_loss

end H696.Active

namespace H696.Escape
open TM Active

/-- Both kinds of phase change contribute a digit to the extended score. -/
def digit (g s : Nat) : Nat :=
  if g%3=2 then s else 2*s + (if g≤1 then 1 else 0)

def rank : List Nat → Nat
  | [] => 0
  | g::gs => digit g (rank gs)

def carry (r : Response) : Nat := rank ((r.lead+2)::r.rest)

/-- If the list is nonempty the final gap includes a reserved run of at least
    three ones. The marker zero at its end is followed by 100. -/
def backed : List Nat → Prop
  | [] => True
  | [g] => 3 ≤ g
  | _::g::gs => backed (g::gs)

theorem backed_tail {g : Nat} {gs : List Nat} (he : backed (g::gs)) : backed gs := by
  cases gs with
  | nil => trivial
  | cons => exact he

theorem backed_grow {g : Nat} {gs : List Nat} (he : backed (g::gs)) (u : Nat) (hu : g ≤ u) :
    backed (u::gs) := by
  cases gs with
  | nil => exact Nat.le_trans he hu
  | cons => exact he

theorem wrap_backed {r : Response} (ok : backed (r.lead::r.rest)) (k : Nat) :
    backed ((r.wrap k).lead::(r.wrap k).rest) := by
  cases k with
  | zero => exact backed_grow ok (r.lead+3) (by omega)
  | succ k =>
    have inc := backed_grow ok (r.lead+2) (by omega)
    exact inc

theorem restart_backed {r : Response} (ok : backed (r.lead::r.rest)) (k : Nat) :
    backed (restart k r).gaps := by
  cases k with
  | zero => exact backed_tail ok
  | succ k => exact backed_grow ok _ (by omega)

theorem rank_restart (r : Response) (k : Nat) : rank (restart k r).gaps ≤ carry r := by
  cases k with
  | zero =>
    change rank r.rest ≤ digit (r.lead+2) (rank r.rest)
    unfold digit
    split <;> omega
  | succ k => exact Nat.le_refl _

theorem carry_wrap (r : Response) (k : Nat) {s : Nat} (lt : carry r < s) :
    carry (r.wrap k) < digit (k+2) s := by
  cases k with
  | zero =>
    change digit (r.lead+3+2) (rank r.rest) < s
    change digit (r.lead+2) (rank r.rest) < s at lt
    unfold digit at lt ⊢
    repeat' split at *
    all_goals omega
  | succ k =>
    change digit k (carry r) < digit (k+1+2) s
    unfold digit
    repeat' split
    all_goals omega

theorem digit_large (g s : Nat) (h : 1 < g) : digit g s ≤ 2*s := by
  unfold digit
  repeat' split
  all_goals omega

theorem digit_lower (g s : Nat) : s ≤ digit g s := by
  unfold digit
  split <;> omega

theorem rank_two (j : Nat) (gs : List Nat) :
    rank (List.replicate j 2 ++ gs) = rank gs := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih

def readGaps (gs : List Nat) (R : Tape) : Tape := app (pack gs) R
def after (r : Response) (R : Tape) : Tape := tail (readGaps (r.lead::r.rest) R)
def input (s : State) (R : Tape) : Config :=
  ⟨blank,cons false (readGaps ((s.first+2)::s.gaps) R),.A⟩
def marker (R : Tape) : Tape := cons true (cons false (cons false R))

theorem read_cons (g : Nat) (gs : List Nat) (R : Tape) :
    readGaps (g::gs) R = app (List.replicate g true) (cons false (readGaps gs R)) := by
  simp only [readGaps,pack,← app_app,app_cons]

theorem read_zero (gs : List Nat) (R : Tape) :
    readGaps (0::gs) R = cons false (readGaps gs R) := rfl

theorem read_succ (g : Nat) (gs : List Nat) (R : Tape) :
    readGaps ((g+1)::gs) R = cons true (readGaps (g::gs) R) := by
  rw [read_cons,read_cons,List.replicate_succ]
  rfl

theorem read_run (k : Nat) (gs : List Nat) (R : Tape) :
    readGaps ((k+2)::gs) R = app (run k) (readGaps gs R) := by
  rw [read_cons,run,← app_app]
  rfl

theorem read_twos (j : Nat) (gs : List Nat) (R : Tape) :
    readGaps (List.replicate j 2 ++ gs) R = rep j [true,true,false] (readGaps gs R) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,read_cons,rep_succ,ih]
    rfl

theorem head_tail (r : Response) (R : Tape) :
    cons (!r.pre) (after r R) = readGaps (r.lead::r.rest) R := by
  obtain ⟨a,xs,p⟩ := r
  cases a with
  | zero => rfl
  | succ n => simp [after,read_succ,Response.pre]

theorem wrap_read (k : Nat) (r : Response) (R : Tape) :
    app (blockOut k r.pre) (after r R) = after (r.wrap k) R := by
  cases k with
  | zero =>
    simp only [blockOut,app_cons,app_nil,head_tail]
    simp only [Response.wrap,after,read_succ,tail_cons]
  | succ l =>
    rw [blockOut,← app_app]
    simp only [app_cons,app_nil,head_tail]
    simp only [Response.wrap,after,read_zero,tail_cons,read_cons l,read_succ]

def Forward (xs ys : List Nat) (k : Nat) : Prop :=
  ∀ L R, ∃ n, steps n ⟨L,readGaps xs R,.B⟩ =
    some ⟨cons true (cons true (rep (k+1) [false] L)),readGaps ys R,.B⟩

def Return (gs : List Nat) (r : Response) : Prop :=
  ∀ L R, ∃ n, steps n ⟨L,readGaps gs R,.B⟩ =
    some (onL L (after r R) (sg true true r.pre))

def Dies (gs : List Nat) : Prop :=
  ∀ L R, TM.Halts trans ⟨L,readGaps gs (marker R),.B⟩

theorem before_halt {a b : Config} {n : Nat} (h : steps n a = some b)
    (stop : TM.Halts trans b) : TM.Halts trans a := by
  obtain ⟨m,c,hm,hc⟩ := stop
  exact ⟨_,c,steps_seq trans h hm,hc⟩

theorem ordinary (k : Nat) (gs : List Nat) : Forward ((k+2)::gs) gs k := by
  intro L R
  rw [read_run]
  exact ⟨_,rrun k _ _⟩

theorem longer (j k : Nat) (gs : List Nat) :
    Forward (1::(List.replicate j 2 ++ (k+3)::gs)) gs (3*j+k+3) := by
  intro L R
  have eq : readGaps (1::(List.replicate j 2 ++ (k+3)::gs)) R =
      app (pcells (.tok j k)) (readGaps gs R) := by
    rw [read_succ,read_zero,read_twos,read_run (k+1),pcells,← app_app,← app_app,app_y]
    rfl
  rw [eq]
  exact ⟨_,rtok j k _ _⟩

theorem forward_dies {xs ys : List Nat} {k : Nat} (hf : Forward xs ys k)
    (stop : Dies ys) : Dies xs := by
  intro L R
  obtain ⟨_,h⟩ := hf L (marker R)
  exact before_halt h (stop _ R)

theorem forward_return {xs ys : List Nat} {k : Nat} {r : Response} (hf : Forward xs ys k)
    (ret : Return ys r) : Return xs (r.wrap k) := by
  intro L R
  obtain ⟨_,h⟩ := hf L R
  obtain ⟨_,hr⟩ := ret (cons true (cons true (rep (k+1) [false] L))) R
  have hb := lblock k r.pre L (after r R)
  rw [wrap_read] at hb
  rw [wrap_pre]
  exact ⟨_,steps_seq trans (steps_seq trans h hr) hb⟩

theorem ordinary_turn (e : Nat) (es : List Nat) :
    Return (0::e::es) ⟨e+2,es,.f29⟩ := by
  intro L R
  refine ⟨1,?_⟩
  simp only [after,read_succ,read_zero,tail_cons]
  rfl

theorem token_zero (j : Nat) (gs : List Nat) :
    Dies (1::(List.replicate j 2 ++ 0::gs)) := by
  intro L R
  rw [read_succ,read_zero,read_twos,read_zero]
  exact ⟨_,tok_halt j _ _⟩


theorem erase_zeros (n : Nat) (L R : Tape) :
    steps n (onL (rep n [false] L) R .E) =
      some (onL L (app (List.replicate n true) R) .E) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [rep_succ]
    have h : steps 1 (onL (app [false] (rep n [false] L)) R .E) =
        some (onL (rep n [false] L) (cons true R) .E) := rfl
    have run := steps_seq trans h (ih (cons true R))
    rw [Nat.add_comm 1 n,app_rep_true] at run
    exact run

/-- B on 10, any number of 110 words, and another 10 returns via C0. -/
theorem token_one (j e : Nat) (es : List Nat) :
    Return (1::(List.replicate j 2 ++ 1::e::es)) ⟨0,(3*j+2)::(e+1)::es,.f29⟩ := by
  intro L R
  let Y := readGaps (e::es) R
  have start : steps 2 ⟨L,readGaps (1::(List.replicate j 2 ++ 1::e::es)) R,.B⟩ =
      some ⟨cons false (cons false L),rep j [true,true,false] (cons true (cons false Y)),.F⟩ := by
    rw [read_succ,read_zero,read_twos,read_succ,read_zero]
    rfl
  have cross := fys j (cons false (cons false L)) (cons true (cons false Y))
  have eq : rep (3*j) [false] (cons false (cons false L)) = rep (3*j+2) [false] L := by
    rw [rep_add]
    rfl
  rw [rep_fff,eq] at cross
  let Z := rep (3*j+2) [false] L
  have turn : steps 3 ⟨Z,cons true (cons false Y),.F⟩ =
      some (onL Z (cons false (cons true Y)) .E) := rfl
  have back := erase_zeros (3*j+2) L (cons false (cons true Y))
  have run := steps_seq trans (steps_seq trans (steps_seq trans start cross) turn) back
  refine ⟨2+3*j+3+(3*j+2),?_⟩
  simp only [after,read_zero,tail_cons,read_cons (3*j+2),read_succ e]
  exact run

theorem after_twos {g : Nat} {gs : List Nat} (small : g ≤ 2) (ok : backed (g::gs)) :
    ∃ j u us, gs = List.replicate j 2 ++ u::us ∧ u ≠ 2 ∧ backed (u::us) := by
  induction gs generalizing g with
  | nil =>
    change 3 ≤ g at ok
    omega
  | cons e es ih =>
    by_cases he : e = 2
    · subst e
      obtain ⟨j,u,us,he,ne,endok⟩ := ih (g := 2) (by decide) ok
      exact ⟨j+1,u,us,by rw [List.replicate_succ,List.cons_append,← he],ne,endok⟩
    · exact ⟨0,e,es,rfl,he,ok⟩

theorem strip_twos (j e : Nat) (es : List Nat) :
    rank (1::(List.replicate j 2 ++ e::es)) = 2*rank (e::es)+1 := by
  rw [rank,rank_two]
  rfl

def Result (gs : List Nat) : Prop :=
  Dies gs ∨ ∃ r, Return gs r ∧ backed (r.lead::r.rest) ∧ r.lead ≠ 1 ∧ carry r < rank gs

theorem forward_result {xs ys : List Nat} {k : Nat} (hf : Forward xs ys k)
    (bound : digit (k+2) (rank ys) ≤ rank xs) (next : Result ys) : Result xs := by
  rcases next with stop | ⟨r,hr,he,_,hlt⟩
  · exact .inl (forward_dies hf stop)
  · exact .inr ⟨r.wrap k,forward_return hf hr,wrap_backed he k,
      by cases k <;> simp [Response.wrap],Nat.lt_of_lt_of_le (carry_wrap _ k hlt) bound⟩

/-- All gap residues, including token chains and the second kind of return. -/
theorem evaluate (gs : List Nat) (ok : backed gs) : Result gs := by
  generalize hn : gs.length = n
  induction n using Nat.strongRecOn generalizing gs with
  | ind n ih =>
    subst n
    cases gs with
    | nil =>
      left
      intro L R
      exact ⟨2,_,rfl,rfl⟩
    | cons g gs =>
      match g with
      | 0 =>
        cases gs with
        | nil =>
          change 3 ≤ 0 at ok
          contradiction
        | cons e es =>
          have valid := backed_grow (backed_tail ok) (e+2) (by omega)
          refine .inr ⟨_,ordinary_turn e es,valid,by change e+2 ≠ 1; omega,?_⟩
          change digit (e+2+2) (rank es) < 2*digit e (rank es)+1
          have upper := digit_large (e+2+2) (rank es) (by omega)
          have lower := digit_lower e (rank es)
          omega
      | 1 =>
        obtain ⟨j,e,es,hgs,ne,valid⟩ := after_twos (g := 1) (by decide) ok
        subst gs
        match e with
        | 0 => exact .inl (token_zero j es)
        | 1 =>
          cases es with
          | nil =>
            change 3 ≤ 1 at valid
            contradiction
          | cons a xs =>
            right
            refine ⟨_,token_one j a xs,?_,by exact (show 0 ≠ 1 by decide),?_⟩
            · exact backed_grow (backed_tail valid) (a+1) (by omega)
            · rw [strip_twos]
              change digit (3*j+2) (digit (a+1) (rank xs)) <
                2*(2*digit a (rank xs)+1)+1
              have three : (3*j+2)%3=2 := by omega
              have lower := digit_lower a (rank xs)
              have upper : digit (a+1) (rank xs) ≤ 2*rank xs+1 := by
                unfold digit
                repeat' split
                all_goals omega
              rw [digit]
              simp only [three,ite_true]
              omega
        | 2 => contradiction
        | k+3 =>
          apply forward_result (longer j k es)
          · rw [strip_twos]
            change digit (3*j+k+3+2) (rank es) ≤ 2 * digit (k+3) (rank es) + 1
            have upper := digit_large (3*j+k+3+2) (rank es) (by omega)
            have lower := digit_lower (k+3) (rank es)
            omega
          · exact ih es.length (by simp; omega) es (backed_tail valid) rfl
      | k+2 =>
        apply forward_result (ordinary k gs) (Nat.le_refl _)
        exact ih gs.length (by simp) gs (backed_tail ok) rfl

theorem input_run {s : State} {r : Response} (ret : Return s.gaps r) (R : Tape) :
    ∃ n, steps n (input s R) = some (input (restart s.first r) R) := by
  have initial : steps 1 (input s R) =
      some ⟨cons true blank,readGaps ((s.first+2)::s.gaps) R,.B⟩ := rfl
  obtain ⟨_,hr⟩ := forward_return (ordinary s.first s.gaps) ret (cons true blank) R
  let w := r.wrap s.first
  have join : steps 1 (onL (cons true blank) (after w R) (sg true true w.pre)) =
      some ⟨blank,cons false (readGaps (w.lead::w.rest) R),.A⟩ := by
    rw [← head_tail]
    cases w.pre <;> rfl
  have before := steps_seq trans (steps_seq trans initial hr) join
  suffices bounce : ∃ m, steps m ⟨blank,cons false (readGaps (w.lead::w.rest) R),.A⟩ =
        some (input (restart s.first r) R) by
    obtain ⟨m,hm⟩ := bounce
    exact ⟨_,steps_seq trans before hm⟩
  dsimp only [w]
  cases s.first with
  | zero => exact ⟨0,rfl⟩
  | succ k =>
    refine ⟨3,?_⟩
    simp only [Response.wrap,read_zero,restart,input,read_succ]
    rfl

theorem input_dies {s : State} (stop : Dies s.gaps) (R : Tape) :
    TM.Halts trans (input s (marker R)) := by
  have initial : steps 1 (input s (marker R)) =
      some ⟨cons true blank,readGaps ((s.first+2)::s.gaps) (marker R),.B⟩ := rfl
  exact before_halt initial (forward_dies (ordinary s.first s.gaps) stop _ R)

theorem trap_halts (s : State) (ok : backed s.gaps) (R : Tape) :
    TM.Halts trans (input s (marker R)) := by
  generalize sc : rank s.gaps = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    subst n
    rcases evaluate s.gaps ok with stop | ⟨r,ret,valid,_,lt⟩
    · exact input_dies stop R
    · obtain ⟨_,hr⟩ := input_run (s := s) ret (marker R)
      have dec := Nat.lt_of_le_of_lt (rank_restart r s.first) lt
      exact before_halt hr (ih _ dec _ (restart_backed valid s.first) rfl)

#print axioms evaluate
#print axioms trap_halts

def fresh (P : Tape) : Config := ⟨blank,cons false P,.A⟩

theorem return_head {gs : List Nat} {r : Response} (ret : Return gs r) (R : Tape) :
    ∃ n, steps n (fresh (readGaps gs R)) =
      some (fresh (readGaps (r.lead::r.rest) R)) := by
  have first : steps 1 (fresh (readGaps gs R)) =
      some ⟨cons true blank,readGaps gs R,.B⟩ := rfl
  obtain ⟨_,hr⟩ := ret (cons true blank) R
  have join : steps 1 (onL (cons true blank) (after r R) (sg true true r.pre)) =
      some (fresh (readGaps (r.lead::r.rest) R)) := by
    rw [← head_tail]
    cases r.pre <;> rfl
  exact ⟨_,steps_seq trans (steps_seq trans first hr) join⟩

theorem fresh_halts (gs : List Nat) (ok : backed gs) (R : Tape) :
    TM.Halts trans (fresh (readGaps gs (marker R))) := by
  rcases evaluate gs ok with stop | ⟨r,ret,valid,ne,_⟩
  · have first : steps 1 (fresh (readGaps gs (marker R))) =
        some ⟨cons true blank,readGaps gs (marker R),.B⟩ := rfl
    exact before_halt first (stop _ _)
  · obtain ⟨_,hr⟩ := return_head ret (marker R)
    apply before_halt hr
    obtain ⟨lead,rest,phase⟩ := r
    change backed (lead::rest) at valid
    change lead ≠ 1 at ne
    match lead with
    | 0 =>
      cases rest with
      | nil =>
        change 3 ≤ 0 at valid
        contradiction
      | cons g gs =>
        have bounce : steps 3 (fresh (readGaps (0::g::gs) (marker R))) =
            some (input ⟨g,gs,phase⟩ (marker R)) := by
          simp only [read_zero,input,read_succ]
          rfl
        exact before_halt bounce (trap_halts ⟨g,gs,phase⟩ (backed_tail (backed_tail valid)) _)
    | 1 => contradiction
    | k+2 => exact trap_halts ⟨k,rest,phase⟩ (backed_tail valid) R

def trap : List Bool := [true,true,true,false,true,false,false]

theorem encode_marker (P : List Bool) :
    ∃ g gs, pack (g::gs) = P ++ [true,true,true,false] ∧ backed (g::gs) := by
  induction P with
  | nil => exact ⟨3,[],rfl,Nat.le_refl _⟩
  | cons b P ih =>
    obtain ⟨g,gs,eq,hg⟩ := ih
    cases b with
    | false =>
      refine ⟨0,g::gs,?_,hg⟩
      change false::pack (g::gs) = false::(P ++ [true,true,true,false])
      rw [eq]
    | true =>
      refine ⟨g+1,gs,?_,backed_grow hg _ (by omega)⟩
      simp only [pack,List.replicate_succ,List.cons_append]
      simp only [pack] at eq
      rw [eq]

/-- Any finite word after a fresh blank in A can be completed to halt,
    regardless of all cells placed to the right of the seven-symbol word. -/
theorem universal_trap (P : List Bool) (R : Tape) :
    TM.Halts trans (fresh (app P (app trap R))) := by
  obtain ⟨g,gs,hg,ok⟩ := encode_marker P
  have h := fresh_halts (g::gs) ok R
  rw [readGaps,hg,← app_app] at h
  exact h

/-- The head reaches a cell at the indicated distance to the right.
    A left move increases the outstanding distance by one. -/
inductive HitsRight : Nat → Config → Prop
  | here (c : Config) : HitsRight 0 c
  | left {n : Nat} {L R : Tape} {s t : St} {w : Bool}
      (move : trans s (R 0) = some (w,.L,t))
      (later : HitsRight (n+1) ⟨tail L,cons (L 0) (cons w (tail R)),t⟩) :
      HitsRight n ⟨L,R,s⟩
  | right {n : Nat} {L R : Tape} {s t : St} {w : Bool}
      (move : trans s (R 0) = some (w,.R,t))
      (later : HitsRight n ⟨cons w L,tail R,t⟩) :
      HitsRight (n+1) ⟨L,R,s⟩

def agree (n : Nat) (R S : Tape) := ∀ i, i < n → R i = S i

theorem agree_cons {n : Nat} {R S : Tape} (h : agree n R S) (b : Bool) :
    agree (n+1) (cons b R) (cons b S) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

theorem agree_tail {n : Nat} {R S : Tape} (h : agree (n+1) R S) :
    agree n (tail R) (tail S) := fun i hi => h (i+1) (by omega)

theorem agree_app (P : List Bool) (R S : Tape) : agree P.length (app P R) (app P S) := by
  induction P with
  | nil => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | cons b P ih => exact agree_cons ih b

theorem distinguish {c : Config} {n m : Nat} {s : St} {L R S : Tape}
    (hw : agree n R S) (forever : ¬ TM.Halts trans ⟨L,R,s⟩)
    (run : steps m ⟨L,S,s⟩ = some c) (stop : step c = none) :
    HitsRight n ⟨L,R,s⟩ := by
  induction m generalizing n s L R S with
  | zero =>
    cases n with
    | zero => exact .here _
    | succ n =>
      change some _ = some _ at run
      cases run
      have same := hw 0 (by omega)
      cases move : trans s (R 0) with
      | none =>
        exact False.elim (forever ⟨0,_,rfl,by simp only [TM.step,move]⟩)
      | some row =>
        obtain ⟨w,dir,t⟩ := row
        cases dir <;> simp [step,TM.step,← same,move] at stop
  | succ m ih =>
    cases n with
    | zero => exact .here _
    | succ n =>
      have same := hw 0 (by omega)
      cases move : trans s (R 0) with
      | none =>
        exact False.elim (forever ⟨0,_,rfl,by simp only [TM.step,move]⟩)
      | some row =>
        obtain ⟨w,dir,t⟩ := row
        cases dir with
        | L =>
          apply HitsRight.left move
          apply ih (agree_cons (agree_cons (agree_tail hw) w) (L 0))
          · exact fun h => forever (before_halt (n := 1) (by simp only [steps,TM.steps,TM.step,move]) h)
          · simpa only [steps,TM.steps,TM.step,← same,move] using run
        | R =>
          apply HitsRight.right move
          apply ih (agree_tail hw)
          · exact fun h => forever (before_halt (n := 1) (by simp only [steps,TM.steps,TM.step,move]) h)
          · simpa only [steps,TM.steps,TM.step,← same,move] using run

theorem infinite_visits (P : List Bool) (R : Tape)
    (h : ¬ TM.Halts trans (fresh (app P R))) :
    HitsRight (P.length+1) (fresh (app P R)) := by
  obtain ⟨m,c,run,stop⟩ := universal_trap P blank
  exact distinguish (agree_cons (agree_app P R (app trap blank)) false) h run stop

theorem blank_prefix (n : Nat) : app (List.replicate n false) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,app_cons,ih]
    funext i
    cases i <;> rfl

/-- On the actual blank tape, running forever forces unbounded visits to the right. -/
theorem right_unbounded (h : ¬ HaltsFromBlank) (n : Nat) : HitsRight n init := by
  cases n with
  | zero => exact .here _
  | succ n =>
    have same : fresh (app (List.replicate n false) blank) = init := by
      rw [blank_prefix]
      have hb : cons false blank = blank := by
        funext i
        cases i <;> rfl
      rw [fresh,hb]
      rfl
    have reach := infinite_visits (List.replicate n false) blank (by rwa [same])
    rwa [same,List.length_replicate] at reach

#print axioms universal_trap
#print axioms right_unbounded

def Universal (w : List Bool) : Prop :=
  ∀ (P : List Bool) (R : Tape), TM.Halts trans (fresh (app P (app w R)))

def secondTrap : List Bool := [true,true,false,true,false,false,false]

def ones : Tape := fun _ => true

theorem add_one : cons true ones = ones := by
  funext i
  cases i <;> rfl

theorem stream_runs (n : Nat) (L : Tape) :
    ∃ c, steps (3*n) ⟨L,ones,.B⟩ = some c := by
  induction n generalizing L with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    have h := zz L ones
    simp only [add_one] at h
    obtain ⟨c,hc⟩ := ih (cons false L)
    rw [show 3*(n+1)=3+3*n by omega]
    exact ⟨c,steps_seq trans h hc⟩

theorem stream_never_halts (L : Tape) : ¬ TM.Halts trans ⟨L,ones,.B⟩ := by
  apply TM.not_halts_of_forall
  intro n
  obtain ⟨c,hc⟩ := stream_runs n L
  rw [show 3*n=n+2*n by omega] at hc
  exact TM.steps_le trans hc

/-- A finite calculation with blank exterior to the left and ones on the right. -/
def extendOnes (c : FCfg St) : Config := ⟨app c.l blank,app c.r ones,c.st⟩

def stepOnes (c : FCfg St) : Option (FCfg St) :=
  match trans c.st (c.r.headD true) with
  | none => none
  | some (b,.R,q) => some ⟨b::c.l,c.r.tail,q⟩
  | some (b,.L,q) => some ⟨c.l.tail,
      c.l.headD false::b::c.r.tail,q⟩

theorem stepOnes_eq (c : FCfg St) :
    step (extendOnes c) = (stepOnes c).map extendOnes := by
  have head : app c.r ones 0 = c.r.headD true := by cases c.r <;> rfl
  have rest : tail (app c.r ones) = app c.r.tail ones := by cases c.r <;> rfl
  unfold extendOnes step stepOnes TM.step
  simp only [head,rest,app_head,app_tail]
  cases trans c.st (c.r.headD true) with
  | none => rfl
  | some row =>
    obtain ⟨_,dir,_⟩ := row
    cases dir <;> rfl

def escapeTest : Nat → FCfg St → Bool
  | 0, _ => false
  | n+1, c =>
    if c.st == .B && c.r.all id then true
    else ((stepOnes c).map (escapeTest n)).getD false

theorem ones_of_all (w : List Bool) (h : w.all id = true) : app w ones = ones := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => contradiction
    | true =>
      rw [app_cons,ih h,add_one]

theorem forever_prev {a b : Config} (h : step a = some b) (run : ¬ TM.Halts trans b) :
    ¬ TM.Halts trans a := by
  rintro ⟨n,c,hn,hc⟩
  cases n with
  | zero =>
    change some _ = some _ at hn
    cases hn
    rw [show TM.step trans a = some b from h] at hc
    contradiction
  | succ n =>
    simp only [TM.steps,show TM.step trans a = some b from h] at hn
    exact run ⟨n,c,hn,hc⟩

theorem escapeTest_sound {n : Nat} {c : FCfg St} (checked : escapeTest n c = true) :
    ¬ TM.Halts trans (extendOnes c) := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    simp only [escapeTest] at checked
    split at checked
    · rename_i good
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      rw [extendOnes,good.1,ones_of_all _ good.2]
      exact stream_never_halts _
    · cases hs : stepOnes c with
      | none => simp [hs] at checked
      | some d =>
        simp only [hs,Option.map_some,Option.getD_some] at checked
        exact forever_prev (by rw [stepOnes_eq,hs]; rfl) (ih checked)

def escapePrefixes : List (List Bool) :=
  [[],[false],[true],[false,false],[true,false],[false,false,true,false],
   [false,true,false,false,false,true,false]]

def hasEscape (w : List Bool) : Bool :=
  escapePrefixes.any fun p => escapeTest 260 ⟨[],false :: (p ++ w),.A⟩

theorem escape_refutes {w : List Bool} (test : hasEscape w = true) : ¬ Universal w := by
  obtain ⟨p,_,h⟩ := List.any_eq_true.mp test
  intro all
  have bad := all p ones
  rw [app_app] at bad
  exact escapeTest_sound h bad

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem all_words {w : List Bool} {n : Nat} (len : w.length=n) : w ∈ words n := by
  subst n
  induction w with
  | nil => exact .head _
  | cons b w ih =>
    rw [List.length_cons,words]
    cases b
    · exact List.mem_append_left _ (List.mem_map_of_mem ih)
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem all_six : (words 6).all hasEscape = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem all_seven : (words 7).all (fun w => w == trap || w == secondTrap || hasEscape w) =
    true := by decide +kernel

theorem min_length {w : List Bool} (h : Universal w) : 7 ≤ w.length := by
  apply Classical.byContradiction
  intro short
  let ext := List.replicate (6-w.length) false
  have len : (w++ext).length = 6 := by
    simp only [List.length_append,ext,List.length_replicate]
    omega
  have no := escape_refutes (List.all_eq_true.mp all_six _ (all_words len))
  apply no
  intro P R
  rw [← app_app]
  exact h P _

theorem only_two {w : List Bool} (len : w.length=7) (h : Universal w) :
    w=trap ∨ w=secondTrap := by
  have hw := List.all_eq_true.mp all_seven _ (all_words len)
  simp only [Bool.or_eq_true,beq_iff_eq] at hw
  exact hw.resolve_right (fun test => escape_refutes test h)

#print axioms min_length
#print axioms only_two

def closedWord (w : List Bool) : Bool := w == trap || w == secondTrap

theorem closed_length {w : List Bool} (h : closedWord w = true) : w.length = 7 := by
  simp only [closedWord,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

def incoming (q : St) : Prop := q = .A ∨ q = .B ∨ q = .D ∨ q = .F

theorem right_arrival {q t : St} {b v : Bool} (move : trans q b = some (v,.R,t)) :
    incoming t := by
  cases q <;> cases b <;> simp [trans] at move
  all_goals simp [incoming,← move.2]

/-- Check the excursion while inside the seven cells. The state is safe if
    the machine halts or returns to the left with one of the two words. -/
def stays : Nat → List Bool → List Bool → St → Bool
  | 0, _, _, _ => false
  | _+1, _, [], _ => false
  | n+1, l, b::bs, q =>
    match trans q b with
    | none => true
    | some (v,.R,t) => stays n (v::l) bs t
    | some (v,.L,t) =>
      match l with
      | [] => closedWord (v::bs)
      | d::ds => stays n ds (d::v::bs) t

theorem entry_stays {w : List Bool} {q : St} (hw : closedWord w = true) (arr : incoming q) :
    stays 11 [] w q = true := by
  simp only [closedWord,Bool.or_eq_true,beq_iff_eq] at hw
  rcases hw with rfl | rfl <;> rcases arr with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The distance counts through the end of the blocked word. -/
inductive Sealed : Nat → Config → Prop
  | outside (L R : Tape) (s : St) (b : Bool) (p w : List Bool) (hw : closedWord w = true) :
    Sealed (p.length+7+1) ⟨L,cons b (app p (app w R)),s⟩
  | inside (L R : Tape) (s : St) (l r : List Bool) (n : Nat) (safe : stays n l r s = true) :
    Sealed r.length ⟨app l L,app r R,s⟩

def preserved (n : Nat) (c : Config) : Prop :=
  match trans c.st (c.r 0) with
  | none => True
  | some (b,.R,t) => Sealed (n-1) ⟨cons b c.l,tail c.r,t⟩
  | some (b,.L,t) => Sealed (n+1) ⟨tail c.l,cons (c.l 0) (cons b (tail c.r)),t⟩

theorem sealed_step {n : Nat} {c : Config} (h : Sealed n c) : 0 < n ∧ preserved n c := by
  cases h with
  | outside L R s b p w hw =>
    refine ⟨by omega,?_⟩
    simp only [preserved,cons_zero,tail_cons]
    cases move : trans s b with
    | none => trivial
    | some row =>
      obtain ⟨v,dir,t⟩ := row
      cases dir with
      | L => exact .outside (tail L) R t (L 0) (v::p) w hw
      | R =>
        cases p with
        | nil =>
          have inside := Sealed.inside (cons v L) R t [] w 11 (entry_stays hw (right_arrival move))
          rw [closed_length hw] at inside
          exact inside
        | cons d ds => exact .outside (cons v L) R t d ds w hw
  | inside L R s l r k safe =>
    cases k with
    | zero => contradiction
    | succ k =>
      cases r with
      | nil => contradiction
      | cons b bs =>
        refine ⟨by simp,?_⟩
        simp only [preserved,app_cons,cons_zero,tail_cons,stays] at safe ⊢
        cases move : trans s b with
        | none => trivial
        | some row =>
          obtain ⟨v,dir,t⟩ := row
          cases dir with
          | R =>
            rw [move] at safe
            exact .inside L R t (v::l) bs k safe
          | L =>
            rw [move] at safe
            cases l with
            | nil =>
              have len := closed_length (w := v::bs) safe
              have out := Sealed.outside (tail L) R t (L 0) [] (v::bs) safe
              change Sealed ((v::bs).length+1) _
              rw [len]
              exact out
            | cons d ds => exact .inside L R t ds (d::v::bs) k safe

theorem sealed_no_hit {n : Nat} {c : Config} (barrier : Sealed n c) (hit : HitsRight n c) :
    False := by
  induction hit with
  | here =>
    have h := (sealed_step barrier).1
    omega
  | left move _ ih =>
    have h := (sealed_step barrier).2
    simp only [preserved,move] at h
    exact ih h
  | right move _ ih =>
    have h := (sealed_step barrier).2
    simp only [preserved,move,Nat.add_sub_cancel] at h
    exact ih h

theorem both_universal {w : List Bool} (hw : closedWord w = true) : Universal w := by
  intro P R
  apply Classical.byContradiction
  intro forever
  have barrier := Sealed.outside blank R .A false P w hw
  have run := infinite_visits (P++w) R (by rwa [← app_app])
  rw [List.length_append,closed_length hw,← app_app] at run
  exact sealed_no_hit barrier run

theorem classify_seven {w : List Bool} (len : w.length = 7) :
    Universal w ↔ w = trap ∨ w = secondTrap := by
  refine ⟨only_two len,?_⟩
  intro h
  exact both_universal (by simpa [closedWord] using h)

#print axioms classify_seven

def takeOnes : Nat → Tape → Tape
  | 0, _ => ones
  | n+1, R => cons (R 0) (takeOnes n (tail R))

theorem takeOnes_app (w : List Bool) (R : Tape) :
    takeOnes w.length (app w R) = app w ones := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,app_cons,takeOnes,cons_zero,tail_cons,ih]
    rfl

def goodEntry (L : Tape) (q : St) : Prop :=
  (q=.A ∧ L 0 = true) ∨ q=.B ∨ q=.D ∨ q=.F

theorem entry_ok {q t : St} {b v : Bool} (L : Tape) (move : trans q b = some (v,.R,t)) :
    goodEntry (cons v L) t := by
  cases q <;> cases b <;> simp [trans] at move
  all_goals simp [goodEntry,← move.2,← move.1]

theorem on_stream_A (Z : Tape) (h : Z 0 = true) : ¬ TM.Halts trans ⟨Z,ones,.A⟩ := by
  have back : step ⟨Z,ones,.A⟩ = some ⟨tail Z,ones,.B⟩ := by
    change some (⟨tail Z,cons (Z 0) (cons true ones),.B⟩ : Config) = _
    rw [h,add_one,add_one]
  exact forever_prev back (stream_never_halts _)

theorem on_stream {L : Tape} {q : St} (good : goodEntry L q) :
    ¬ TM.Halts trans ⟨L,ones,q⟩ := by
  rcases good with ⟨rfl,h⟩ | rfl | rfl | rfl
  · exact on_stream_A L h
  · exact stream_never_halts _
  · have move : step ⟨L,ones,.D⟩ = some ⟨cons true L,ones,.A⟩ := rfl
    exact forever_prev move (on_stream_A (cons true L) rfl)
  · exact forever_prev (show step ⟨L,ones,.F⟩ = some ⟨cons false L,ones,.B⟩ from rfl)
      (stream_never_halts _)

theorem escape_of_hit {n : Nat} {c : Config} (hit : HitsRight n c)
    (start : n=0 → goodEntry c.l c.st) :
    ¬ TM.Halts trans ⟨c.l,takeOnes n c.r,c.st⟩ := by
  induction hit with
  | here c => exact on_stream (start rfl)
  | @left n L R s t w move _ ih =>
    cases n with
    | zero => exact on_stream (start rfl)
    | succ n =>
      have after := ih (by omega)
      apply forever_prev _ after
      simp only [takeOnes,step,TM.step,cons_zero,tail_cons,move]
  | @right n L R s t w move _ ih =>
    have after := ih (fun _ => entry_ok L move)
    apply forever_prev _ after
    simp only [takeOnes,step,TM.step,cons_zero,tail_cons,move]

/-- With a prescribed finite prefix, a continuation of ones escapes exactly
    when any continuation can escape. -/
theorem ones_suffice (P : List Bool) :
    (∃ R, ¬ TM.Halts trans (fresh (app P R))) ↔
        ¬ TM.Halts trans (fresh (app P ones)) := by
  constructor
  · rintro ⟨R,h⟩
    have win := escape_of_hit (infinite_visits P R h) (by omega)
    simpa only [fresh,takeOnes,cons_zero,tail_cons,takeOnes_app] using win
  · exact fun h => ⟨ones,h⟩

theorem forces_halt (P : List Bool) :
    (∀ R, TM.Halts trans (fresh (app P R))) ↔ TM.Halts trans (fresh (app P ones)) := by
  refine ⟨fun h => h ones,?_⟩
  intro h R
  apply Classical.byContradiction
  intro run
  exact (ones_suffice P).mp ⟨R,run⟩ h

#print axioms escape_of_hit
#print axioms forces_halt


theorem same_hit {n : Nat} {c : Config} (hit : HitsRight n c)
    {S : Tape} (hw : agree n c.r S) : HitsRight n ⟨c.l,S,c.st⟩ := by
  induction hit generalizing S with
  | here => exact .here _
  | @left n L R s t w move _ ih =>
    cases n with
    | zero => exact .here _
    | succ n =>
      have same : R 0 = S 0 := hw 0 (by omega)
      rw [same] at move
      exact .left move (ih (agree_cons (agree_cons (agree_tail hw) w) (L 0)))
  | @right n L R s t w move _ ih =>
    have same : R 0 = S 0 := hw 0 (by omega)
    rw [same] at move
    exact .right move (ih (agree_tail hw))

theorem complete_prefix (P : List Bool) (R : Tape) :
    HitsRight (P.length+1) (fresh (app P R)) ↔
    ¬ TM.Halts trans (fresh (app P ones)) := by
  refine ⟨?_,fun h => same_hit (infinite_visits P ones h)
    (agree_cons (agree_app P ones R) false)⟩
  intro hit
  have win := escape_of_hit hit (by omega)
  simpa only [fresh,takeOnes,cons_zero,tail_cons,takeOnes_app] using win

theorem finite_range {n m : Nat} {c z : Config}
    (hit : HitsRight n c) (run : steps m c = some z) (stop : step z = none) : n ≤ m := by
  induction hit generalizing m with
  | here => omega
  | left move _ ih =>
    cases m with
    | zero =>
      change some _ = some _ at run
      cases run
      simp [step,TM.step,move] at stop
    | succ m =>
      simp only [steps,TM.steps,TM.step,move] at run
      have bound := ih run
      omega
  | right move _ ih =>
    cases m with
    | zero =>
      change some _ = some _ at run
      cases run
      simp [step,TM.step,move] at stop
    | succ m =>
      simp only [steps,TM.steps,TM.step,move] at run
      exact Nat.succ_le_succ (ih run)

def zerosOnes (n : Nat) := fresh (app (List.replicate n false) ones)

theorem prefix_blank (n : Nat) :
    HitsRight (n+1) init ↔ ¬ TM.Halts trans (zerosOnes n) := by
  have same : fresh (app (List.replicate n false) blank) = init := by
    rw [blank_prefix]
    have hb : cons false blank = blank := by
      funext i
      cases i <;> rfl
    rw [fresh,hb]
    rfl
  have test := complete_prefix (List.replicate n false) blank
  rwa [same,List.length_replicate] at test

theorem blank_characterization :
    HaltsFromBlank ↔ ∃ n, TM.Halts trans (zerosOnes n) := by
  constructor
  · rintro ⟨n,c,hn,hc⟩
    refine ⟨n,?_⟩
    apply Classical.byContradiction
    intro h
    have range := finite_range ((prefix_blank n).mpr h) hn hc
    omega
  · rintro ⟨n,halt⟩
    apply Classical.byContradiction
    intro h
    exact (prefix_blank n).mp (right_unbounded h _) halt

theorem longer_zeros {m n : Nat} (le : m ≤ n) (h : TM.Halts trans (zerosOnes m)) :
    TM.Halts trans (zerosOnes n) := by
  have all := (forces_halt (List.replicate m false)).mpr h
  have split (u v : Nat) : List.replicate (u+v) false =
      List.replicate u false ++ List.replicate v false := by
    induction u with
    | zero => simp
    | succ u ih => simp only [Nat.succ_add,List.replicate_succ,List.cons_append,ih]
  unfold zerosOnes
  rw [show n=m+(n-m) by omega,split,← app_app]
  exact all _

#print axioms complete_prefix
#print axioms blank_characterization

end H696.Escape

namespace H696.Example
open TM Active

/-- Four blocks, the genuine frame 29, no adjacent pair in the data. -/
def exampleState : State :=
  ⟨25,[2,2,12,11,9,2,54,2,2,2,2,2,2,5,8],.f29⟩

def exampleTape : FCfg St := ⟨[],exampleState.cells,.A⟩

theorem preconditions : legal exampleState.gaps ∧ covered exampleState.gaps = true ∧
    hasLatent exampleState.gaps = false ∧ 0 ∉ exampleState.gaps := by
  refine ⟨(legalCheck_iff _).mp ?_,?_,?_,?_⟩ <;> decide +kernel

def exactHalt (o : Option (FCfg St)) : Bool :=
  match o with
  | none => false
  | some c => (fstep c).isNone

theorem witness {n : Nat} {start : FCfg St}
    (h : exactHalt (fsteps n start) = true) :
    ∃ c, steps n start.toCfg = some c ∧ step c = none := by
  cases e : fsteps n start with
  | none => rw [e] at h; contradiction
  | some c =>
    rw [e] at h
    change (fstep c).isNone = true at h
    refine ⟨c.toCfg,?_,?_⟩
    · rw [steps,FCfg.steps_eq,show TM.fsteps trans n start = some c from e]
      rfl
    · rw [step,FCfg.step_eq,show TM.fstep trans c = none from Option.isNone_iff_eq_none.mp h]
      rfl

set_option maxRecDepth 120000 in
set_option maxHeartbeats 8000000 in
theorem four_block_halt :
    ∃ c, steps 12419 exampleTape.toCfg = some c ∧ step c = none := by
  exact witness (by decide +kernel)

#print axioms four_block_halt

/-- Variable-width example in section 25. The auxiliary run has a width
    of 28 immediately after the loss and two more right turns. -/
def chainState : State :=
  ⟨37,[2,2,12,11,11,9,2,8,2,8,2,18,5,2,2,2,2,5,8,2,2,2,2,2,2,2,2,2,5,8],.f29⟩

def chainTape : FCfg St := ⟨[],chainState.cells,.A⟩

theorem chain_preconditions : legal chainState.gaps ∧ covered chainState.gaps = true ∧
    hasLatent chainState.gaps = false ∧ 0 ∉ chainState.gaps := by
  refine ⟨(legalCheck_iff _).mp ?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 16000000 in
theorem chain_halt :
    ∃ c, steps 25941 chainTape.toCfg = some c ∧ step c = none := by
  exact witness (by decide +kernel)

#print axioms chain_halt
end H696.Example

namespace H696.Defect

/-- The local right-to-left series convention of the published gap calculation.
    XorLucas supplies the bit test and Pascal's rule without importing Hop,
    whose run declaration conflicts with Trip in the shared namespace. -/
def agree (n : Nat) (w v : Nat → Bool) := ∀ i, i<n → w i = v i
def ones : Nat → Bool := fun _ => true
def mask (t i : Nat) := disj i t
def mz (w : Nat → Bool) : Nat → Bool
  | 0 => w 0
  | i+1 => w (i+1) != w i

theorem mz_agree (n : Nat) (w v : Nat → Bool) : agree n (mz w) (mz v) ↔ agree n w v := by
  constructor
  · intro h i hi
    induction i with
    | zero => exact h _ hi
    | succ i ih =>
      have prev := ih (by omega)
      have now := h _ hi
      simp only [mz,prev] at now
      cases a : w (i+1) <;> cases b : v (i+1) <;> cases c : v i <;> simp_all
  · intro h i hi
    cases i with
    | zero => exact h 0 hi
    | succ i => simp only [mz,h (i+1) hi,h i (by omega)]

theorem mask_zero : mask 0 = ones := by
  funext i
  exact disj_zero_right i

theorem mz_mask (t : Nat) : mz (mask (t+1)) = mask t := by
  funext i
  cases i with
  | zero => simp [mz,mask,disj_zero_left]
  | succ i =>
    have r := pascal_rule (i+1) (t+1) (by omega) (by omega)
    simp only [mz,mask,r,Nat.add_sub_cancel]
    cases disj (i+1) t <;> cases disj i (t+1) <;> rfl

theorem high_low_disj (n m t : Nat) (ht : t<2^n) : disj (2^n*m) t = true := by
  induction n generalizing t with
  | zero =>
    have : t=0 := by simp at ht; omega
    subst t
    exact disj_zero_right _
  | succ n ih =>
    rw [Nat.pow_succ] at ht ⊢
    rw [show 2^n*2*m=2*(2^n*m) by rw [Nat.mul_comm (2^n),Nat.mul_assoc],disj_eq]
    rw [show 2*(2^n*m)%2=0 by omega,show 2*(2^n*m)/2=2^n*m by omega]
    simp only [ih (t/2) (by omega)]
    rfl

theorem symmetric_disj (a b : Nat) : disj a b = disj b a := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a=0
    · subst a
      rw [disj_zero_left,disj_zero_right]
    rw [disj_eq a b,disj_eq b a,Bool.and_comm (a%2 == 1),ih (a/2) (by omega)]

theorem split_disj (n m t i : Nat) (hi : i<2^n) :
    disj (2^n*m+i) t = (disj (2^n*m) t && disj i t) := by
  induction n generalizing t i with
  | zero =>
    have : i=0 := by simp at hi; omega
    subst i
    simp [disj_zero_left]
  | succ n ih =>
    rw [Nat.pow_succ] at hi ⊢
    rw [show 2^n*2*m=2*(2^n*m) by rw [Nat.mul_comm (2^n),Nat.mul_assoc]]
    let u := 2^n*m
    change disj (2*u+i) t = (disj (2*u) t && disj i t)
    rw [disj_eq (2*u+i) t,disj_eq (2*u) t,disj_eq i t]
    rw [show (2*u+i)%2=i%2 by omega,show (2*u)%2=0 by omega,
      show (2*u+i)/2=u+i/2 by omega,show (2*u)/2=u by omega]
    have cut := ih (t/2) (i/2) (by omega)
    change disj (u+i/2) (t/2) = _ at cut
    rw [cut]
    simp [u,Bool.and_left_comm]

theorem full_low_bits {n t : Nat} (ht : disj (2^n-1) t = true) {i : Nat}
    (hi : i<2^n) : disj i t = true := by
  induction n generalizing t i with
  | zero =>
    have : i=0 := by simp at hi; omega
    subst i
    exact disj_zero_left t
  | succ n ih =>
    have pos : 0<2^n := Nat.two_pow_pos n
    rw [Nat.pow_succ] at ht hi
    rw [disj_eq] at ht
    rw [show (2^n*2-1)%2=1 by omega,show (2^n*2-1)/2=2^n-1 by omega] at ht
    simp only [Bool.and_eq_true] at ht
    rw [disj_eq,ih ht.2 (i := i/2) (by omega)]
    cases h : (t%2 == 1)
    · simp
    · simp [h] at ht

def flank (n m : Nat) := 2^(n+1)*m

theorem large_unit (n m t : Nat) (ht : t≤2^n) : mask t (flank n m) = true := by
  have pos := Nat.two_pow_pos n
  have hi : t<2^(n+1) := by rw [Nat.pow_succ]; omega
  exact high_low_disj (n+1) m t hi

theorem block_factor (n m t i : Nat) (hi : i < 2^n) :
    mask t (flank n m+i) = (mask t (flank n m) && disj i t) :=
  split_disj (n+1) m t i (by rw [Nat.pow_succ]; omega)

theorem band_full_of_last (n m t : Nat)
    (last : mask t (flank n m + 2^n-1) = true) (i : Nat)
    (lo : flank n m ≤ i) (hi : i < flank n m + 2^n) : mask t i = true := by
  have pos : 0<2^n := Nat.two_pow_pos n
  rw [show flank n m + 2^n-1=flank n m + (2^n-1) by omega,
    block_factor n m _ _ (by omega)] at last
  simp only [Bool.and_eq_true] at last
  rw [show i=flank n m+(i-flank n m) by omega,block_factor n m _ _ (by omega)]
  simp only [Bool.and_eq_true]
  exact ⟨last.1,full_low_bits last.2 (by omega)⟩

theorem band_full_at_q (n m i : Nat) (lo : flank n m ≤ i) (hi : i < flank n m + 2^n) :
    mask (2^n) i = true := by
  have small : i-flank n m<2^n := by omega
  rw [show i=flank n m+(i-flank n m) by omega,block_factor n m _ _ small,
      large_unit n m _ (Nat.le_refl _),symmetric_disj]
  have h := high_low_disj n 1 _ small
  simpa using h

/-- Slot indices increase towards the left, as in Gaps.lean. One through
    sweep may erase a terminal run of occupied slots before taking mz. -/
inductive ReachesFull (L : Nat) : Nat → (Nat → Bool) → Prop
  | done {w : Nat → Bool} (full : agree L w ones) : ReachesFull L 0 w
  | through {d : Nat} {w v : Nat → Bool} {k : Nat}
      (len : k ≤ L) (hole : 0<k → w (k-1) = false)
      (filled : ∀ i, k≤i → i<L → w i = true)
      (pass : agree k v (mz w))
      (cleared : ∀ i, k≤i → i<L → v i = false)
      (later : ReachesFull L d v) : ReachesFull L (d+1) w

theorem protected_band (n m : Nat) {d : Nat} {w : Nat → Bool}
    (path : ReachesFull (flank n m + 2^n) d w) :
    agree (flank n m + 1) w (mask d) ∧
    (∃ i, flank n m ≤ i ∧ i < flank n m + 2^n ∧ w i = true) ∧
    (2^n ≤ d → ¬ agree (flank n m + 2^n) w (mask d)) := by
  have pos : 0<2^n := Nat.two_pow_pos n
  induction path with
  | done full =>
    rw [mask_zero]
    exact ⟨fun i h => full i (by omega),⟨flank n m,by omega,by omega,
      full _ (by omega)⟩,by omega⟩
  | @through d w v k hlen hole filled pass cleared _ ih =>
    obtain ⟨old,⟨j,hlo,hhi,hj⟩,neq⟩ := ih
    have intact : flank n m < k := by
      apply Classical.byContradiction
      intro bad
      have no := cleared j (by omega) hhi
      rw [no] at hj
      contradiction
    have sameMask : agree (flank n m+1) w (mask (d+1)) := by
      apply (mz_agree _ _ _).mp
      rw [mz_mask]
      intro i hi
      exact (pass i (by omega)).symm.trans (old i hi)
    have differs : 2^n ≤ d+1 → ¬ agree (flank n m+2^n) w (mask (d+1)) := by
      intro hd all
      have empty : mask (d+1) (k-1) = false := (all _ (by omega)).symm.trans (hole (by omega))
      have hk : k=flank n m+2^n := by
        apply Classical.byContradiction
        intro ne
        have atEnd : mask (d+1) (flank n m+2^n-1) = true :=
          (all _ (by omega)).symm.trans (filled _ (by omega) (by omega))
        have yes := band_full_of_last n m _ atEnd (k-1) (by omega) (by omega)
        rw [empty] at yes
        contradiction
      by_cases eq : d+1=2^n
      · rw [eq] at empty
        have yes := band_full_at_q n m (k-1) (by omega) (by omega)
        rw [empty] at yes
        contradiction
      · apply neq (by omega)
        have pushed := (mz_agree _ _ _).mpr all
        rw [mz_mask] at pushed
        intro i hi
        exact (pass i (by omega)).trans (pushed i hi)
    refine ⟨sameMask,?_,differs⟩
    by_cases first : w (flank n m) = true
    · exact ⟨flank n m,by omega,by omega,first⟩
    have gap : mask (d+1) (flank n m) = false := by
      rw [← sameMask _ (by omega)]
      exact Bool.eq_false_iff.mpr first
    have large : 2^n ≤ d+1 := by
      apply Classical.byContradiction
      intro h
      have hit := large_unit n m (d+1) (by omega)
      rw [gap] at hit
      contradiction
    apply Classical.byContradiction
    intro none
    apply differs large
    intro i hi
    by_cases lo : flank n m ≤ i
    · have no : w i = false := Bool.eq_false_iff.mpr (fun y => none ⟨i,lo,hi,y⟩)
      have zero := block_factor n m (d+1) (i-flank n m) (by omega)
      rw [show flank n m+(i-flank n m)=i by omega,gap] at zero
      exact no.trans zero.symm
    · exact sameMask i (by omega)

#print axioms protected_band

theorem recover_clock (b d e : Nat) (h : ∀ i, i<b → mask d (2^i)=mask e (2^i)) :
    d%2^b = e%2^b := by
  induction b generalizing d e with
  | zero => simp only [Nat.pow_zero]; omega
  | succ b ih =>
    have unit := h 0 (by omega)
    simp only [mask,Nat.pow_zero,disj_eq 1 d,disj_eq 1 e] at unit
    have low : d%2=e%2 := by
      have hd : d%2=0 ∨ d%2=1 := by omega
      have he : e%2=0 ∨ e%2=1 := by omega
      rcases hd with hd|hd <;> rcases he with he|he <;>
        rw [hd,he] <;> first | rfl | simp [hd,he,disj_zero_left] at unit
    have high : d/2%2^b=e/2%2^b := by
      apply ih
      intro i hi
      have next := h (i+1) (by omega)
      rw [Nat.pow_succ,Nat.mul_comm,mask,mask,disj_eq (2*2^i) d,disj_eq (2*2^i) e,
        show (2*2^i)%2=0 by omega,show (2*2^i)/2=2^i by omega] at next
      exact next
    rw [Nat.pow_succ,Nat.mul_comm (2^b),Nat.mod_mul,Nat.mod_mul (x := e),low,high]

theorem last_power (n m b : Nat) (nonpower : 0<m) (small : 2^b<flank n m + 2^n) :
    2^b ≤ flank n m := by
  have pos := Nat.two_pow_pos n
  have eq : flank n m = 2^n*(2*m) := by rw [flank,Nat.pow_succ,Nat.mul_assoc]
  have bigger : 2^n ≤ flank n m := by
    rw [eq]
    have h := Nat.mul_le_mul_left (2^n) (show 1 ≤ 2*m by omega)
    simpa using h
  apply Classical.byContradiction
  intro h
  have le : n ≤ b := by
    apply Classical.byContradiction
    intro no
    have gt := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤n by omega)
    omega
  have expand : 2^b=2^n*2^(b-n) := by rw [← Nat.pow_add]; congr; omega
  have a : 2*m<2^(b-n) := Nat.lt_of_mul_lt_mul_left (a := 2^n) (by rw [← eq,← expand]; omega)
  have c : 2^(b-n)<2*m+1 := Nat.lt_of_mul_lt_mul_left (a := 2^n) (by
    rw [Nat.mul_add,Nat.mul_one,← eq,← expand]
    assumption)
  omega

/-- A non-power-of-two width fixes the time modulo the first power of two
    covering that width, even if the last part of the block differs. -/
theorem clock_of_band (n m b : Nat) (nonpower : 0<m)
    (small : 2^b<flank n m + 2^n) {d e : Nat} {w v : Nat → Bool}
    (first : ReachesFull (flank n m + 2^n) d w)
    (second : ReachesFull (flank n m + 2^n) e v)
    (known : agree (flank n m+1) w v) : d%2^(b+1) = e%2^(b+1) := by
  apply recover_clock
  intro i hi
  have pi := Nat.pow_le_pow_right (n:=2) (by decide) (show i≤b by omega)
  have loc := last_power n m b nonpower small
  have inside : 2^i<flank n m+1 := by omega
  exact ((protected_band n m first).1 _ inside).symm.trans
    ((known _ inside).trans ((protected_band n m second).1 _ inside))

theorem too_wide (n m : Nat) {d : Nat} {w : Nat → Bool}
    (empty : ∀ i, flank n m ≤ i → i<flank n m+2^n → w i=false) :
    ¬ ReachesFull (flank n m+2^n) d w := by
  intro path
  obtain ⟨i,lo,hi,yes⟩ := (protected_band n m path).2.1
  rw [empty _ lo hi] at yes
  contradiction

#print axioms clock_of_band
#print axioms too_wide

end H696.Defect

/-! ## Exact scanner with the moving frame, including losses and token chains -/

namespace H696.Guarded
open TM Active Escape

def front : Phase → Nat
  | .f27 => 6
  | .f28 => 3
  | .f29 => 15
  | .f30 => 12
  | .f31 => 9

def core (p : Phase) : Tape := app (p.cells.drop (front p+1)) blank

theorem front_ge (p : Phase) : 3 ≤ front p := by cases p <;> decide

theorem front_shape (p : Phase) :
    p.cells = List.replicate (front p) true ++ false::p.cells.drop (front p+1) := by
  cases p <;> decide +kernel

theorem many_ones (s t : Nat) : List.replicate (s+t) true =
    List.replicate s true ++ List.replicate t true := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,
      List.cons_append]

theorem to_core (t : Nat) (p : Phase) :
    readGaps [t+front p] (core p) = app (List.replicate t true) (app p.cells blank) := by
  rw [read_cons,many_ones,← app_app]
  have h : app p.cells blank = app (List.replicate (front p) true) (cons false (core p)) := by
    conv => lhs; rw [front_shape]
    rw [← app_app]
    rfl
  rw [h]
  rfl

def emitCost : Phase → Nat
  | .f28 => 1
  | _ => 0

def rim (p : Phase) (t : Nat) : Response :=
  ⟨0, if p = .f28 then [t,2,front p.next] else [t+front p.next], p.next⟩

theorem rim_after (p : Phase) (t : Nat) :
    after (rim p t) (core p.next) =
      app (List.replicate t true) (body p.emit p.next) := by
  cases p <;> simp only [rim,after,read_zero,tail_cons] <;> simp only [ite_true,reduceCtorEq,ite_false]
  all_goals first
    | exact to_core _ _
    | rw [read_cons,read_cons,show front Phase.f28.next = 0 + front Phase.f28.next by rfl,
          to_core]; rfl

theorem head3 (p : Phase) (t : Nat) : ∃ R, readGaps [t+front p] (core p) =
    cons true (cons true (cons true R)) := by
  have h := front_ge p
  rw [show t+front p=(t+front p-3)+3 by omega,read_succ,read_succ,read_succ]
  exact ⟨_,rfl⟩

theorem push (p : Phase) (t : Nat) (L : Tape) :
    steps (3*t) ⟨L,readGaps [t+front p] (core p),.B⟩ =
      some ⟨rep t [false] L,app p.cells blank,.B⟩ := by
  induction t generalizing L with
  | zero => rw [to_core]; rfl
  | succ t ih =>
    have first : steps 3 ⟨L,readGaps [(t+1)+front p] (core p),.B⟩ =
        some ⟨cons false L,readGaps [t+front p] (core p),.B⟩ := by
      rw [show t+1+front p=t+front p+1 by omega,read_succ]
      obtain ⟨R,h⟩ := head3 p t
      rw [h]
      rfl
    have hi := ih (cons false L)
    have comm : rep t [false] (cons false L) = rep (t+1) [false] L :=
      rep_app_comm t _ L
    rw [comm] at hi
    rw [show 3*(t+1)=3+3*t by omega]
    exact steps_seq trans first hi

theorem rim_run (p : Phase) (t : Nat) (L : Tape) :
    steps (3*t+p.moves+t) ⟨L,readGaps [t+front p] (core p),.B⟩ =
      some (onL L (after (rim p t) (core p.next)) .E) := by
  have h := steps_seq trans (push p t L) (phase_rule p (rep t [false] L))
  rw [rim_after]
  exact steps_seq trans h (erase_zeros t L (body p.emit p.next))

theorem rim_from_F (p : Phase) (t : Nat) (L : Tape) :
    ∃ n, steps n ⟨L,readGaps [t+front p] (core p),.F⟩ =
      some (onL L (after (rim p t) (core p.next)) .E) := by
  have run := rim_run p t L
  have enough : 3 ≤ p.moves := by cases p <;> decide +kernel
  obtain ⟨R,h⟩ := head3 p t
  let k := 3*t+p.moves+t-3
  rw [h,show 3*t+p.moves+t=k+3 by dsimp [k]; omega] at run
  rw [h]
  exact ⟨k+1, run⟩

theorem rim_plus (p : Phase) (s t : Nat) :
    app (List.replicate s true) (after (rim p t) (core p.next)) =
      after (rim p (s+t)) (core p.next) := by
  rw [rim_after,rim_after,many_ones,← app_app]

theorem rim_token (p : Phase) (j t : Nat) (L : Tape) :
    ∃ n, steps n ⟨L,readGaps (1::(List.replicate j 2 ++ [t+front p])) (core p),.B⟩ =
      some (onL L (after (rim p (3*j+2+t)) (core p.next)) .E) := by
  let Y := readGaps [t+front p] (core p)
  have start : steps 2 ⟨L,readGaps (1::(List.replicate j 2 ++ [t+front p])) (core p),.B⟩ =
      some ⟨cons false (cons false L),rep j [true,true,false] Y,.F⟩ := by
    rw [read_succ,read_zero,read_twos]
    rfl
  have cross := fys j (cons false (cons false L)) Y
  have eq : rep (3*j) [false] (cons false (cons false L)) = rep (3*j+2) [false] L := by
    rw [rep_add]
    rfl
  rw [rep_fff,eq] at cross
  obtain ⟨n,h⟩ := rim_from_F p t (rep (3*j+2) [false] L)
  have back := erase_zeros (3*j+2) L (after (rim p t) (core p.next))
  rw [rim_plus] at back
  exact ⟨_,steps_seq trans (steps_seq trans (steps_seq trans start cross) h) back⟩

end H696.Guarded

namespace H696.Guarded
open TM Active Escape

/-- The last zero belongs to the phase and may have more than its required
    run of ones. This list must contain at least that zero. -/
def Good (p : Phase) : List Nat → Prop
  | [] => False
  | [g] => front p ≤ g
  | _::g::gs => Good p (g::gs)

theorem good_grow {p : Phase} {g : Nat} {gs : List Nat} (h : Good p (g::gs))
    (u : Nat) (inc : g ≤ u) : Good p (u::gs) := by
  cases gs with
  | nil => exact Nat.le_trans h inc
  | cons => exact h

theorem good_wrap {r : Response} (ok : Good r.phase (r.lead::r.rest)) (k : Nat) :
    Good (r.wrap k).phase ((r.wrap k).lead::(r.wrap k).rest) := by
  cases k with
  | zero => exact good_grow ok (r.lead+3) (by omega)
  | succ k => exact good_grow ok (r.lead+2) (by omega)

theorem phase_wrap (r : Response) (k : Nat) : (r.wrap k).phase = r.phase := by
  cases k <;> rfl

theorem good_restart {r : Response} (ok : Good r.phase (r.lead::r.rest)) (k : Nat) :
    Good (restart k r).phase (((restart k r).first+2)::(restart k r).gaps) := by
  cases k with
  | zero => exact good_grow ok (r.lead+1+2) (by omega)
  | succ k => exact good_grow ok (r.lead+2) (by omega)

def weight (g : Nat) := if g%3=2 then 0 else 1

def walls : List Nat → Nat
  | [] => 0
  | [_] => 0
  | g::h::hs => weight g + walls (h::hs)

def cost (r : Response) := walls ((r.lead+2)::r.rest)

theorem walls_cons {gs : List Nat} (ne : gs ≠ []) (g : Nat) :
    walls (g::gs) = weight g + walls gs := by
  cases gs with
  | nil => contradiction
  | cons => rfl

theorem walls_le (g : Nat) (gs : List Nat) : walls gs ≤ walls (g::gs) := by
  cases gs with
  | nil => exact Nat.le_refl _
  | cons => rw [walls]; omega

theorem walls_one (g : Nat) (gs : List Nat) : walls (g::gs) ≤ 1 + walls gs := by
  cases gs with
  | nil => simp [walls]
  | cons => rw [walls]; unfold weight; split <;> omega

theorem walls_twos (j : Nat) (gs : List Nat) :
    walls (List.replicate j 2 ++ gs) = walls gs := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,← ih]
    suffices h : ∀ ys, walls (2::ys) = walls ys from h _
    intro ys
    cases ys with
    | nil => rfl
    | cons => rw [walls,show weight 2=0 by decide,Nat.zero_add]

theorem cost_wrap (r : Response) (k : Nat) :
    cost (r.wrap k) = weight (k+2) + cost r := by
  cases k with
  | zero =>
    unfold cost
    simp only [Response.wrap,show weight 2=0 by decide,Nat.zero_add]
    cases r.rest with
    | nil => rfl
    | cons =>
      simp only [walls]
      unfold weight
      split <;> split <;> omega
  | succ k =>
    simp only [cost,Response.wrap,walls,show weight 2=0 by decide,Nat.zero_add]
    unfold weight
    split <;> split <;> omega

theorem cost_restart (r : Response) (k : Nat) : walls (restart k r).gaps ≤ cost r := by
  cases k with
  | zero => exact walls_le (r.lead+2) r.rest
  | succ => exact Nat.le_refl _

/-- A gap with wait g/3 can turn after that many later events.
    Count one more turn for each two additional such events. -/
def price (g n : Nat) : Nat :=
  if g%3 = 2 then n else n+(n+2-g/3)/2

def potential : List Nat → Nat
  | [] => 0
  | g::gs => price g (potential gs)

def balance (r : Response) := potential ((r.lead+2)::r.rest)

def capacity : Nat → Nat
  | 0 => 1
  | w+1 => capacity w + (capacity w + 1)/2

theorem capacity_mono {n m : Nat} (le : n ≤ m) : capacity n ≤ capacity m := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [capacity]; omega

theorem price_bounds (g n : Nat) : n ≤ price g n ∧ price g n ≤ n+(n+2)/2 := by
  unfold price
  split <;> omega

theorem potential_restart (r : Response) (k : Nat) : potential (restart k r).gaps ≤ balance r := by
  cases k with
  | zero => exact (price_bounds _ _).1
  | succ => exact Nat.le_refl _

theorem balance_wrap (r : Response) (k : Nat) {s : Nat} (lt : balance r < s) :
    balance (r.wrap k) < price (k+2) s := by
  cases k with
  | zero =>
    change price (r.lead+3+2) (potential r.rest) < s
    change price (r.lead+2) (potential r.rest) < s at lt
    unfold price at lt ⊢
    split at lt <;> split <;> omega
  | succ k =>
    change price k (balance r) < price (k+1+2) s
    unfold price
    split <;> split <;> omega

theorem potential_bound {p : Phase} {gs : List Nat} (ok : Good p gs) :
    potential gs < capacity (walls gs) := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    cases gs with
    | nil =>
      have hg := Nat.le_trans (front_ge p) (show front p ≤ g from ok)
      simp only [potential,price,walls,capacity]
      split <;> omega
    | cons u us =>
      have bound := ih ok
      rw [potential,walls,Nat.add_comm]
      simp only [price,weight]
      split
      · exact bound
      · rw [capacity]
        omega

def Progress (p q : Phase) (x y w z : Nat) : Prop :=
  (q=p ∧ y<x ∧ z≤w) ∨ (q=p.next ∧ z≤w+emitCost p)

def Account (p : Phase) (gs : List Nat) (r : Response) :=
  Progress p r.phase (potential gs) (balance r) (walls gs) (cost r)

theorem account_wrap {p : Phase} {xs ys : List Nat} {r : Response} {k : Nat}
    (prev : Account p ys r) (rk : price (k+2) (potential ys) ≤ potential xs)
    (wk : weight (k+2)+walls ys ≤ walls xs) : Account p xs (r.wrap k) := by
  unfold Account
  rw [phase_wrap,cost_wrap]
  rcases prev with ⟨eq,lt,le⟩ | ⟨eq,le⟩
  · exact Or.inl ⟨eq,Nat.lt_of_lt_of_le (balance_wrap r k lt) rk,by omega⟩
  · exact Or.inr ⟨eq,by omega⟩

theorem rim_good (p : Phase) (t : Nat) : Good p.next ((rim p t).lead::(rim p t).rest) := by
  simp only [rim]
  split
  · exact Nat.le_refl _
  · exact Nat.le_add_left _ _

theorem rim_account (p : Phase) (gs : List Nat) (t : Nat) :
    Account p gs (rim p t) := by
  refine Or.inr ⟨rfl,?_⟩
  suffices h : cost (rim p t) ≤ emitCost p from Nat.le_trans h (Nat.le_add_left _ _)
  cases p <;> simp [cost,rim,walls,emitCost,weight] <;> split <;> omega

end H696.Guarded

namespace H696.Guarded
open TM Active Escape

def strip : List Nat → Nat × List Nat
  | 2::xs => let u := strip xs; (u.1+1,u.2)
  | xs => (0,xs)

theorem strip_read (j e : Nat) (es : List Nat) (ne : e ≠ 2) :
    strip (List.replicate j 2 ++ e::es) = (j,e::es) := by
  induction j with
  | zero =>
    match e with
    | 0 => rfl
    | 1 => rfl
    | 2 => contradiction
    | _+3 => rfl
  | succ j ih => simp [List.replicate_succ,strip,ih]

theorem after_many {p : Phase} {g : Nat} {gs : List Nat} (small : g ≤ 2)
    (ok : Good p (g::gs)) :
    ∃ j u us, gs = List.replicate j 2 ++ u::us ∧ u ≠ 2 ∧ Good p (u::us) := by
  induction gs generalizing g with
  | nil =>
    have ge : front p ≤ g := ok
    have h := front_ge p
    omega
  | cons e es ih =>
    by_cases he : e = 2
    · subst e
      obtain ⟨j,u,us,he,ne,endok⟩ := ih (g := 2) (by decide) ok
      exact ⟨j+1,u,us,by rw [List.replicate_succ,List.cons_append,← he],ne,endok⟩
    · exact ⟨0,e,es,rfl,he,ok⟩

def readToken (p : Phase) (recur : List Nat → Option Response) (j : Nat) :
    List Nat → Option Response
  | 1::a::xs => some ⟨0,(3*j+2)::(a+1)::xs,p⟩
  | (k+3)::es =>
    if es=[] then some (rim p (3*j+2+(k+3-front p)))
    else (recur es).map (Response.wrap (3*j+k+3))
  | _ => none

/-- The last count includes the frame's leading ones. Fuel is list length.
    On valid input the only none branch actually taken is a token meeting zero. -/
def drive (p : Phase) : Nat → List Nat → Option Response
  | 0, _ => none
  | _+1, [] => none
  | n+1, g::xs =>
    if xs=[] then some (rim p (g-front p))
    else match g with
      | 0 => match xs with
        | e::es => some ⟨e+2,es,p⟩
        | [] => none
      | 1 => readToken p (drive p n) (strip xs).1 (strip xs).2
      | k+2 => (drive p n xs).map (Response.wrap k)

inductive Fatal : List Nat → Prop
  | hit (j : Nat) (xs : List Nat) : Fatal (1::(List.replicate j 2 ++ 0::xs))
  | pass (k : Nat) {xs : List Nat} : Fatal xs → Fatal ((k+2)::xs)
  | skip (j k : Nat) {xs : List Nat} :
      Fatal xs → Fatal (1::(List.replicate j 2 ++ (k+3)::xs))

theorem fatal_halts {xs : List Nat} (h : Fatal xs) (L R : Tape) :
    TM.Halts trans ⟨L,readGaps xs R,.B⟩ := by
  induction h generalizing L with
  | hit j xs =>
    rw [read_succ,read_zero,read_twos,read_zero]
    exact ⟨_,tok_halt j _ _⟩
  | pass k h ih =>
    obtain ⟨_,hf⟩ := ordinary k _ L R
    exact before_halt hf (ih _)
  | skip j k h ih =>
    obtain ⟨_,hf⟩ := longer j k _ L R
    exact before_halt hf (ih _)

def Returns (p : Phase) (xs : List Nat) (r : Response) :=
  ∀ L, ∃ n, steps n ⟨L,readGaps xs (core p),.B⟩ =
    some (onL L (after r (core r.phase)) (sg true true r.pre))

def Verified (p : Phase) (xs : List Nat) : Option Response → Prop
  | none => Fatal xs
  | some r => Returns p xs r ∧ Good r.phase (r.lead::r.rest) ∧ Account p xs r

theorem verify_forward {xs ys : List Nat} {p : Phase} {k : Nat} {o : Option Response}
    (hf : Forward xs ys k) (bad : Fatal ys → Fatal xs)
    (rk : price (k+2) (potential ys) ≤ potential xs) (wk : weight (k+2)+walls ys ≤ walls xs)
    (ok : Verified p ys o) : Verified p xs (o.map (Response.wrap k)) := by
  cases o with
  | none => exact bad ok
  | some r =>
    obtain ⟨run,good,acc⟩ := (show Returns p ys r ∧ Good r.phase (r.lead::r.rest) ∧
      Account p ys r from ok)
    refine ⟨?_,good_wrap good k,account_wrap acc rk wk⟩
    intro L
    obtain ⟨_,h⟩ := hf L (core p)
    obtain ⟨_,hr⟩ := run (cons true (cons true (rep (k+1) [false] L)))
    have hb := lblock k r.pre L (after r (core r.phase))
    rw [wrap_read] at hb
    rw [wrap_pre,phase_wrap]
    exact ⟨_,steps_seq trans (steps_seq trans h hr) hb⟩

theorem one_price (j e : Nat) (es : List Nat) :
    potential (1::(List.replicate j 2 ++ e::es)) = price 1 (potential (e::es)) := by
  suffices eq : potential (List.replicate j 2 ++ e::es) = potential (e::es) by
    rw [potential,eq]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,potential,ih]
    rfl

theorem one_wall (j e : Nat) (es : List Nat) :
    walls (1::(List.replicate j 2 ++ e::es)) = 1 + walls (e::es) := by
  rw [walls_cons (by simp),walls_twos]
  rfl

theorem verify_turn (p : Phase) (e : Nat) (es : List Nat) (ok : Good p (e::es)) :
    Verified p (0::e::es) (some ⟨e+2,es,p⟩) := by
  refine ⟨?_,good_grow ok (e+2) (by omega),Or.inl ⟨rfl,?_,?_⟩⟩
  · intro L
    exact ordinary_turn e es L (core p)
  · change price (e+2+2) (potential es) < price 0 (price e (potential es))
    have first : ∀ b, price 0 b = b+(b+2)/2 := by intro b; rfl
    match e with
    | 0 => rw [first,first,price]; simp; omega
    | 1 =>
      have lo := (price_bounds 1 (potential es)).1
      rw [first,price]
      simp
      omega
    | k+2 =>
      have lo := (price_bounds (k+2) (potential es)).1
      have hi : price (k+2+2+2) (potential es) ≤ potential es + potential es/2 := by
        unfold price
        split <;> omega
      rw [first]
      omega
  · change walls ((e+2+2)::es) ≤ 1 + walls (e::es)
    have upper := walls_one (e+2+2) es
    have lower := walls_le e es
    omega

theorem verify_pair (p : Phase) (j a : Nat) (xs : List Nat) (ok : Good p (a::xs)) :
    Verified p (1::(List.replicate j 2 ++ 1::a::xs))
      (some ⟨0,(3*j+2)::(a+1)::xs,p⟩) := by
  refine ⟨?_,good_grow ok (a+1) (by omega),Or.inl ⟨rfl,?_,?_⟩⟩
  · intro L
    exact token_one j a xs L (core p)
  · rw [one_price]
    change price (3*j+2) (price (a+1) (potential xs)) <
      price 1 (price 1 (price a (potential xs)))
    have lo := (price_bounds a (potential xs)).1
    have hi := (price_bounds (a+1) (potential xs)).2
    have cp : ∀ b, price 1 b = b+(b+2)/2 := by intro b; rfl
    rw [cp,cp,price,ite_eq_left (show (3*j+2)%3=2 by omega)]
    omega
  · rw [one_wall]
    change walls (2::(3*j+2)::(a+1)::xs) ≤ 1+(1+walls (a::xs))
    have lower := walls_le a xs
    have upper := walls_one (a+1) xs
    rw [walls,walls,show weight 2=0 by decide,show weight (3*j+2)=0 by
      simp [weight,show (3*j+2)%3=2 by omega]]
    omega

theorem drive_verified (p : Phase) (n : Nat) (gs : List Nat)
    (ok : Good p gs) (enough : gs.length ≤ n) : Verified p gs (drive p n gs) := by
  induction n generalizing gs with
  | zero =>
    cases gs with
    | nil => contradiction
    | cons => simp at enough
  | succ n ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      by_cases empty : gs=[]
      · subst gs
        have ge : front p ≤ g := ok
        simp only [drive,ite_true]
        refine ⟨?_,rim_good p _,rim_account p _ _⟩
        intro L
        have h := rim_run p (g-front p) L
        rw [Nat.sub_add_cancel ge] at h
        exact ⟨_,h⟩
      simp only [drive,ite_eq_right empty]
      have len : gs.length ≤ n := Nat.le_of_succ_le_succ enough
      match g with
      | 0 =>
        cases gs with
        | nil => contradiction
        | cons e es => exact verify_turn p e es ok
      | 1 =>
        obtain ⟨j,e,es,hgs,ne,valid⟩ := after_many (g := 1) (by decide) ok
        subst gs
        simp only [strip_read j e es ne]
        match e with
        | 0 => exact Fatal.hit j es
        | 1 =>
          cases es with
          | nil =>
            have ge : front p ≤ 1 := valid
            have h := front_ge p
            omega
          | cons a xs => exact verify_pair p j a xs valid
        | 2 => contradiction
        | k+3 =>
          simp only [readToken]
          by_cases last : es=[]
          · subst es
            have ge : front p ≤ k+3 := valid
            simp only [ite_true]
            refine ⟨?_,rim_good p _,rim_account p _ _⟩
            intro L
            have h := rim_token p j (k+3-front p) L
            rw [Nat.sub_add_cancel ge] at h
            exact h
          · rw [ite_eq_right last]
            apply verify_forward (longer j k es) (Fatal.skip j k)
            · rw [one_price]
              change price (3*j+k+3+2) (potential es) ≤ price 1 (price (k+3) (potential es))
              have upper := (price_bounds (3*j+k+3+2) (potential es)).2
              have lower := (price_bounds (k+3) (potential es)).1
              have cp : ∀ b, price 1 b = b+(b+2)/2 := by intro b; rfl
              rw [cp]
              omega
            · rw [one_wall]
              have lower := walls_le (k+3) es
              unfold weight
              split <;> omega
            · apply ih
              · cases es with
                | nil => contradiction
                | cons => exact valid
              · simp at len
                omega
      | k+2 =>
        apply verify_forward (ordinary k gs) (Fatal.pass k) (Nat.le_refl _)
        · rw [walls_cons empty]
          exact Nat.le_refl _
        · apply ih gs _ len
          cases gs with
          | nil => contradiction
          | cons => exact ok

#print axioms drive_verified

end H696.Guarded

namespace H696.Guarded
open TM Active Escape

def config (s : State) := input s (core s.phase)
def Valid (s : State) := Good s.phase ((s.first+2)::s.gaps)

/-- With no data zero left, the run from the head reaches the frame. -/
def solo (p : Phase) (t : Nat) : State :=
  if p = .f28 then ⟨t,[2,front p.next],p.next⟩ else ⟨t+front p.next,[],p.next⟩

def advanceAll (s : State) : Option State :=
  if s.gaps=[] then some (solo s.phase (s.first+2-front s.phase))
  else (drive s.phase s.gaps.length s.gaps).map (restart s.first)

def Sound (s t : State) : Prop :=
  Valid t ∧
  Progress s.phase t.phase (potential s.gaps) (potential t.gaps) (walls s.gaps) (walls t.gaps) ∧
  ∃ n, 0<n ∧ steps n (config s) = some (config t)

theorem solo_sound (k : Nat) (p : Phase) (enough : front p ≤ k+2) :
    Sound ⟨k,[],p⟩ (solo p (k+2-front p)) := by
  let t := k+2-front p
  have eq : t+front p=k+2 := Nat.sub_add_cancel enough
  refine ⟨?_,Or.inr ⟨?_,?_⟩,?_⟩
  · cases p <;> simp [Valid,Good,solo,front,Phase.next] <;> omega
  · unfold solo; split <;> rfl
  · cases p <;> simp [solo,walls,weight,emitCost]
  · have initial : steps 1 (config ⟨k,[],p⟩) =
        some ⟨cons true blank,readGaps [k+2] (core p),.B⟩ := rfl
    have run := rim_run p t (cons true blank)
    rw [eq] at run
    have last : steps 4 (onL (cons true blank) (after (rim p t) (core p.next)) .E) =
        some (config (solo p t)) := by
      cases p <;> simp only [config,input,solo,rim,after,ite_true,reduceCtorEq,ite_false,
        read_zero,tail_cons,read_succ] <;> rfl
    exact ⟨_,by omega,steps_seq trans (steps_seq trans initial run) last⟩

theorem data_run (s : State) (r : Response) (h : Returns s.phase s.gaps r) :
    ∃ n, 0<n ∧ steps n (config s) = some (config (restart s.first r)) := by
  have initial : steps 1 (config s) =
      some ⟨cons true blank,readGaps ((s.first+2)::s.gaps) (core s.phase),.B⟩ := rfl
  obtain ⟨n,hf⟩ := ordinary s.first s.gaps (cons true blank) (core s.phase)
  obtain ⟨m,hr⟩ := h (cons true (cons true (rep (s.first+1) [false] (cons true blank))))
  have hl := lblock s.first r.pre (cons true blank) (after r (core r.phase))
  rw [wrap_read] at hl
  let w := r.wrap s.first
  have join : steps 1 (onL (cons true blank) (after w (core r.phase)) (sg true true w.pre)) =
      some ⟨blank,cons false (readGaps (w.lead::w.rest) (core r.phase)),.A⟩ := by
    rw [← head_tail]
    cases w.pre <;> rfl
  dsimp only [w] at join
  rw [wrap_pre] at join
  have before := steps_seq trans (steps_seq trans (steps_seq trans
    (steps_seq trans initial hf) hr) hl) join
  suffices bounce : ∃ k, steps k ⟨blank,cons false
      (readGaps (w.lead::w.rest) (core r.phase)),.A⟩ =
        some (config (restart s.first r)) by
    obtain ⟨k,hk⟩ := bounce
    exact ⟨_,by omega,steps_seq trans before hk⟩
  dsimp only [w]
  cases s.first with
  | zero => exact ⟨0,rfl⟩
  | succ k =>
    refine ⟨3,?_⟩
    simp only [config,Response.wrap,read_zero,restart,input,read_succ]
    rfl

theorem data_fatal (s : State) (h : Fatal s.gaps) : TM.Halts trans (config s) := by
  have initial : steps 1 (config s) =
      some ⟨cons true blank,readGaps ((s.first+2)::s.gaps) (core s.phase),.B⟩ := rfl
  exact before_halt initial (fatal_halts (.pass s.first h) _ _)

theorem advanceAll_spec (s : State) (ok : Valid s) :
    match advanceAll s with
    | none => Fatal s.gaps
    | some t => Sound s t := by
  by_cases empty : s.gaps=[]
  · obtain ⟨k,xs,p⟩ := s
    dsimp only at empty
    subst xs
    exact solo_sound k p ok
  · have good : Good s.phase s.gaps := by
      unfold Valid at ok
      cases h : s.gaps with
      | nil => contradiction
      | cons => rw [h] at ok; exact ok
    have out := drive_verified s.phase s.gaps.length s.gaps good (Nat.le_refl _)
    unfold advanceAll
    rw [ite_eq_right empty]
    cases he : drive s.phase s.gaps.length s.gaps with
    | none => rw [he] at out; exact out
    | some r =>
      rw [he,Verified] at out
      obtain ⟨run,hg,acc⟩ := out
      refine ⟨good_restart hg s.first,?_,data_run s r run⟩
      have pe : (restart s.first r).phase = r.phase := by cases s.first <;> rfl
      have wk := cost_restart r s.first
      have rk := potential_restart r s.first
      rcases acc with ⟨eq,lt,le⟩ | ⟨eq,le⟩
      · exact Or.inl ⟨pe.trans eq,Nat.lt_of_le_of_lt rk lt,Nat.le_trans wk le⟩
      · exact Or.inr ⟨pe.trans eq,Nat.le_trans wk le⟩

#print axioms advanceAll_spec

end H696.Guarded

namespace H696.Guarded
open TM Active Escape

def includeFrame (s : State) : State :=
  ⟨s.first, s.gaps ++ [front s.phase], s.phase⟩

theorem pack_join (xs ys : List Nat) : pack (xs++ys) = pack xs ++ pack ys := by
  induction xs with
  | nil => rfl
  | cons g gs ih => simp [pack,ih]

theorem include_eq (s : State) : config (includeFrame s) = s.cfg := by
  have same : readGaps [front s.phase] (core s.phase) = app s.phase.cells blank := by
    simpa using to_core 0 s.phase
  unfold readGaps at same
  simp only [config,includeFrame,input,readGaps,← List.cons_append,pack_join,
    ← app_app,same,State.cfg,body]

theorem valid_include (s : State) : Valid (includeFrame s) := by
  suffices last : ∀ xs, Good s.phase (xs++[front s.phase]) from last ((s.first+2)::s.gaps)
  intro xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases gs with
    | nil => exact ih
    | cons => exact ih

inductive Path (start : State) : State → Prop
  | refl : Path start start
  | more {s t} : Path start s → advanceAll s = some t → Path start t

theorem next_sound {s t : State} (ok : Valid s) (eq : advanceAll s = some t) :
    Sound s t := by
  have h := advanceAll_spec s ok
  rw [eq] at h
  exact h

theorem next_fatal {s : State} (ok : Valid s) (eq : advanceAll s = none) :
    Fatal s.gaps := by
  have h := advanceAll_spec s ok
  rw [eq] at h
  exact h

theorem path_sound {start s : State} (ok : Valid start) (p : Path start s) :
    Valid s ∧ ∃ n, steps n (config start) = some (config s) := by
  induction p with
  | refl => exact ⟨ok,0,rfl⟩
  | more _ eq ih =>
    obtain ⟨good,i,hi⟩ := ih
    obtain ⟨gt,_,j,_,hj⟩ := next_sound good eq
    exact ⟨gt,_,steps_seq trans hi hj⟩

theorem run_long {start : State} (ok : Valid start)
    (safe : ∀ s, Path start s → advanceAll s ≠ none) (n : Nat) :
    ∃ s k, Path start s ∧ Valid s ∧ n ≤ k ∧ steps k (config start) = some (config s) := by
  induction n with
  | zero => exact ⟨start,0,.refl,ok,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨s,k,hs,hl,hk,hr⟩ := ih
    cases he : advanceAll s with
    | none => exact False.elim (safe s hs he)
    | some t =>
      obtain ⟨ht,_,a,ha,hh⟩ := next_sound hl he
      exact ⟨t,k+a,.more hs he,ht,by omega,steps_seq trans hr hh⟩

theorem halt_iff_stop {start : State} {n : Nat} (ok : Valid start)
    (reached : steps n init = some (config start)) :
    HaltsFromBlank ↔ ∃ s, Path start s ∧ advanceAll s = none := by
  constructor
  · intro stop
    apply Classical.byContradiction
    intro no
    refine (TM.not_halts_of_forall trans (c := init) ?_) stop
    intro i
    have safe : ∀ s, Path start s → advanceAll s ≠ none := fun s hs bad => no ⟨s,hs,bad⟩
    obtain ⟨s,k,_,_,hk,hr⟩ := run_long ok safe i
    have run := steps_seq trans reached hr
    rw [show n+k=i+(n+k-i) by omega] at run
    exact TM.steps_le trans run
  · rintro ⟨s,p,e⟩
    obtain ⟨good,_,run⟩ := path_sound ok p
    exact before_halt (steps_seq trans reached run) (data_fatal s (next_fatal good e))

theorem halt_iff_fatal {start : State} {n : Nat} (ok : Valid start)
    (reached : steps n init = some (config start)) :
    HaltsFromBlank ↔ ∃ s, Path start s ∧ Fatal s.gaps := by
  constructor
  · intro h
    obtain ⟨s,p,e⟩ := (halt_iff_stop ok reached).mp h
    exact ⟨s,p,next_fatal (path_sound ok p).1 e⟩
  · rintro ⟨s,p,e⟩
    obtain ⟨_,_,run⟩ := path_sound ok p
    exact before_halt (steps_seq trans reached run) (data_fatal s e)

opaque saved : {s : State // s = initialAt 13824152} :=
  ⟨initialAt 13824152, rfl⟩

def seed : State := includeFrame saved.val

theorem seed_reached : steps 13824152 init = some (config seed) := by
  rw [seed,include_eq,saved.property]
  exact (reachedAt _ checkpoint_ok).1

theorem seed_good : Valid seed := valid_include saved.val

theorem blank_iff_fatal : HaltsFromBlank ↔ ∃ s, Path seed s ∧ Fatal s.gaps :=
  halt_iff_fatal (start := seed) (n := 13824152) seed_good seed_reached

#print axioms halt_iff_fatal
#print axioms blank_iff_fatal

end H696.Guarded

namespace H696.Guarded
open TM Active Escape

/-- Number of guard visits before the one which emits. -/
def wait : Phase → Nat
  | .f27 => 1
  | .f28 => 0
  | .f29 => 4
  | .f30 => 3
  | .f31 => 2

def credit (s : State) : Nat := wait s.phase * capacity (walls s.gaps) + potential s.gaps

theorem potential_lt {s : State} (ok : Valid s) : potential s.gaps < capacity (walls s.gaps) := by
  unfold Valid at ok
  cases h : s.gaps with
  | nil => decide
  | cons g gs =>
    rw [h] at ok
    exact potential_bound (p := s.phase) ok

theorem credit_bound {s : State} (ok : Valid s) : credit s + 1 ≤ 5 * capacity (walls s.gaps) := by
  have rk := potential_lt ok
  have le : wait s.phase ≤ 4 := by cases s.phase <;> decide
  have h := Nat.mul_le_mul_right (capacity (walls s.gaps)) le
  unfold credit
  omega

def emits (s t : State) := s.phase = Phase.f28 ∧ t.phase = Phase.f29

instance (s t : State) : Decidable (emits s t) := by unfold emits; infer_instance

theorem smaller {s t : State} (out : Sound s t) (no : ¬ emits s t) :
    walls t.gaps ≤ walls s.gaps ∧ credit t < credit s := by
  obtain ⟨ok,prog,_⟩ := out
  have rk := potential_lt ok
  rcases prog with ⟨eq,lt,w⟩ | ⟨eq,w⟩
  · refine ⟨w,?_⟩
    have h := Nat.mul_le_mul_left (wait s.phase) (capacity_mono w)
    rw [credit,credit,eq]
    omega
  · have ne : s.phase ≠ Phase.f28 := by
      intro he
      exact no ⟨he,by rw [eq,he]; rfl⟩
    have phase : ∀ p, p ≠ Phase.f28 → emitCost p=0 ∧ wait p=wait p.next+1 := by
      intro p h
      cases p <;> first | contradiction | decide
    obtain ⟨zero,hw⟩ := phase _ ne
    rw [zero,Nat.add_zero] at w
    refine ⟨w,?_⟩
    have inc := capacity_mono w
    have ih := Nat.mul_le_mul_left (wait s.phase.next) inc
    rw [credit,credit,eq,hw,Nat.add_mul,Nat.one_mul]
    omega

theorem next_walls {s t : State} (out : Sound s t) :
    walls t.gaps ≤ walls s.gaps + 1 := by
  have le : emitCost s.phase ≤ 1 := by cases s.phase <;> decide
  rcases out.2.1 with ⟨_,_,w⟩ | ⟨_,w⟩ <;> omega

inductive Walk : Nat → State → State → Prop
  | nil (s : State) : Walk 0 s s
  | cons {s t u : State} {k : Nat} : advanceAll s = some t → Walk k t u → Walk (k+1) s u

theorem walk_run {s t : State} {k : Nat} (ok : Valid s) (w : Walk k s t) :
    Valid t ∧ ∃ n, k≤n ∧ steps n (config s) = some (config t) := by
  induction w with
  | nil => exact ⟨ok,0,Nat.le_refl _,rfl⟩
  | cons eq _ ih =>
    obtain ⟨vt,_,i,pos,run⟩ := next_sound ok eq
    obtain ⟨vu,j,lo,run'⟩ := ih vt
    exact ⟨vu,i+j,by omega,steps_seq trans run run'⟩

def toEmission : Nat → State → Option State
  | 0, _ => none
  | n+1, s =>
    match advanceAll s with
    | none => none
    | some t => if emits s t then some t else toEmission n t

def period (s : State) : Option State := toEmission (credit s+1) s

def PeriodOK (s : State) (n : Nat) : Option State → Prop
  | none => ∃ k t, k<n ∧ Walk k s t ∧ Fatal t.gaps
  | some t => t.phase = Phase.f29 ∧ walls t.gaps ≤ walls s.gaps+1 ∧
      ∃ k, 0<k ∧ k≤n ∧ Walk k s t

theorem toEmission_ok (n : Nat) (s : State) (ok : Valid s) (enough : credit s < n) :
    PeriodOK s n (toEmission n s) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [toEmission]
    cases h : advanceAll s with
    | none => exact ⟨0,s,by omega,Walk.nil s,next_fatal ok h⟩
    | some t =>
      have out := next_sound ok h
      by_cases yes : emits s t
      · simp only [ite_eq_left yes]
        exact ⟨yes.2,next_walls out,1,by decide,by omega,.cons h (.nil t)⟩
      · simp only [ite_eq_right yes]
        obtain ⟨wt,lt⟩ := smaller out yes
        have w := ih t out.1 (by omega)
        cases u : toEmission n t with
        | none =>
          rw [u,PeriodOK] at w
          obtain ⟨k,v,hk,wk,bad⟩ := w
          exact ⟨k+1,v,by omega,.cons h wk,bad⟩
        | some v =>
          rw [u,PeriodOK] at w
          obtain ⟨p,b,k,_,hk,wk⟩ := w
          exact ⟨p,by omega,k+1,by omega,by omega,.cons h wk⟩

theorem period_ok {s : State} (ok : Valid s) :
    PeriodOK s (credit s+1) (period s) := toEmission_ok _ s ok (by omega)

#print axioms period_ok

end H696.Guarded

namespace H696.Guarded
open TM Active Escape

theorem walk_add {a b c : State} {i j : Nat} (u : Walk i a b) (v : Walk j b c) :
    Walk (i+j) a c := by
  induction u with
  | nil => simpa using v
  | cons h _ ih =>
    rw [Nat.succ_add]
    exact .cons h (ih v)

def limit (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => limit w n + 5 * capacity (w+n)

theorem limit_succ (w n : Nat) :
    limit w (n+1) = limit w n + 5 * capacity (w+n) := by rfl

def cycles : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (cycles n s).bind period

def Budget (s : State) (n : Nat) : Option State → Prop
  | none => ∃ k t, k<limit (walls s.gaps) n ∧ Walk k s t ∧ Fatal t.gaps
  | some t => Valid t ∧ walls t.gaps ≤ walls s.gaps + n ∧
      ∃ k, n≤k ∧ k≤limit (walls s.gaps) n ∧ Walk k s t

theorem cycles_ok (n : Nat) (s : State) (ok : Valid s) : Budget s n (cycles n s) := by
  induction n with
  | zero => exact ⟨ok,Nat.le_refl _,0,Nat.le_refl _,Nat.zero_le _,.nil s⟩
  | succ n ih =>
    rw [cycles]
    cases h : cycles n s with
    | none =>
      rw [h,Budget] at ih
      obtain ⟨k,t,lo,w,bad⟩ := ih
      exact ⟨k,t,by rw [limit_succ]; omega,w,bad⟩
    | some t =>
      rw [h,Budget] at ih
      obtain ⟨vt,le,i,lo,hi,w⟩ := ih
      have bound := capacity_mono le
      have cb := credit_bound vt
      have next := period_ok vt
      rw [Option.bind_some]
      cases e : period t with
      | none =>
        rw [e,PeriodOK] at next
        obtain ⟨j,u,lt,part,bad⟩ := next
        exact ⟨i+j,u,by rw [limit_succ]; omega,walk_add w part,bad⟩
      | some u =>
        rw [e,PeriodOK] at next
        obtain ⟨_,wu,j,lo',hi',part⟩ := next
        exact ⟨(walk_run vt part).1,by omega,i+j,by omega,by rw [limit_succ]; omega,
          walk_add w part⟩

theorem cycles_halt {start : State} {k : Nat} (ok : Valid start)
    (reached : steps k init = some (config start)) :
    HaltsFromBlank ↔ ∃ n, cycles n start = none := by
  constructor
  · intro stop
    apply Classical.byContradiction
    intro no
    refine (TM.not_halts_of_forall trans (c := init) ?_) stop
    intro n
    have h := cycles_ok n start ok
    cases p : cycles n start with
    | none => exact False.elim (no ⟨_,p⟩)
    | some t =>
      rw [p,Budget] at h
      obtain ⟨_,_,i,lo,_,w⟩ := h
      obtain ⟨_,j,lj,run⟩ := walk_run ok w
      have hlong := steps_seq trans reached run
      rw [show k+j=n+(k+j-n) by omega] at hlong
      exact TM.steps_le trans hlong
  · rintro ⟨n,p⟩
    have h := cycles_ok n start ok
    rw [p,Budget] at h
    obtain ⟨_,t,_,w,bad⟩ := h
    obtain ⟨_,_,_,run⟩ := walk_run ok w
    exact before_halt (steps_seq trans reached run) (data_fatal t bad)

theorem blank_iff_failed_cycle : HaltsFromBlank ↔ ∃ n, cycles n seed = none :=
  cycles_halt seed_good seed_reached

theorem initial_walls : walls seed.gaps = 18 := by native_decide

theorem blank_budget (n : Nat) :
    (∃ k t, k < limit 18 n ∧ Walk k seed t ∧ Fatal t.gaps) ∨
    (∃ t k, cycles n seed = some t ∧ Valid t ∧ walls t.gaps ≤ 18+n ∧
      n ≤ k ∧ k ≤ limit 18 n ∧ Walk k seed t) := by
  have ok := cycles_ok n seed seed_good
  cases h : cycles n seed with
  | none =>
    rw [h,Budget,initial_walls] at ok
    exact Or.inl ok
  | some t =>
    rw [h,Budget,initial_walls] at ok
    obtain ⟨v,le,k,lo,hi,w⟩ := ok
    exact Or.inr ⟨t,k,rfl,v,le,lo,hi,w⟩

#print axioms cycles_ok
#print axioms blank_iff_failed_cycle
#print axioms blank_budget

end H696.Guarded
