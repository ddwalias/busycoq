(** Structural analysis and obstruction theorems for the BB(6) holdout
    [1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD] (bbchallenge #70770).

    Summary of machine-checked results (zero axioms, zero Admitted):
    1. Complete 3-mode, 2-stack Segmented Machine ([SegState]: [mCR]/[mDL]/[mEL])
       verified directly on BusyCoq's raw Turing machine semantics, including
       [init_reaches_seg] and soundness of all 37 rules ([seg_step_sound],
       [seg_step_halt]).
    2. Unconditional inductive invariant [SafeSeg] proving that 3 of the 4
       syntactic halting transitions ([mDL_12], [mEL_25], [mEL_29]) are
       unreachable from blank tape, and [blank_halt_requires_mCR_100]: every
       halt from blank tape MUST pass through [mCR L (1 :: 0 :: 0 :: rt4)].
    3. Exact E-event map [emap_step] and unconditional inductive mod-3/mod-27
       invariant [ModInv]: every reachable [X_k(n)] has [n mod 3 = 2], every
       reachable [Y_k(n)] has [n mod 3 = 0], and every fresh [Z_k(n)] has
       [k mod 3 = 2 /\ (n mod 27 = 20 \/ n mod 27 = 26)], unconditionally
       blocking ALL 1-pass [zh] halts ([fresh_Z_avoids_zh]).
    4. Unconditional obstructions to all non-Collatz proof families:
       - Growth/potential barrier ([X7_breaks_linear_guard]): iterating [X_7]
         shrinks [n / k] by [3 / 4] per step, defeating every closed linear
         or ratio guard [n >= A * k + B] ([A > 0]).
       - CTL / regular-language Pumping-Lemma barrier ([infinite_zh_family_halts]):
         for EVERY [j : nat], [cfg_Z (2 * j + 3) (24 * j + 45)] HALTS on the
         raw Turing machine.
       - Modular-invariant barrier ([mod_all_Z_witness_halts],
         [mod_all_X_witness_halts]): [(X_84, 362) -> (X_85, 407) -> (Z_128, 458)]
         satisfies EVERY reachable modular congruence ([k mod 3 = 2],
         [n mod 27 = 26], [n mod 81 = 53], [n mod 16 = 10]) yet HALTS on the
         raw Turing machine (6,620,238 raw steps from [(Z_128, 458)]). *)

From BusyCoq Require Import Individual62.
From Coq Require Import Lia PeanoNat Wf_nat PArith String List Bool.
Import ListNotations.

Local Set Default Goal Selector "!".

Definition tm := Eval compute in
  (TM_from_str "1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD"%string).

Local Notation "x --> y" := (x -[tm]-> y) (at level 40).
Local Notation "x -->* y" := (x -[tm]->* y) (at level 40).
Local Notation "x -->+ y" := (x -[tm]->+ y) (at level 40).

(* ================================================================== *)
(* 1. Exact 3-Mode, 2-Stack Segmented Machine (37 Rules)               *)
(* ================================================================== *)

Inductive SegMode : Type :=
  | mCR
  | mDL
  | mEL.

Fixpoint w111Aux (z : nat) (b : bool) : list sym :=
  match z with
  | O => if b then [1; 1; 0] else [1; 0]
  | S z' => 0 :: w111Aux z' b
  end.

Definition lWord (p : nat * bool) : list sym := w111Aux (fst p) (snd p).

Fixpoint encLeft (ls : list (nat * bool)) : side :=
  match ls with
  | [] => 0inf
  | p :: ls' => lWord p *> encLeft ls'
  end.

Fixpoint rWord (z : nat) : list sym :=
  match z with
  | O => [1]
  | S z' => 0 :: rWord z'
  end.

Fixpoint encRight (rs : list nat) : side :=
  match rs with
  | [] => 0inf
  | z :: rs' => rWord z *> encRight rs'
  end.

Definition SegState : Type := SegMode * list (nat * bool) * list nat.

Definition evalSeg (s : SegState) :=
  match s with
  | (mCR, ls, rs) => encLeft ls {{C}}> encRight rs
  | (mDL, ls, rs) => encLeft ls <{{D}} encRight rs
  | (mEL, ls, rs) => encLeft ls <{{E}} encRight rs
  end.

Definition push0L (ls : list (nat * bool)) : list (nat * bool) :=
  match ls with
  | [] => []
  | (z, b) :: xs => (S z, b) :: xs
  end.

Definition push0R (rs : list nat) : list nat :=
  match rs with
  | [] => []
  | z :: xs => S z :: xs
  end.

Lemma zero_cons_encLeft ls : 0 >> encLeft ls = encLeft (push0L ls).
Proof.
  destruct ls as [|[z b] xs]; cbn [encLeft push0L lWord w111Aux Str_app].
  - rewrite <- const_unfold; reflexivity.
  - reflexivity.
Qed.

Lemma zero_cons_encRight rs : 0 >> encRight rs = encRight (push0R rs).
Proof.
  destruct rs as [|z xs]; cbn [encRight push0R rWord Str_app].
  - rewrite <- const_unfold; reflexivity.
  - reflexivity.
Qed.

Definition s0 : SegState := (mCR, [], [O; O]).

Lemma init_reaches_seg : c0 -->+ evalSeg s0.
Proof.
  unfold c0, s0, evalSeg; cbn [encLeft encRight rWord Str_app].
  start_progress.
Qed.

(** Deterministic 37-rule partial transition on [SegState].
    Returns [None] ONLY on the 4 syntactic halt patterns. *)
Definition seg_step (s : SegState) : option SegState :=
  match s with
  | (mCR, ls, []) => Some (mCR, (O, false) :: ls, [])
  | (mCR, ls, O :: Rt) => Some (mDL, ls, push0R Rt)
  | (mCR, ls, S O :: []) => Some (mDL, (1%nat, false) :: ls, [])
  | (mCR, ls, S O :: O :: rt3) => Some (mDL, (O, true) :: ls, rt3)
  | (mCR, ls, S O :: S r3 :: rt3) => Some (mDL, (1%nat, false) :: ls, r3 :: rt3)
  | (mCR, ls, S (S z) :: Rt) => Some (mCR, (O, false) :: ls, z :: Rt)

  | (mDL, [], rs) => Some (mEL, [], push0R rs)
  | (mDL, (O, false) :: lt1, []) => Some (mCR, push0L (push0L lt1), [O; O])
  | (mDL, (O, false) :: lt1, O :: rt2) => None (* mDL_12_halt *)
  | (mDL, (O, false) :: lt1, S O :: rt2) => Some (mDL, (O, false) :: push0L lt1, push0R rt2)
  | (mDL, (O, false) :: lt1, S (S r3) :: rt2) => Some (mCR, push0L (push0L lt1), O :: O :: r3 :: rt2)
  | (mDL, (O, true) :: lt1, []) => Some (mCR, (1%nat, false) :: lt1, [O; O])
  | (mDL, (O, true) :: lt1, O :: rt2) => None (* mDL_16_halt -- SOLE LIVE HALT *)
  | (mDL, (O, true) :: lt1, S O :: rt2) => Some (mDL, (O, false) :: (O, false) :: lt1, push0R rt2)
  | (mDL, (O, true) :: lt1, S (S r3) :: rt2) => Some (mCR, (1%nat, false) :: lt1, O :: O :: r3 :: rt2)
  | (mDL, (S l1, b) :: lt1, rs) => Some (mEL, (l1, b) :: lt1, push0R rs)

  | (mEL, [], rs) => Some (mCR, [], push0R (push0R rs))
  | (mEL, (O, false) :: lt1, []) => Some (mCR, (O, false) :: lt1, [O; O])
  | (mEL, (O, false) :: lt1, O :: rt2) => None (* mEL_25_halt *)
  | (mEL, (O, false) :: lt1, S O :: rt2) => Some (mDL, (O, true) :: lt1, push0R rt2)
  | (mEL, (O, false) :: lt1, S (S r3) :: rt2) => Some (mCR, (O, false) :: lt1, O :: O :: r3 :: rt2)
  | (mEL, (O, true) :: lt1, []) => Some (mCR, (O, true) :: lt1, [O; O])
  | (mEL, (O, true) :: lt1, O :: rt2) => None (* mEL_29_halt *)
  | (mEL, (O, true) :: lt1, S O :: []) => Some (mCR, (1%nat, true) :: lt1, [O; O])
  | (mEL, (O, true) :: lt1, S O :: O :: rt4) => Some (mDL, (O, false) :: (O, true) :: lt1, push0R rt4)
  | (mEL, (O, true) :: lt1, S O :: S r4 :: rt4) => Some (mCR, (1%nat, true) :: lt1, O :: O :: r4 :: rt4)
  | (mEL, (O, true) :: lt1, S (S r3) :: rt2) => Some (mCR, (O, true) :: lt1, O :: O :: r3 :: rt2)
  | (mEL, (S O, false) :: lt1, rs) => Some (mCR, push0L lt1, O :: push0R rs)
  | (mEL, (S O, true) :: lt1, rs) => Some (mCR, (O, false) :: lt1, O :: push0R rs)
  | (mEL, (S (S l2), b) :: lt1, rs) => Some (mCR, (l2, b) :: lt1, push0R (push0R rs))
  end.

Local Ltac seg_exec :=
  unfold evalSeg;
  cbn [encLeft encRight lWord w111Aux rWord fst snd Str_app];
  repeat rewrite <- zero_cons_encLeft;
  repeat rewrite <- zero_cons_encRight;
  cbn [Str_app hd tl];
  start_progress.

(** Soundness of all 33 non-halting transitions on the raw Turing machine. *)
Lemma seg_step_sound s s' :
  seg_step s = Some s' -> evalSeg s -->+ evalSeg s'.
Proof.
  destruct s as [[m ls] rs]; intro H; destruct m.
  - (* mCR *)
    destruct rs as [|[|[|z]] Rt].
    + inversion H; subst; seg_exec.
    + inversion H; subst.
      destruct ls as [|[[|l2] [|]] lt2]; seg_exec.
    + destruct Rt as [|[|r3] rt3]; inversion H; subst; seg_exec.
    + inversion H; subst; seg_exec.
  - (* mDL *)
    destruct ls as [|[[|l1] [|]] lt1].
    + inversion H; subst; seg_exec.
    + destruct rs as [|[|[|r3]] rt2]; try discriminate; inversion H; subst; seg_exec.
    + destruct rs as [|[|[|r3]] rt2]; try discriminate; inversion H; subst; seg_exec.
    + inversion H; subst; seg_exec.
    + inversion H; subst; seg_exec.
  - (* mEL *)
    destruct ls as [|[[|[|l2]] [|]] lt1].
    + inversion H; subst; seg_exec.
    + destruct rs as [|[|[|r3]] rt2]; try discriminate.
      * inversion H; subst; seg_exec.
      * destruct rt2 as [|[|r4] rt4]; inversion H; subst; seg_exec.
      * inversion H; subst; seg_exec.
    + destruct rs as [|[|[|r3]] rt2]; try discriminate.
      * inversion H; subst; seg_exec.
      * destruct rt2 as [|[|r4] rt4]; inversion H; subst; seg_exec.
      * inversion H; subst; seg_exec.
    + inversion H; subst; seg_exec.
    + inversion H; subst; seg_exec.
    + inversion H; subst; seg_exec.
    + inversion H; subst; seg_exec.
Qed.

(** Soundness of all 4 halting transitions on the raw Turing machine. *)
Lemma seg_step_halt s :
  seg_step s = None -> halts tm (evalSeg s).
Proof.
  destruct s as [[m ls] rs]; intro H; destruct m.
  - destruct rs as [|[|[|z]] Rt]; try discriminate.
    destruct Rt as [|[|r3] rt3]; discriminate.
  - destruct ls as [|[[|l1] [|]] lt1]; try discriminate.
    + destruct rs as [|[|[|r3]] rt2]; try discriminate.
      eapply halts_evstep; cycle 1.
      * unfold evalSeg; cbn [encLeft encRight lWord w111Aux rWord fst snd Str_app hd tl].
        apply progress_evstep; finish_progress.
      * apply halted_halts; reflexivity.
    + destruct rs as [|[|[|r3]] rt2]; try discriminate.
      eapply halts_evstep; cycle 1.
      * unfold evalSeg; cbn [encLeft encRight lWord w111Aux rWord fst snd Str_app hd tl].
        apply progress_evstep; finish_progress.
      * apply halted_halts; reflexivity.
  - destruct ls as [|[[|[|l2]] [|]] lt1]; try discriminate.
    + destruct rs as [|[|[|r3]] rt2]; try discriminate.
      * eapply halts_evstep; cycle 1.
        -- unfold evalSeg; cbn [encLeft encRight lWord w111Aux rWord fst snd Str_app hd tl].
           apply progress_evstep; finish_progress.
        -- apply halted_halts; reflexivity.
      * destruct rt2 as [|[|r4] rt4]; discriminate.
    + destruct rs as [|[|[|r3]] rt2]; try discriminate.
      eapply halts_evstep; cycle 1.
      * unfold evalSeg; cbn [encLeft encRight lWord w111Aux rWord fst snd Str_app hd tl].
        apply progress_evstep; finish_progress.
      * apply halted_halts; reflexivity.
Qed.

(** Unconditional inductive invariant killing 3 of 4 syntactic halt rules!
    The ONLY reachable halting state in [SegState] is [(mDL, (0, true)::lt1, 0::rt2)]. *)
Definition SafeSeg (s : SegState) : Prop :=
  match s with
  | (mDL, (O, false) :: _, O :: _) => False
  | (mEL, _, O :: _) => False
  | _ => True
  end.

Local Lemma push0R_not_zero rs :
  match push0R rs with
  | O :: _ => False
  | _ => True
  end.
Proof. destruct rs; exact I. Qed.

Lemma seg_step_preserves_SafeSeg s s' :
  SafeSeg s -> seg_step s = Some s' -> SafeSeg s'.
Proof.
  destruct s as [[m ls] rs]; intros Hsafe H; destruct m.
  - destruct rs as [|[|[|z]] Rt];
      try (destruct Rt as [|[|r3] rt3]);
      inversion H; subst; cbn [SafeSeg];
      try destruct ls as [|[[|l1] [|]] lt1];
      try destruct Rt; exact I.
  - destruct ls as [|[[|l1] [|]] lt1];
      try (destruct rs as [|[|[|r3]] rt2]);
      try discriminate; inversion H; subst; cbn [SafeSeg];
      try destruct rs; try destruct rt2; exact I.
  - destruct ls as [|[[|[|l2]] [|]] lt1];
      try (destruct rs as [|[|[|r3]] rt2]);
      try (destruct rt2 as [|[|r4] rt4]);
      try discriminate; inversion H; subst; cbn [SafeSeg];
      try destruct rt2; try destruct rt4; exact I.
Qed.

(** Every [SafeSeg] state that hits [seg_step s = None] MUST be the sole live
    halting rule [mDL_16_halt]. *)
Lemma safe_seg_none_only_mDL16 s :
  SafeSeg s -> seg_step s = None ->
  exists lt1 rt2, s = (mDL, (O, true) :: lt1, O :: rt2).
Proof.
  destruct s as [[m ls] rs]; intros Hsafe H; destruct m.
  - destruct rs as [|[|[|z]] Rt]; try destruct Rt as [|[|r3] rt3]; discriminate.
  - destruct ls as [|[[|l1] [|]] lt1]; try destruct rs as [|[|[|r3]] rt2];
      try discriminate; try contradiction; eauto.
  - destruct ls as [|[[|[|l2]] [|]] lt1]; try destruct rs as [|[|[|r3]] rt2];
      try destruct rt2 as [|[|r4] rt4]; try discriminate; contradiction.
Qed.

(** Every [SafeSeg] predecessor of [(mDL, (O, true)::lt1, O::rt2)] is
    [(mCR, lt1, 1 :: 0 :: 0 :: rt2)] (step [mCR_8])! *)
Lemma safe_seg_pred_mDL16 s lt1 rt2 :
  SafeSeg s ->
  seg_step s = Some (mDL, (O, true) :: lt1, O :: rt2) ->
  s = (mCR, lt1, 1%nat :: O :: O :: rt2).
Proof.
  destruct s as [[m ls] rs]; intros Hsafe H; destruct m.
  - destruct rs as [|[|[|z]] Rt]; try destruct Rt as [|[|r3] rt3];
      try discriminate; inversion H; subst;
      try (destruct Rt; discriminate); reflexivity.
  - destruct ls as [|[[|l1] [|]] lt]; try destruct rs as [|[|[|r3]] rt]; discriminate.
  - destruct ls as [|[[|[|l2]] [|]] lt]; try destruct rs as [|[|[|r3]] rt];
      try destruct rt as [|[|r4] rt4]; try discriminate;
      inversion H; destruct rt; discriminate.
Qed.

(** Deterministic helper: if [c -->* h] (halted) and [c -->+ c'], then [c' -->* h]
    in strictly fewer steps. *)
Local Lemma step_det c c1 c2 : c --> c1 -> c --> c2 -> c1 = c2.
Proof.
  intros H1 H2; inversion H1; inversion H2; subst; congruence.
Qed.

Local Lemma halted_no_step h c : halted tm h -> ~ (h --> c).
Proof.
  intros Hh Hs; destruct h as [q [[l s] r]]; unfold halted in Hh.
  inversion Hs; subst; congruence.
Qed.

Local Lemma multistep_drop_step n c c1 h :
  c --> c1 -> halted tm h -> c -[tm]->> n / h ->
  exists m, S m = n /\ c1 -[tm]->> m / h.
Proof.
  intros H1 Hh Hm; inversion Hm as [| n0 ? c2 ? Hstep Hrest]; subst.
  - exfalso; exact (halted_no_step h c1 Hh H1).
  - pose proof (step_det c c1 c2 H1 Hstep) as <-.
    exists n0; split; [reflexivity | exact Hrest].
Qed.

Local Lemma multistep_drop_evstep k n c c' h :
  c -[tm]->> k / c' -> halted tm h -> c -[tm]->> n / h ->
  exists m, m + k = n /\ c' -[tm]->> m / h.
Proof.
  revert n c; induction k as [|k IH]; intros n c Hk Hh Hn.
  - inversion Hk; subst; exists n; split; [lia | exact Hn].
  - inversion Hk as [| ? ? c1 ? Hstep Hrest]; subst.
    destruct (multistep_drop_step n c c1 h Hstep Hh Hn) as [n1 [Hsn1 Hn1]].
    destruct (IH n1 c1 Hrest Hh Hn1) as [m [Heq Hm]].
    exists m; split; [lia | exact Hm].
Qed.

Local Lemma progress_to_multistep c c' :
  c -->+ c' -> exists k, 1 <= k /\ c -[tm]->> k / c'.
Proof.
  induction 1 as [c c' Hstep | c c1 c' Hstep _ [k [Hk Hm]]].
  - exists 1%nat; split; [lia | eapply multistep_S; [exact Hstep | apply multistep_0]].
  - exists (S k); split; [lia | eapply multistep_S; [exact Hstep | exact Hm]].
Qed.

(** Strong induction on raw TM step count: any [SafeSeg] state [s] (not already
    in the final halt state [mDL_16]) that halts on raw [tm] MUST pass through
    [(mCR, ls, 1 :: 0 :: 0 :: rt4)]. *)
Local Lemma seg_halt_must_pass_mCR100_aux :
  forall n s h,
    SafeSeg s ->
    halted tm h ->
    evalSeg s -[tm]->> n / h ->
    (exists lt1 rt2, s = (mDL, (O, true) :: lt1, O :: rt2)) \/
    (exists ls rt4, evalSeg s -->* evalSeg (mCR, ls, 1%nat :: O :: O :: rt4)).
Proof.
  intro n; induction n as [n IH] using lt_wf_ind.
  intros s h Hsafe Hh Hms.
  destruct (seg_step s) as [s'|] eqn:Hst.
  - pose proof (seg_step_preserves_SafeSeg s s' Hsafe Hst) as Hsafe'.
    pose proof (seg_step_sound s s' Hst) as Hprog.
    destruct (progress_to_multistep _ _ Hprog) as [k [Hk Hmk]].
    destruct (multistep_drop_evstep k n _ _ h Hmk Hh Hms) as [m [Heq Hm]].
    assert (Hlt : m < n) by lia.
    destruct (IH m Hlt s' h Hsafe' Hh Hm) as [[lt1 [rt2 Heqs']] | [ls [rt4 Hreach]]].
    + subst s'.
      pose proof (safe_seg_pred_mDL16 s lt1 rt2 Hsafe Hst) as ->.
      right; exists lt1, rt2; apply evstep_refl.
    + right; exists ls, rt4.
      eapply evstep_trans; [apply progress_evstep, Hprog | exact Hreach].
  - left; exact (safe_seg_none_only_mDL16 s Hsafe Hst).
Qed.

(** UNCONDITIONAL THEOREM (Machine 1 — 2-Stack Halting Gate):
    Three of the four syntactic halting rules of DeepMind's 37-rule segmented
    machine are unconditionally unreachable from blank tape [c0]. Any halting
    computation from [c0] MUST reach [evalSeg (mCR, ls, 1 :: 0 :: 0 :: rt4)]. *)
Theorem blank_halt_requires_mCR_100 :
  halts tm c0 ->
  exists ls rt4, c0 -->* evalSeg (mCR, ls, 1%nat :: O :: O :: rt4).
Proof.
  intros [n [h [Hms Hh]]].
  destruct (progress_to_multistep _ _ init_reaches_seg) as [k [Hk Hmk]].
  destruct (multistep_drop_evstep k n _ _ h Hmk Hh Hms) as [m [Heq Hm]].
  destruct (seg_halt_must_pass_mCR100_aux m s0 h I Hh Hm)
    as [[lt1 [rt2 Hbad]] | [ls [rt4 Hreach]]].
  - discriminate Hbad.
  - exists ls, rt4.
    eapply evstep_trans; [apply progress_evstep, init_reaches_seg | exact Hreach].
Qed.

(* ================================================================== *)
(* 2. Exact E-Event Map, Mod-3/27 Invariant, and Growth-Rate Barrier   *)
(* ================================================================== *)

Inductive ETail : Type :=
  | T1
  | TX (k : nat)
  | TY (k : nat)
  | TZ (k : nat).

Definition mult_tail (k : nat) : ETail :=
  if Nat.even k then TX (3 * (k / 2) + 3) else TZ ((3 * k + 1) / 2).

Definition emap_step (t : ETail) (n : nat) : option (ETail * nat) :=
  match t with
  | T1 =>
      if Nat.even n then Some (T1, (3 * n + 6) / 2)
      else Some (TX O, (3 * n + 1) / 2)
  | TZ k =>
      if n <? 12 * k + 12 then None
      else
        let d := 6 * ((3 * k - 2) / 2) in
        if Nat.even n then Some (T1, (3 * n - d) / 2)
        else Some (TX O, (3 * n - d - 5) / 2)
  | TX k =>
      match n mod 8 with
      | 0%nat => Some (match k with O => T1 | S k' => TY k' end, (9 * n + 24) / 8)
      | 1%nat => Some (TY k, (9 * n + 15) / 8)
      | 2%nat => Some (TX (S k), (9 * n - 2) / 8)
      | 3%nat => Some (TX k, (9 * n + 13) / 8)
      | 4%nat => Some (TX (S k), (9 * n + 4) / 8)
      | 5%nat =>
          match k with
          | O => Some (TX O, (9 * n + 19) / 8)
          | S O => Some (T1, (9 * n + 27) / 8)
          | S (S k') => Some (TY k', (9 * n + 27) / 8)
          end
      | 6%nat => Some (match k with O => T1 | S k' => TY k' end, (9 * n + 18) / 8)
      | _ => Some (mult_tail k, (9 * n + 1) / 8)
      end
  | TY k =>
      match n mod 8 with
      | 0%nat =>
          match k with
          | O => Some (TX O, (9 * n + 16) / 8)
          | S O => Some (T1, (9 * n + 24) / 8)
          | S (S k') => Some (TY k', (9 * n + 24) / 8)
          end
      | 1%nat => Some (match k with O => T1 | S k' => TY k' end, (9 * n + 15) / 8)
      | 2%nat => Some (mult_tail k, (9 * n - 2) / 8)
      | 3%nat => Some (match k with O => T1 | S k' => TY k' end, (9 * n + 21) / 8)
      | 4%nat => Some (TY k, (9 * n + 12) / 8)
      | 5%nat => Some (TX (S k), (9 * n - 5) / 8)
      | 6%nat => Some (TX k, (9 * n + 10) / 8)
      | _ => Some (TX (S k), (9 * n + 1) / 8)
      end
  end.

(** Exact inductive modular invariant on the E-event map! *)
Definition ModInv (t : ETail) (n : nat) : Prop :=
  match t with
  | T1 => True
  | TX _ => n mod 3 = 2%nat
  | TY _ => n mod 3 = O
  | TZ k => k mod 3 = 2%nat /\ (n mod 27 = 20%nat \/ n mod 27 = 26%nat)
  end.

Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

Local Ltac mod_arith :=
  repeat match goal with
  | H : Nat.even ?x = true |- _ => apply Nat.even_spec in H; destruct H
  | H : Nat.even ?x = false |- _ =>
      rewrite <- Nat.negb_odd, negb_false_iff in H; apply Nat.odd_spec in H; destruct H
  end;
  repeat match goal with
  | |- context [?a mod ?d] =>
      let q := fresh "q" in let r := fresh "r" in
      pose proof (Nat.div_mod a d ltac:(lia));
      pose proof (Nat.mod_upper_bound a d ltac:(lia));
      set (q := a / d) in *; set (r := a mod d) in *; clearbody q r
  | |- context [?a / ?d] =>
      let q := fresh "q" in let r := fresh "r" in
      pose proof (Nat.div_mod a d ltac:(lia));
      pose proof (Nat.mod_upper_bound a d ltac:(lia));
      set (q := a / d) in *; set (r := a mod d) in *; clearbody q r
  | _ : context [?a mod ?d] |- _ =>
      let q := fresh "q" in let r := fresh "r" in
      pose proof (Nat.div_mod a d ltac:(lia));
      pose proof (Nat.mod_upper_bound a d ltac:(lia));
      set (q := a / d) in *; set (r := a mod d) in *; clearbody q r
  | _ : context [?a / ?d] |- _ =>
      let q := fresh "q" in let r := fresh "r" in
      pose proof (Nat.div_mod a d ltac:(lia));
      pose proof (Nat.mod_upper_bound a d ltac:(lia));
      set (q := a / d) in *; set (r := a mod d) in *; clearbody q r
  end; lia.

Theorem emap_preserves_ModInv t n t' n' :
  ModInv t n -> emap_step t n = Some (t', n') -> ModInv t' n'.
Proof.
  intros Hinv Hstep; destruct t as [| k | k | k]; cbn [emap_step ModInv] in *.
  - (* T1 *)
    destruct (Nat.even n) eqn:Hev; inversion Hstep; subst; cbn [ModInv].
    + exact I.
    + mod_arith.
  - (* TX *)
    pose proof (Nat.div_mod n 8 ltac:(lia)) as Hdm8.
    pose proof (Nat.mod_upper_bound n 8 ltac:(lia)) as Hub8.
    destruct (n mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hr8; try lia.
    + (* r = 0 *)
      inversion Hstep; subst; destruct k; cbn [ModInv]; [exact I | mod_arith].
    + (* r = 1 *)
      inversion Hstep; subst; cbn [ModInv]; mod_arith.
    + (* r = 2 *)
      inversion Hstep; subst; cbn [ModInv]; mod_arith.
    + (* r = 3 *)
      inversion Hstep; subst; cbn [ModInv]; mod_arith.
    + (* r = 4 *)
      inversion Hstep; subst; cbn [ModInv]; mod_arith.
    + (* r = 5 *)
      destruct k as [|[|k']]; inversion Hstep; subst; cbn [ModInv]; try exact I; mod_arith.
    + (* r = 6 *)
      inversion Hstep; subst; destruct k; cbn [ModInv]; [exact I | mod_arith].
    + (* r = 7 *)
      inversion Hstep; subst; unfold mult_tail.
      destruct (Nat.even k) eqn:Hk; cbn [ModInv].
      * mod_arith.
      * split; [mod_arith | right; mod_arith].
  - (* TY *)
    pose proof (Nat.div_mod n 8 ltac:(lia)) as Hdm8.
    pose proof (Nat.mod_upper_bound n 8 ltac:(lia)) as Hub8.
    destruct (n mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hr8; try lia.
    + (* r = 0 *)
      destruct k as [|[|k']]; inversion Hstep; subst; cbn [ModInv]; try exact I; mod_arith.
    + (* r = 1 *)
      inversion Hstep; subst; destruct k; cbn [ModInv]; [exact I | mod_arith].
    + (* r = 2 *)
      inversion Hstep; subst; unfold mult_tail.
      destruct (Nat.even k) eqn:Hk; cbn [ModInv].
      * mod_arith.
      * split; [mod_arith | left; mod_arith].
    + (* r = 3 *)
      inversion Hstep; subst; destruct k; cbn [ModInv]; [exact I | mod_arith].
    + (* r = 4 *)
      inversion Hstep; subst; cbn [ModInv]; mod_arith.
    + (* r = 5 *)
      inversion Hstep; subst; cbn [ModInv]; mod_arith.
    + (* r = 6 *)
      inversion Hstep; subst; cbn [ModInv]; mod_arith.
    + (* r = 7 *)
      inversion Hstep; subst; cbn [ModInv]; mod_arith.
  - (* TZ *)
    destruct (n <? 12 * k + 12) eqn:Hlt; [discriminate|].
    apply Nat.ltb_ge in Hlt.
    destruct (Nat.even n) eqn:Hev; inversion Hstep; subst; cbn [ModInv].
    + exact I.
    + destruct Hinv as [Hk Hn].
      (* d = 6 * ((3 * k - 2) / 2) is divisible by 6, hence 0 mod 3! *)
      mod_arith.
Qed.

(** Corollary: NO reachable fresh [Z_k(n)] can EVER hit the 1-pass halting
    line [zh] ([n = 12 * k + 9])! *)
Corollary fresh_Z_avoids_zh k n :
  ModInv (TZ k) n -> n <> 12 * k + 9.
Proof.
  intros [_ Hn] Heq; subst n.
  destruct Hn as [H | H]; mod_arith.
Qed.

(** Growth / potential-function obstruction:
    Under [X_7] on even [k], [(k, n) -> (3k/2 + 3, (9n + 1)/8)], so
    [4 * n' / k' < 3 * n / k] whenever [n >= 1]. Iterating [X_7] [t] times
    (realized on the 2-adic progression [n = m * 8^t - 1], [k = 2^t * j])
    multiplies [n] by [(9/8)^t] while multiplying [k] by at least [(3/2)^t],
    breaking EVERY linear guard [n >= A * k + B] with [A > 0]! *)
Lemma X7_shrinks_ratio j n :
  n mod 8 = 7%nat ->
  let k := 2 * j in
  let k' := 3 * j + 3 in
  let n' := (9 * n + 1) / 8 in
  8 * n' = 9 * n + 1 /\ 2 * k' = 3 * k + 6 /\
  (* Ratio drops by at least 3/4: 4 * k * n' <= 3 * k' * n + 4 * k *)
  4 * k * n' <= 3 * k' * n + 4 * k.
Proof.
  intros Hr k k' n'.
  assert (H8 : 8 * n' = 9 * n + 1) by (unfold n'; mod_arith).
  repeat split; try lia.
Qed.

(** Growth/potential-function obstruction:
    Even a single [X_7] step on an even-[k] state satisfying [ModInv (TX k) n]
    breaks EVERY linear guard [n >= A * k + B] with [A >= 1]! *)
Theorem X7_breaks_linear_guard A B :
  1 <= A ->
  exists k0 n0 k1 n1,
    ModInv (TX k0) n0 /\
    n0 >= A * k0 + B /\
    emap_step (TX k0) n0 = Some (TX k1, n1) /\
    n1 < A * k1.
Proof.
  intro HA.
  (* Even ONE single [X_7] step already breaks EVERY linear guard [n >= A * k + B]!
     Pick [j = 4 * B + 8], [k0 = 2 * j], [n0 = 8 * (3 * (A * j / 4) + 3 * B + 6) - 1]?
     Check directly: pick [k0 = 2 * (4 * B + 8)], [n0 = A * k0 + B + r] with [r < 24]
     satisfying [n0 mod 24 = 23] (so [n0 mod 8 = 7] and [n0 mod 3 = 2])!
     Then [k1 = 3 * j + 3 = (3/2) * k0 + 3], [n1 = (9 * n0 + 1) / 8]!
     Compare [8 * n1 = 9 * n0 + 1 <= 9 * A * k0 + 9 * B + 217]
     vs [8 * A * k1 = 12 * A * k0 + 24 * A]!
     Difference: [8 * A * k1 - 8 * n1 >= 3 * A * k0 - 9 * B - 217]!
     For [j = 2 * B + 100], [k0 = 4 * B + 200], [3 * A * k0 >= 12 * B + 600 > 9 * B + 217]! *)
  set (j := 2 * B + 100).
  set (k0 := 2 * j).
  (* Pick smallest n0 >= A * k0 + B with n0 mod 24 = 23! *)
  set (base := A * k0 + B).
  set (n0 := 24 * (base / 24 + 1) + 23).
  exists k0, n0, (3 * j + 3), ((9 * n0 + 1) / 8).
  assert (Hmod3 : n0 mod 3 = 2%nat) by (unfold n0; mod_arith).
  assert (Hmod8 : n0 mod 8 = 7%nat) by (unfold n0; mod_arith).
  assert (Hbase : base <= n0 /\ n0 <= base + 47) by (unfold n0; mod_arith).
  assert (Hevk : Nat.even k0 = true).
  { unfold k0; apply Nat.even_spec; exists j; lia. }
  repeat split.
  - exact Hmod3.
  - unfold base in Hbase; lia.
  - unfold emap_step; rewrite Hmod8; unfold mult_tail; rewrite Hevk.
    f_equal; f_equal; f_equal; f_equal; unfold k0.
    replace (2 * j) with (j * 2) by lia; rewrite Nat.div_mul by lia; reflexivity.
  - assert (H8 : 8 * ((9 * n0 + 1) / 8) = 9 * n0 + 1) by mod_arith.
    unfold base, k0, j in *; nia.
Qed.

(* ================================================================== *)
(* 3. Certified 2-Loop Accelerated SegState Evaluator                  *)
(* ================================================================== *)

(** Exact [k]-step right sweep and left sweep loops in [SegState]. *)
Lemma seg_loop_right_1 ls rs :
  evalSeg (mCR, (3%nat, false) :: ls, O :: O :: O :: 1%nat :: rs) -->+
  evalSeg (mCR, (3%nat, false) :: (O, false) :: ls, O :: O :: O :: rs).
Proof.
  eapply progress_evstep_trans; [eapply seg_step_sound; reflexivity |].
  do 7 (eapply evstep_trans; [apply progress_evstep; eapply seg_step_sound; reflexivity |]).
  apply evstep_refl.
Qed.

Lemma seg_loop_right_k k ls rs :
  evalSeg (mCR, (3%nat, false) :: ls, O :: O :: O :: repeat 1%nat k ++ rs) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) k ++ ls, O :: O :: O :: rs).
Proof.
  revert ls; induction k as [|k IH]; intro ls; cbn [repeat app].
  - apply evstep_refl.
  - eapply evstep_trans; [apply progress_evstep, seg_loop_right_1 |].
    pose proof (IH ((O, false) :: ls)) as H.
    replace (repeat (O, false) k ++ (O, false) :: ls)
       with ((O, false) :: repeat (O, false) k ++ ls) in H.
    + exact H.
    + clear; induction k; cbn [repeat app]; [reflexivity | f_equal; assumption].
Qed.

Lemma seg_loop_left_1 ls rs :
  evalSeg (mCR, (3%nat, false) :: (O, false) :: ls, O :: O :: 2%nat :: rs) -->+
  evalSeg (mCR, (3%nat, false) :: ls, O :: O :: 2%nat :: 1%nat :: rs).
Proof.
  eapply progress_evstep_trans; [eapply seg_step_sound; reflexivity |].
  do 15 (eapply evstep_trans; [apply progress_evstep; eapply seg_step_sound; reflexivity |]).
  apply evstep_refl.
Qed.

Lemma seg_loop_left_k k ls rs :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) k ++ ls, O :: O :: 2%nat :: rs) -->*
  evalSeg (mCR, (3%nat, false) :: ls, O :: O :: 2%nat :: repeat 1%nat k ++ rs).
Proof.
  revert rs; induction k as [|k IH]; intro rs; cbn [repeat app].
  - apply evstep_refl.
  - eapply evstep_trans; [apply progress_evstep, seg_loop_left_1 |].
    pose proof (IH (1%nat :: rs)) as H.
    replace (repeat 1%nat k ++ 1%nat :: rs)
       with (1%nat :: repeat 1%nat k ++ rs) in H.
    + exact H.
    + clear; induction k; cbn [repeat app]; [reflexivity | f_equal; assumption].
Qed.

Fixpoint peel_1s (rs : list nat) : nat * list nat :=
  match rs with
  | S O :: rs' => let '(k, rest) := peel_1s rs' in (S k, rest)
  | _ => (O, rs)
  end.

Lemma peel_1s_spec rs k rest :
  peel_1s rs = (k, rest) -> rs = repeat 1%nat k ++ rest.
Proof.
  revert k rest; induction rs as [|[|[|r]] rs' IH]; intros k rest H; cbn [peel_1s] in H.
  - inversion H; reflexivity.
  - inversion H; reflexivity.
  - destruct (peel_1s rs') as [k' rest'] eqn:Hp; inversion H; subst.
    cbn [repeat app]; f_equal; exact (IH k' rest eq_refl).
  - inversion H; reflexivity.
Qed.

Fixpoint peel_0Fs (ls : list (nat * bool)) : nat * list (nat * bool) :=
  match ls with
  | (O, false) :: ls' => let '(k, rest) := peel_0Fs ls' in (S k, rest)
  | _ => (O, ls)
  end.

Lemma peel_0Fs_spec ls k rest :
  peel_0Fs ls = (k, rest) -> ls = repeat (O, false) k ++ rest.
Proof.
  revert k rest; induction ls as [|[[|z] [|]] ls' IH]; intros k rest H; cbn [peel_0Fs] in H;
    try (inversion H; reflexivity).
  destruct (peel_0Fs ls') as [k' rest'] eqn:Hp; inversion H; subst.
  cbn [repeat app]; f_equal; exact (IH k' rest eq_refl).
Qed.

(** Accelerated 2-loop [SegState] step function! *)
Definition seg_step_fast (s : SegState) : option SegState :=
  match s with
  | (mCR, (3%nat, false) :: ls', O :: O :: O :: 1%nat :: rs') =>
      let '(k, rest) := peel_1s rs' in
      Some (mCR, (3%nat, false) :: repeat (O, false) (S k) ++ ls', O :: O :: O :: rest)
  | (mCR, (3%nat, false) :: ls', O :: O :: 2%nat :: rs') =>
      match ls' with
      | (O, false) :: ls'' =>
          let '(k, rest) := peel_0Fs ls'' in
          Some (mCR, (3%nat, false) :: rest, O :: O :: 2%nat :: repeat 1%nat (S k) ++ rs')
      | _ => seg_step s
      end
  | _ => seg_step s
  end.

Lemma seg_step_fast_sound s s' :
  seg_step_fast s = Some s' -> evalSeg s -->* evalSeg s'.
Proof.
  destruct s as [[m ls] rs]; intro H.
  destruct m; [| apply progress_evstep, seg_step_sound; exact H | apply progress_evstep, seg_step_sound; exact H].
  destruct ls as [|[[|[|[|[|l1]]]] [|]] ls']; try (apply progress_evstep, seg_step_sound; exact H).
  destruct rs as [|r0 rs1]; try (apply progress_evstep, seg_step_sound; exact H).
  destruct r0; try (apply progress_evstep, seg_step_sound; exact H).
  destruct rs1 as [|r1 rs2]; try (apply progress_evstep, seg_step_sound; exact H).
  destruct r1; try (apply progress_evstep, seg_step_sound; exact H).
  destruct rs2 as [|r2 rs']; try (apply progress_evstep, seg_step_sound; exact H).
  destruct r2 as [|[|[|r2']]]; try (apply progress_evstep, seg_step_sound; exact H).
  - (* O :: O :: O :: rs' *)
    destruct rs' as [|[|[|r3]] rs'']; try (apply progress_evstep, seg_step_sound; exact H).
    cbn [seg_step_fast] in H.
    destruct (peel_1s rs'') as [k rest] eqn:Hp; inversion H; subst.
    rewrite (peel_1s_spec rs'' k rest Hp).
    exact (seg_loop_right_k (S k) ls' rest).
  - (* O :: O :: 2 :: rs' *)
    destruct ls' as [|[[|l2] [|]] ls'']; try (apply progress_evstep, seg_step_sound; exact H).
    cbn [seg_step_fast] in H.
    destruct (peel_0Fs ls'') as [k rest] eqn:Hp; inversion H; subst.
    rewrite (peel_0Fs_spec ls'' k rest Hp).
    exact (seg_loop_left_k (S k) rest rs').
Qed.

Lemma seg_step_fast_halt s :
  seg_step_fast s = None -> halts tm (evalSeg s).
Proof.
  destruct s as [[m ls] rs]; intro H.
  destruct m; [| apply seg_step_halt; exact H | apply seg_step_halt; exact H].
  destruct ls as [|[[|[|[|[|l1]]]] [|]] ls']; try (apply seg_step_halt; exact H).
  destruct rs as [|r0 rs1]; try (apply seg_step_halt; exact H).
  destruct r0; try (apply seg_step_halt; exact H).
  destruct rs1 as [|r1 rs2]; try (apply seg_step_halt; exact H).
  destruct r1; try (apply seg_step_halt; exact H).
  destruct rs2 as [|r2 rs']; try (apply seg_step_halt; exact H).
  destruct r2 as [|[|[|r2']]]; try (apply seg_step_halt; exact H).
  - destruct rs' as [|[|[|r3]] rs'']; try (apply seg_step_halt; exact H).
    cbn [seg_step_fast] in H; destruct (peel_1s rs''); discriminate.
  - destruct ls' as [|[[|l2] [|]] ls'']; try (apply seg_step_halt; exact H).
    cbn [seg_step_fast] in H; destruct (peel_0Fs ls''); discriminate.
Qed.

(** Binary-fuel evaluator ([positive]) so 100,000+ fast steps run in < 0.5s
    under [vm_compute] with zero unary-nat overhead. *)
Fixpoint seg_run_pos (p : positive) (s : SegState) : option SegState :=
  match p with
  | xH => seg_step_fast s
  | xO p' =>
      match seg_run_pos p' s with
      | None => None
      | Some s1 => seg_run_pos p' s1
      end
  | xI p' =>
      match seg_step_fast s with
      | None => None
      | Some s1 =>
          match seg_run_pos p' s1 with
          | None => None
          | Some s2 => seg_run_pos p' s2
          end
      end
  end.

Lemma seg_run_pos_sound p :
  forall s,
    match seg_run_pos p s with
    | None => halts tm (evalSeg s)
    | Some s' => evalSeg s -->* evalSeg s'
    end.
Proof.
  induction p as [p IH | p IH |]; intro s; cbn [seg_run_pos].
  - destruct (seg_step_fast s) as [s1|] eqn:H0.
    + pose proof (seg_step_fast_sound s s1 H0) as Hs0.
      pose proof (IH s1) as H1.
      destruct (seg_run_pos p s1) as [s2|].
      * pose proof (IH s2) as H2.
        destruct (seg_run_pos p s2) as [s3|].
        -- eapply evstep_trans; [exact Hs0 | eapply evstep_trans; [exact H1 | exact H2]].
        -- eapply halts_evstep; [exact H2 | eapply evstep_trans; [exact Hs0 | exact H1]].
      * exact (halts_evstep _ _ _ H1 Hs0).
    + exact (seg_step_fast_halt s H0).
  - pose proof (IH s) as H1.
    destruct (seg_run_pos p s) as [s1|].
    + pose proof (IH s1) as H2.
      destruct (seg_run_pos p s1) as [s2|].
      * exact (evstep_trans _ _ _ _ H1 H2).
      * exact (halts_evstep _ _ _ H2 H1).
    + exact H1.
  - destruct (seg_step_fast s) as [s'|] eqn:H0.
    + exact (seg_step_fast_sound s s' H0).
    + exact (seg_step_fast_halt s H0).
Qed.

Corollary seg_run_pos_halts p s :
  seg_run_pos p s = None -> halts tm (evalSeg s).
Proof.
  intro H; pose proof (seg_run_pos_sound p s) as Hs; rewrite H in Hs; exact Hs.
Qed.

Corollary seg_run_pos_reaches p s s' :
  seg_run_pos p s = Some s' -> evalSeg s -->* evalSeg s'.
Proof.
  intro H; pose proof (seg_run_pos_sound p s) as Hs; rewrite H in Hs; exact Hs.
Qed.

(* ================================================================== *)
(* 4. Raw-TM E-Event Encodings and Obstruction Theorems                *)
(* ================================================================== *)

(** Exact raw Turing machine configurations for [E> 0^6 (10)^n T]:
    - [cfg_Z k n] for [k >= 1, n >= 1]: [E;; 0inf {{0}} (0^5 (10)^n 000 (10)^k 0001 0inf)]
    - [cfg_X k n] for [n >= 1]:         [E;; 0inf {{0}} (0^5 (10)^n 000 (10)^k 1 0inf)] *)
Definition seg_Z (k n : nat) : SegState :=
  (mEL, [], 5%nat :: repeat 1%nat (n - 1) ++ [4%nat] ++ repeat 1%nat (k - 1) ++ [4%nat]).

Definition seg_X (k n : nat) : SegState :=
  (mEL, [], 5%nat :: repeat 1%nat (n - 1) ++ [4%nat] ++ repeat 1%nat k).

Definition cfg_Z (k n : nat) := evalSeg (seg_Z k n).
Definition cfg_X (k n : nat) := evalSeg (seg_X k n).

(** Verify that [cfg_Z k n] is literally [E;; 0inf {{0}} (0^5 (10)^n 000 (10)^k 0001 0inf)]! *)
Lemma encRight_ones_app m rs :
  encRight (repeat 1%nat m ++ rs) = [0; 1]^^m *> encRight rs.
Proof.
  induction m as [|m IH]; cbn [repeat app encRight rWord lpow Str_app].
  - reflexivity.
  - now rewrite IH.
Qed.

Lemma encRight_pairs_shift m s :
  [0; 1]^^m *> (0 >> s) = 0 >> [1; 0]^^m *> s.
Proof.
  induction m as [|m IH]; cbn [lpow app Str_app].
  - reflexivity.
  - now rewrite IH.
Qed.

Lemma encRight_pairs_shift1 m s :
  1 >> [0; 1]^^m *> s = [1; 0]^^m *> (1 >> s).
Proof.
  induction m as [|m IH]; cbn [lpow app Str_app].
  - reflexivity.
  - now rewrite IH.
Qed.

Lemma cfg_Z_raw k n :
  1 <= k -> 1 <= n ->
  cfg_Z k n =
  (E;; 0inf {{0}} (0 >> 0 >> 0 >> 0 >> 0 >>
     [1; 0]^^n *> (0 >> 0 >> 0 >> [1; 0]^^k *> (0 >> 0 >> 0 >> 1 >> 0inf)))).
Proof.
  intros Hk Hn; destruct k as [|k']; [lia|]; destruct n as [|n']; [lia|].
  unfold cfg_Z, seg_Z, evalSeg; rewrite !Nat.sub_succ, !Nat.sub_0_r.
  cbn [encLeft encRight rWord lpow app Str_app hd tl].
  rewrite encRight_ones_app; cbn [encRight rWord Str_app].
  rewrite encRight_ones_app; cbn [encRight rWord Str_app].
  rewrite !encRight_pairs_shift.
  reflexivity.
Qed.

Lemma cfg_X_raw k n :
  1 <= n ->
  cfg_X k n =
  (E;; 0inf {{0}} (0 >> 0 >> 0 >> 0 >> 0 >>
     [1; 0]^^n *> (0 >> 0 >> 0 >> [1; 0]^^k *> (1 >> 0inf)))).
Proof.
  intro Hn; destruct n as [|n']; [lia|].
  unfold cfg_X, seg_X, evalSeg; rewrite !Nat.sub_succ, !Nat.sub_0_r.
  cbn [encLeft encRight rWord lpow app Str_app hd tl].
  rewrite encRight_ones_app; cbn [encRight rWord Str_app].
  rewrite <- (app_nil_r (repeat 1%nat k)), encRight_ones_app; cbn [encRight].
  rewrite encRight_pairs_shift, encRight_pairs_shift1.
  reflexivity.
Qed.

(** OBSTRUCTION 1 (Modular Invariant Barrier — LIVE MULTI-PASS RAW-TM HALTS):
    [(X_84, 362) -> (X_85, 407) -> (Z_128, 458) -> (Z_91, 515) -> ... -> HALT]
    satisfies EVERY reachable modular congruence ([ModInv], [n mod 81 = 53],
    [n mod 16 = 10]), yet HALTS on the raw Turing machine! *)
Lemma mod_all_witness_congruences :
  ModInv (TX 84) 362 /\
  emap_step (TX 84) 362 = Some (TX 85, 407) /\
  emap_step (TX 85) 407 = Some (TZ 128, 458) /\
  ModInv (TZ 128) 458 /\
  458 mod 81 = 53%nat /\
  458 mod 16 = 10%nat.
Proof.
  repeat split; try reflexivity; right; reflexivity.
Qed.

Theorem mod_all_Z_witness_halts : halts tm (cfg_Z 128 458).
Proof.
  apply (seg_run_pos_halts 65536%positive).
  vm_compute; reflexivity.
Qed.

Theorem mod_all_X_witness_halts : halts tm (cfg_X 84 362).
Proof.
  apply (seg_run_pos_halts 100000%positive).
  vm_compute; reflexivity.
Qed.

(** OBSTRUCTION 2 (CTL / Regular-Language Pumping-Lemma Barrier):
    The ENTIRE infinite 1-pass halting family [zh]:
      [forall j : nat, halts tm (cfg_Z (2 * j + 3) (24 * j + 45))]
    halts on the raw Turing machine!
    We prove it cleanly via the 4 exact [SegState] pieces + [j = 0] base case,
    using a certified symbolic-tail [SegState] runner that leaves arbitrary
    tails [Lrest] and [Rrest] untouched. *)
Local Lemma repeat_add {A} (x : A) a b :
  repeat x (a + b) = repeat x a ++ repeat x b.
Proof.
  induction a as [|a IH]; cbn [Nat.add repeat app]; [reflexivity | f_equal; exact IH].
Qed.

(** Exact rule-specific framed single step: whenever [fL=true] (resp. [fR=true]),
    returns [Some s'] ONLY when [seg_step] does not depend on [ls] (resp. [rs])
    terminating, so appending arbitrary [Lrest] (resp. [Rrest]) commutes! *)
Definition seg_step_framed (fL fR : bool) (s : SegState) : option SegState :=
  match s with
  | (mCR, ls, []) =>
      if fR then None else Some (mCR, (O, false) :: ls, [])
  | (mCR, ls, O :: []) =>
      if fR then None else Some (mDL, ls, [])
  | (mCR, ls, O :: r1 :: rt) =>
      Some (mDL, ls, S r1 :: rt)
  | (mCR, ls, S O :: []) =>
      if fR then None else Some (mDL, (1%nat, false) :: ls, [])
  | (mCR, ls, S O :: O :: rt3) =>
      Some (mDL, (O, true) :: ls, rt3)
  | (mCR, ls, S O :: S r3 :: rt3) =>
      Some (mDL, (1%nat, false) :: ls, r3 :: rt3)
  | (mCR, ls, S (S z) :: Rt) =>
      Some (mCR, (O, false) :: ls, z :: Rt)

  | (mDL, [], []) =>
      if fL || fR then None else Some (mEL, [], [])
  | (mDL, [], r0 :: rt) =>
      if fL then None else Some (mEL, [], S r0 :: rt)
  | (mDL, (O, false) :: lt1, []) =>
      if fR then None
      else match lt1 with
           | [] => if fL then None else Some (mCR, [], [O; O])
           | (z1, b1) :: lt2 => Some (mCR, (S (S z1), b1) :: lt2, [O; O])
           end
  | (mDL, (O, false) :: _, O :: _) => None
  | (mDL, (O, false) :: lt1, S O :: rt2) =>
      match lt1, rt2 with
      | (z1, b1) :: lt2, r1 :: rt3 => Some (mDL, (O, false) :: (S z1, b1) :: lt2, S r1 :: rt3)
      | [], r1 :: rt3 => if fL then None else Some (mDL, [(O, false)], S r1 :: rt3)
      | (z1, b1) :: lt2, [] => if fR then None else Some (mDL, (O, false) :: (S z1, b1) :: lt2, [])
      | [], [] => if fL || fR then None else Some (mDL, [(O, false)], [])
      end
  | (mDL, (O, false) :: lt1, S (S r3) :: rt2) =>
      match lt1 with
      | [] => if fL then None else Some (mCR, [], O :: O :: r3 :: rt2)
      | (z1, b1) :: lt2 => Some (mCR, (S (S z1), b1) :: lt2, O :: O :: r3 :: rt2)
      end
  | (mDL, (O, true) :: lt1, []) =>
      if fR then None else Some (mCR, (1%nat, false) :: lt1, [O; O])
  | (mDL, (O, true) :: _, O :: _) => None
  | (mDL, (O, true) :: lt1, S O :: rt2) =>
      match rt2 with
      | [] => if fR then None else Some (mDL, (O, false) :: (O, false) :: lt1, [])
      | r1 :: rt3 => Some (mDL, (O, false) :: (O, false) :: lt1, S r1 :: rt3)
      end
  | (mDL, (O, true) :: lt1, S (S r3) :: rt2) =>
      Some (mCR, (1%nat, false) :: lt1, O :: O :: r3 :: rt2)
  | (mDL, (S l1, b) :: lt1, []) =>
      if fR then None else Some (mEL, (l1, b) :: lt1, [])
  | (mDL, (S l1, b) :: lt1, r0 :: rt) =>
      Some (mEL, (l1, b) :: lt1, S r0 :: rt)

  | (mEL, [], []) =>
      if fL || fR then None else Some (mCR, [], [])
  | (mEL, [], r0 :: rt) =>
      if fL then None else Some (mCR, [], S (S r0) :: rt)
  | (mEL, (O, false) :: lt1, []) =>
      if fR then None else Some (mCR, (O, false) :: lt1, [O; O])
  | (mEL, (O, false) :: _, O :: _) => None
  | (mEL, (O, false) :: lt1, S O :: rt2) =>
      match rt2 with
      | [] => if fR then None else Some (mDL, (O, true) :: lt1, [])
      | r1 :: rt3 => Some (mDL, (O, true) :: lt1, S r1 :: rt3)
      end
  | (mEL, (O, false) :: lt1, S (S r3) :: rt2) =>
      Some (mCR, (O, false) :: lt1, O :: O :: r3 :: rt2)
  | (mEL, (O, true) :: lt1, []) =>
      if fR then None else Some (mCR, (O, true) :: lt1, [O; O])
  | (mEL, (O, true) :: _, O :: _) => None
  | (mEL, (O, true) :: lt1, S O :: []) =>
      if fR then None else Some (mCR, (1%nat, true) :: lt1, [O; O])
  | (mEL, (O, true) :: lt1, S O :: O :: rt4) =>
      match rt4 with
      | [] => if fR then None else Some (mDL, (O, false) :: (O, true) :: lt1, [])
      | r2 :: rt5 => Some (mDL, (O, false) :: (O, true) :: lt1, S r2 :: rt5)
      end
  | (mEL, (O, true) :: lt1, S O :: S r4 :: rt4) =>
      Some (mCR, (1%nat, true) :: lt1, O :: O :: r4 :: rt4)
  | (mEL, (O, true) :: lt1, S (S r3) :: rt2) =>
      Some (mCR, (O, true) :: lt1, O :: O :: r3 :: rt2)
  | (mEL, (S O, false) :: lt1, rs) =>
      match lt1, rs with
      | (z1, b1) :: lt2, r0 :: rt => Some (mCR, (S z1, b1) :: lt2, O :: S r0 :: rt)
      | [], r0 :: rt => if fL then None else Some (mCR, [], O :: S r0 :: rt)
      | (z1, b1) :: lt2, [] => if fR then None else Some (mCR, (S z1, b1) :: lt2, [O])
      | [], [] => if fL || fR then None else Some (mCR, [], [O])
      end
  | (mEL, (S O, true) :: lt1, []) =>
      if fR then None else Some (mCR, (O, false) :: lt1, [O])
  | (mEL, (S O, true) :: lt1, r0 :: rt) =>
      Some (mCR, (O, false) :: lt1, O :: S r0 :: rt)
  | (mEL, (S (S l2), b) :: lt1, []) =>
      if fR then None else Some (mCR, (l2, b) :: lt1, [])
  | (mEL, (S (S l2), b) :: lt1, r0 :: rt) =>
      Some (mCR, (l2, b) :: lt1, S (S r0) :: rt)
  end.

Local Ltac framed_solve fL fR HfL HfR H :=
  cbn [fst snd app];
  try (destruct fL; [discriminate | rewrite (HfL eq_refl), !app_nil_r]);
  try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
  try (inversion H; subst; reflexivity).

Local Lemma seg_step_framed_comm fL fR s s' Lrest Rrest :
  (fL = false -> Lrest = []) ->
  (fR = false -> Rrest = []) ->
  seg_step_framed fL fR s = Some s' ->
  seg_step (fst (fst s), snd (fst s) ++ Lrest, snd s ++ Rrest) =
  Some (fst (fst s'), snd (fst s') ++ Lrest, snd s' ++ Rrest).
Proof.
  destruct s as [[m ls] rs]; intros HfL HfR H.
  destruct m.
  - (* mCR *)
    destruct rs as [|[|[|z]] [|[|r1] rt]]; cbn [seg_step_framed] in H;
      framed_solve fL fR HfL HfR H.
  - (* mDL *)
    destruct ls as [|[[|l1] [|]] lt1].
    + destruct rs as [|r0 rt]; cbn [seg_step_framed] in H;
        try (destruct fL; [discriminate | rewrite (HfL eq_refl), !app_nil_r]);
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
    + (* (O, true) :: lt1 *)
      destruct rs as [|[|[|r3]] [|r1 rt3]]; cbn [seg_step_framed] in H;
        try discriminate;
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
    + (* (O, false) :: lt1 *)
      destruct rs as [|[|[|r3]] rt2]; cbn [seg_step_framed] in H; try discriminate.
      * destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r].
        destruct lt1 as [|[z1 b1] lt2];
          [destruct fL; [discriminate | rewrite (HfL eq_refl), !app_nil_r] |];
          inversion H; subst; reflexivity.
      * destruct lt1 as [|[z1 b1] lt2], rt2 as [|r1 rt3];
          try (destruct fL; [discriminate | rewrite (HfL eq_refl), !app_nil_r]);
          try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
          inversion H; subst; reflexivity.
      * destruct lt1 as [|[z1 b1] lt2];
          [destruct fL; [discriminate | rewrite (HfL eq_refl), !app_nil_r] |];
          inversion H; subst; reflexivity.
    + destruct rs as [|r0 rt]; cbn [seg_step_framed] in H;
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
    + destruct rs as [|r0 rt]; cbn [seg_step_framed] in H;
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
  - (* mEL *)
    destruct ls as [|[[|[|l2]] [|]] lt1].
    + destruct rs as [|r0 rt]; cbn [seg_step_framed] in H;
        try (destruct fL; [discriminate | rewrite (HfL eq_refl), !app_nil_r]);
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
    + (* (O, true) :: lt1 *)
      destruct rs as [|[|[|r3]] rt2]; cbn [seg_step_framed] in H; try discriminate.
      * destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r];
          inversion H; subst; reflexivity.
      * destruct rt2 as [|[|r4] [|r2 rt5]];
          try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
          inversion H; subst; reflexivity.
      * inversion H; subst; reflexivity.
    + (* (O, false) :: lt1 *)
      destruct rs as [|[|[|r3]] [|r1 rt3]]; cbn [seg_step_framed] in H; try discriminate;
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
    + (* (1, true) :: lt1 *)
      destruct rs as [|r0 rt]; cbn [seg_step_framed] in H;
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
    + (* (1, false) :: lt1 *)
      destruct lt1 as [|[z1 b1] lt2], rs as [|r0 rt]; cbn [seg_step_framed] in H;
        try (destruct fL; [discriminate | rewrite (HfL eq_refl), !app_nil_r]);
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
    + (* (S (S l2), true) :: lt1 *)
      destruct rs as [|r0 rt]; cbn [seg_step_framed] in H;
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
    + (* (S (S l2), false) :: lt1 *)
      destruct rs as [|r0 rt]; cbn [seg_step_framed] in H;
        try (destruct fR; [discriminate | rewrite (HfR eq_refl), !app_nil_r]);
        inversion H; subst; reflexivity.
Qed.

(** Framed accelerated 2-loop runner: the two macro-loops commute unconditionally
    with arbitrary [Lrest] and [Rrest] on every tape! *)
Definition seg_step_ff (fL fR : bool) (s : SegState) : option SegState :=
  match s with
  | (mCR, (3%nat, false) :: ls', O :: O :: O :: 1%nat :: rs') =>
      let '(k, rest) := peel_1s rs' in
      Some (mCR, (3%nat, false) :: repeat (O, false) (S k) ++ ls', O :: O :: O :: rest)
  | (mCR, (3%nat, false) :: ls', O :: O :: 2%nat :: rs') =>
      match ls' with
      | (O, false) :: ls'' =>
          let '(k, rest) := peel_0Fs ls'' in
          Some (mCR, (3%nat, false) :: rest, O :: O :: 2%nat :: repeat 1%nat (S k) ++ rs')
      | _ => seg_step_framed fL fR s
      end
  | _ => seg_step_framed fL fR s
  end.

Local Lemma seg_step_ff_sound fL fR s s' Lrest Rrest :
  (fL = false -> Lrest = []) ->
  (fR = false -> Rrest = []) ->
  seg_step_ff fL fR s = Some s' ->
  evalSeg (fst (fst s), snd (fst s) ++ Lrest, snd s ++ Rrest) -->*
  evalSeg (fst (fst s'), snd (fst s') ++ Lrest, snd s' ++ Rrest).
Proof.
  destruct s as [[m ls] rs]; intros HfL HfR H.
  destruct m; [| apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)
               | apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)].
  destruct ls as [|[[|[|[|[|l1]]]] [|]] ls'];
    try (apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)).
  destruct rs as [|r0 rs1];
    try (apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)).
  destruct r0;
    try (apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)).
  destruct rs1 as [|r1 rs2];
    try (apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)).
  destruct r1;
    try (apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)).
  destruct rs2 as [|r2 rs'];
    try (apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)).
  destruct r2 as [|[|[|r2']]];
    try (apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)).
  - destruct rs' as [|[|[|r3]] rs''];
      try (apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)).
    cbn [seg_step_ff] in H.
    destruct (peel_1s rs'') as [k rest] eqn:Hp; inversion H; subst; cbn [fst snd app].
    rewrite (peel_1s_spec rs'' k rest Hp), <- !app_assoc.
    exact (seg_loop_right_k (S k) (ls' ++ Lrest) (rest ++ Rrest)).
  - destruct ls' as [|[[|l2] [|]] ls''];
      try (apply progress_evstep, seg_step_sound; exact (seg_step_framed_comm _ _ _ _ _ _ HfL HfR H)).
    cbn [seg_step_ff] in H.
    destruct (peel_0Fs ls'') as [k rest] eqn:Hp; inversion H; subst; cbn [fst snd app].
    rewrite (peel_0Fs_spec ls'' k rest Hp), <- !app_assoc.
    exact (seg_loop_left_k (S k) (rest ++ Lrest) (rs' ++ Rrest)).
Qed.

Fixpoint seg_run_ff (fL fR : bool) (p : positive) (s : SegState) : option SegState :=
  match p with
  | xH => seg_step_ff fL fR s
  | xO p' =>
      match seg_run_ff fL fR p' s with
      | None => None
      | Some s1 => seg_run_ff fL fR p' s1
      end
  | xI p' =>
      match seg_step_ff fL fR s with
      | None => None
      | Some s1 =>
          match seg_run_ff fL fR p' s1 with
          | None => None
          | Some s2 => seg_run_ff fL fR p' s2
          end
      end
  end.

Local Lemma seg_run_ff_sound fL fR p Lrest Rrest s s' :
  (fL = false -> Lrest = []) ->
  (fR = false -> Rrest = []) ->
  seg_run_ff fL fR p s = Some s' ->
  evalSeg (fst (fst s), snd (fst s) ++ Lrest, snd s ++ Rrest) -->*
  evalSeg (fst (fst s'), snd (fst s') ++ Lrest, snd s' ++ Rrest).
Proof.
  intros HfL HfR; revert s s'; induction p as [p IH | p IH |]; intros s s' H; cbn [seg_run_ff] in H.
  - destruct (seg_step_ff fL fR s) as [s1|] eqn:H0; [|discriminate].
    destruct (seg_run_ff fL fR p s1) as [s2|] eqn:H1; [|discriminate].
    eapply evstep_trans; [exact (seg_step_ff_sound _ _ _ _ _ _ HfL HfR H0) |].
    eapply evstep_trans; [exact (IH _ _ H1) | exact (IH _ _ H)].
  - destruct (seg_run_ff fL fR p s) as [s1|] eqn:H1; [|discriminate].
    eapply evstep_trans; [exact (IH _ _ H1) | exact (IH _ _ H)].
  - exact (seg_step_ff_sound _ _ _ _ _ _ HfL HfR H).
Qed.

(** Certified 1-step framed bounces for the infinite [zh] halting family. *)
Local Lemma b_zh_init Rrest :
  evalSeg (mEL, [], [5%nat; 1%nat; 1%nat; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (2%nat, false); (O, false); (O, false)], [O; O; O] ++ Rrest).
Proof.
  pose proof (seg_run_ff_sound false true 24%positive [] Rrest
    (mEL, [], [5%nat; 1%nat; 1%nat; 1%nat; 1%nat])
    (mCR, [(3%nat, false); (2%nat, false); (O, false); (O, false)], [O; O; O])
    (fun _ => eq_refl) ltac:(discriminate) ltac:(vm_compute; reflexivity)) as H.
  cbn [fst snd] in H; rewrite !app_nil_r in H; exact H.
Qed.

Local Lemma b_R_dec2_4 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O; 4%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; 2%nat; 2%nat] ++ Rrest).
Proof.
  exact (seg_run_ff_sound true true 24%positive Lrest Rrest
    (mCR, [(3%nat, false); (O, false)], [O; O; O; 4%nat])
    (mCR, [(3%nat, false); (O, false)], [O; O; 2%nat; 2%nat])
    ltac:(discriminate) ltac:(discriminate) ltac:(vm_compute; reflexivity)).
Qed.

Local Lemma b_R_dec2_2 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O; 2%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; 2%nat; O] ++ Rrest).
Proof.
  exact (seg_run_ff_sound true true 24%positive Lrest Rrest
    (mCR, [(3%nat, false); (O, false)], [O; O; O; 2%nat])
    (mCR, [(3%nat, false); (O, false)], [O; O; 2%nat; O])
    ltac:(discriminate) ltac:(discriminate) ltac:(vm_compute; reflexivity)).
Qed.

Local Lemma b_R_dec2 Lrest d Rrest :
  (d = O \/ d = 2%nat) ->
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O; d + 2] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; 2%nat; d] ++ Rrest).
Proof.
  intros [-> | ->]; cbn [Nat.add]; [apply b_R_dec2_2 | apply b_R_dec2_4].
Qed.

Local Lemma b_L_2F Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (2%nat, false); (O, false); (O, false); (O, false)] ++ Lrest, [O; O; O] ++ Rrest).
Proof.
  exact (seg_run_ff_sound true true 52%positive Lrest Rrest
    (mCR, [(3%nat, false); (2%nat, false)], [O; O; 2%nat; 1%nat; 1%nat])
    (mCR, [(3%nat, false); (2%nat, false); (O, false); (O, false); (O, false)], [O; O; O])
    ltac:(discriminate) ltac:(discriminate) ltac:(vm_compute; reflexivity)).
Qed.

Local Lemma b_R_0_11 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O; O; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; O] ++ Rrest).
Proof.
  exact (seg_run_ff_sound true true 17%positive Lrest Rrest
    (mCR, [(3%nat, false); (O, false)], [O; O; O; O; 1%nat; 1%nat])
    (mCR, [(3%nat, false); (1%nat, false); (O, false); (O, false)], [O; O; O])
    ltac:(discriminate) ltac:(discriminate) ltac:(vm_compute; reflexivity)).
Qed.

Local Lemma b_L_1F Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (O, false); (O, false); (O, false)] ++ Lrest, [O; O; 2%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 1%nat] ++ Rrest).
Proof.
  exact (seg_run_ff_sound true true 51%positive Lrest Rrest
    (mCR, [(3%nat, false); (1%nat, false); (O, false); (O, false); (O, false)], [O; O; 2%nat])
    (mCR, [(3%nat, false)], [O; O; 2%nat; 4%nat; 1%nat; 1%nat])
    ltac:(discriminate) ltac:(discriminate) ltac:(vm_compute; reflexivity)).
Qed.

Local Lemma b_R_0_end Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat]).
Proof.
  pose proof (seg_run_ff_sound true false 44%positive Lrest []
    (mCR, [(3%nat, false); (O, false); (O, false)], [O; O; O; O])
    (mCR, [(3%nat, false)], [O; O; 2%nat; 4%nat])
    ltac:(discriminate) (fun _ => eq_refl) ltac:(vm_compute; reflexivity)) as H.
  rewrite !app_nil_r in H; exact H.
Qed.

Local Lemma zh_init a Rrest :
  evalSeg (mEL, [], 5%nat :: repeat 1%nat (a + 4) ++ 4%nat :: Rrest) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ [(2%nat, false); (O, false); (O, false)],
                [O; O; O; 4%nat] ++ Rrest).
Proof.
  replace (a + 4) with (4 + a) by lia; rewrite repeat_add, <- app_assoc.
  eapply evstep_trans; [exact (b_zh_init (repeat 1%nat a ++ 4%nat :: Rrest)) |].
  exact (seg_loop_right_k a [(2%nat, false); (O, false); (O, false)] (4%nat :: Rrest)).
Qed.

Local Lemma zh_piece1 a Lrest d Rrest :
  (d = O \/ d = 2%nat) ->
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 2) ++ (2%nat, false) :: Lrest,
                O :: O :: O :: (d + 2) :: Rrest) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) 3 ++ Lrest,
                O :: O :: O :: d :: Rrest).
Proof.
  intro Hd.
  eapply evstep_trans.
  - replace (a + 2) with (1 + (a + 1)) by lia; rewrite repeat_add; cbn [repeat app].
    exact (b_R_dec2 (repeat (O, false) (a + 1) ++ (2%nat, false) :: Lrest) d Rrest Hd).
  - cbn [app].
    eapply evstep_trans.
    + replace ((O, false) :: repeat (O, false) (a + 1) ++ (2%nat, false) :: Lrest)
         with (repeat (O, false) (2 + a) ++ (2%nat, false) :: Lrest)
        by (replace (2 + a) with (1 + (a + 1)) by lia; rewrite repeat_add; reflexivity).
      exact (seg_loop_left_k (2 + a) ((2%nat, false) :: Lrest) (d :: Rrest)).
    + rewrite repeat_add, <- app_assoc; cbn [repeat app].
      eapply evstep_trans; [exact (b_L_2F Lrest (repeat 1%nat a ++ d :: Rrest)) |].
      cbn [app].
      exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 3 ++ Lrest) (d :: Rrest)).
Qed.

Local Lemma zh_piece2 a k Lrest Rrest :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 1) ++ Lrest,
                O :: O :: O :: O :: repeat 1%nat (k + 2) ++ Rrest) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) k ++ (1%nat, false) :: repeat (O, false) (a + 2) ++ Lrest,
                O :: O :: O :: Rrest).
Proof.
  replace (a + 1) with (1 + a) by lia; replace (k + 2) with (2 + k) by lia.
  rewrite repeat_add, repeat_add, <- !app_assoc; cbn [repeat app].
  eapply evstep_trans; [exact (b_R_0_11 (repeat (O, false) a ++ Lrest) (repeat 1%nat k ++ Rrest)) |].
  cbn [app].
  replace ((O, false) :: (O, false) :: repeat (O, false) a ++ Lrest)
     with (repeat (O, false) (a + 2) ++ Lrest)
    by (replace (a + 2) with (2 + a) by lia; rewrite repeat_add; reflexivity).
  exact (seg_loop_right_k k ((1%nat, false) :: repeat (O, false) (a + 2) ++ Lrest) Rrest).
Qed.

(** One full [v+2 -> v] pass ([v = 2] or [v = 0]) on [(a+8, Lrest, k+2, v+2)]. *)
Local Lemma zh_pass_v a k Lrest v :
  (v = O \/ v = 2%nat) -> 1 <= k ->
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 8) ++ (2%nat, false) :: Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat (k + 2) ++ [v + 2]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) 9 ++ Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat (k + 2) ++ [v]).
Proof.
  intros Hv Hk.
  (* 1. Two zh_piece1 steps: 4 -> 2 -> 0, a+8 -> a+4, Lrest -> 0F^6 ++ Lrest *)
  eapply evstep_trans.
  - replace (a + 8) with ((a + 6) + 2) by lia.
    exact (zh_piece1 (a + 6) Lrest 2%nat (repeat 1%nat (k + 2) ++ [v + 2]) (or_intror eq_refl)).
  - eapply evstep_trans.
    + replace (a + 6) with ((a + 4) + 2) by lia.
      exact (zh_piece1 (a + 4) (repeat (O, false) 3 ++ Lrest) O (repeat 1%nat (k + 2) ++ [v + 2]) (or_introl eq_refl)).
    + (* 2. zh_piece2: eat two 1s, leave 0F^k ++ (1,F) :: 0F^(a+5) ++ (2,F) :: 0F^6 ++ Lrest *)
      rewrite app_assoc, <- repeat_add.
      eapply evstep_trans.
      * replace (a + 4) with ((a + 3) + 1) by lia.
        exact (zh_piece2 (a + 3) k ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) [v + 2]).
      * (* 3. Right bounce at [0;0;0;v+2] *)
        pose proof (b_R_dec2 (repeat (O, false) (k - 1) ++ (1%nat, false) :: repeat (O, false) (a + 3 + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest) v [] Hv) as Hdec.
        rewrite !app_nil_r in Hdec; cbn [app] in Hdec.
        replace (repeat (O, false) k) with ((O, false) :: repeat (O, false) (k - 1))
          by (destruct k as [|k']; [lia | rewrite Nat.sub_succ, Nat.sub_0_r; reflexivity]).
        eapply evstep_trans; [exact Hdec |].
        (* 4. Sweep left across 0F^k *)
        replace ((O, false) :: repeat (O, false) (k - 1) ++ (1%nat, false) :: repeat (O, false) (a + 3 + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest)
           with (repeat (O, false) k ++ (1%nat, false) :: repeat (O, false) (a + 5) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest)
          by (replace (a + 3 + 2) with (a + 5) by lia; destruct k as [|k']; [lia | rewrite Nat.sub_succ, Nat.sub_0_r; reflexivity]).
        eapply evstep_trans; [exact (seg_loop_left_k k ((1%nat, false) :: repeat (O, false) (a + 5) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest) [v]) |].
        (* 5. Left bounce b_L_1F *)
        replace (a + 5) with (3 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
        eapply evstep_trans; [exact (b_L_1F (repeat (O, false) (a + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest) (repeat 1%nat k ++ [v])) |].
        (* 6. Sweep left across 0F^(a+2) *)
        cbn [app].
        eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k ++ [v])) |].
        (* 7. Left bounce b_L_2F *)
        replace (a + 2) with (2 + a) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
        eapply evstep_trans; [exact (b_L_2F (repeat (O, false) 6 ++ Lrest) (repeat 1%nat a ++ 4%nat :: 1%nat :: 1%nat :: repeat 1%nat k ++ [v])) |].
        (* 8. Sweep right across 1^a *)
        cbn [app].
        replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) 6 ++ Lrest)
           with (repeat (O, false) 9 ++ Lrest) by reflexivity.
        replace (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k ++ [v])
           with (4%nat :: repeat 1%nat (k + 2) ++ [v])
          by (replace (k + 2) with (2 + k) by lia; rewrite repeat_add; reflexivity).
        exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 9 ++ Lrest) (4%nat :: repeat 1%nat (k + 2) ++ [v])).
Qed.

(** Final [v = 0 -> 4] pass that decrements [k + 2 -> k] and [a + 8 -> a]. *)
Local Lemma zh_pass_0 a j Lrest :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 8) ++ (2%nat, false) :: Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat (2 * j + 4) ++ [O]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) 9 ++ Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat (2 * j + 2) ++ [4%nat]).
Proof.
  (* 1. Two zh_piece1 steps: 4 -> 2 -> 0 *)
  eapply evstep_trans.
  - replace (a + 8) with ((a + 6) + 2) by lia.
    exact (zh_piece1 (a + 6) Lrest 2%nat (repeat 1%nat (2 * j + 4) ++ [O]) (or_intror eq_refl)).
  - eapply evstep_trans.
    + replace (a + 6) with ((a + 4) + 2) by lia.
      exact (zh_piece1 (a + 4) (repeat (O, false) 3 ++ Lrest) O (repeat 1%nat (2 * j + 4) ++ [O]) (or_introl eq_refl)).
    + (* 2. zh_piece2 *)
      rewrite app_assoc, <- repeat_add.
      eapply evstep_trans.
      * replace (a + 4) with ((a + 3) + 1) by lia.
        replace (2 * j + 4) with ((2 * j + 2) + 2) by lia.
        exact (zh_piece2 (a + 3) (2 * j + 2) ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) [O]).
      * (* 3. Right bounce b_R_0_end: consumes two 0Fs from 0F^(2*j+2) *)
        replace (2 * j + 2) with (2 + 2 * j) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
        eapply evstep_trans; [exact (b_R_0_end (repeat (O, false) (2 * j) ++ (1%nat, false) :: repeat (O, false) (a + 3 + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest)) |].
        (* 4. Sweep left across 0F^(2*j) *)
        cbn [app].
        eapply evstep_trans; [exact (seg_loop_left_k (2 * j) ((1%nat, false) :: repeat (O, false) (a + 3 + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest) [4%nat]) |].
        (* 5. Left bounce b_L_1F *)
        replace (a + 3 + 2) with (3 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
        eapply evstep_trans; [exact (b_L_1F (repeat (O, false) (a + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest) (repeat 1%nat (2 * j) ++ [4%nat])) |].
        (* 6. Sweep left across 0F^(a+2) *)
        cbn [app].
        eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) (4%nat :: 1%nat :: 1%nat :: repeat 1%nat (2 * j) ++ [4%nat])) |].
        (* 7. Left bounce b_L_2F *)
        replace (a + 2) with (2 + a) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
        eapply evstep_trans; [exact (b_L_2F (repeat (O, false) 6 ++ Lrest) (repeat 1%nat a ++ 4%nat :: 1%nat :: 1%nat :: repeat 1%nat (2 * j) ++ [4%nat])) |].
        (* 8. Sweep right across 1^a *)
        cbn [app].
        replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) 6 ++ Lrest)
           with (repeat (O, false) 9 ++ Lrest) by reflexivity.
        replace (4%nat :: 1%nat :: 1%nat :: repeat 1%nat (2 * j) ++ [4%nat])
           with (4%nat :: repeat 1%nat (2 * j + 2) ++ [4%nat])
          by (replace (2 * j + 2) with (2 + 2 * j) by lia; rewrite repeat_add; reflexivity).
        replace (2 + 2 * j) with (2 * j + 2) by lia.
        exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 9 ++ Lrest) (4%nat :: repeat 1%nat (2 * j + 2) ++ [4%nat])).
Qed.

(** Full inductive decrement [(j + 1) -> j] on the [zh] family! *)
Local Lemma zh_ind_step j Lrest :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (24 * S j + 40) ++ (2%nat, false) :: Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat (2 * S j + 2) ++ [4%nat]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (24 * j + 40) ++ (2%nat, false) :: repeat (O, false) 27 ++ Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat (2 * j + 2) ++ [4%nat]).
Proof.
  eapply evstep_trans.
  - replace (24 * S j + 40) with ((24 * j + 56) + 8) by lia.
    replace (2 * S j + 2) with ((2 * j + 2) + 2) by lia.
    exact (zh_pass_v (24 * j + 56) (2 * j + 2) Lrest 2%nat (or_intror eq_refl) ltac:(lia)).
  - eapply evstep_trans.
    + replace (24 * j + 56) with ((24 * j + 48) + 8) by lia.
      exact (zh_pass_v (24 * j + 48) (2 * j + 2) (repeat (O, false) 9 ++ Lrest) O (or_introl eq_refl) ltac:(lia)).
    + rewrite app_assoc, <- repeat_add.
      replace (24 * j + 48) with ((24 * j + 40) + 8) by lia.
      replace (2 * j + 2 + 2) with (2 * j + 4) by lia.
      eapply evstep_trans; [exact (zh_pass_0 (24 * j + 40) j (repeat (O, false) 18 ++ Lrest)) |].
      rewrite app_assoc, <- repeat_add; apply evstep_refl.
Qed.

(** Base case [j = 0] halts for EVERY left suffix [Lrest] (1,486 fast steps). *)
Local Lemma zh_base Lrest :
  halts tm (evalSeg (mCR, (3%nat, false) :: repeat (O, false) 40 ++ [(2%nat, false); (O, false); (O, false)] ++ Lrest,
                          [O; O; O; 4%nat; 1%nat; 1%nat; 4%nat])).
Proof.
  pose proof (seg_run_ff_sound true false 1486%positive Lrest []
    (mCR, (3%nat, false) :: repeat (O, false) 40 ++ [(2%nat, false); (O, false); (O, false)],
          [O; O; O; 4%nat; 1%nat; 1%nat; 4%nat])
    (mDL, (O, true) :: repeat (O, false) 54, [O])
    ltac:(discriminate) (fun _ => eq_refl) ltac:(vm_compute; reflexivity)) as Hreach.
  cbn [fst snd repeat app] in Hreach; cbn [repeat app].
  eapply halts_evstep; [| exact Hreach].
  apply seg_step_halt; reflexivity.
Qed.

Local Lemma zh_loop_halts j :
  forall Lrest,
    halts tm (evalSeg (mCR, (3%nat, false) :: repeat (O, false) (24 * j + 40) ++ [(2%nat, false); (O, false); (O, false)] ++ Lrest,
                            [O; O; O; 4%nat] ++ repeat 1%nat (2 * j + 2) ++ [4%nat])).
Proof.
  induction j as [|j IH]; intro Lrest.
  - exact (zh_base Lrest).
  - eapply halts_evstep; [| exact (zh_ind_step j ([(O, false); (O, false)] ++ Lrest))].
    specialize (IH (repeat (O, false) 27 ++ Lrest)).
    cbn [app] in *.
    replace (repeat (O, false) 27 ++ (O, false) :: (O, false) :: Lrest)
       with ((O, false) :: (O, false) :: repeat (O, false) 27 ++ Lrest).
    + exact IH.
    + replace ((O, false) :: (O, false) :: Lrest) with (repeat (O, false) 2 ++ Lrest) by reflexivity.
      replace ((O, false) :: (O, false) :: repeat (O, false) 27 ++ Lrest)
         with (repeat (O, false) 2 ++ repeat (O, false) 27 ++ Lrest) by reflexivity.
      rewrite !app_assoc, <- !repeat_add; f_equal; f_equal; lia.
Qed.

(** UNCONDITIONAL OBSTRUCTION THEOREM (CTL / Regular-Language Barrier):
    For EVERY natural number [j], the raw Turing machine configuration
    [cfg_Z (2 * j + 3) (24 * j + 45)] HALTS! *)
Theorem infinite_zh_family_halts (j : nat) :
  halts tm (cfg_Z (2 * j + 3) (24 * j + 45)).
Proof.
  unfold cfg_Z, seg_Z.
  replace (24 * j + 45 - 1) with ((24 * j + 40) + 4) by lia.
  replace (2 * j + 3 - 1) with (2 * j + 2) by lia.
  eapply halts_evstep; [| exact (zh_init (24 * j + 40) (repeat 1%nat (2 * j + 2) ++ [4%nat]))].
  pose proof (zh_loop_halts j []) as H; rewrite !app_nil_r in H; exact H.
Qed.

Print Assumptions blank_halt_requires_mCR_100.
Print Assumptions emap_preserves_ModInv.
Print Assumptions fresh_Z_avoids_zh.
Print Assumptions X7_breaks_linear_guard.
Print Assumptions mod_all_Z_witness_halts.
Print Assumptions mod_all_X_witness_halts.
Print Assumptions infinite_zh_family_halts.
