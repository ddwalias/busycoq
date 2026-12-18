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
         raw Turing machine (6,620,238 raw steps from [(Z_128, 458)]).
    5. Exact autonomous W-map collapse ([W_step_equiv_emap], [W_step_badZ_iff]):
       under [ModInv], [W(X_k, n) = 3*n + 1] and [W(Y_k, n) = 3*n] collapse all
       16 [TX]/[TY] branches into one autonomous [W]-iteration, plus the 3-adic
       refinement [emap_preserves_ModInv3] / [T1_entry_W0_mod27] ([T1] has
       [n mod 3 = 0] and every [T1 -> X_0] entry satisfies [W_0 mod 27 = 16]).
    6. Closed safe basin and conditional [emap_step] reduction
       ([basin_closed_under_W_safety], [universal_W_safety_implies_emap_never_badZ]):
       universal phase safety on [W_step] closes the basin [B] entered at pass 7.
    7. Unconditional power-saving almost-all theorem ([surv_residues_bound],
       [badZ_power_saving_list], [badZ_power_saving_horizon]): a 4-state
       [k mod 4] supermartingale ([Phi4 = (213, 191, 217, 191)]) + exact affine
       bijection mod [8^L] proves that bad-[Z] starts in [0..M] satisfy
       [1528^L * count <= 37 * M * 1433^L] ([O(M^(1 - delta))],
       [delta = log_8(1528/1433) ~ 0.03087], 99.46% of the 2-adic ceiling).
    8. Complete raw-TM soundness of [emap_step] on all safe-basin-scale states
       ([emap_step_sound]), blank-tape reachability of [(T1, 39)]
       ([blank_reaches_cfg_1_39]), and the direct end-to-end raw-TM conditional
       non-halting theorem [universal_W_safety_implies_nonhalting]:
       [Universal_W_Phase_Safety -> ~ halts tm c0].
    9. Nonlinear Lyapunov invariant ([W_lyapunov_monotone]: [(W-7)^7 / (k+6)^2]
       is monotonically non-decreasing on every [W_step] branch) and the
       unconditional Büchi-arithmetic / base-2 automatic invariant barrier
       ([no_base2_dfa_invariant]): NO finite-state synchronous base-2 DFA
       (hence NO formula in [FO(N, +, V_2)], combining Presburger linear
       inequalities, arbitrary modular congruences, and exact 2-adic
       valuations) can prove [Universal_W_Phase_Safety].
   10. Infinite 2-pass [ModInv]- and mod-729-valid halting family on raw [tm]
       ([infinite_mod_all_Z_family_halts], [infinite_mod_all_X_family_halts]):
       for EVERY [m : nat], [cfg_X (204*m+95) (1536*m+719)] steps in 1 pass to
       [cfg_Z (306*m+143) (1728*m+809)] and HALTS in 2 passes (with [m = 81*r]
       preserving [(k mod 9, W mod 729) = (5, 700)] inside the exact refined
       3-adic attractor). *)

From BusyCoq Require Import Individual62.
From Coq Require Import Lia PeanoNat Wf_nat PArith String List Bool Permutation.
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

Local Arguments Nat.pow _ _ : simpl never.

(* ================================================================== *)
(* 5. Exact Autonomous W-Map Collapse & 3-Adic T1 Refinement           *)
(* ================================================================== *)

Inductive WOutcome : Type :=
  | WCont (W' k' : nat)
  | WExit1 (n' : nat)
  | WExitZ (k' n' : nat).

Definition W_of (t : ETail) (n : nat) : nat :=
  match t with
  | TX _ => 3 * n + 1
  | TY _ => 3 * n
  | _ => O
  end.

Definition decode_W (W k : nat) : ETail * nat :=
  match W mod 9 with
  | 7%nat => (TX k, (W - 1) / 3)
  | _ => (TY k, W / 3)
  end.

Definition decode_WOutcome (o : WOutcome) : ETail * nat :=
  match o with
  | WCont W' k' => decode_W W' k'
  | WExit1 n' => (T1, n')
  | WExitZ k' n' => (TZ k', n')
  end.

Definition W_b (s k : nat) : nat :=
  match s with
  | 0%nat => match k with O => 7%nat | _ => 9%nat end
  | 1%nat | 3%nat | 4%nat => 9%nat
  | _ => 7%nat
  end.

Definition W_d_plus7 (s k : nat) : nat :=
  8 * W_b s k + 7 - 9 * s.

Definition W_step (W k : nat) : WOutcome :=
  match W mod 8 with
  | 0%nat =>
      match k with
      | O => WCont (9 * (W / 8) + 7) O
      | S O => WExit1 (3 * (W / 8) + 3)
      | S (S k') => WCont (9 * (W / 8) + 9) k'
      end
  | 1%nat | 3%nat =>
      match k with
      | O => WExit1 (3 * (W / 8) + 3)
      | S k' => WCont (9 * (W / 8) + 9) k'
      end
  | 2%nat => WCont (9 * (W / 8) + 7) k
  | 4%nat => WCont (9 * (W / 8) + 9) k
  | 5%nat | 7%nat => WCont (9 * (W / 8) + 7) (S k)
  | _ (* 6 *) =>
      if Nat.even k then WCont (9 * (W / 8) + 7) (3 * (k / 2) + 3)
      else WExitZ ((3 * k + 1) / 2) (3 * (W / 8) + 2)
  end.

Local Lemma decode_W_9q7 q k :
  decode_W (9 * q + 7) k = (TX k, 3 * q + 2).
Proof.
  unfold decode_W.
  replace ((9 * q + 7) mod 9) with 7%nat by mod_arith.
  f_equal; mod_arith.
Qed.

Local Lemma decode_W_9q9 q k :
  decode_W (9 * q + 9) k = (TY k, 3 * q + 3).
Proof.
  unfold decode_W.
  replace ((9 * q + 9) mod 9) with O by mod_arith.
  f_equal; mod_arith.
Qed.

(** UNCONDITIONAL THEOREM: Exact equivalence of the collapsed autonomous
    [W_step] with [emap_step] on ALL 16 ModInv-valid [(TX k, n)] and
    [(TY k, n)] branches (including [k = 0, 1] and [Z]-exits). *)
Theorem W_step_equiv_emap t k n :
  (t = TX k \/ t = TY k) ->
  ModInv t n ->
  emap_step t n = Some (decode_WOutcome (W_step (W_of t n) k)).
Proof.
  intros [-> | ->] Hinv; cbn [emap_step ModInv W_of] in *.
  - (* TX k *)
    pose proof (Nat.div_mod n 8 ltac:(lia)) as Hdm8.
    pose proof (Nat.mod_upper_bound n 8 ltac:(lia)) as Hub8.
    destruct (n mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hr8; try lia.
    + (* n mod 8 = 0 -> s = 1 *)
      unfold W_step; replace ((3 * n + 1) mod 8) with 1%nat by mod_arith.
      destruct k as [|k']; cbn [decode_WOutcome]; [f_equal; f_equal; mod_arith |].
      rewrite decode_W_9q9; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 1 -> s = 4 *)
      unfold W_step; replace ((3 * n + 1) mod 8) with 4%nat by mod_arith.
      cbn [decode_WOutcome]; rewrite decode_W_9q9; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 2 -> s = 7 *)
      unfold W_step; replace ((3 * n + 1) mod 8) with 7%nat by mod_arith.
      cbn [decode_WOutcome]; rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 3 -> s = 2 *)
      unfold W_step; replace ((3 * n + 1) mod 8) with 2%nat by mod_arith.
      cbn [decode_WOutcome]; rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 4 -> s = 5 *)
      unfold W_step; replace ((3 * n + 1) mod 8) with 5%nat by mod_arith.
      cbn [decode_WOutcome]; rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 5 -> s = 0 *)
      unfold W_step; replace ((3 * n + 1) mod 8) with O by mod_arith.
      destruct k as [|[|k']]; cbn [decode_WOutcome].
      * rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
      * f_equal; f_equal; mod_arith.
      * rewrite decode_W_9q9; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 6 -> s = 3 *)
      unfold W_step; replace ((3 * n + 1) mod 8) with 3%nat by mod_arith.
      destruct k as [|k']; cbn [decode_WOutcome]; [f_equal; f_equal; mod_arith |].
      rewrite decode_W_9q9; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 7 -> s = 6 *)
      unfold W_step; replace ((3 * n + 1) mod 8) with 6%nat by mod_arith.
      unfold mult_tail; destruct (Nat.even k); cbn [decode_WOutcome].
      * rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
      * f_equal; f_equal; mod_arith.
  - (* TY k *)
    pose proof (Nat.div_mod n 8 ltac:(lia)) as Hdm8.
    pose proof (Nat.mod_upper_bound n 8 ltac:(lia)) as Hub8.
    destruct (n mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hr8; try lia.
    + (* n mod 8 = 0 -> s = 0 *)
      unfold W_step; replace ((3 * n) mod 8) with O by mod_arith.
      destruct k as [|[|k']]; cbn [decode_WOutcome].
      * rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
      * f_equal; f_equal; mod_arith.
      * rewrite decode_W_9q9; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 1 -> s = 3 *)
      unfold W_step; replace ((3 * n) mod 8) with 3%nat by mod_arith.
      destruct k as [|k']; cbn [decode_WOutcome]; [f_equal; f_equal; mod_arith |].
      rewrite decode_W_9q9; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 2 -> s = 6 *)
      unfold W_step; replace ((3 * n) mod 8) with 6%nat by mod_arith.
      unfold mult_tail; destruct (Nat.even k); cbn [decode_WOutcome].
      * rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
      * f_equal; f_equal; mod_arith.
    + (* n mod 8 = 3 -> s = 1 *)
      unfold W_step; replace ((3 * n) mod 8) with 1%nat by mod_arith.
      destruct k as [|k']; cbn [decode_WOutcome]; [f_equal; f_equal; mod_arith |].
      rewrite decode_W_9q9; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 4 -> s = 4 *)
      unfold W_step; replace ((3 * n) mod 8) with 4%nat by mod_arith.
      cbn [decode_WOutcome]; rewrite decode_W_9q9; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 5 -> s = 7 *)
      unfold W_step; replace ((3 * n) mod 8) with 7%nat by mod_arith.
      cbn [decode_WOutcome]; rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 6 -> s = 2 *)
      unfold W_step; replace ((3 * n) mod 8) with 2%nat by mod_arith.
      cbn [decode_WOutcome]; rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
    + (* n mod 8 = 7 -> s = 5 *)
      unfold W_step; replace ((3 * n) mod 8) with 5%nat by mod_arith.
      cbn [decode_WOutcome]; rewrite decode_W_9q7; f_equal; f_equal; mod_arith.
Qed.

Local Lemma decode_W_mod9_7 W k :
  W mod 9 = 7%nat ->
  decode_W W k = (TX k, (W - 1) / 3).
Proof.
  intro H; unfold decode_W; rewrite H; reflexivity.
Qed.

Local Lemma decode_W_mod9_0 W k :
  W mod 9 = O ->
  decode_W W k = (TY k, W / 3).
Proof.
  intro H; unfold decode_W; rewrite H; reflexivity.
Qed.

Local Ltac solve_cont_7 H :=
  injection H as <- <-;
  rewrite decode_W_mod9_7 by mod_arith; cbn [fst snd ModInv W_of];
  repeat split; try (left; mod_arith); try (left; reflexivity); mod_arith.

Local Ltac solve_cont_9 H :=
  injection H as <- <-;
  rewrite decode_W_mod9_0 by mod_arith; cbn [fst snd ModInv W_of];
  repeat split; try (right; mod_arith); try (right; reflexivity); mod_arith.

(** Exact structural, mod-9, round-trip, affine, and growth properties of [W_step]. *)
Lemma W_step_cont_props W k W' k' :
  W_step W k = WCont W' k' ->
  (W' mod 9 = 7%nat \/ W' mod 9 = O) /\
  ModInv (fst (decode_W W' k')) (snd (decode_W W' k')) /\
  W_of (fst (decode_W W' k')) (snd (decode_W W' k')) = W' /\
  (fst (decode_W W' k') = TX k' \/ fst (decode_W W' k') = TY k') /\
  8 * W' + 7 = 9 * W + W_d_plus7 (W mod 8) k /\
  2 * (k' + 6) <= 3 * (k + 6).
Proof.
  unfold W_step, W_d_plus7, W_b.
  pose proof (Nat.div_mod W 8 ltac:(lia)) as Hdm8.
  pose proof (Nat.mod_upper_bound W 8 ltac:(lia)) as Hub8.
  destruct (W mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hs; try lia; intro H.
  - destruct k as [|[|k0]]; [solve_cont_7 H | discriminate | solve_cont_9 H].
  - destruct k as [|k0]; [discriminate | solve_cont_9 H].
  - solve_cont_7 H.
  - destruct k as [|k0]; [discriminate | solve_cont_9 H].
  - solve_cont_9 H.
  - solve_cont_7 H.
  - destruct (Nat.even k) eqn:Hev; [solve_cont_7 H | discriminate].
  - solve_cont_7 H.
Qed.

Lemma W_step_W_lower W k W' k' :
  7 <= W ->
  W_step W k = WCont W' k' ->
  9 * (W - 7) <= 8 * (W' - 7).
Proof.
  intros HW Hst.
  destruct (W_step_cont_props W k W' k' Hst) as [_ [_ [_ [_ [Haff _]]]]].
  lia.
Qed.

Lemma W_step_strict_inc W k W' k' :
  8 <= W ->
  W_step W k = WCont W' k' ->
  W < W'.
Proof.
  intros HW Hst.
  destruct (W_step_cont_props W k W' k' Hst) as [_ [_ [_ [_ [Haff _]]]]].
  lia.
Qed.

Theorem W_step_badZ_iff W k k' n' :
  W_step W k = WExitZ k' n' ->
  (n' < 12 * k' + 12 <-> W <= 48 * k + 46).
Proof.
  unfold W_step.
  pose proof (Nat.div_mod W 8 ltac:(lia)) as Hdm8.
  pose proof (Nat.mod_upper_bound W 8 ltac:(lia)) as Hub8.
  destruct (W mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hs; try lia; intro H;
    try (destruct k as [|[|?]]; discriminate);
    try discriminate.
  destruct (Nat.even k) eqn:Hev; [discriminate | inversion H; subst].
  split; intro Hle; mod_arith.
Qed.

Lemma W_step_exitZ_props W k k' n' :
  (W mod 9 = 7%nat \/ W mod 9 = O) ->
  W_step W k = WExitZ k' n' ->
  2 <= k' /\ ModInv (TZ k') n'.
Proof.
  intro Hw9; unfold W_step.
  pose proof (Nat.div_mod W 8 ltac:(lia)) as Hdm8.
  pose proof (Nat.mod_upper_bound W 8 ltac:(lia)) as Hub8.
  destruct (W mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hs; try lia; intro H;
    try (destruct k as [|[|?]]; discriminate);
    try discriminate.
  destruct (Nat.even k) eqn:Hev; [discriminate | inversion H; subst].
  cbn [ModInv]; repeat split; [mod_arith | mod_arith |].
  destruct Hw9 as [Hw9 | Hw9]; [right; mod_arith | left; mod_arith].
Qed.

Lemma W_step_exit1_bound W k n' :
  124 <= W ->
  W_step W k = WExit1 n' ->
  48 <= n' /\ n' mod 3 = O.
Proof.
  intro HW; unfold W_step.
  pose proof (Nat.div_mod W 8 ltac:(lia)) as Hdm8.
  pose proof (Nat.mod_upper_bound W 8 ltac:(lia)) as Hub8.
  destruct (W mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hs; try lia; intro H;
    try discriminate;
    try (destruct k as [|[|?]]; try discriminate; inversion H; subst; split; mod_arith).
  destruct (Nat.even k); discriminate.
Qed.

(** 3-adic refinement of [ModInv] discovered in Step 1:
    every reachable [T1(n)] satisfies [n mod 3 = 0], and every [T1 -> X_0]
    phase entry therefore satisfies [W_0 mod 27 = 16] ([n_1 mod 9 = 5]). *)
Definition ModInv3 (t : ETail) (n : nat) : Prop :=
  match t with
  | T1 => n mod 3 = O
  | _ => ModInv t n
  end.

Theorem emap_preserves_ModInv3 t n t' n' :
  ModInv3 t n -> emap_step t n = Some (t', n') -> ModInv3 t' n'.
Proof.
  intros Hinv Hstep.
  assert (Hinv0 : ModInv t n) by (destruct t; [exact I | exact Hinv | exact Hinv | exact Hinv]).
  pose proof (emap_preserves_ModInv t n t' n' Hinv0 Hstep) as Hinv'.
  destruct t'; try exact Hinv'.
  cbn [ModInv3].
  destruct t as [|k|k|k]; cbn [emap_step] in Hstep.
  - destruct (Nat.even n) eqn:Hev; inversion Hstep; subst; mod_arith.
  - pose proof (Nat.div_mod n 8 ltac:(lia)) as Hdm8.
    pose proof (Nat.mod_upper_bound n 8 ltac:(lia)) as Hub8.
    destruct (n mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hr8; try lia;
      try discriminate;
      try (destruct k as [|[|?]]; inversion Hstep; subst; cbn [ModInv3] in Hinv; mod_arith).
    unfold mult_tail in Hstep; destruct (Nat.even k); discriminate.
  - pose proof (Nat.div_mod n 8 ltac:(lia)) as Hdm8.
    pose proof (Nat.mod_upper_bound n 8 ltac:(lia)) as Hub8.
    destruct (n mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hr8; try lia;
      try discriminate;
      try (destruct k as [|[|?]]; inversion Hstep; subst; cbn [ModInv3] in Hinv; mod_arith).
    unfold mult_tail in Hstep; destruct (Nat.even k); discriminate.
  - destruct (n <? 12 * k + 12); [discriminate |].
    destruct (Nat.even n) eqn:Hev; inversion Hstep; subst; destruct Hinv as [Hk Hn]; mod_arith.
Qed.

Corollary T1_entry_W0_mod27 n n1 :
  ModInv3 T1 n ->
  emap_step T1 n = Some (TX O, n1) ->
  (3 * n1 + 1) mod 27 = 16%nat.
Proof.
  intros Hinv Hstep; cbn [emap_step] in Hstep; cbn [ModInv3] in Hinv.
  destruct (Nat.even n) eqn:Hev; inversion Hstep; subst; mod_arith.
Qed.

(* ================================================================== *)
(* 6. Closed Safe Basin & Conditional Reduction to W-Phase Safety      *)
(* ================================================================== *)

Fixpoint W_run (steps : nat) (W k : nat) : WOutcome :=
  match steps with
  | O => WCont W k
  | S steps' =>
      match W_step W k with
      | WCont W' k' => W_run steps' W' k'
      | exit => exit
      end
  end.

Fixpoint emap_run (steps : nat) (s : ETail * nat) : option (ETail * nat) :=
  match steps with
  | O => Some s
  | S steps' =>
      match emap_step (fst s) (snd s) with
      | None => None
      | Some s' => emap_run steps' s'
      end
  end.

Lemma emap_run_add a b s s1 :
  emap_run a s = Some s1 ->
  emap_run (a + b) s = emap_run b s1.
Proof.
  revert s; induction a as [|a IH]; intros s Ha; cbn [Nat.add emap_run] in *.
  - inversion Ha; reflexivity.
  - destruct (emap_step (fst s) (snd s)) as [s'|]; [exact (IH s' Ha) | discriminate].
Qed.

Definition W_hits_badZ_from (steps W k : nat) : Prop :=
  exists k' n', W_run steps W k = WExitZ k' n' /\ n' < 12 * k' + 12.

Definition W_hits_badZ_in (steps W0 : nat) : Prop :=
  W_hits_badZ_from steps W0 O.

Definition Universal_W_Phase_Safety : Prop :=
  forall W0 steps,
    124 <= W0 ->
    W0 mod 9 = 7%nat ->
    ~ W_hits_badZ_in steps W0.

Definition InBasin (t : ETail) (n : nat) : Prop :=
  match t with
  | T1 => 27 <= n
  | TX O => 41 <= n /\ n mod 3 = 2%nat
  | _ => False
  end.

Lemma blank_reaches_basin :
  emap_run 7 (T1, O) = Some (T1, 39%nat) /\ InBasin T1 39%nat.
Proof.
  split; [vm_compute; reflexivity | cbn [InBasin]; lia].
Qed.

Definition SafeOrbitState (t : ETail) (n : nat) : Prop :=
  match t with
  | T1 => 27 <= n
  | TX k | TY k =>
      ModInv t n /\
      124 <= W_of t n /\
      (forall steps, ~ W_hits_badZ_from steps (W_of t n) k)
  | TZ k =>
      2 <= k /\ ModInv (TZ k) n /\ 12 * k + 12 <= n
  end.

Lemma basin_enters_SafeOrbitState t n :
  Universal_W_Phase_Safety ->
  InBasin t n ->
  SafeOrbitState t n.
Proof.
  intros Hsafe Hin; destruct t as [|[|k]|k|k]; cbn [InBasin SafeOrbitState] in *; try contradiction.
  - exact Hin.
  - destruct Hin as [Hn Hmod].
    repeat split; [exact Hmod | cbn [W_of]; lia |].
    intro steps; apply Hsafe; cbn [W_of]; [lia | mod_arith].
Qed.

Lemma emap_preserves_SafeOrbitState t n :
  Universal_W_Phase_Safety ->
  SafeOrbitState t n ->
  exists t' n', emap_step t n = Some (t', n') /\ SafeOrbitState t' n'.
Proof.
  intros Hsafe Hst; destruct t as [|k|k|k]; cbn [SafeOrbitState] in Hst.
  - (* T1 *)
    cbn [emap_step]; destruct (Nat.even n) eqn:Hev.
    + exists T1, ((3 * n + 6) / 2); split; [reflexivity | cbn [SafeOrbitState]; mod_arith].
    + exists (TX O), ((3 * n + 1) / 2); split; [reflexivity |].
      apply basin_enters_SafeOrbitState; [exact Hsafe | cbn [InBasin]; split; mod_arith].
  - (* TX k *)
    destruct Hst as [Hinv [HW Hnobad]].
    pose proof (W_step_equiv_emap (TX k) k n (or_introl eq_refl) Hinv) as Heq.
    destruct (W_step (W_of (TX k) n) k) as [W' k' | n' | k' n'] eqn:Hws.
    + destruct (W_step_cont_props _ _ _ _ Hws) as [_ [Hinv' [HWof' [Hxy' _]]]].
      pose proof (W_step_strict_inc (W_of (TX k) n) k W' k' ltac:(lia) Hws) as Hinc.
      exists (fst (decode_W W' k')), (snd (decode_W W' k')).
      split; [rewrite Heq; cbn [decode_WOutcome]; destruct (decode_W W' k'); reflexivity |].
      destruct Hxy' as [Htx | Hty]; [rewrite Htx in * | rewrite Hty in *];
        cbn [SafeOrbitState]; repeat split; try exact Hinv'; try lia;
        intros steps Hhit; apply (Hnobad (S steps));
        unfold W_hits_badZ_from in *; cbn [W_run]; rewrite Hws, <- HWof'; exact Hhit.
    + pose proof (W_step_exit1_bound _ _ _ HW Hws) as [Hn' _].
      exists T1, n'; split; [exact Heq | cbn [SafeOrbitState]; lia].
    + assert (Hw9 : W_of (TX k) n mod 9 = 7%nat \/ W_of (TX k) n mod 9 = O)
        by (left; cbn [W_of]; cbn [ModInv] in Hinv; mod_arith).
      pose proof (W_step_exitZ_props _ _ _ _ Hw9 Hws) as [Hk' Hinv'].
      assert (Hgood : 12 * k' + 12 <= n').
      { destruct (Nat.le_gt_cases (12 * k' + 12) n') as [Hle | Hlt]; [exact Hle |].
        exfalso; apply (Hnobad 1%nat); exists k', n'; cbn [W_run]; rewrite Hws; split; [reflexivity | exact Hlt]. }
      exists (TZ k'), n'; split; [exact Heq | cbn [SafeOrbitState]; split; [exact Hk' | split; [exact Hinv' | exact Hgood]]].
  - (* TY k *)
    destruct Hst as [Hinv [HW Hnobad]].
    pose proof (W_step_equiv_emap (TY k) k n (or_intror eq_refl) Hinv) as Heq.
    destruct (W_step (W_of (TY k) n) k) as [W' k' | n' | k' n'] eqn:Hws.
    + destruct (W_step_cont_props _ _ _ _ Hws) as [_ [Hinv' [HWof' [Hxy' _]]]].
      pose proof (W_step_strict_inc (W_of (TY k) n) k W' k' ltac:(lia) Hws) as Hinc.
      exists (fst (decode_W W' k')), (snd (decode_W W' k')).
      split; [rewrite Heq; cbn [decode_WOutcome]; destruct (decode_W W' k'); reflexivity |].
      destruct Hxy' as [Htx | Hty]; [rewrite Htx in * | rewrite Hty in *];
        cbn [SafeOrbitState]; repeat split; try exact Hinv'; try lia;
        intros steps Hhit; apply (Hnobad (S steps));
        unfold W_hits_badZ_from in *; cbn [W_run]; rewrite Hws, <- HWof'; exact Hhit.
    + pose proof (W_step_exit1_bound _ _ _ HW Hws) as [Hn' _].
      exists T1, n'; split; [exact Heq | cbn [SafeOrbitState]; lia].
    + assert (Hw9 : W_of (TY k) n mod 9 = 7%nat \/ W_of (TY k) n mod 9 = O)
        by (right; cbn [W_of]; cbn [ModInv] in Hinv; mod_arith).
      pose proof (W_step_exitZ_props _ _ _ _ Hw9 Hws) as [Hk' Hinv'].
      assert (Hgood : 12 * k' + 12 <= n').
      { destruct (Nat.le_gt_cases (12 * k' + 12) n') as [Hle | Hlt]; [exact Hle |].
        exfalso; apply (Hnobad 1%nat); exists k', n'; cbn [W_run]; rewrite Hws; split; [reflexivity | exact Hlt]. }
      exists (TZ k'), n'; split; [exact Heq | cbn [SafeOrbitState]; split; [exact Hk' | split; [exact Hinv' | exact Hgood]]].
  - (* TZ k *)
    destruct Hst as [Hk [Hinv Hgood]].
    cbn [emap_step].
    destruct (n <? 12 * k + 12) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia |].
    destruct (Nat.even n) eqn:Hev.
    + exists T1, ((3 * n - 6 * ((3 * k - 2) / 2)) / 2).
      split; [reflexivity | cbn [SafeOrbitState]; mod_arith].
    + exists (TX O), ((3 * n - 6 * ((3 * k - 2) / 2) - 5) / 2).
      split; [reflexivity |].
      apply basin_enters_SafeOrbitState; [exact Hsafe |].
      cbn [InBasin]; destruct Hinv as [Hk3 Hn27]; split; mod_arith.
Qed.

Lemma SafeOrbitState_emap_run m t n :
  Universal_W_Phase_Safety ->
  SafeOrbitState t n ->
  exists t' n', emap_run m (t, n) = Some (t', n') /\ SafeOrbitState t' n'.
Proof.
  intro Hsafe; revert t n; induction m as [|m IH]; intros t n Hst; cbn [emap_run].
  - exists t, n; split; [reflexivity | exact Hst].
  - destruct (emap_preserves_SafeOrbitState t n Hsafe Hst) as [t1 [n1 [Hstep Hst1]]].
    cbn [fst snd]; rewrite Hstep; exact (IH t1 n1 Hst1).
Qed.

Theorem basin_closed_under_W_safety :
  Universal_W_Phase_Safety ->
  forall t n m, InBasin t n -> emap_run m (t, n) <> None.
Proof.
  intros Hsafe t n m Hin.
  destruct (SafeOrbitState_emap_run m t n Hsafe (basin_enters_SafeOrbitState t n Hsafe Hin))
    as [t' [n' [Heq _]]].
  rewrite Heq; discriminate.
Qed.

Theorem universal_W_safety_implies_emap_never_badZ :
  Universal_W_Phase_Safety ->
  forall m, emap_run m (T1, O) <> None.
Proof.
  intros Hsafe m.
  destruct (Nat.lt_ge_cases m 7) as [Hlt | Hge].
  - destruct m as [|[|[|[|[|[|[|m']]]]]]]; try lia; vm_compute; discriminate.
  - replace m with (7 + (m - 7)) by lia.
    destruct blank_reaches_basin as [H7 Hin].
    rewrite (emap_run_add 7 (m - 7) (T1, O) (T1, 39%nat) H7).
    exact (basin_closed_under_W_safety Hsafe T1 39%nat (m - 7) Hin).
Qed.

(* ================================================================== *)
(* 7. Unconditional Power-Saving Almost-All Theorem (k mod 4)          *)
(* ================================================================== *)

Definition Phi4 (k : nat) : nat :=
  match k mod 4 with
  | 0%nat => 213%nat
  | 2%nat => 217%nat
  | _ => 191%nat
  end.

Lemma Phi4_ge_191 k : 191 <= Phi4 k.
Proof.
  unfold Phi4; destruct (k mod 4) as [|[|[|[|?]]]]; lia.
Qed.

Fixpoint W_survives (L W k : nat) : bool :=
  match L with
  | O => true
  | S L' =>
      match W_step W k with
      | WCont W' k' => W_survives L' W' k'
      | _ => false
      end
  end.

Fixpoint W_surv_weight (L W k : nat) : nat :=
  match L with
  | O => Phi4 k
  | S L' =>
      match W_step W k with
      | WCont W' k' => W_surv_weight L' W' k'
      | _ => O
      end
  end.

Lemma W_surv_weight_ge L W k :
  W_survives L W k = true -> 191 <= W_surv_weight L W k.
Proof.
  revert W k; induction L as [|L IH]; intros W k H; cbn [W_survives W_surv_weight] in *.
  - apply Phi4_ge_191.
  - destruct (W_step W k) as [W' k' | n' | k' n']; [exact (IH W' k' H) | discriminate | discriminate].
Qed.

Lemma W_run_W_lower t W0 k0 Wt kt :
  7 <= W0 ->
  W_run t W0 k0 = WCont Wt kt ->
  9 ^ t * (W0 - 7) <= 8 ^ t * (Wt - 7) /\ 7 <= Wt.
Proof.
  revert W0 k0; induction t as [|t IH]; intros W0 k0 HW0 Hrun; cbn [W_run] in Hrun.
  - inversion Hrun; subst; rewrite !Nat.pow_0_r; lia.
  - destruct (W_step W0 k0) as [W1 k1 | | ] eqn:Hws; try discriminate.
    pose proof (W_step_W_lower W0 k0 W1 k1 HW0 Hws) as Hstep.
    assert (HW1 : 7 <= W1) by (destruct (W_step_cont_props _ _ _ _ Hws) as [_ [_ [_ [_ [Haff _]]]]]; lia).
    destruct (IH W1 k1 HW1 Hrun) as [Hih HWt].
    split; [| exact HWt].
    rewrite !Nat.pow_succ_r'.
    assert (Hmul : 9 ^ t * (9 * (W0 - 7)) <= 9 ^ t * (8 * (W1 - 7))) by nia.
    nia.
Qed.

Lemma W_run_u_upper t W0 k0 Wt kt :
  W_run t W0 k0 = WCont Wt kt ->
  2 ^ t * (kt + 6) <= 3 ^ t * (k0 + 6).
Proof.
  revert W0 k0; induction t as [|t IH]; intros W0 k0 Hrun; cbn [W_run] in Hrun.
  - inversion Hrun; subst; rewrite !Nat.pow_0_r; lia.
  - destruct (W_step W0 k0) as [W1 k1 | | ] eqn:Hws; try discriminate.
    destruct (W_step_cont_props _ _ _ _ Hws) as [_ [_ [_ [_ [_ Hu]]]]].
    pose proof (IH W1 k1 Hrun) as Hih.
    rewrite !Nat.pow_succ_r'; nia.
Qed.

Lemma W_run_exitZ_decomp steps W0 k0 k' n' :
  W_run steps W0 k0 = WExitZ k' n' ->
  exists t Wt kt, t < steps /\ W_run t W0 k0 = WCont Wt kt /\ W_step Wt kt = WExitZ k' n'.
Proof.
  revert W0 k0; induction steps as [|steps IH]; intros W0 k0 H; cbn [W_run] in H; [discriminate |].
  destruct (W_step W0 k0) as [W1 k1 | n1 | k1 n1] eqn:Hws; try discriminate.
  - destruct (IH W1 k1 H) as [t [Wt [kt [Hlt [Hrun Hst]]]]].
    exists (S t), Wt, kt; split; [lia | split; [cbn [W_run]; rewrite Hws; exact Hrun | exact Hst]].
  - inversion H; subst.
    exists O, W0, k0; split; [lia | split; [reflexivity | exact Hws]].
Qed.

Lemma W_run_cont_survives L t W0 k0 Wt kt :
  L <= t ->
  W_run t W0 k0 = WCont Wt kt ->
  W_survives L W0 k0 = true.
Proof.
  revert t W0 k0; induction L as [|L IH]; intros t W0 k0 Hle Hrun; cbn [W_survives].
  - reflexivity.
  - destruct t as [|t']; [lia | cbn [W_run] in Hrun].
    destruct (W_step W0 k0) as [W1 k1 | | ] eqn:Hws; try discriminate.
    exact (IH t' W1 k1 ltac:(lia) Hrun).
Qed.

Lemma pow_3_4_mono a b :
  a <= b -> 3 ^ b * 4 ^ a <= 3 ^ a * 4 ^ b.
Proof.
  intro Hle; induction Hle as [|b Hle IH].
  - lia.
  - rewrite (Nat.pow_succ_r' 3 b), (Nat.pow_succ_r' 4 b); nia.
Qed.

(** Key length lower bound: any [W0] satisfying [3^L * (W0 - 7) >= 288 * 4^L]
    that enters bad-[Z] MUST survive at least [L] steps! *)
Lemma badZ_large_survives L steps W0 :
  7 <= W0 ->
  288 * 4 ^ L <= 3 ^ L * (W0 - 7) ->
  W_hits_badZ_in steps W0 ->
  W_survives L W0 O = true.
Proof.
  intros HW0 Hbig [k' [n' [Hrun Hbad]]].
  destruct (W_run_exitZ_decomp steps W0 O k' n' Hrun) as [t [Wt [kt [_ [Hcont Hexit]]]]].
  pose proof (proj1 (W_step_badZ_iff Wt kt k' n' Hexit) Hbad) as Hwle.
  destruct (W_run_W_lower t W0 O Wt kt HW0 Hcont) as [HWlo _].
  pose proof (W_run_u_upper t W0 O Wt kt Hcont) as Huhi.
  (* 9^t * (W0 - 7) <= 8^t * (Wt - 7) < 48 * 8^t * (kt + 6) <= 288 * 12^t *)
  assert (Hpow8 : 8 ^ t = 4 ^ t * 2 ^ t) by (rewrite <- Nat.pow_mul_l; reflexivity).
  assert (Hpow12 : 12 ^ t = 4 ^ t * 3 ^ t) by (rewrite <- Nat.pow_mul_l; reflexivity).
  assert (Hpow9 : 9 ^ t = 3 ^ t * 3 ^ t) by (rewrite <- Nat.pow_mul_l; reflexivity).
  assert (Hp3 : 1 <= 3 ^ t) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  assert (Hp4 : 1 <= 4 ^ t) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  assert (Hstrict : 3 ^ t * (W0 - 7) < 288 * 4 ^ t).
  { assert (H1 : 8 ^ t * (Wt - 7) < 48 * 8 ^ t * (kt + 6)) by (assert (1 <= 8 ^ t) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia); nia).
    assert (H2 : 48 * 8 ^ t * (kt + 6) <= 288 * 4 ^ t * 3 ^ t) by nia.
    nia. }
  assert (Hge : L <= t).
  { destruct (Nat.le_gt_cases L t) as [Hle | Hlt]; [exact Hle |].
    pose proof (pow_3_4_mono t L ltac:(lia)) as Hmono.
    assert (Hp3L : 1 <= 3 ^ L) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    nia. }
  exact (W_run_cont_survives L t W0 O Wt kt Hge Hcont).
Qed.

(** Mod-8^L periodicity of [W_surv_weight] and [W_survives]. *)
Lemma mod_pow8_step L W1 W2 :
  W1 mod 8 ^ (S L) = W2 mod 8 ^ (S L) ->
  W1 mod 8 = W2 mod 8 /\ (W1 / 8) mod 8 ^ L = (W2 / 8) mod 8 ^ L.
Proof.
  intro H; rewrite Nat.pow_succ_r' in H.
  assert (Hp : 0 < 8 ^ L) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  pose proof (Nat.div_mod W1 (8 * 8 ^ L) ltac:(lia)) as H1.
  pose proof (Nat.div_mod W2 (8 * 8 ^ L) ltac:(lia)) as H2.
  pose proof (Nat.div_mod W1 8 ltac:(lia)) as Hd1.
  pose proof (Nat.div_mod W2 8 ltac:(lia)) as Hd2.
  pose proof (Nat.mod_upper_bound W1 8 ltac:(lia)) as Hu1.
  pose proof (Nat.mod_upper_bound W2 8 ltac:(lia)) as Hu2.
  pose proof (Nat.div_mod (W1 / 8) (8 ^ L) ltac:(lia)) as Hq1.
  pose proof (Nat.div_mod (W2 / 8) (8 ^ L) ltac:(lia)) as Hq2.
  pose proof (Nat.mod_upper_bound (W1 / 8) (8 ^ L) ltac:(lia)) as Hqu1.
  pose proof (Nat.mod_upper_bound (W2 / 8) (8 ^ L) ltac:(lia)) as Hqu2.
  (* W1 = 8 * (8^L * Q1 + r1) + s1 = (8 * 8^L) * Q1 + (8 * r1 + s1) *)
  assert (Hr1 : W1 mod (8 * 8 ^ L) = 8 * ((W1 / 8) mod 8 ^ L) + W1 mod 8).
  { replace W1 with (8 * ((W1 / 8) mod 8 ^ L) + W1 mod 8 + (W1 / 8 / 8 ^ L) * (8 * 8 ^ L)) at 1 by nia.
    rewrite Nat.Div0.mod_add, Nat.mod_small; nia. }
  assert (Hr2 : W2 mod (8 * 8 ^ L) = 8 * ((W2 / 8) mod 8 ^ L) + W2 mod 8).
  { replace W2 with (8 * ((W2 / 8) mod 8 ^ L) + W2 mod 8 + (W2 / 8 / 8 ^ L) * (8 * 8 ^ L)) at 1 by nia.
    rewrite Nat.Div0.mod_add, Nat.mod_small; nia. }
  lia.
Qed.

Lemma mod_linear_compat m a b x y :
  0 < m ->
  x mod m = y mod m ->
  (a * x + b) mod m = (a * y + b) mod m.
Proof.
  intros Hm Hxy.
  rewrite <- Nat.Div0.add_mod_idemp_l, <- Nat.Div0.mul_mod_idemp_r, Hxy,
          Nat.Div0.mul_mod_idemp_r, Nat.Div0.add_mod_idemp_l.
  reflexivity.
Qed.

Lemma W_surv_weight_mod_pow8 L :
  forall W1 W2 k,
    W1 mod 8 ^ L = W2 mod 8 ^ L ->
    W_surv_weight L W1 k = W_surv_weight L W2 k.
Proof.
  induction L as [|L IH]; intros W1 W2 k Hmod; cbn [W_surv_weight].
  - reflexivity.
  - destruct (mod_pow8_step L W1 W2 Hmod) as [Hs Hq].
    assert (Hp : 0 < 8 ^ L) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    unfold W_step; rewrite <- Hs.
    destruct (W1 mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]].
    + destruct k as [|[|k']]; [apply IH | reflexivity | apply IH]; apply mod_linear_compat; assumption.
    + destruct k as [|k']; [reflexivity | apply IH, mod_linear_compat; assumption].
    + apply IH, mod_linear_compat; assumption.
    + destruct k as [|k']; [reflexivity | apply IH, mod_linear_compat; assumption].
    + apply IH, mod_linear_compat; assumption.
    + apply IH, mod_linear_compat; assumption.
    + destruct (Nat.even k); [apply IH, mod_linear_compat; assumption | reflexivity].
    + apply IH, mod_linear_compat; assumption.
    + destruct (Nat.even k); [apply IH, mod_linear_compat; assumption | reflexivity].
Qed.

Lemma W_survives_mod_pow8 L :
  forall W1 W2 k,
    W1 mod 8 ^ L = W2 mod 8 ^ L ->
    W_survives L W1 k = W_survives L W2 k.
Proof.
  induction L as [|L IH]; intros W1 W2 k Hmod; cbn [W_survives].
  - reflexivity.
  - destruct (mod_pow8_step L W1 W2 Hmod) as [Hs Hq].
    assert (Hp : 0 < 8 ^ L) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    unfold W_step; rewrite <- Hs.
    destruct (W1 mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]].
    + destruct k as [|[|k']]; [apply IH | reflexivity | apply IH]; apply mod_linear_compat; assumption.
    + destruct k as [|k']; [reflexivity | apply IH, mod_linear_compat; assumption].
    + apply IH, mod_linear_compat; assumption.
    + destruct k as [|k']; [reflexivity | apply IH, mod_linear_compat; assumption].
    + apply IH, mod_linear_compat; assumption.
    + apply IH, mod_linear_compat; assumption.
    + destruct (Nat.even k); [apply IH, mod_linear_compat; assumption | reflexivity].
    + apply IH, mod_linear_compat; assumption.
    + destruct (Nat.even k); [apply IH, mod_linear_compat; assumption | reflexivity].
Qed.

(** Elementary coprimality of 9 and 8^L (pure [lia], zero external gcd lemmas). *)
Lemma pow8_div_mul9 L :
  forall x, (exists q, 9 * x = q * 8 ^ L) -> exists q', x = q' * 8 ^ L.
Proof.
  induction L as [|L IH]; intros x [q Hq].
  - exists x; rewrite Nat.pow_0_r; lia.
  - rewrite Nat.pow_succ_r' in Hq.
    (* 9 * x = 8 * x + x = 8 * (q * 8^L) => x = 8 * (q * 8^L - x) *)
    assert (Hx8 : x = 8 * (q * 8 ^ L - x)) by lia.
    set (x' := q * 8 ^ L - x) in *.
    assert (Hq' : 9 * x' = q * 8 ^ L) by lia.
    destruct (IH x' (ex_intro _ q Hq')) as [q' Hx'].
    exists q'; rewrite Nat.pow_succ_r'; nia.
Qed.

Lemma affine_mul9_mod_pow8_inj L b x y :
  x < 8 ^ L -> y < 8 ^ L ->
  (9 * x + b) mod 8 ^ L = (9 * y + b) mod 8 ^ L ->
  x = y.
Proof.
  intros Hx Hy Hmod.
  assert (Hp : 0 < 8 ^ L) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  pose proof (Nat.div_mod (9 * x + b) (8 ^ L) ltac:(lia)) as H1.
  pose proof (Nat.div_mod (9 * y + b) (8 ^ L) ltac:(lia)) as H2.
  destruct (Nat.le_ge_cases x y) as [Hle | Hge].
  - assert (Hdiff : exists q, 9 * (y - x) = q * 8 ^ L).
    { exists ((9 * y + b) / 8 ^ L - (9 * x + b) / 8 ^ L); nia. }
    destruct (pow8_div_mul9 L (y - x) Hdiff) as [q' Hq'].
    destruct q'; nia.
  - assert (Hdiff : exists q, 9 * (x - y) = q * 8 ^ L).
    { exists ((9 * x + b) / 8 ^ L - (9 * y + b) / 8 ^ L); nia. }
    destruct (pow8_div_mul9 L (x - y) Hdiff) as [q' Hq'].
    destruct q'; nia.
Qed.

(** Finite list summation and permutation invariance. *)
Fixpoint sum_list (xs : list nat) : nat :=
  match xs with
  | [] => O
  | x :: xs' => x + sum_list xs'
  end.

Lemma sum_list_app xs ys : sum_list (xs ++ ys) = sum_list xs + sum_list ys.
Proof.
  induction xs as [|x xs IH]; cbn [app sum_list]; lia.
Qed.

Lemma sum_list_perm xs ys : Permutation xs ys -> sum_list xs = sum_list ys.
Proof.
  induction 1; cbn [sum_list]; lia.
Qed.

Lemma sum_list_map_ext {A} (f g : A -> nat) xs :
  (forall x, In x xs -> f x = g x) ->
  sum_list (map f xs) = sum_list (map g xs).
Proof.
  induction xs as [|x xs IH]; intro H; cbn [map sum_list].
  - reflexivity.
  - rewrite (H x (or_introl eq_refl)), IH; [reflexivity | intros y Hy; apply H; right; exact Hy].
Qed.

Lemma sum_list_map_le {A} (f g : A -> nat) xs :
  (forall x, In x xs -> f x <= g x) ->
  sum_list (map f xs) <= sum_list (map g xs).
Proof.
  induction xs as [|x xs IH]; intro H; cbn [map sum_list].
  - lia.
  - pose proof (H x (or_introl eq_refl)).
    pose proof (IH (fun y Hy => H y (or_intror Hy))).
    lia.
Qed.

Lemma sum_list_map_mul {A} c (f : A -> nat) xs :
  c * sum_list (map f xs) = sum_list (map (fun x => c * f x) xs).
Proof.
  induction xs as [|x xs IH]; cbn [map sum_list]; lia.
Qed.

Lemma sum_list_map_add {A} (f g : A -> nat) xs :
  sum_list (map (fun x => f x + g x) xs) = sum_list (map f xs) + sum_list (map g xs).
Proof.
  induction xs as [|x xs IH]; cbn [map sum_list]; lia.
Qed.

Lemma sum_list_map_const {A} c (xs : list A) :
  sum_list (map (fun _ => c) xs) = c * length xs.
Proof.
  induction xs as [|x xs IH]; cbn [map sum_list length]; lia.
Qed.

Lemma NoDup_map_inj {A B} (f : A -> B) xs :
  NoDup xs ->
  (forall x y, In x xs -> In y xs -> f x = f y -> x = y) ->
  NoDup (map f xs).
Proof.
  induction xs as [|x xs IH]; intros Hnd Hinj; cbn [map].
  - constructor.
  - inversion Hnd; subst; constructor.
    + rewrite in_map_iff; intros [y [Heq Hy]].
      assert (y = x) by (apply Hinj; [right; exact Hy | left; reflexivity | exact Heq]).
      subst; contradiction.
    + apply IH; [assumption | intros a b Ha Hb; apply Hinj; right; assumption].
Qed.

Lemma affine_mul9_perm L b :
  Permutation (map (fun q => (9 * q + b) mod 8 ^ L) (seq O (8 ^ L))) (seq O (8 ^ L)).
Proof.
  assert (Hp : 0 < 8 ^ L) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  set (f := fun q => (9 * q + b) mod 8 ^ L).
  assert (Hnd1 : NoDup (map f (seq O (8 ^ L)))).
  { apply NoDup_map_inj; [apply seq_NoDup |].
    intros x y Hx Hy; rewrite in_seq in Hx, Hy; apply affine_mul9_mod_pow8_inj; lia. }
  assert (Hnd2 : NoDup (seq O (8 ^ L))) by apply seq_NoDup.
  assert (Hincl : incl (map f (seq O (8 ^ L))) (seq O (8 ^ L))).
  { intros r Hr; rewrite in_map_iff in Hr; destruct Hr as [q [<- _]].
    rewrite in_seq; split; [lia | apply Nat.mod_upper_bound; lia]. }
  assert (Hlen : length (seq O (8 ^ L)) <= length (map f (seq O (8 ^ L))))
    by (rewrite map_length; lia).
  pose proof (NoDup_length_incl Hnd1 Hlen Hincl) as Hincl2.
  apply NoDup_Permutation; [exact Hnd1 | exact Hnd2 |].
  intro x; split; [apply Hincl | apply Hincl2].
Qed.

Lemma sum_affine_mul9_pow8 L b f :
  (forall x y, x mod 8 ^ L = y mod 8 ^ L -> f x = f y) ->
  sum_list (map (fun q => f (9 * q + b)) (seq O (8 ^ L))) =
  sum_list (map f (seq O (8 ^ L))).
Proof.
  intro Hper.
  assert (Hp : 0 < 8 ^ L) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  transitivity (sum_list (map (fun q => f ((9 * q + b) mod 8 ^ L)) (seq O (8 ^ L)))).
  - apply sum_list_map_ext; intros q _; apply Hper; rewrite Nat.Div0.mod_mod; reflexivity.
  - rewrite <- map_map.
    apply sum_list_perm, Permutation_map, affine_mul9_perm.
Qed.

(** Split [sum_{w < 8 * N} f w = sum_{s < 8} sum_{q < N} f (8 * q + s)]. *)
Lemma sum_seq_split8 N f :
  sum_list (map f (seq O (8 * N))) =
  sum_list (map (fun s => sum_list (map (fun q => f (8 * q + s)) (seq O N))) [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 6%nat; 7%nat]).
Proof.
  induction N as [|N IH].
  - reflexivity.
  - replace (8 * S N) with (8 * N + 8) by lia.
    rewrite seq_app, map_app, sum_list_app, IH.
    replace (S N) with (N + 1) by lia.
    cbn [map sum_list].
    rewrite !seq_app, !map_app, !sum_list_app; cbn [Nat.add].
    assert (Hseq8 : seq (8 * N) 8 =
      [8 * N + 0; 8 * N + 1; 8 * N + 2; 8 * N + 3; 8 * N + 4; 8 * N + 5; 8 * N + 6; 8 * N + 7]).
    { cbn [seq]; do 7 (f_equal; [lia |]); f_equal; lia. }
    rewrite Hseq8; cbn [map seq sum_list]; lia.
Qed.

(** 1-step [Phi4] supermartingale inequality:
    for EVERY [k : nat], [191 * sum_{s=0}^7 Phi4(next_k s k) <= 1433 * Phi4 k]. *)
Definition W_next_weight_sum (k : nat) : nat :=
  sum_list (map (fun s =>
    match W_step s k with
    | WCont _ k' => Phi4 k'
    | _ => O
    end) [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 6%nat; 7%nat]).

Lemma Phi4_step_bound k :
  191 * W_next_weight_sum k <= 1433 * Phi4 k.
Proof.
  unfold W_next_weight_sum, W_step; cbn [map sum_list].
  replace (0 mod 8) with 0%nat by reflexivity; replace (0 / 8) with 0%nat by reflexivity.
  replace (1 mod 8) with 1%nat by reflexivity; replace (1 / 8) with 0%nat by reflexivity.
  replace (2 mod 8) with 2%nat by reflexivity; replace (2 / 8) with 0%nat by reflexivity.
  replace (3 mod 8) with 3%nat by reflexivity; replace (3 / 8) with 0%nat by reflexivity.
  replace (4 mod 8) with 4%nat by reflexivity; replace (4 / 8) with 0%nat by reflexivity.
  replace (5 mod 8) with 5%nat by reflexivity; replace (5 / 8) with 0%nat by reflexivity.
  replace (6 mod 8) with 6%nat by reflexivity; replace (6 / 8) with 0%nat by reflexivity.
  replace (7 mod 8) with 7%nat by reflexivity; replace (7 / 8) with 0%nat by reflexivity.
  destruct k as [|[|k']].
  - (* k = 0 *)
    replace (3 * (0 / 2) + 3) with 3%nat by reflexivity.
    cbn [Nat.even]; change (Phi4 0%nat) with 213%nat; change (Phi4 1%nat) with 191%nat; change (Phi4 3%nat) with 191%nat; lia.
  - (* k = 1 *)
    cbn [Nat.even]; change (Phi4 0%nat) with 213%nat; change (Phi4 1%nat) with 191%nat; change (Phi4 2%nat) with 217%nat; lia.
  - (* k = S (S k') >= 2 *)
    set (k := S (S k')).
    assert (Hk2 : 2 <= k) by (unfold k; lia).
    pose proof (Nat.div_mod k 4 ltac:(lia)) as Hdm4.
    pose proof (Nat.mod_upper_bound k 4 ltac:(lia)) as Hub4.
    assert (Hkr : k' = k - 2) by (unfold k; lia).
    assert (Hk1 : S k' = k - 1) by (unfold k; lia).
    destruct (k mod 4) as [|[|[|[|?]]]] eqn:Hr4; try lia.
    + (* k mod 4 = 0 *)
      assert (Hev : Nat.even k = true) by (apply Nat.even_spec; exists (2 * (k / 4)); lia).
      rewrite Hev.
      assert (H0 : Phi4 k = 213%nat) by (unfold Phi4; rewrite Hr4; reflexivity).
      assert (Hm2 : Phi4 k' = 217%nat) by (unfold Phi4; replace (k' mod 4) with 2%nat by mod_arith; reflexivity).
      assert (Hm1 : Phi4 (S k') = 191%nat) by (unfold Phi4; replace (S k' mod 4) with 3%nat by mod_arith; reflexivity).
      assert (Hp1 : Phi4 (S k) = 191%nat) by (unfold Phi4; replace (S k mod 4) with 1%nat by mod_arith; reflexivity).
      assert (Hs6 : Phi4 (3 * (k / 2) + 3) = 191%nat).
      { unfold Phi4; assert (Hodd : (3 * (k / 2) + 3) mod 4 = 1%nat \/ (3 * (k / 2) + 3) mod 4 = 3%nat) by mod_arith.
        destruct Hodd as [-> | ->]; reflexivity. }
      fold k; rewrite H0, Hm2, Hm1, Hp1, Hs6; lia.
    + (* k mod 4 = 1 *)
      assert (Hodd : Nat.even k = false).
      { rewrite <- Nat.negb_odd, negb_false_iff; apply Nat.odd_spec; exists (2 * (k / 4)); lia. }
      rewrite Hodd.
      assert (H0 : Phi4 k = 191%nat) by (unfold Phi4; rewrite Hr4; reflexivity).
      assert (Hm2 : Phi4 k' = 191%nat) by (unfold Phi4; replace (k' mod 4) with 3%nat by mod_arith; reflexivity).
      assert (Hm1 : Phi4 (S k') = 213%nat) by (unfold Phi4; replace (S k' mod 4) with 0%nat by mod_arith; reflexivity).
      assert (Hp1 : Phi4 (S k) = 217%nat) by (unfold Phi4; replace (S k mod 4) with 2%nat by mod_arith; reflexivity).
      fold k; rewrite H0, Hm2, Hm1, Hp1; lia.
    + (* k mod 4 = 2 *)
      assert (Hev : Nat.even k = true) by (apply Nat.even_spec; exists (2 * (k / 4) + 1); lia).
      rewrite Hev.
      assert (H0 : Phi4 k = 217%nat) by (unfold Phi4; rewrite Hr4; reflexivity).
      assert (Hm2 : Phi4 k' = 213%nat) by (unfold Phi4; replace (k' mod 4) with 0%nat by mod_arith; reflexivity).
      assert (Hm1 : Phi4 (S k') = 191%nat) by (unfold Phi4; replace (S k' mod 4) with 1%nat by mod_arith; reflexivity).
      assert (Hp1 : Phi4 (S k) = 191%nat) by (unfold Phi4; replace (S k mod 4) with 3%nat by mod_arith; reflexivity).
      assert (Hs6 : Phi4 (3 * (k / 2) + 3) <= 217%nat) by (unfold Phi4; destruct ((3 * (k / 2) + 3) mod 4) as [|[|[|[|?]]]]; lia).
      fold k; rewrite H0, Hm2, Hm1, Hp1; lia.
    + (* k mod 4 = 3 *)
      assert (Hodd : Nat.even k = false).
      { rewrite <- Nat.negb_odd, negb_false_iff; apply Nat.odd_spec; exists (2 * (k / 4) + 1); lia. }
      rewrite Hodd.
      assert (H0 : Phi4 k = 191%nat) by (unfold Phi4; rewrite Hr4; reflexivity).
      assert (Hm2 : Phi4 k' = 191%nat) by (unfold Phi4; replace (k' mod 4) with 1%nat by mod_arith; reflexivity).
      assert (Hm1 : Phi4 (S k') = 217%nat) by (unfold Phi4; replace (S k' mod 4) with 2%nat by mod_arith; reflexivity).
      assert (Hp1 : Phi4 (S k) = 213%nat) by (unfold Phi4; replace (S k mod 4) with 0%nat by mod_arith; reflexivity).
      fold k; rewrite H0, Hm2, Hm1, Hp1; lia.
Qed.

(** Core L-step supermartingale bound over all 8^L residues mod 8^L! *)
Theorem sum_W_surv_weight_bound L :
  forall k,
    191 ^ L * sum_list (map (fun w => W_surv_weight L w k) (seq O (8 ^ L))) <=
    1433 ^ L * Phi4 k.
Proof.
  induction L as [|L IH]; intro k.
  - rewrite !Nat.pow_0_r; cbn [seq map sum_list W_surv_weight]; lia.
  - rewrite (Nat.pow_succ_r' 8 L), sum_seq_split8.
    assert (Hbranch : forall s, s < 8 ->
      191 ^ L * sum_list (map (fun q => W_surv_weight (S L) (8 * q + s) k) (seq O (8 ^ L))) <=
      1433 ^ L * match W_step s k with WCont _ k' => Phi4 k' | _ => O end).
    { intros s Hs.
      assert (Hstep_eq : forall q,
        W_surv_weight (S L) (8 * q + s) k =
        match W_step s k with
        | WCont b k' => W_surv_weight L (9 * q + b) k'
        | _ => O
        end).
      { intro q; cbn [W_surv_weight]; unfold W_step.
        replace ((8 * q + s) mod 8) with s by mod_arith.
        replace ((8 * q + s) / 8) with q by mod_arith.
        replace (s mod 8) with s by mod_arith.
        replace (s / 8) with O by mod_arith.
        destruct s as [|[|[|[|[|[|[|[|?]]]]]]]]; try lia;
          try (destruct k as [|[|?]]; reflexivity);
          try reflexivity.
        destruct (Nat.even k); reflexivity. }
      rewrite (sum_list_map_ext _ _ _ (fun q _ => Hstep_eq q)).
      destruct (W_step s k) as [b k' | n' | k' n'].
      - rewrite (sum_affine_mul9_pow8 L b (fun w => W_surv_weight L w k')
                   (fun x y Hxy => W_surv_weight_mod_pow8 L x y k' Hxy)).
        exact (IH k').
      - rewrite sum_list_map_const; lia.
      - rewrite sum_list_map_const; lia. }
    assert (Hsum_le :
      191 ^ L * sum_list (map (fun s => sum_list (map (fun q => W_surv_weight (S L) (8 * q + s) k) (seq O (8 ^ L)))) [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 6%nat; 7%nat]) <=
      1433 ^ L * W_next_weight_sum k).
    { unfold W_next_weight_sum.
      rewrite !sum_list_map_mul.
      apply sum_list_map_le; intros s Hs.
      apply Hbranch; cbn [In] in Hs; lia. }
    pose proof (Phi4_step_bound k) as Hphi.
    rewrite (Nat.pow_succ_r' 191 L), (Nat.pow_succ_r' 1433 L).
    nia.
Qed.

Definition surv_residues (L : nat) : list nat :=
  filter (fun w => W_survives L w O) (seq O (8 ^ L)).

Theorem surv_residues_bound L :
  191 ^ (S L) * length (surv_residues L) <= 213 * 1433 ^ L.
Proof.
  pose proof (sum_W_surv_weight_bound L O) as Hsum.
  change (Phi4 O) with 213%nat in Hsum.
  assert (Hcnt : 191 * length (surv_residues L) <= sum_list (map (fun w => W_surv_weight L w O) (seq O (8 ^ L)))).
  { unfold surv_residues.
    generalize (seq O (8 ^ L)) as xs; intro xs.
    induction xs as [|x xs IH]; cbn [filter map sum_list length].
    - lia.
    - destruct (W_survives L x O) eqn:Hx.
      + cbn [length]; pose proof (W_surv_weight_ge L x O Hx); lia.
      + lia. }
  rewrite (Nat.pow_succ_r' 191 L); nia.
Qed.

(** Final Unconditional Power-Saving Almost-All Theorem:
    Every [NoDup] list [xs] of bad-[Z] starts [n1 <= M] ([n1 mod 3 = 2])
    with [8^L <= M < 8^(S L)] satisfies:
      [1528^L * length xs <= 37 * M * 1433^L],
    i.e. [#badZ(M) <= 37 * M * (1433/1528)^floor(log_8 M) = O(M^(1 - 0.030868))]. *)
Lemma filter_partition_length {A} (p : A -> bool) (xs : list A) :
  length xs = length (filter p xs) + length (filter (fun x => negb (p x)) xs).
Proof.
  induction xs as [|x xs IH]; cbn [filter length]; [lia | destruct (p x); cbn [negb length]; lia].
Qed.

Lemma NoDup_filter {A} (p : A -> bool) (xs : list A) :
  NoDup xs -> NoDup (filter p xs).
Proof.
  induction 1 as [|x xs Hni Hnd IH]; cbn [filter]; [constructor |].
  destruct (p x); [constructor; [rewrite filter_In; tauto | exact IH] | exact IH].
Qed.

Lemma NoDup_nat_bound (xs : list nat) (B : nat) :
  NoDup xs ->
  (forall x, In x xs -> x < B) ->
  length xs <= B.
Proof.
  intros Hnd Hlt.
  replace B with (length (seq O B)) by (rewrite seq_length; reflexivity).
  apply NoDup_incl_length; [exact Hnd |].
  intros x Hx; rewrite in_seq; split; [lia | exact (Hlt x Hx)].
Qed.

Theorem badZ_power_saving_list (L M : nat) (xs : list nat) :
  8 ^ L <= M ->
  M < 8 ^ (S L) ->
  NoDup xs ->
  (forall n1, In n1 xs ->
     n1 <= M /\ n1 mod 3 = 2%nat /\
     exists steps, W_hits_badZ_in steps (3 * n1 + 1)) ->
  1528 ^ L * length xs <= 37 * M * 1433 ^ L.
Proof.
  intros HMlo HMhi Hnd Hxs.
  set (p_small := fun n1 => 3 ^ L * (n1 / 3) <? 32 * 4 ^ L).
  set (xs_small := filter p_small xs).
  set (xs_large := filter (fun n1 => negb (p_small n1)) xs).
  pose proof (filter_partition_length p_small xs) as Hpart.
  (* 1. Bound xs_small: n1 |-> n1 / 3 is injective on n1 mod 3 = 2, and 3^L * m < 32 * 4^L *)
  assert (Hsmall : 191 ^ (S L) * length xs_small <= 33 * 191 * 1433 ^ L).
  { assert (Hp3 : 1 <= 3 ^ L) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    set (ms := map (fun n1 => n1 / 3) xs_small).
    assert (Hnd_ms : NoDup ms).
    { apply NoDup_map_inj; [apply NoDup_filter; exact Hnd |].
      intros a b Ha Hb Heq; unfold xs_small in Ha, Hb; rewrite filter_In in Ha, Hb.
      destruct (Hxs a (proj1 Ha)) as [_ [Ha3 _]].
      destruct (Hxs b (proj1 Hb)) as [_ [Hb3 _]].
      mod_arith. }
    assert (Hbound_ms : length ms <= (32 * 4 ^ L) / 3 ^ L + 1).
    { apply NoDup_nat_bound; [exact Hnd_ms |].
      intros m Hm; unfold ms in Hm; rewrite in_map_iff in Hm.
      destruct Hm as [n1 [<- Hn1]]; unfold xs_small in Hn1; rewrite filter_In in Hn1.
      destruct Hn1 as [_ Hsm]; unfold p_small in Hsm; apply Nat.ltb_lt in Hsm.
      pose proof (Nat.div_mod (32 * 4 ^ L) (3 ^ L) ltac:(lia)).
      pose proof (Nat.mod_upper_bound (32 * 4 ^ L) (3 ^ L) ltac:(lia)).
      nia. }
    assert (Hlen_sm : 3 ^ L * length xs_small <= 33 * 4 ^ L).
    { rewrite <- (map_length (fun n1 => n1 / 3) xs_small); fold ms.
      pose proof (Nat.div_mod (32 * 4 ^ L) (3 ^ L) ltac:(lia)).
      assert (H34 : 3 ^ L <= 4 ^ L) by (apply Nat.pow_le_mono_l; lia).
      nia. }
    assert (Hpow_cmp : 191 ^ L * 4 ^ L <= 3 ^ L * 1433 ^ L).
    { rewrite <- !Nat.pow_mul_l; apply Nat.pow_le_mono_l; lia. }
    rewrite (Nat.pow_succ_r' 191 L); nia. }
  (* 2. Bound xs_large: partition m = n1 / 3 < 3 * 8^L into 3 blocks of length 8^L *)
  assert (Hlarge : 191 ^ (S L) * length xs_large <= 639 * 1433 ^ L).
  { assert (Hp8 : 1 <= 8 ^ L) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    set (ms := map (fun n1 => n1 / 3) xs_large).
    assert (Hnd_ms : NoDup ms).
    { apply NoDup_map_inj; [apply NoDup_filter; exact Hnd |].
      intros a b Ha Hb Heq; unfold xs_large in Ha, Hb; rewrite filter_In in Ha, Hb.
      destruct (Hxs a (proj1 Ha)) as [_ [Ha3 _]].
      destruct (Hxs b (proj1 Hb)) as [_ [Hb3 _]].
      mod_arith. }
    assert (Hms_props : forall m, In m ms -> m < 3 * 8 ^ L /\ W_survives L (9 * m + 7) O = true).
    { intros m Hm; unfold ms in Hm; rewrite in_map_iff in Hm.
      destruct Hm as [n1 [<- Hn1]]; unfold xs_large in Hn1; rewrite filter_In in Hn1.
      destruct Hn1 as [Hin Hneg]; unfold p_small in Hneg; rewrite negb_true_iff in Hneg.
      apply Nat.ltb_ge in Hneg.
      destruct (Hxs n1 Hin) as [HleM [Hmod3 [steps Hhit]]].
      assert (Hn1_eq : n1 = 3 * (n1 / 3) + 2) by mod_arith.
      split.
      - rewrite Nat.pow_succ_r' in HMhi; lia.
      - replace (9 * (n1 / 3) + 7) with (3 * n1 + 1) by lia.
        apply (badZ_large_survives L steps (3 * n1 + 1)); [lia | | exact Hhit].
        replace (3 * n1 + 1 - 7) with (9 * (n1 / 3)) by lia; nia. }
    (* Helper: any block [j * 8^L, (j+1) * 8^L) has at most length (surv_residues L) elements *)
    assert (Hblk : forall j,
      length (filter (fun m => Nat.eqb (m / 8 ^ L) j) ms) <= length (surv_residues L)).
    { intro j; set (bj := filter (fun m => Nat.eqb (m / 8 ^ L) j) ms).
      rewrite <- (map_length (fun m => (9 * m + 7) mod 8 ^ L) bj).
      apply NoDup_incl_length.
      - apply NoDup_map_inj; [apply NoDup_filter; exact Hnd_ms |].
        intros a b Ha Hb Heq; unfold bj in Ha, Hb; rewrite filter_In in Ha, Hb.
        destruct Ha as [_ Haq], Hb as [_ Hbq];
          apply Nat.eqb_eq in Haq; apply Nat.eqb_eq in Hbq.
        pose proof (Nat.div_mod a (8 ^ L) ltac:(lia)) as Hda.
        pose proof (Nat.div_mod b (8 ^ L) ltac:(lia)) as Hdb.
        assert (Hmoda : (9 * (a mod 8 ^ L) + 7) mod 8 ^ L = (9 * (b mod 8 ^ L) + 7) mod 8 ^ L).
        { rewrite <- (mod_linear_compat (8 ^ L) 9 7 a (a mod 8 ^ L) ltac:(lia) ltac:(rewrite Nat.Div0.mod_mod; reflexivity)).
          rewrite <- (mod_linear_compat (8 ^ L) 9 7 b (b mod 8 ^ L) ltac:(lia) ltac:(rewrite Nat.Div0.mod_mod; reflexivity)).
          exact Heq. }
        pose proof (affine_mul9_mod_pow8_inj L 7 (a mod 8 ^ L) (b mod 8 ^ L)
                      (Nat.mod_upper_bound a (8 ^ L) ltac:(lia))
                      (Nat.mod_upper_bound b (8 ^ L) ltac:(lia)) Hmoda).
        lia.
      - intros r Hr; rewrite in_map_iff in Hr; destruct Hr as [m [<- Hm]].
        unfold bj in Hm; rewrite filter_In in Hm; destruct Hm as [Hmin _].
        destruct (Hms_props m Hmin) as [_ Hsurv].
        unfold surv_residues; rewrite filter_In, in_seq; split.
        + split; [lia | apply Nat.mod_upper_bound; lia].
        + rewrite <- (W_survives_mod_pow8 L (9 * m + 7) ((9 * m + 7) mod 8 ^ L) O);
            [exact Hsurv | rewrite Nat.Div0.mod_mod; reflexivity]. }
    (* Total length of ms <= b0 + b1 + b2 since every m in ms has m / 8^L in {0, 1, 2} *)
    assert (Hms_3 : length ms <=
      length (filter (fun m => Nat.eqb (m / 8 ^ L) 0%nat) ms) +
      length (filter (fun m => Nat.eqb (m / 8 ^ L) 1%nat) ms) +
      length (filter (fun m => Nat.eqb (m / 8 ^ L) 2%nat) ms)).
    { assert (Hgen : forall l, (forall m, In m l -> m / 8 ^ L < 3) ->
        length l <=
        length (filter (fun m => Nat.eqb (m / 8 ^ L) 0%nat) l) +
        length (filter (fun m => Nat.eqb (m / 8 ^ L) 1%nat) l) +
        length (filter (fun m => Nat.eqb (m / 8 ^ L) 2%nat) l)).
      { induction l as [|x l IH]; intro Hl; cbn [filter length]; [lia |].
        pose proof (Hl x (or_introl eq_refl)) as Hx.
        pose proof (IH (fun y Hy => Hl y (or_intror Hy))) as Hrest.
        destruct (x / 8 ^ L) as [|[|[|?]]]; cbn [Nat.eqb length]; lia. }
      apply Hgen; intros m Hm.
      destruct (Hms_props m Hm) as [Hlt _].
      pose proof (Nat.div_mod m (8 ^ L) ltac:(lia)); nia. }
    pose proof (Hblk 0%nat); pose proof (Hblk 1%nat); pose proof (Hblk 2%nat).
    pose proof (surv_residues_bound L).
    rewrite <- (map_length (fun n1 => n1 / 3) xs_large); fold ms; nia. }
  (* 3. Combine small + large and multiply by 8^L <= M *)
  assert (Hcomb : 191 ^ (S L) * length xs <= 37 * 191 * 1433 ^ L).
  { rewrite Hpart; fold xs_small xs_large; rewrite Nat.mul_add_distr_l; lia. }
  rewrite Nat.pow_succ_r' in Hcomb.
  assert (Hcomb2 : 191 ^ L * length xs <= 37 * 1433 ^ L) by nia.
  assert (H1528 : 1528 ^ L = 8 ^ L * 191 ^ L) by (rewrite <- Nat.pow_mul_l; reflexivity).
  rewrite H1528.
  assert (Hstep1 : 8 ^ L * 191 ^ L * length xs <= 8 ^ L * (37 * 1433 ^ L)) by nia.
  assert (Hstep2 : 8 ^ L * (37 * 1433 ^ L) <= M * (37 * 1433 ^ L)) by nia.
  nia.
Qed.

(** Decidable finite-horizon bad-[Z] counting function and corollary. *)
Fixpoint W_hits_badZ_within (H W0 : nat) : bool :=
  match H with
  | O => false
  | S H' =>
      match W_run (S H') W0 O with
      | WExitZ k' n' => (n' <? 12 * k' + 12) || W_hits_badZ_within H' W0
      | _ => W_hits_badZ_within H' W0
      end
  end.

Lemma W_hits_badZ_within_sound H W0 :
  W_hits_badZ_within H W0 = true ->
  exists steps, W_hits_badZ_in steps W0.
Proof.
  induction H as [|H IH]; intro Heq; cbn [W_hits_badZ_within] in Heq; [discriminate |].
  destruct (W_run (S H) W0 O) as [W' k' | n' | k' n'] eqn:Hrun;
    try exact (IH Heq).
  rewrite orb_true_iff in Heq; destruct Heq as [Hlt | Hrest].
  - apply Nat.ltb_lt in Hlt; exists (S H), k', n'; split; assumption.
  - exact (IH Hrest).
Qed.

Definition badZ_count_within (H M : nat) : nat :=
  length (filter (fun n1 => Nat.eqb (n1 mod 3) 2 && W_hits_badZ_within H (3 * n1 + 1)) (seq O (S M))).

Corollary badZ_power_saving_horizon (H L M : nat) :
  8 ^ L <= M ->
  M < 8 ^ (S L) ->
  1528 ^ L * badZ_count_within H M <= 37 * M * 1433 ^ L.
Proof.
  intros HMlo HMhi; unfold badZ_count_within.
  apply (badZ_power_saving_list L M _ HMlo HMhi).
  - apply NoDup_filter, seq_NoDup.
  - intros n1 Hn1; rewrite filter_In, in_seq, andb_true_iff in Hn1.
    destruct Hn1 as [[_ Hle] [Hmod Hhit]].
    apply Nat.eqb_eq in Hmod.
    split; [lia | split; [exact Hmod | exact (W_hits_badZ_within_sound H _ Hhit)]].
Qed.


(* ================================================================== *)
(* 8. Complete Raw-TM Soundness of emap_step & Non-Halting Reduction   *)
(* ================================================================== *)


Local Ltac prove_bounce_TT p :=
  match goal with
  | |- evalSeg (?m1, ?l1 ++ ?Lr, ?r1 ++ ?Rr) -->* evalSeg (?m2, ?l2 ++ ?Lr, ?r2 ++ ?Rr) =>
      exact (seg_run_ff_sound true true p Lr Rr (m1, l1, r1) (m2, l2, r2)
        ltac:(discriminate) ltac:(discriminate) ltac:(vm_compute; reflexivity))
  end.

Local Ltac prove_bounce_TF p :=
  match goal with
  | |- evalSeg (?m1, ?l1 ++ ?Lr, ?r1) -->* evalSeg (?m2, ?l2 ++ ?Lr, ?r2) =>
      let H := fresh "H" in
      pose proof (seg_run_ff_sound true false p Lr [] (m1, l1, r1) (m2, l2, r2)
        ltac:(discriminate) (fun _ => eq_refl) ltac:(vm_compute; reflexivity)) as H;
      cbn [fst snd] in H; rewrite !app_nil_r in H; exact H
  end.

Local Ltac prove_bounce_FT p :=
  match goal with
  | |- evalSeg (?m1, ?l1, ?r1 ++ ?Rr) -->* evalSeg (?m2, ?l2, ?r2 ++ ?Rr) =>
      let H := fresh "H" in
      pose proof (seg_run_ff_sound false true p [] Rr (m1, l1, r1) (m2, l2, r2)
        (fun _ => eq_refl) ltac:(discriminate) ltac:(vm_compute; reflexivity)) as H;
      cbn [fst snd] in H; rewrite !app_nil_r in H; exact H
  end.
Definition seg_1 (n : nat) : SegState :=
  (mEL, [], 5%nat :: repeat 1%nat n).

Definition seg_Y (k n : nat) : SegState :=
  (mEL, [], 5%nat :: repeat 1%nat n ++ [O] ++ repeat 1%nat k).

Definition seg_of (t : ETail) (n : nat) : SegState :=
  match t with
  | T1 => seg_1 n
  | TX k => seg_X k n
  | TY k => seg_Y k n
  | TZ k => seg_Z k n
  end.

(** Strict-progress entry bounce (24 fast steps, first step strictly [-->+]). *)
Local Lemma b_zh_init_plus Rrest :
  evalSeg (mEL, [], [5%nat; 1%nat; 1%nat; 1%nat; 1%nat] ++ Rrest) -->+
  evalSeg (mCR, [(3%nat, false); (2%nat, false); (O, false); (O, false)], [O; O; O] ++ Rrest).
Proof.
  eapply progress_evstep_trans.
  - apply seg_step_sound; cbn [app seg_step push0R]; reflexivity.
  - pose proof (seg_run_ff_sound false true 23%positive [] Rrest
      (mCR, [], [7%nat; 1%nat; 1%nat; 1%nat; 1%nat])
      (mCR, [(3%nat, false); (2%nat, false); (O, false); (O, false)], [O; O; O])
      (fun _ => eq_refl) ltac:(discriminate) ltac:(vm_compute; reflexivity)) as H.
    cbn [fst snd] in H; rewrite !app_nil_r in H; exact H.
Qed.

Local Lemma zh_init_gen_plus a Rrest :
  evalSeg (mEL, [], 5%nat :: repeat 1%nat (a + 4) ++ Rrest) -->+
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ [(2%nat, false); (O, false); (O, false)],
                [O; O; O] ++ Rrest).
Proof.
  replace (a + 4) with (4 + a) by lia; rewrite repeat_add, <- app_assoc.
  eapply progress_evstep_trans; [exact (b_zh_init_plus (repeat 1%nat a ++ Rrest)) |].
  exact (seg_loop_right_k a [(2%nat, false); (O, false); (O, false)] Rrest).
Qed.

(** Universal exit bounce from [(mCR, [(3,F)], [0;0;2] ++ 1^m ++ Rrest)] ([m >= 1]). *)
Local Lemma b_finish_1 Rrest :
  evalSeg (mCR, [(3%nat, false)], [O; O; 2%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mEL, [], [5%nat; 1%nat; 1%nat; 1%nat] ++ Rrest).
Proof. prove_bounce_FT 28%positive. Qed.

Local Lemma finish_left_k b c Rrest :
  1 <= b + c ->
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) b, [O; O; 2%nat] ++ repeat 1%nat c ++ Rrest) -->*
  evalSeg (mEL, [], 5%nat :: repeat 1%nat (b + c + 2) ++ Rrest).
Proof.
  intro Hbc.
  eapply evstep_trans.
  - pose proof (seg_loop_left_k b [] (repeat 1%nat c ++ Rrest)) as H.
    rewrite app_nil_r in H; exact H.
  - rewrite app_assoc, <- repeat_add.
    replace (b + c) with (1 + (b + c - 1)) at 1 by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_finish_1 (repeat 1%nat (b + c - 1) ++ Rrest)) |].
    cbn [app].
    replace (5%nat :: 1%nat :: 1%nat :: 1%nat :: repeat 1%nat (b + c - 1) ++ Rrest)
       with (5%nat :: repeat 1%nat (3 + (b + c - 1)) ++ Rrest) by (cbn [repeat app]; reflexivity).
    replace (3 + (b + c - 1)) with (b + c + 2) by lia; apply evstep_refl.
Qed.

(** Right-end bounces at [R = [0;0;0]] and T1 2-to-3 loop. *)
Local Lemma b_R_empty Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; 2%nat]).
Proof. prove_bounce_TF 24%positive. Qed.

Local Lemma b_R_empty_F1 Lrest :
  evalSeg (mCR, [(3%nat, false); (1%nat, false)] ++ Lrest, [O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false); (1%nat, false)] ++ Lrest, [O; O; 2%nat]).
Proof. prove_bounce_TF 24%positive. Qed.

Local Lemma sweep_left_from_empty m Lrest :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) m ++ (1%nat, false) :: Lrest, [O; O; O]) -->*
  evalSeg (mCR, (3%nat, false) :: (1%nat, false) :: Lrest, O :: O :: 2%nat :: repeat 1%nat m).
Proof.
  destruct m as [|m']; cbn [repeat app].
  - exact (b_R_empty_F1 Lrest).
  - eapply evstep_trans; [exact (b_R_empty (repeat (O, false) m' ++ (1%nat, false) :: Lrest)) |].
    pose proof (seg_loop_left_k (S m') ((1%nat, false) :: Lrest) []) as H;
      cbn [repeat app] in *; rewrite app_nil_r in H; exact H.
Qed.

(** Universal right-sweep across [1^m], bounce off empty right end, and sweep back to [(3,F)::(1,F)::Lrest]. *)
Local Lemma sweep_F1_roundtrip m Lrest :
  evalSeg (mCR, (3%nat, false) :: (1%nat, false) :: Lrest, O :: O :: O :: repeat 1%nat m) -->*
  evalSeg (mCR, (3%nat, false) :: (1%nat, false) :: Lrest, O :: O :: 2%nat :: repeat 1%nat m).
Proof.
  eapply evstep_trans; [rewrite <- (app_nil_r (repeat 1%nat m)); exact (seg_loop_right_k m ((1%nat, false) :: Lrest) []) |].
  exact (sweep_left_from_empty m Lrest).
Qed.

Local Lemma t1_step a Lrest :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 2) ++ (2%nat, false) :: Lrest, [O; O; O]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) 3 ++ Lrest, [O; O; O]).
Proof.
  replace (a + 2) with (1 + (a + 1)) by lia; rewrite repeat_add; cbn [repeat app].
  eapply evstep_trans; [exact (b_R_empty (repeat (O, false) (a + 1) ++ (2%nat, false) :: Lrest)) |].
  cbn [app].
  replace ((O, false) :: repeat (O, false) (a + 1) ++ (2%nat, false) :: Lrest)
     with (repeat (O, false) (2 + a) ++ (2%nat, false) :: Lrest)
    by (replace (2 + a) with (1 + (a + 1)) by lia; rewrite repeat_add; reflexivity).
  eapply evstep_trans; [pose proof (seg_loop_left_k (2 + a) ((2%nat, false) :: Lrest) []) as H; rewrite app_nil_r in H; exact H |].
  rewrite repeat_add; cbn [repeat app].
  eapply evstep_trans; [exact (b_L_2F Lrest (repeat 1%nat a)) |].
  cbn [app]; rewrite <- (app_nil_r (repeat 1%nat a));
    exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 3 ++ Lrest) []).
Qed.

Local Lemma t1_loop m a Lrest :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 2 * m) ++ (2%nat, false) :: Lrest, [O; O; O]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) (3 * m) ++ Lrest, [O; O; O]).
Proof.
  revert Lrest; induction m as [|m IH]; intro Lrest.
  - replace (a + 2 * 0) with a by lia; replace (3 * 0) with 0%nat by lia; cbn [repeat app]; apply evstep_refl.
  - replace (a + 2 * S m) with ((a + 2 * m) + 2) by lia.
    eapply evstep_trans; [exact (t1_step (a + 2 * m) Lrest) |].
    eapply evstep_trans; [exact (IH (repeat (O, false) 3 ++ Lrest)) |].
    rewrite app_assoc, <- repeat_add; replace (3 * m + 3) with (3 * S m) by lia; apply evstep_refl.
Qed.

Local Lemma b_t1_end0 Lrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat]).
Proof. prove_bounce_TF 107%positive. Qed.

Local Lemma b_t1_end1 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 4%nat]).
Proof. prove_bounce_TF 156%positive. Qed.

(** Finish from [T1]-loop state [(mCR, (3,F) :: 0F^a :: (2,F) :: 0F^b, [0;0;0])]! *)
Local Lemma t1_core_even m b :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (2 * m) ++ (2%nat, false) :: repeat (O, false) b, [O; O; O]) -->*
  evalSeg (seg_1 (3 * m + b + 7)).
Proof.
  replace (2 * m) with (0 + 2 * m) by lia.
  eapply evstep_trans; [exact (t1_loop m O (repeat (O, false) b)) |].
  cbn [repeat app]; rewrite <- repeat_add.
  eapply evstep_trans; [exact (b_t1_end0 (repeat (O, false) (3 * m + b))) |].
  cbn [app].
  eapply evstep_trans; [exact (finish_left_k (3 * m + b) 5%nat [] ltac:(lia)) |].
  unfold seg_1; rewrite app_nil_r; replace (3 * m + b + 5 + 2) with (3 * m + b + 7) by lia; apply evstep_refl.
Qed.

Local Lemma t1_core_odd m b :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (2 * m + 1) ++ (2%nat, false) :: repeat (O, false) b, [O; O; O]) -->*
  evalSeg (seg_X O (3 * m + b + 6)).
Proof.
  replace (2 * m + 1) with (1 + 2 * m) by lia.
  eapply evstep_trans; [exact (t1_loop m 1%nat (repeat (O, false) b)) |].
  cbn [repeat app]; rewrite <- repeat_add.
  eapply evstep_trans; [exact (b_t1_end1 (repeat (O, false) (3 * m + b))) |].
  cbn [app].
  eapply evstep_trans; [exact (finish_left_k (3 * m + b) 3%nat [4%nat] ltac:(lia)) |].
  unfold seg_X; rewrite app_nil_r; replace (3 * m + b + 3 + 2) with (3 * m + b + 6 - 1) by lia; apply evstep_refl.
Qed.

Lemma emap_T1_sound n :
  4 <= n ->
  evalSeg (seg_1 n) -->+
  evalSeg (if Nat.even n then seg_1 ((3 * n + 6) / 2) else seg_X O ((3 * n + 1) / 2)).
Proof.
  intro Hn; unfold seg_1.
  replace n with ((n - 4) + 4) at 1 by lia.
  rewrite <- (app_nil_r (repeat 1%nat ((n - 4) + 4))).
  eapply progress_evstep_trans; [exact (zh_init_gen_plus (n - 4) []) |].
  rewrite app_nil_r.
  replace [(2%nat, false); (O, false); (O, false)] with ((2%nat, false) :: repeat (O, false) 2) by reflexivity.
  destruct (Nat.even n) eqn:Hev.
  - apply Nat.even_spec in Hev; destruct Hev as [q Hq].
    replace (n - 4) with (2 * (q - 2)) by lia.
    eapply evstep_trans; [exact (t1_core_even (q - 2) 2) |].
    replace (3 * (q - 2) + 2 + 7) with ((3 * n + 6) / 2)
      by (subst n; replace (3 * (2 * q) + 6) with ((3 * q + 3) * 2) by lia; rewrite Nat.div_mul by lia; lia).
    apply evstep_refl.
  - rewrite <- Nat.negb_odd, negb_false_iff in Hev; apply Nat.odd_spec in Hev; destruct Hev as [q Hq].
    replace (n - 4) with (2 * (q - 2) + 1) by lia.
    eapply evstep_trans; [exact (t1_core_odd (q - 2) 2) |].
    replace (3 * (q - 2) + 2 + 6) with ((3 * n + 1) / 2)
      by (subst n; replace (3 * (2 * q + 1) + 1) with ((3 * q + 2) * 2) by lia; rewrite Nat.div_mul by lia; lia).
    apply evstep_refl.
Qed.

(** Unified XY 8-to-9 loop! *)
Local Lemma b_xy0_k1 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat]).
Proof. prove_bounce_TF 68%positive. Qed.

Local Lemma xy_pass_0 a k Lrest :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 4) ++ (2%nat, false) :: Lrest,
                O :: O :: O :: O :: repeat 1%nat k) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) 3 ++ Lrest,
                O :: O :: O :: 4%nat :: repeat 1%nat k).
Proof.
  destruct k as [|[|k']].
  - (* k = 0 *)
    cbn [repeat]; replace (a + 4) with (2 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_R_0_end (repeat (O, false) (a + 2) ++ (2%nat, false) :: Lrest)) |].
    cbn [app]; eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: Lrest) [4%nat]) |].
    replace (a + 2) with (2 + a) by lia; rewrite (repeat_add 1%nat 2%nat a), <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_L_2F Lrest (repeat 1%nat a ++ [4%nat])) |].
    cbn [app]; exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 3 ++ Lrest) [4%nat]).
  - (* k = 1 *)
    cbn [repeat]; replace (a + 4) with (2 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_xy0_k1 (repeat (O, false) (a + 2) ++ (2%nat, false) :: Lrest)) |].
    cbn [app]; eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: Lrest) [4%nat; 1%nat]) |].
    replace (a + 2) with (2 + a) by lia; rewrite (repeat_add 1%nat 2%nat a), <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_L_2F Lrest (repeat 1%nat a ++ [4%nat; 1%nat])) |].
    cbn [app]; exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 3 ++ Lrest) [4%nat; 1%nat]).
  - (* k = S (S k') >= 2 *)
    replace (a + 4) with ((a + 3) + 1) by lia.
    replace (S (S k')) with (k' + 2) by lia.
    rewrite <- (app_nil_r (repeat 1%nat (k' + 2))).
    eapply evstep_trans; [exact (zh_piece2 (a + 3) k' ((2%nat, false) :: Lrest) []) |].
    rewrite app_nil_r.
    eapply evstep_trans; [exact (sweep_left_from_empty k' (repeat (O, false) (a + 3 + 2) ++ (2%nat, false) :: Lrest)) |].
    replace (a + 3 + 2) with (3 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_L_1F (repeat (O, false) (a + 2) ++ (2%nat, false) :: Lrest) (repeat 1%nat k')) |].
    cbn [app].
    eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: Lrest) (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k')) |].
    replace (a + 2) with (2 + a) by lia; rewrite (repeat_add 1%nat 2%nat a), <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_L_2F Lrest (repeat 1%nat a ++ 4%nat :: 1%nat :: 1%nat :: repeat 1%nat k')) |].
    cbn [app].
    replace (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k') with (4%nat :: repeat 1%nat (k' + 2))
      by (replace (k' + 2) with (2 + k') by lia; rewrite repeat_add; reflexivity).
    exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 3 ++ Lrest) (4%nat :: repeat 1%nat (k' + 2))).
Qed.

Local Lemma xy_step_8 a b k :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 8) ++ (2%nat, false) :: repeat (O, false) b,
                O :: O :: O :: 4%nat :: repeat 1%nat k) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) (b + 9),
                O :: O :: O :: 4%nat :: repeat 1%nat k).
Proof.
  eapply evstep_trans.
  - replace (a + 8) with ((a + 6) + 2) by lia.
    exact (zh_piece1 (a + 6) (repeat (O, false) b) 2%nat (repeat 1%nat k) (or_intror eq_refl)).
  - eapply evstep_trans.
    + replace (a + 6) with ((a + 4) + 2) by lia.
      exact (zh_piece1 (a + 4) (repeat (O, false) 3 ++ repeat (O, false) b) O (repeat 1%nat k) (or_introl eq_refl)).
    + rewrite app_assoc, <- repeat_add.
      eapply evstep_trans; [exact (xy_pass_0 a k (repeat (O, false) 6 ++ repeat (O, false) b)) |].
      rewrite !app_assoc, <- !repeat_add; replace (3 + 6 + b) with (b + 9) by lia; apply evstep_refl.
Qed.

Local Lemma xy_loop_8 q r b k :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (r + 8 * q) ++ (2%nat, false) :: repeat (O, false) b,
                O :: O :: O :: 4%nat :: repeat 1%nat k) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) r ++ (2%nat, false) :: repeat (O, false) (b + 9 * q),
                O :: O :: O :: 4%nat :: repeat 1%nat k).
Proof.
  revert b; induction q as [|q IH]; intro b.
  - replace (r + 8 * 0) with r by lia; replace (b + 9 * 0) with b by lia; apply evstep_refl.
  - replace (r + 8 * S q) with ((r + 8 * q) + 8) by lia.
    eapply evstep_trans; [exact (xy_step_8 (r + 8 * q) b k) |].
    eapply evstep_trans; [exact (IH (b + 9)) |].
    replace (b + 9 + 9 * q) with (b + 9 * S q) by lia; apply evstep_refl.
Qed.

(** All residue ending framed bounces for XY_state r b k (r in 0..7). *)
Local Lemma b_end4_a0_k0 Lrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; 4%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 4%nat]).
Proof. prove_bounce_TF 129%positive. Qed.

Local Lemma b_end4_a0_k1 Lrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; 4%nat; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat]).
Proof. prove_bounce_TF 97%positive. Qed.

Local Lemma b_end4_a0_k2 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; 4%nat; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat; O] ++ Rrest).
Proof. prove_bounce_TT 97%positive. Qed.

Local Lemma b_end4_a1_k0 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; 4%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat]).
Proof. prove_bounce_TF 124%positive. Qed.

Local Lemma b_end4_a1_k1 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; 4%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat; O] ++ Rrest).
Proof. prove_bounce_TT 124%positive. Qed.

Local Lemma b_end2_a0_k0 Lrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; 2%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 1%nat; 1%nat]).
Proof. prove_bounce_TF 159%positive. Qed.

Local Lemma b_end2_a0_k1 Lrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; 2%nat; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 4%nat]).
Proof. prove_bounce_TF 190%positive. Qed.

Local Lemma b_end2_a0_k2 Lrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; 2%nat; 1%nat; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat]).
Proof. prove_bounce_TF 235%positive. Qed.

Local Lemma b_end2_a0_k3 Lrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; 2%nat; 1%nat; 1%nat; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 1%nat; 1%nat; 1%nat; 4%nat]).
Proof. prove_bounce_TF 285%positive. Qed.

Local Lemma b_end2_a0_k4_enter Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; 2%nat; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (3%nat, false); (O, false); (O, false); (O, false)] ++ Lrest, [O; O; O] ++ Rrest).
Proof. prove_bounce_TT 77%positive. Qed.

Local Lemma b_L_3F_11 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (2%nat, false); (O, false); (O, false); (1%nat, false)] ++ Lrest, [O; O; O] ++ Rrest).
Proof. prove_bounce_TT 52%positive. Qed.

Local Lemma b_end2_a1_k0 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; 2%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat]).
Proof. prove_bounce_TF 111%positive. Qed.

Local Lemma b_end2_a1_k1 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; 2%nat; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat; O]).
Proof. prove_bounce_TF 135%positive. Qed.

Local Lemma b_end2_a1_k2_enter Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; 2%nat; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (2%nat, false); (O, false); (O, false); (O, false)] ++ Lrest, [O; O; O] ++ Rrest).
Proof. prove_bounce_TT 86%positive. Qed.

Local Lemma b_end0_a0_k0 Lrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; O]).
Proof. prove_bounce_TF 67%positive. Qed.

Local Lemma b_end0_a0_k1 Lrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; O; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; O; 1%nat]).
Proof. prove_bounce_TF 91%positive. Qed.

Local Lemma b_end0_a0_k2_enter Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; O; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O] ++ Rrest).
Proof. prove_bounce_TT 17%positive. Qed.

Local Lemma b_end0_a1_k0 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat]).
Proof. prove_bounce_TF 106%positive. Qed.

Local Lemma b_end0_a1_k1 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; O; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 1%nat]).
Proof. prove_bounce_TF 130%positive. Qed.

Local Lemma b_end0_a2_k0 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 4%nat]).
Proof. prove_bounce_TF 147%positive. Qed.

Local Lemma b_end0_a2_k1 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; O; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 4%nat; 1%nat]).
Proof. prove_bounce_TF 195%positive. Qed.

Local Lemma b_end0_a3_k0 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 4%nat; 1%nat]).
Proof. prove_bounce_TF 200%positive. Qed.

Local Lemma b_end0_a3_k1 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; O; 1%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 4%nat; 1%nat; 1%nat]).
Proof. prove_bounce_TF 248%positive. Qed.

Local Lemma b_L_1F_f2_0 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (2%nat, false)] ++ Lrest, [O; O; 2%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; O; 1%nat] ++ Rrest).
Proof. prove_bounce_TT 49%positive. Qed.

Local Lemma b_L_1F_f2_1 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; 2%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; O; 1%nat; 1%nat] ++ Rrest).
Proof. prove_bounce_TT 74%positive. Qed.

Local Lemma b_L_1F_f2_2 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (O, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; 2%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 1%nat; 1%nat] ++ Rrest).
Proof. prove_bounce_TT 113%positive. Qed.

Local Lemma b_L_2F_r411_to0 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (O, false); (O, false); (O, false); (O, false); (O, false); (O, false)] ++ Lrest, [O; O; O] ++ Rrest).
Proof. prove_bounce_TT 75%positive. Qed.

Local Lemma b_L_2F_r1411_to0 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 4%nat; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (O, false); (1%nat, false); (O, false); (O, false); (O, false); (O, false); (O, false); (O, false)] ++ Lrest, [O; O; O] ++ Rrest).
Proof. prove_bounce_TT 104%positive. Qed.

(** Master 8-residue finisher for [XY_state r b k] ([b >= 1]). *)
Definition xy_res_target (r b k : nat) : ETail * nat :=
  match r with
  | 0%nat =>
      match k with
      | O => (TX O, b + 6)
      | S O => (T1, b + 7)
      | S (S k') => (TY k', b + 7)
      end
  | 1%nat =>
      match k with
      | O => (T1, b + 7)
      | S k' => (TY k', b + 7)
      end
  | 2%nat => (mult_tail k, b + 6)
  | 3%nat =>
      match k with
      | O => (T1, b + 10)
      | S k' => (TY k', b + 10)
      end
  | 4%nat => (TY k, b + 10)
  | 5%nat => (TX (S k), b + 9)
  | 6%nat => (TX k, b + 12)
  | _ (* 7 *) => (TX (S k), b + 12)
  end.

Lemma xy_res_sound r b k :
  r < 8 -> 1 <= b ->
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) r ++ (2%nat, false) :: repeat (O, false) b,
                O :: O :: O :: 4%nat :: repeat 1%nat k) -->*
  evalSeg (seg_of (fst (xy_res_target r b k)) (snd (xy_res_target r b k))).
Proof.
  intros Hr Hb.
  destruct r as [|[|[|[|[|[|[|[|?]]]]]]]]; try lia; cbn [xy_res_target fst snd repeat app].
  - (* r = 0 *)
    destruct k as [|[|k']]; cbn [repeat seg_of].
    + eapply evstep_trans; [exact (b_end4_a0_k0 (repeat (O, false) b)) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k b 3%nat [4%nat] ltac:(lia)) |].
      unfold seg_X; cbn [repeat app]; replace (b + 3 + 2) with (b + 6 - 1) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end4_a0_k1 (repeat (O, false) b)) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k b 5%nat [] ltac:(lia)) |].
      unfold seg_1; rewrite app_nil_r; replace (b + 5 + 2) with (b + 7) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end4_a0_k2 (repeat (O, false) b) (repeat 1%nat k')) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k b 5%nat (O :: repeat 1%nat k') ltac:(lia)) |].
      unfold seg_Y; replace (b + 5 + 2) with (b + 7) by lia; apply evstep_refl.
  - (* r = 1 *)
    destruct k as [|k']; cbn [repeat seg_of].
    + eapply evstep_trans; [exact (b_end4_a1_k0 (repeat (O, false) b)) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k b 5%nat [] ltac:(lia)) |].
      unfold seg_1; rewrite app_nil_r; replace (b + 5 + 2) with (b + 7) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end4_a1_k1 (repeat (O, false) b) (repeat 1%nat k')) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k b 5%nat (O :: repeat 1%nat k') ltac:(lia)) |].
      unfold seg_Y; replace (b + 5 + 2) with (b + 7) by lia; apply evstep_refl.
  - (* r = 2: mult_tail k *)
    eapply evstep_trans.
    { replace [(O, false); (O, false)] with (repeat (O, false) (0 + 2)) by reflexivity.
      exact (zh_piece1 O (repeat (O, false) b) 2%nat (repeat 1%nat k) (or_intror eq_refl)). }
    rewrite <- repeat_add; cbn [repeat app].
    destruct k as [|[|[|[|k4]]]].
    + (* k = 0 *)
      cbn [mult_tail repeat seg_of].
      eapply evstep_trans; [exact (b_end2_a0_k0 (repeat (O, false) (3 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (3 + b) O [4%nat; 1%nat; 1%nat; 1%nat] ltac:(lia)) |].
      unfold seg_X; replace (3 + b + 0 + 2) with (b + 6 - 1) by lia; apply evstep_refl.
    + (* k = 1 *)
      cbn [mult_tail repeat seg_of].
      eapply evstep_trans; [exact (b_end2_a0_k1 (repeat (O, false) (3 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (3 + b) O [4%nat; 1%nat; 4%nat] ltac:(lia)) |].
      unfold seg_Z; replace (3 + b + 0 + 2) with (b + 6 - 1) by lia; apply evstep_refl.
    + (* k = 2 *)
      cbn [mult_tail repeat seg_of].
      eapply evstep_trans; [exact (b_end2_a0_k2 (repeat (O, false) (3 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (3 + b) O [4%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat; 1%nat] ltac:(lia)) |].
      unfold seg_X; replace (3 + b + 0 + 2) with (b + 6 - 1) by lia; apply evstep_refl.
    + (* k = 3 *)
      cbn [mult_tail repeat seg_of].
      eapply evstep_trans; [exact (b_end2_a0_k3 (repeat (O, false) (3 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (3 + b) O [4%nat; 1%nat; 1%nat; 1%nat; 1%nat; 4%nat] ltac:(lia)) |].
      unfold seg_Z; replace (3 + b + 0 + 2) with (b + 6 - 1) by lia; apply evstep_refl.
    + (* k = S (S (S (S k4))) >= 4 *)
      set (k := S (S (S (S k4)))).
      replace (repeat 1%nat k) with ([1%nat; 1%nat] ++ repeat 1%nat (S (S k4))) by reflexivity.
      eapply evstep_trans; [exact (b_end2_a0_k4_enter (repeat (O, false) (3 + b)) (repeat 1%nat (S (S k4)))) |].
      cbn [app].
      eapply evstep_trans; [rewrite <- (app_nil_r (repeat 1%nat (S (S k4))));
        exact (seg_loop_right_k (S (S k4)) ((3%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b)) []) |].
      cbn [repeat app].
      eapply evstep_trans; [exact (b_R_empty (repeat (O, false) (S k4) ++ (3%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))) |].
      eapply evstep_trans; [pose proof (seg_loop_left_k (S (S k4)) ((3%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b)) []) as H;
        rewrite app_nil_r in H; exact H |].
      cbn [repeat app].
      eapply evstep_trans; [exact (b_L_3F_11 ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b)) (repeat 1%nat k4)) |].
      cbn [app].
      eapply evstep_trans; [rewrite <- (app_nil_r (repeat 1%nat k4));
        exact (seg_loop_right_k k4 ((2%nat, false) :: (O, false) :: (O, false) :: (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b)) []) |].
      unfold mult_tail; destruct (Nat.even k) eqn:Hev; cbn [seg_of].
      * (* even k = 2 * j + 4, k4 = 2 * j *)
        apply Nat.even_spec in Hev; destruct Hev as [q Hq].
        set (j := q - 2).
        assert (Hk4 : k4 = 0 + 2 * j) by (unfold k, j in *; lia).
        rewrite Hk4.
        eapply evstep_trans; [exact (t1_loop j O ((O, false) :: (O, false) :: (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))) |].
        cbn [repeat app].
        eapply evstep_trans; [exact (b_t1_end0 (repeat (O, false) (3 * j) ++ (O, false) :: (O, false) :: (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))) |].
        cbn [app].
        replace (repeat (O, false) (3 * j) ++ (O, false) :: (O, false) :: (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))
           with (repeat (O, false) (3 * j + 2) ++ (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))
          by (rewrite repeat_add, <- app_assoc; reflexivity).
        eapply evstep_trans; [exact (seg_loop_left_k (3 * j + 2) ((1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b)) [1%nat; 1%nat; 1%nat; 1%nat; 1%nat]) |].
        eapply evstep_trans; [exact (b_L_1F (repeat (O, false) (3 + b)) (repeat 1%nat (3 * j + 2) ++ [1%nat; 1%nat; 1%nat; 1%nat; 1%nat])) |].
        cbn [app].
        eapply evstep_trans; [exact (finish_left_k (3 + b) O (4%nat :: 1%nat :: 1%nat :: repeat 1%nat (3 * j + 2) ++ [1%nat; 1%nat; 1%nat; 1%nat; 1%nat]) ltac:(lia)) |].
        unfold seg_X; replace (3 + b + 0 + 2) with (b + 6 - 1) by lia.
        replace (1%nat :: 1%nat :: repeat 1%nat (3 * j + 2) ++ [1%nat; 1%nat; 1%nat; 1%nat; 1%nat])
           with (repeat 1%nat (3 * (k / 2) + 3)).
        { apply evstep_refl. }
        replace [1%nat; 1%nat; 1%nat; 1%nat; 1%nat] with (repeat 1%nat 5) by reflexivity.
        replace (1%nat :: 1%nat :: repeat 1%nat (3 * j + 2) ++ repeat 1%nat 5)
           with (repeat 1%nat 2 ++ repeat 1%nat (3 * j + 2) ++ repeat 1%nat 5) by reflexivity.
        rewrite <- !repeat_add; f_equal.
        assert (Hdiv : k / 2 = q) by (rewrite Hq; replace (2 * q) with (q * 2) by lia; rewrite Nat.div_mul by lia; reflexivity).
        unfold k, j in *; lia.
      * (* odd k = 2 * j + 5, k4 = 2 * j + 1 *)
        rewrite <- Nat.negb_odd, negb_false_iff in Hev; apply Nat.odd_spec in Hev; destruct Hev as [q Hq].
        set (j := q - 2).
        assert (Hk4 : k4 = 1 + 2 * j) by (unfold k, j in *; lia).
        rewrite Hk4.
        eapply evstep_trans; [exact (t1_loop j 1%nat ((O, false) :: (O, false) :: (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))) |].
        cbn [repeat app].
        eapply evstep_trans; [exact (b_t1_end1 (repeat (O, false) (3 * j) ++ (O, false) :: (O, false) :: (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))) |].
        cbn [app].
        replace (repeat (O, false) (3 * j) ++ (O, false) :: (O, false) :: (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))
           with (repeat (O, false) (3 * j + 2) ++ (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))
          by (rewrite repeat_add, <- app_assoc; reflexivity).
        eapply evstep_trans; [exact (seg_loop_left_k (3 * j + 2) ((1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b)) [1%nat; 1%nat; 1%nat; 4%nat]) |].
        eapply evstep_trans; [exact (b_L_1F (repeat (O, false) (3 + b)) (repeat 1%nat (3 * j + 2) ++ [1%nat; 1%nat; 1%nat; 4%nat])) |].
        cbn [app].
        eapply evstep_trans; [exact (finish_left_k (3 + b) O (4%nat :: 1%nat :: 1%nat :: repeat 1%nat (3 * j + 2) ++ [1%nat; 1%nat; 1%nat; 4%nat]) ltac:(lia)) |].
        unfold seg_Z; replace (3 + b + 0 + 2) with (b + 6 - 1) by lia.
        replace (1%nat :: 1%nat :: repeat 1%nat (3 * j + 2) ++ [1%nat; 1%nat; 1%nat; 4%nat])
           with (repeat 1%nat ((3 * k + 1) / 2 - 1) ++ [4%nat]).
        { apply evstep_refl. }
        replace [1%nat; 1%nat; 1%nat; 4%nat] with (repeat 1%nat 3 ++ [4%nat]) by reflexivity.
        replace (1%nat :: 1%nat :: repeat 1%nat (3 * j + 2) ++ repeat 1%nat 3 ++ [4%nat])
           with (repeat 1%nat 2 ++ repeat 1%nat (3 * j + 2) ++ repeat 1%nat 3 ++ [4%nat]) by reflexivity.
        rewrite !app_assoc, <- !repeat_add; f_equal; f_equal.
        assert (Hdiv : (3 * k + 1) / 2 = 3 * q + 2).
        { rewrite Hq; replace (3 * (2 * q + 1) + 1) with ((3 * q + 2) * 2) by lia; rewrite Nat.div_mul by lia; reflexivity. }
        unfold k, j in *; lia.
  - (* r = 3 *)
    eapply evstep_trans.
    { replace [(O, false); (O, false); (O, false)] with (repeat (O, false) (1 + 2)) by reflexivity.
      exact (zh_piece1 1%nat (repeat (O, false) b) 2%nat (repeat 1%nat k) (or_intror eq_refl)). }
    rewrite <- repeat_add; cbn [repeat app].
    destruct k as [|[|k']]; cbn [repeat seg_of].
    + eapply evstep_trans; [exact (b_end2_a1_k0 (repeat (O, false) (3 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (3 + b) 5%nat [] ltac:(lia)) |].
      unfold seg_1; rewrite app_nil_r; replace (3 + b + 5 + 2) with (b + 10) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end2_a1_k1 (repeat (O, false) (3 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (3 + b) 5%nat [O] ltac:(lia)) |].
      unfold seg_Y; cbn [repeat app]; replace (3 + b + 5 + 2) with (b + 10) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end2_a1_k2_enter (repeat (O, false) (3 + b)) (repeat 1%nat k')) |].
      cbn [app].
      eapply evstep_trans; [exact (sweep_F1_roundtrip k' ((2%nat, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b))) |].
      eapply evstep_trans; [exact (b_L_1F_f2_0 ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b)) (repeat 1%nat k')) |].
      cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (3 + b)) with (repeat (O, false) (6 + b))
        by (replace (6 + b) with (3 + (3 + b)) by lia; rewrite repeat_add; reflexivity).
      eapply evstep_trans; [exact (finish_left_k (6 + b) 2%nat (O :: 1%nat :: repeat 1%nat k') ltac:(lia)) |].
      unfold seg_Y; replace (6 + b + 2 + 2) with (b + 10) by lia; apply evstep_refl.
  - (* r = 4 *)
    eapply evstep_trans.
    { replace [(O, false); (O, false); (O, false); (O, false)] with (repeat (O, false) (2 + 2)) by reflexivity.
      exact (zh_piece1 2%nat (repeat (O, false) b) 2%nat (repeat 1%nat k) (or_intror eq_refl)). }
    eapply evstep_trans.
    { replace (repeat (O, false) 2) with (repeat (O, false) (0 + 2)) by reflexivity.
      exact (zh_piece1 O (repeat (O, false) 3 ++ repeat (O, false) b) O (repeat 1%nat k) (or_introl eq_refl)). }
    rewrite app_assoc, <- !repeat_add; replace (3 + 3 + b) with (6 + b) by lia; cbn [repeat app].
    destruct k as [|[|k']]; cbn [repeat seg_of].
    + eapply evstep_trans; [exact (b_end0_a0_k0 (repeat (O, false) (6 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) 2%nat [O] ltac:(lia)) |].
      unfold seg_Y; cbn [repeat app]; replace (6 + b + 2 + 2) with (b + 10) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end0_a0_k1 (repeat (O, false) (6 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) 2%nat [O; 1%nat] ltac:(lia)) |].
      unfold seg_Y; cbn [repeat app]; replace (6 + b + 2 + 2) with (b + 10) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end0_a0_k2_enter (repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app].
      eapply evstep_trans; [exact (sweep_F1_roundtrip k' ((O, false) :: (2%nat, false) :: repeat (O, false) (6 + b))) |].
      eapply evstep_trans; [exact (b_L_1F_f2_1 (repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) 2%nat (O :: 1%nat :: 1%nat :: repeat 1%nat k') ltac:(lia)) |].
      unfold seg_Y; replace (6 + b + 2 + 2) with (b + 10) by lia; apply evstep_refl.
  - (* r = 5 *)
    eapply evstep_trans.
    { replace [(O, false); (O, false); (O, false); (O, false); (O, false)] with (repeat (O, false) (3 + 2)) by reflexivity.
      exact (zh_piece1 3%nat (repeat (O, false) b) 2%nat (repeat 1%nat k) (or_intror eq_refl)). }
    eapply evstep_trans.
    { replace (repeat (O, false) 3) with (repeat (O, false) (1 + 2)) by reflexivity.
      exact (zh_piece1 1%nat (repeat (O, false) 3 ++ repeat (O, false) b) O (repeat 1%nat k) (or_introl eq_refl)). }
    rewrite app_assoc, <- !repeat_add; replace (3 + 3 + b) with (6 + b) by lia; cbn [repeat app].
    destruct k as [|[|k']]; cbn [repeat seg_of].
    + eapply evstep_trans; [exact (b_end0_a1_k0 (repeat (O, false) (6 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) O [4%nat; 1%nat] ltac:(lia)) |].
      unfold seg_X; replace (6 + b + 0 + 2) with (b + 9 - 1) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end0_a1_k1 (repeat (O, false) (6 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) O [4%nat; 1%nat; 1%nat] ltac:(lia)) |].
      unfold seg_X; replace (6 + b + 0 + 2) with (b + 9 - 1) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_R_0_11 ((2%nat, false) :: repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app].
      eapply evstep_trans; [exact (sweep_F1_roundtrip k' ((O, false) :: (O, false) :: (2%nat, false) :: repeat (O, false) (6 + b))) |].
      eapply evstep_trans; [exact (b_L_1F_f2_2 (repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) O (4%nat :: 1%nat :: 1%nat :: 1%nat :: repeat 1%nat k') ltac:(lia)) |].
      unfold seg_X; replace (6 + b + 0 + 2) with (b + 9 - 1) by lia; apply evstep_refl.
  - (* r = 6 *)
    eapply evstep_trans.
    { replace [(O, false); (O, false); (O, false); (O, false); (O, false); (O, false)] with (repeat (O, false) (4 + 2)) by reflexivity.
      exact (zh_piece1 4%nat (repeat (O, false) b) 2%nat (repeat 1%nat k) (or_intror eq_refl)). }
    eapply evstep_trans.
    { replace (repeat (O, false) 4) with (repeat (O, false) (2 + 2)) by reflexivity.
      exact (zh_piece1 2%nat (repeat (O, false) 3 ++ repeat (O, false) b) O (repeat 1%nat k) (or_introl eq_refl)). }
    rewrite app_assoc, <- !repeat_add; replace (3 + 3 + b) with (6 + b) by lia; cbn [repeat app].
    destruct k as [|[|k']]; cbn [repeat seg_of].
    + eapply evstep_trans; [exact (b_end0_a2_k0 (repeat (O, false) (6 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) 3%nat [4%nat] ltac:(lia)) |].
      unfold seg_X; cbn [repeat app]; replace (6 + b + 3 + 2) with (b + 12 - 1) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end0_a2_k1 (repeat (O, false) (6 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) 3%nat [4%nat; 1%nat] ltac:(lia)) |].
      unfold seg_X; replace (6 + b + 3 + 2) with (b + 12 - 1) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_R_0_11 ((O, false) :: (2%nat, false) :: repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app].
      eapply evstep_trans; [exact (sweep_F1_roundtrip k' ((O, false) :: (O, false) :: (O, false) :: (2%nat, false) :: repeat (O, false) (6 + b))) |].
      eapply evstep_trans; [exact (b_L_1F ((2%nat, false) :: repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app].
      eapply evstep_trans; [exact (b_L_2F_r411_to0 (repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app].
      eapply evstep_trans; [exact (sweep_F1_roundtrip k' ((O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b))) |].
      eapply evstep_trans; [exact (b_L_1F ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b)) with (repeat (O, false) (9 + b))
        by (replace (9 + b) with (3 + (6 + b)) by lia; rewrite repeat_add; reflexivity).
      eapply evstep_trans; [exact (finish_left_k (9 + b) O (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k') ltac:(lia)) |].
      unfold seg_X; replace (9 + b + 0 + 2) with (b + 12 - 1) by lia; apply evstep_refl.
  - (* r = 7 *)
    eapply evstep_trans.
    { replace [(O, false); (O, false); (O, false); (O, false); (O, false); (O, false); (O, false)] with (repeat (O, false) (5 + 2)) by reflexivity.
      exact (zh_piece1 5%nat (repeat (O, false) b) 2%nat (repeat 1%nat k) (or_intror eq_refl)). }
    eapply evstep_trans.
    { replace (repeat (O, false) 5) with (repeat (O, false) (3 + 2)) by reflexivity.
      exact (zh_piece1 3%nat (repeat (O, false) 3 ++ repeat (O, false) b) O (repeat 1%nat k) (or_introl eq_refl)). }
    rewrite app_assoc, <- !repeat_add; replace (3 + 3 + b) with (6 + b) by lia; cbn [repeat app].
    destruct k as [|[|k']]; cbn [repeat seg_of].
    + eapply evstep_trans; [exact (b_end0_a3_k0 (repeat (O, false) (6 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) 3%nat [4%nat; 1%nat] ltac:(lia)) |].
      unfold seg_X; replace (6 + b + 3 + 2) with (b + 12 - 1) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_end0_a3_k1 (repeat (O, false) (6 + b))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (6 + b) 3%nat [4%nat; 1%nat; 1%nat] ltac:(lia)) |].
      unfold seg_X; replace (6 + b + 3 + 2) with (b + 12 - 1) by lia; apply evstep_refl.
    + eapply evstep_trans; [exact (b_R_0_11 ((O, false) :: (O, false) :: (2%nat, false) :: repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app].
      eapply evstep_trans; [exact (sweep_F1_roundtrip k' ((O, false) :: (O, false) :: (O, false) :: (O, false) :: (2%nat, false) :: repeat (O, false) (6 + b))) |].
      eapply evstep_trans; [exact (b_L_1F ((O, false) :: (2%nat, false) :: repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app].
      eapply evstep_trans; [exact (seg_loop_left_k 1%nat ((2%nat, false) :: repeat (O, false) (6 + b)) (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k')) |].
      cbn [repeat app].
      eapply evstep_trans; [exact (b_L_2F_r1411_to0 (repeat (O, false) (6 + b)) (repeat 1%nat k')) |].
      cbn [app].
      eapply evstep_trans; [rewrite <- (app_nil_r (repeat 1%nat k'));
        exact (seg_loop_right_k k' ((O, false) :: (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b)) []) |].
      replace (repeat (O, false) k' ++ (O, false) :: (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b))
         with ((O, false) :: repeat (O, false) k' ++ (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b))
        by (clear; induction k'; cbn [repeat app]; [reflexivity | f_equal; assumption]).
      eapply evstep_trans; [exact (b_R_empty (repeat (O, false) k' ++ (1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b))) |].
      eapply evstep_trans; [pose proof (seg_loop_left_k (S k') ((1%nat, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b)) []) as H;
        rewrite app_nil_r in H; exact H |].
      eapply evstep_trans; [exact (b_L_1F ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b)) (repeat 1%nat (S k'))) |].
      cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b)) with (repeat (O, false) (9 + b))
        by (replace (9 + b) with (3 + (6 + b)) by lia; rewrite repeat_add; reflexivity).
      eapply evstep_trans; [exact (finish_left_k (9 + b) O (4%nat :: 1%nat :: 1%nat :: 1%nat :: repeat 1%nat k') ltac:(lia)) |].
      unfold seg_X; replace (9 + b + 0 + 2) with (b + 12 - 1) by lia; apply evstep_refl.
Qed.

Local Ltac solve_div8 :=
  repeat match goal with
  | |- context [?a / 8] =>
      let q := fresh "q" in let r := fresh "r" in
      pose proof (Nat.div_mod a 8 ltac:(lia));
      pose proof (Nat.mod_upper_bound a 8 ltac:(lia));
      set (q := a / 8) in *; set (r := a mod 8) in *; clearbody q r
  end; lia.

Lemma emap_TX_sound k n t' n' :
  5 <= n ->
  emap_step (TX k) n = Some (t', n') ->
  evalSeg (seg_X k n) -->+ evalSeg (seg_of t' n').
Proof.
  intros Hn Hstep.
  unfold seg_X; replace (n - 1) with ((n - 5) + 4) by lia.
  eapply progress_evstep_trans; [exact (zh_init_gen_plus (n - 5) (4%nat :: repeat 1%nat k)) |].
  replace [(2%nat, false); (O, false); (O, false)] with ((2%nat, false) :: repeat (O, false) 2) by reflexivity.
  set (q := (n - 5) / 8); set (r := (n - 5) mod 8).
  pose proof (Nat.div_mod (n - 5) 8 ltac:(lia)) as Hdm; fold q r in Hdm.
  pose proof (Nat.mod_upper_bound (n - 5) 8 ltac:(lia)) as Hub; fold r in Hub.
  replace (n - 5) with (r + 8 * q) by lia.
  eapply evstep_trans; [exact (xy_loop_8 q r 2%nat k) |].
  eapply evstep_trans; [exact (xy_res_sound r (2 + 9 * q) k Hub ltac:(lia)) |].
  assert (Heq : (t', n') = xy_res_target r (2 + 9 * q) k).
  { cbn [emap_step] in Hstep.
    pose proof (Nat.div_mod n 8 ltac:(lia)) as Hdn.
    pose proof (Nat.mod_upper_bound n 8 ltac:(lia)) as Hun.
    unfold xy_res_target; destruct r as [|[|[|[|[|[|[|[|?]]]]]]]]; try lia;
      [ replace (n mod 8) with 5%nat in Hstep by lia; destruct k as [|[|k']]; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 6%nat in Hstep by lia; destruct k as [|k']; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 7%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 0%nat in Hstep by lia; destruct k as [|k']; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 1%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 2%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 3%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 4%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8 ]. }
  rewrite <- Heq; apply evstep_refl.
Qed.

Lemma emap_TY_sound k n t' n' :
  8 <= n ->
  emap_step (TY k) n = Some (t', n') ->
  evalSeg (seg_Y k n) -->+ evalSeg (seg_of t' n').
Proof.
  intros Hn Hstep.
  unfold seg_Y; replace n with ((n - 4) + 4) at 1 by lia.
  eapply progress_evstep_trans; [exact (zh_init_gen_plus (n - 4) (O :: repeat 1%nat k)) |].
  replace [(2%nat, false); (O, false); (O, false)] with ((2%nat, false) :: repeat (O, false) 2) by reflexivity.
  replace (n - 4) with ((n - 8) + 4) by lia.
  eapply evstep_trans; [exact (xy_pass_0 (n - 8) k (repeat (O, false) 2)) |].
  rewrite <- repeat_add; replace (3 + 2) with 5%nat by lia.
  set (q := (n - 8) / 8); set (r := (n - 8) mod 8).
  pose proof (Nat.div_mod (n - 8) 8 ltac:(lia)) as Hdm; fold q r in Hdm.
  pose proof (Nat.mod_upper_bound (n - 8) 8 ltac:(lia)) as Hub; fold r in Hub.
  replace (n - 8) with (r + 8 * q) by lia.
  eapply evstep_trans; [exact (xy_loop_8 q r 5%nat k) |].
  eapply evstep_trans; [exact (xy_res_sound r (5 + 9 * q) k Hub ltac:(lia)) |].
  assert (Heq : (t', n') = xy_res_target r (5 + 9 * q) k).
  { cbn [emap_step] in Hstep.
    pose proof (Nat.div_mod n 8 ltac:(lia)) as Hdn.
    pose proof (Nat.mod_upper_bound n 8 ltac:(lia)) as Hun.
    unfold xy_res_target; destruct r as [|[|[|[|[|[|[|[|?]]]]]]]]; try lia;
      [ replace (n mod 8) with 0%nat in Hstep by lia; destruct k as [|[|k']]; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 1%nat in Hstep by lia; destruct k as [|k']; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 2%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 3%nat in Hstep by lia; destruct k as [|k']; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 4%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 5%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 6%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8
      | replace (n mod 8) with 7%nat in Hstep by lia; inversion Hstep; subst; f_equal; try reflexivity; solve_div8 ]. }
  rewrite <- Heq; apply evstep_refl.
Qed.

(** Good [TZ k n] soundness ([2 <= k /\ 12 * k + 12 <= n])! *)
Local Lemma b_R_dec2_F1 Lrest d Rrest :
  (d = O \/ d = 2%nat) ->
  evalSeg (mCR, [(3%nat, false); (1%nat, false)] ++ Lrest, [O; O; O; d + 2] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (1%nat, false)] ++ Lrest, [O; O; 2%nat; d] ++ Rrest).
Proof.
  intros [-> | ->]; cbn [Nat.add]; prove_bounce_TT 24%positive.
Qed.

Local Lemma b_R_0_end_F1_3 Lrest :
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (O, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 4%nat]).
Proof. prove_bounce_TF 63%positive. Qed.

Local Lemma tz_pass_v_right k Lrest v :
  (v = O \/ v = 2%nat) ->
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) k ++ (1%nat, false) :: Lrest, [O; O; O; v + 2]) -->*
  evalSeg (mCR, (3%nat, false) :: (1%nat, false) :: Lrest, [O; O; 2%nat] ++ repeat 1%nat k ++ [v]).
Proof.
  intro Hv; destruct k as [|k']; cbn [repeat app].
  - pose proof (b_R_dec2_F1 Lrest v [] Hv) as H; rewrite !app_nil_r in H; exact H.
  - eapply evstep_trans.
    + pose proof (b_R_dec2 (repeat (O, false) k' ++ (1%nat, false) :: Lrest) v [] Hv) as H;
        rewrite !app_nil_r in H; exact H.
    + cbn [app]; exact (seg_loop_left_k (S k') ((1%nat, false) :: Lrest) [v]).
Qed.

Local Lemma tz_pass_v a k Lrest v :
  (v = O \/ v = 2%nat) ->
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 8) ++ (2%nat, false) :: Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat (k + 2) ++ [v + 2]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) 9 ++ Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat (k + 2) ++ [v]).
Proof.
  intro Hv.
  eapply evstep_trans; [replace (a + 8) with ((a + 6) + 2) by lia;
    exact (zh_piece1 (a + 6) Lrest 2%nat (repeat 1%nat (k + 2) ++ [v + 2]) (or_intror eq_refl)) |].
  eapply evstep_trans; [replace (a + 6) with ((a + 4) + 2) by lia;
    exact (zh_piece1 (a + 4) (repeat (O, false) 3 ++ Lrest) O (repeat 1%nat (k + 2) ++ [v + 2]) (or_introl eq_refl)) |].
  rewrite app_assoc, <- repeat_add.
  eapply evstep_trans; [replace (a + 4) with ((a + 3) + 1) by lia;
    exact (zh_piece2 (a + 3) k ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) [v + 2]) |].
  eapply evstep_trans; [exact (tz_pass_v_right k (repeat (O, false) (a + 3 + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest) v Hv) |].
  replace (a + 3 + 2) with (3 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
  eapply evstep_trans; [exact (b_L_1F (repeat (O, false) (a + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest) (repeat 1%nat k ++ [v])) |].
  cbn [app]; eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k ++ [v])) |].
  replace (a + 2) with (2 + a) by lia; rewrite (repeat_add 1%nat 2%nat a), <- app_assoc; cbn [repeat app].
  eapply evstep_trans; [exact (b_L_2F (repeat (O, false) 6 ++ Lrest) (repeat 1%nat a ++ 4%nat :: 1%nat :: 1%nat :: repeat 1%nat k ++ [v])) |].
  cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) 6 ++ Lrest) with (repeat (O, false) 9 ++ Lrest) by reflexivity.
  replace (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k ++ [v]) with (4%nat :: repeat 1%nat (k + 2) ++ [v])
    by (replace (k + 2) with (2 + k) by lia; rewrite repeat_add; reflexivity).
  exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 9 ++ Lrest) (4%nat :: repeat 1%nat (k + 2) ++ [v])).
Qed.

Local Lemma b_R_0_end_0F_F1 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (1%nat, false); (O, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 4%nat]).
Proof. prove_bounce_TF 79%positive. Qed.

Local Lemma tz_pass_0 a k Lrest :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 8) ++ (2%nat, false) :: Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat (k + 2) ++ [O]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) 9 ++ Lrest,
                [O; O; O; 4%nat] ++ repeat 1%nat k ++ [4%nat]).
Proof.
  eapply evstep_trans; [replace (a + 8) with ((a + 6) + 2) by lia;
    exact (zh_piece1 (a + 6) Lrest 2%nat (repeat 1%nat (k + 2) ++ [O]) (or_intror eq_refl)) |].
  eapply evstep_trans; [replace (a + 6) with ((a + 4) + 2) by lia;
    exact (zh_piece1 (a + 4) (repeat (O, false) 3 ++ Lrest) O (repeat 1%nat (k + 2) ++ [O]) (or_introl eq_refl)) |].
  rewrite app_assoc, <- repeat_add.
  eapply evstep_trans; [replace (a + 4) with ((a + 3) + 1) by lia;
    exact (zh_piece2 (a + 3) k ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) [O]) |].
  destruct k as [|[|k']].
  - (* k = 0 *)
    cbn [repeat app]; replace (a + 3 + 2) with (3 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_R_0_end_F1_3 (repeat (O, false) (a + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest)) |].
    cbn [app]; eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) [4%nat; 4%nat]) |].
    replace (a + 2) with (2 + a) by lia; rewrite (repeat_add 1%nat 2%nat a), <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_L_2F (repeat (O, false) 6 ++ Lrest) (repeat 1%nat a ++ [4%nat; 4%nat])) |].
    cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) 6 ++ Lrest) with (repeat (O, false) 9 ++ Lrest) by reflexivity.
    exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 9 ++ Lrest) [4%nat; 4%nat]).
  - (* k = 1 *)
    cbn [repeat app]; replace (a + 3 + 2) with (3 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_R_0_end_0F_F1 (repeat (O, false) (a + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest)) |].
    cbn [app]; eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) [4%nat; 1%nat; 4%nat]) |].
    replace (a + 2) with (2 + a) by lia; rewrite (repeat_add 1%nat 2%nat a), <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_L_2F (repeat (O, false) 6 ++ Lrest) (repeat 1%nat a ++ [4%nat; 1%nat; 4%nat])) |].
    cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) 6 ++ Lrest) with (repeat (O, false) 9 ++ Lrest) by reflexivity.
    exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 9 ++ Lrest) [4%nat; 1%nat; 4%nat]).
  - (* k = S (S k') >= 2 *)
    replace (S (S k')) with (2 + k') by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_R_0_end (repeat (O, false) k' ++ (1%nat, false) :: repeat (O, false) (a + 3 + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest)) |].
    cbn [app]; eapply evstep_trans; [exact (seg_loop_left_k k' ((1%nat, false) :: repeat (O, false) (a + 3 + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest) [4%nat]) |].
    replace (a + 3 + 2) with (3 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_L_1F (repeat (O, false) (a + 2) ++ (2%nat, false) :: repeat (O, false) 6 ++ Lrest) (repeat 1%nat k' ++ [4%nat])) |].
    cbn [app]; eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: repeat (O, false) 6 ++ Lrest) (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k' ++ [4%nat])) |].
    replace (a + 2) with (2 + a) by lia; rewrite (repeat_add 1%nat 2%nat a), <- app_assoc; cbn [repeat app].
    eapply evstep_trans; [exact (b_L_2F (repeat (O, false) 6 ++ Lrest) (repeat 1%nat a ++ 4%nat :: 1%nat :: 1%nat :: repeat 1%nat k' ++ [4%nat])) |].
    cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) 6 ++ Lrest) with (repeat (O, false) 9 ++ Lrest) by reflexivity.
    replace (4%nat :: 1%nat :: 1%nat :: repeat 1%nat k' ++ [4%nat]) with (4%nat :: repeat 1%nat (2 + k') ++ [4%nat])
      by (rewrite repeat_add; reflexivity).
    exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) 9 ++ Lrest) (4%nat :: repeat 1%nat (2 + k') ++ [4%nat])).
Qed.

Local Lemma tz_step_24 a k b :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 24) ++ (2%nat, false) :: repeat (O, false) b,
                [O; O; O; 4%nat] ++ repeat 1%nat (k + 2) ++ [4%nat]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) (b + 27),
                [O; O; O; 4%nat] ++ repeat 1%nat k ++ [4%nat]).
Proof.
  eapply evstep_trans; [replace (a + 24) with ((a + 16) + 8) by lia;
    exact (tz_pass_v (a + 16) k (repeat (O, false) b) 2%nat (or_intror eq_refl)) |].
  eapply evstep_trans; [replace (a + 16) with ((a + 8) + 8) by lia;
    exact (tz_pass_v (a + 8) k (repeat (O, false) 9 ++ repeat (O, false) b) O (or_introl eq_refl)) |].
  rewrite app_assoc, <- repeat_add.
  eapply evstep_trans; [exact (tz_pass_0 a k (repeat (O, false) 18 ++ repeat (O, false) b)) |].
  rewrite !app_assoc, <- !repeat_add; replace (9 + 18 + b) with (b + 27) by lia; apply evstep_refl.
Qed.

Local Lemma tz_loop_24 j a k b :
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 24 * j) ++ (2%nat, false) :: repeat (O, false) b,
                [O; O; O; 4%nat] ++ repeat 1%nat (k + 2 * j) ++ [4%nat]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) (b + 27 * j),
                [O; O; O; 4%nat] ++ repeat 1%nat k ++ [4%nat]).
Proof.
  revert b; induction j as [|j IH]; intro b.
  - replace (a + 24 * 0) with a by lia; replace (k + 2 * 0) with k by lia; replace (b + 27 * 0) with b by lia; apply evstep_refl.
  - replace (a + 24 * S j) with ((a + 24 * j) + 24) by lia.
    replace (k + 2 * S j) with ((k + 2 * j) + 2) by lia.
    eapply evstep_trans; [exact (tz_step_24 (a + 24 * j) (k + 2 * j) b) |].
    eapply evstep_trans; [exact (IH (b + 27)) |].
    replace (b + 27 + 27 * j) with (b + 27 * S j) by lia; apply evstep_refl.
Qed.

(** Base reductions for good [TZ]: [k = 1] ([R = [0;0;0;4;4]]) and [k = 2] ([R = [0;0;0;4;1;4]]). *)
Local Lemma b_tz1_0_4 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O; 4%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 2%nat]).
Proof. prove_bounce_TF 44%positive. Qed.

Local Lemma b_tz1_0_2 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O; 2%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; O]).
Proof. prove_bounce_TF 44%positive. Qed.

Local Lemma b_tz1_0_0 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O; O; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 1%nat; 1%nat; 1%nat; 1%nat]).
Proof. prove_bounce_TF 49%positive. Qed.

Local Lemma b_tz1_a3 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; 4%nat; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat] ++ repeat 1%nat 14).
Proof. prove_bounce_TF 355%positive. Qed.

Local Lemma b_tz1_a4 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false); (O, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O; 4%nat; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat] ++ repeat 1%nat 12 ++ [4%nat]).
Proof. prove_bounce_TF 413%positive. Qed.

Local Lemma b_tz2_0_1_4 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O; 1%nat; 4%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; 2%nat]).
Proof. prove_bounce_TF 68%positive. Qed.

Local Lemma b_tz2_0_1_2 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O; 1%nat; 2%nat]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 4%nat; 1%nat; O]).
Proof. prove_bounce_TF 68%positive. Qed.

Local Lemma b_tz2_0_1_0 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O; 1%nat; O]) -->*
  evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat; 7%nat]).
Proof. prove_bounce_TF 56%positive. Qed.

Local Lemma b_R_odd_7 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O; 7%nat]) -->*
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; 2%nat; 5%nat]).
Proof. prove_bounce_TF 24%positive. Qed.

Local Lemma b_R_odd_5 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O; 5%nat]) -->*
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; 2%nat; 3%nat]).
Proof. prove_bounce_TF 24%positive. Qed.

Local Lemma b_R_odd_3 Lrest :
  evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O; 3%nat]) -->*
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; 2%nat]).
Proof. prove_bounce_TF 8%positive. Qed.

Local Lemma tz_base_step8_tail a b Rtail Rtail' :
  (forall Lrest, evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; O; O] ++ Rtail) -->*
                 evalSeg (mCR, [(3%nat, false)] ++ Lrest, [O; O; 2%nat] ++ Rtail')) ->
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 8) ++ (2%nat, false) :: repeat (O, false) b, O :: O :: O :: 4%nat :: Rtail) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) (b + 9), O :: O :: O :: Rtail').
Proof.
  intro Hb.
  eapply evstep_trans; [replace (a + 8) with ((a + 6) + 2) by lia;
    exact (zh_piece1 (a + 6) (repeat (O, false) b) 2%nat Rtail (or_intror eq_refl)) |].
  eapply evstep_trans; [replace (a + 6) with ((a + 4) + 2) by lia;
    exact (zh_piece1 (a + 4) (repeat (O, false) 3 ++ repeat (O, false) b) O Rtail (or_introl eq_refl)) |].
  rewrite app_assoc, <- !repeat_add; replace (3 + 3 + b) with (6 + b) by lia.
  replace (a + 4) with (2 + (a + 2)) by lia; rewrite repeat_add, <- app_assoc; cbn [repeat app].
  eapply evstep_trans; [exact (Hb (repeat (O, false) (a + 2) ++ (2%nat, false) :: repeat (O, false) (6 + b))) |].
  cbn [app]; eapply evstep_trans; [exact (seg_loop_left_k (a + 2) ((2%nat, false) :: repeat (O, false) (6 + b)) Rtail') |].
  replace (a + 2) with (2 + a) by lia; rewrite (repeat_add 1%nat 2%nat a), <- app_assoc; cbn [repeat app].
  eapply evstep_trans; [exact (b_L_2F (repeat (O, false) (6 + b)) (repeat 1%nat a ++ Rtail')) |].
  cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + b)) with (repeat (O, false) (b + 9))
    by (replace (b + 9) with (3 + (6 + b)) by lia; rewrite repeat_add; reflexivity).
  exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) (b + 9)) Rtail').
Qed.

Local Lemma tz_odd_dec2 a b d d' :
  (forall Lrest, evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; O; d]) -->*
                 evalSeg (mCR, [(3%nat, false); (O, false)] ++ Lrest, [O; O; 2%nat; d'])) ->
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) (a + 2) ++ (2%nat, false) :: repeat (O, false) b, [O; O; O; d]) -->*
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) a ++ (2%nat, false) :: repeat (O, false) (b + 3), [O; O; O; d']).
Proof.
  intro Hb; replace (a + 2) with (1 + (a + 1)) by lia; rewrite repeat_add; cbn [repeat app].
  eapply evstep_trans; [exact (Hb (repeat (O, false) (a + 1) ++ (2%nat, false) :: repeat (O, false) b)) |].
  cbn [app].
  replace ((O, false) :: repeat (O, false) (a + 1) ++ (2%nat, false) :: repeat (O, false) b)
     with (repeat (O, false) (2 + a) ++ (2%nat, false) :: repeat (O, false) b)
    by (replace (2 + a) with (1 + (a + 1)) by lia; rewrite repeat_add; reflexivity).
  eapply evstep_trans; [exact (seg_loop_left_k (2 + a) ((2%nat, false) :: repeat (O, false) b) [d']) |].
  rewrite (repeat_add 1%nat 2%nat a), <- app_assoc; cbn [repeat app].
  eapply evstep_trans; [exact (b_L_2F (repeat (O, false) b) (repeat 1%nat a ++ [d'])) |].
  cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) b) with (repeat (O, false) (b + 3))
    by (replace (b + 3) with (3 + b) by lia; rewrite repeat_add; reflexivity).
  exact (seg_loop_right_k a ((2%nat, false) :: repeat (O, false) (b + 3)) [d']).
Qed.

Lemma emap_TZ_sound k n t' n' :
  2 <= k ->
  12 * k + 12 <= n ->
  emap_step (TZ k) n = Some (t', n') ->
  evalSeg (seg_Z k n) -->+ evalSeg (seg_of t' n').
Proof.
  intros Hk Hn Hstep.
  cbn [emap_step] in Hstep.
  destruct (n <? 12 * k + 12) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia |].
  unfold seg_Z; replace (n - 1) with ((n - 5) + 4) by lia.
  eapply progress_evstep_trans; [exact (zh_init_gen_plus (n - 5) (4%nat :: repeat 1%nat (k - 1) ++ [4%nat])) |].
  replace [(2%nat, false); (O, false); (O, false)] with ((2%nat, false) :: repeat (O, false) 2) by reflexivity.
  destruct (Nat.even k) eqn:Hevk.
  - (* even k = 2 * j + 2 *)
    apply Nat.even_spec in Hevk; destruct Hevk as [q Hq].
    set (j := q - 1).
    assert (Hk_eq : k = 2 * j + 2) by (unfold j; lia).
    set (a := n - 5 - 24 * j).
    assert (Ha : 31 <= a /\ n - 5 = a + 24 * j) by (unfold a; lia); clearbody a.
    replace (n - 5) with (a + 24 * j) by lia.
    replace (k - 1) with (1 + 2 * j) by lia.
    eapply evstep_trans; [exact (tz_loop_24 j a 1%nat 2%nat) |].
    cbn [repeat app].
    (* Now at R = [0;0;0;4;1;4], a >= 31, b = 2 + 27 * j *)
    replace a with ((a - 8) + 8) by lia;
      eapply evstep_trans; [exact (tz_base_step8_tail (a - 8) (2 + 27 * j) [1%nat; 4%nat] [4%nat; 1%nat; 2%nat] b_tz2_0_1_4) |].
    replace (a - 8) with ((a - 16) + 8) by lia;
      eapply evstep_trans; [exact (tz_base_step8_tail (a - 16) (2 + 27 * j + 9) [1%nat; 2%nat] [4%nat; 1%nat; O] b_tz2_0_1_2) |].
    replace (a - 16) with ((a - 24) + 8) by lia;
      eapply evstep_trans; [exact (tz_base_step8_tail (a - 24) (2 + 27 * j + 9 + 9) [1%nat; O] [7%nat] b_tz2_0_1_0) |].
    replace (a - 24) with ((a - 26) + 2) by lia;
      eapply evstep_trans; [exact (tz_odd_dec2 (a - 26) (2 + 27 * j + 9 + 9 + 9) 7%nat 5%nat b_R_odd_7) |].
    replace (a - 26) with ((a - 28) + 2) by lia;
      eapply evstep_trans; [exact (tz_odd_dec2 (a - 28) (2 + 27 * j + 9 + 9 + 9 + 3) 5%nat 3%nat b_R_odd_5) |].
    (* b_R_odd_3 -> T1 loop at a' = a - 29, b' = 2 + 27 * j + 36 *)
    eapply evstep_trans.
    { replace (a - 28) with (1 + (a - 29)) by lia; rewrite repeat_add; cbn [repeat app].
      eapply evstep_trans; [exact (b_R_odd_3 (repeat (O, false) (a - 29) ++ (2%nat, false) :: repeat (O, false) (2 + 27 * j + 9 + 9 + 9 + 3 + 3))) |].
      cbn [app].
      replace ((O, false) :: (O, false) :: repeat (O, false) (a - 29) ++ (2%nat, false) :: repeat (O, false) (2 + 27 * j + 9 + 9 + 9 + 3 + 3))
         with (repeat (O, false) (2 + (a - 29)) ++ (2%nat, false) :: repeat (O, false) (2 + 27 * j + 33))
        by (replace (2 + 27 * j + 9 + 9 + 9 + 3 + 3) with (2 + 27 * j + 33) by lia; cbn [repeat app]; reflexivity).
      eapply evstep_trans; [pose proof (seg_loop_left_k (2 + (a - 29)) ((2%nat, false) :: repeat (O, false) (2 + 27 * j + 33)) []) as H;
        rewrite app_nil_r in H; exact H |].
      rewrite (repeat_add 1%nat 2%nat (a - 29)); cbn [repeat app].
      eapply evstep_trans; [exact (b_L_2F (repeat (O, false) (2 + 27 * j + 33)) (repeat 1%nat (a - 29))) |].
      cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (2 + 27 * j + 33))
         with (repeat (O, false) (38 + 27 * j))
        by (replace (38 + 27 * j) with (3 + (2 + 27 * j + 33)) by lia; rewrite repeat_add; reflexivity).
      rewrite <- (app_nil_r (repeat 1%nat (a - 29)));
        exact (seg_loop_right_k (a - 29) ((2%nat, false) :: repeat (O, false) (38 + 27 * j)) []). }
    assert (Hd : (3 * k - 2) / 2 = 3 * j + 2).
    { rewrite Hk_eq; replace (3 * (2 * j + 2) - 2) with ((3 * j + 2) * 2) by lia; rewrite Nat.div_mul by lia; reflexivity. }
    rewrite Hd in Hstep.
    destruct (Nat.even n) eqn:Hevn; inversion Hstep; subst; cbn [seg_of].
    + apply Nat.even_spec in Hevn; destruct Hevn as [m Hm].
      replace (a - 29) with (2 * (m - 12 * j - 17)) by lia.
      eapply evstep_trans; [exact (t1_core_even (m - 12 * j - 17) (38 + 27 * j)) |].
      replace (3 * (m - 12 * j - 17) + (38 + 27 * j) + 7) with ((3 * n - 6 * (3 * j + 2)) / 2)
        by (rewrite Hm; replace (3 * (2 * m) - 6 * (3 * j + 2)) with ((3 * m - 9 * j - 6) * 2) by lia; rewrite Nat.div_mul by lia; lia).
      apply evstep_refl.
    + rewrite <- Nat.negb_odd, negb_false_iff in Hevn; apply Nat.odd_spec in Hevn; destruct Hevn as [m Hm].
      replace (a - 29) with (2 * (m - 12 * j - 17) + 1) by lia.
      eapply evstep_trans; [exact (t1_core_odd (m - 12 * j - 17) (38 + 27 * j)) |].
      replace (3 * (m - 12 * j - 17) + (38 + 27 * j) + 6) with ((3 * n - 6 * (3 * j + 2) - 5) / 2)
        by (rewrite Hm; replace (3 * (2 * m + 1) - 6 * (3 * j + 2) - 5) with ((3 * m - 9 * j - 7) * 2) by lia; rewrite Nat.div_mul by lia; lia).
      apply evstep_refl.
  - (* odd k = 2 * j + 1 (j >= 1 since k >= 2) *)
    rewrite <- Nat.negb_odd, negb_false_iff in Hevk; apply Nat.odd_spec in Hevk; destruct Hevk as [j Hj].
    assert (Hj1 : 1 <= j) by lia.
    set (a := n - 5 - 24 * j).
    assert (Ha : 19 <= a /\ n - 5 = a + 24 * j) by (unfold a; lia); clearbody a.
    replace (n - 5) with (a + 24 * j) by lia.
    replace (k - 1) with (O + 2 * j) by lia.
    eapply evstep_trans; [exact (tz_loop_24 j a O 2%nat) |].
    cbn [repeat app].
    (* Now at R = [0;0;0;4;4], a >= 19, b = 2 + 27 * j *)
    replace a with ((a - 8) + 8) by lia;
      eapply evstep_trans; [exact (tz_base_step8_tail (a - 8) (2 + 27 * j) [4%nat] [4%nat; 2%nat] b_tz1_0_4) |].
    replace (a - 8) with ((a - 16) + 8) by lia;
      eapply evstep_trans; [exact (tz_base_step8_tail (a - 16) (2 + 27 * j + 9) [2%nat] [4%nat; O] b_tz1_0_2) |].
    replace (2 + 27 * j + 9 + 9) with (20 + 27 * j) by lia.
    assert (Hd : (3 * k - 2) / 2 = 3 * j).
    { rewrite Hj; replace (3 * (2 * j + 1) - 2) with (2 * (3 * j) + 1) by lia.
      pose proof (Nat.div_mod (2 * (3 * j) + 1) 2 ltac:(lia));
      pose proof (Nat.mod_upper_bound (2 * (3 * j) + 1) 2 ltac:(lia)); lia. }
    rewrite Hd in Hstep.
    (* Split a - 16: 3 (n = 12k+12), 4 (n = 12k+13), or >= 5 (into t1_loop!) *)
    destruct (Nat.eq_dec (a - 16) 3) as [Ha3 | Hna3].
    + (* a = 19, n = 24 * j + 24 (even) *)
      assert (Hn_eq : n = 24 * j + 24) by lia.
      assert (Hevn : Nat.even n = true) by (apply Nat.even_spec; exists (12 * j + 12); lia).
      rewrite Hevn in Hstep; inversion Hstep; subst; cbn [seg_of].
      rewrite Ha3; cbn [repeat app].
      eapply evstep_trans; [exact (b_tz1_a3 (repeat (O, false) (20 + 27 * j))) |].
      cbn [app]; eapply evstep_trans; [exact (finish_left_k (20 + 27 * j) 14%nat [] ltac:(lia)) |].
      unfold seg_1; rewrite app_nil_r.
      replace (20 + 27 * j + 14 + 2) with ((3 * (24 * j + 24) - 6 * (3 * j)) / 2)
        by (replace (3 * (24 * j + 24) - 6 * (3 * j)) with ((27 * j + 36) * 2) by lia; rewrite Nat.div_mul by lia; lia).
      apply evstep_refl.
    + destruct (Nat.eq_dec (a - 16) 4) as [Ha4 | Hna4].
      * (* a = 20, n = 24 * j + 25 (odd) *)
        assert (Hn_eq : n = 24 * j + 25) by lia.
        assert (Hoddn : Nat.even n = false)
          by (rewrite <- Nat.negb_odd, negb_false_iff; apply Nat.odd_spec; exists (12 * j + 12); lia).
        rewrite Hoddn in Hstep; inversion Hstep; subst; cbn [seg_of].
        rewrite Ha4; cbn [repeat app].
        eapply evstep_trans; [exact (b_tz1_a4 (repeat (O, false) (20 + 27 * j))) |].
        cbn [app]; eapply evstep_trans; [exact (finish_left_k (20 + 27 * j) 12%nat [4%nat] ltac:(lia)) |].
        unfold seg_X; cbn [repeat app].
        replace (20 + 27 * j + 12 + 2) with ((3 * (24 * j + 25) - 6 * (3 * j) - 5) / 2 - 1)
          by (replace (3 * (24 * j + 25) - 6 * (3 * j) - 5) with ((27 * j + 35) * 2) by lia; rewrite Nat.div_mul by lia; lia).
        apply evstep_refl.
      * (* a >= 21: reduce to T1 loop at a_t1 = a - 19, b_t1 = 29 + 27 * j *)
        assert (Ha21 : 21 <= a) by lia.
        replace (a - 16) with ((a - 18) + 2) by lia;
          eapply evstep_trans; [exact (zh_piece1 (a - 18) (repeat (O, false) (20 + 27 * j)) 2%nat [O] (or_intror eq_refl)) |].
        replace (a - 18) with ((a - 20) + 2) by lia;
          eapply evstep_trans; [exact (zh_piece1 (a - 20) (repeat (O, false) 3 ++ repeat (O, false) (20 + 27 * j)) O [O] (or_introl eq_refl)) |].
        rewrite app_assoc, <- !repeat_add; replace (3 + 3 + (20 + 27 * j)) with (6 + (20 + 27 * j)) by lia.
        replace (a - 20) with (1 + (a - 21)) by lia; rewrite (repeat_add (O, false) 1%nat (a - 21)); cbn [repeat app].
        eapply evstep_trans; [exact (b_tz1_0_0 (repeat (O, false) (a - 21) ++ (2%nat, false) :: repeat (O, false) (6 + (20 + 27 * j)))) |].
        cbn [app]; eapply evstep_trans; [exact (seg_loop_left_k (a - 21) ((2%nat, false) :: repeat (O, false) (6 + (20 + 27 * j))) [1%nat; 1%nat; 1%nat; 1%nat]) |].
        replace (repeat 1%nat (a - 21) ++ [1%nat; 1%nat; 1%nat; 1%nat]) with ([1%nat; 1%nat] ++ repeat 1%nat (a - 19))
          by (replace [1%nat; 1%nat; 1%nat; 1%nat] with (repeat 1%nat 4) by reflexivity;
              replace ([1%nat; 1%nat] ++ repeat 1%nat (a - 19)) with (repeat 1%nat 2 ++ repeat 1%nat (a - 19)) by reflexivity;
              rewrite <- !repeat_add; f_equal; lia).
        cbn [app]; eapply evstep_trans; [exact (b_L_2F (repeat (O, false) (6 + (20 + 27 * j))) (repeat 1%nat (a - 19))) |].
        cbn [app]; replace ((O, false) :: (O, false) :: (O, false) :: repeat (O, false) (6 + (20 + 27 * j)))
           with (repeat (O, false) (29 + 27 * j))
          by (replace (29 + 27 * j) with (3 + (6 + (20 + 27 * j))) by lia; rewrite repeat_add; reflexivity).
        eapply evstep_trans; [rewrite <- (app_nil_r (repeat 1%nat (a - 19)));
          exact (seg_loop_right_k (a - 19) ((2%nat, false) :: repeat (O, false) (29 + 27 * j)) []) |].
        destruct (Nat.even n) eqn:Hevn; inversion Hstep; subst; cbn [seg_of].
        -- apply Nat.even_spec in Hevn; destruct Hevn as [m Hm].
           replace (a - 19) with (2 * (m - 12 * j - 12)) by lia.
           eapply evstep_trans; [exact (t1_core_even (m - 12 * j - 12) (29 + 27 * j)) |].
           replace (3 * (m - 12 * j - 12) + (29 + 27 * j) + 7) with ((3 * n - 6 * (3 * j)) / 2)
             by (rewrite Hm; replace (3 * (2 * m) - 6 * (3 * j)) with ((3 * m - 9 * j) * 2) by lia; rewrite Nat.div_mul by lia; lia).
           apply evstep_refl.
        -- rewrite <- Nat.negb_odd, negb_false_iff in Hevn; apply Nat.odd_spec in Hevn; destruct Hevn as [m Hm].
           replace (a - 19) with (2 * (m - 12 * j - 12) + 1) by lia.
           eapply evstep_trans; [exact (t1_core_odd (m - 12 * j - 12) (29 + 27 * j)) |].
           replace (3 * (m - 12 * j - 12) + (29 + 27 * j) + 6) with ((3 * n - 6 * (3 * j) - 5) / 2)
             by (rewrite Hm; replace (3 * (2 * m + 1) - 6 * (3 * j) - 5) with ((3 * m - 9 * j - 1) * 2) by lia; rewrite Nat.div_mul by lia; lia).
           apply evstep_refl.
Qed.

(** Complete raw-TM soundness of [emap_step] on all safe-basin-scale states! *)
Theorem emap_step_sound t n t' n' :
  match t with
  | T1 => 4 <= n
  | TX _ => 5 <= n
  | TY _ => 8 <= n
  | TZ k => 2 <= k /\ 12 * k + 12 <= n
  end ->
  emap_step t n = Some (t', n') ->
  evalSeg (seg_of t n) -->+ evalSeg (seg_of t' n').
Proof.
  destruct t as [|k|k|k]; intros Hpre Hstep; cbn [seg_of].
  - cbn [emap_step] in Hstep.
    pose proof (emap_T1_sound n Hpre) as HT1.
    destruct (Nat.even n); inversion Hstep; subst; exact HT1.
  - exact (emap_TX_sound k n t' n' Hpre Hstep).
  - exact (emap_TY_sound k n t' n' Hpre Hstep).
  - exact (emap_TZ_sound k n t' n' (proj1 Hpre) (proj2 Hpre) Hstep).
Qed.

(** Blank tape reaches the safe basin entry [(T1, 39)] on the raw Turing machine! *)
Theorem blank_reaches_cfg_1_39 :
  c0 -->+ evalSeg (seg_1 39%nat).
Proof.
  eapply progress_evstep_trans; [exact init_reaches_seg |].
  pose proof (seg_run_ff_sound false false 2929%positive [] [] s0 (seg_1 39%nat)
    (fun _ => eq_refl) (fun _ => eq_refl) ltac:(vm_compute; reflexivity)) as H.
  cbn [fst snd] in H; rewrite !app_nil_r in H; exact H.
Qed.

(** Standard progress-to-nonhalting principle on raw [tm]. *)
Local Lemma inf_progress_no_halt (P : Q * tape -> Prop) :
  (forall c, P c -> exists c', c -->+ c' /\ P c') ->
  forall c, P c -> ~ halts tm c.
Proof.
  intros Hstep c Hpc [n [h [Hms Hh]]].
  revert c Hpc Hms; induction n as [n IH] using lt_wf_ind; intros c Hpc Hms.
  destruct (Hstep c Hpc) as [c' [Hprog Hpc']].
  destruct (progress_to_multistep c c' Hprog) as [k [Hk Hmk]].
  destruct (multistep_drop_evstep k n c c' h Hmk Hh Hms) as [m [Heq Hm]].
  exact (IH m ltac:(lia) c' Hpc' Hm).
Qed.

(** DIRECT END-TO-END RAW-TM CONDITIONAL NON-HALTING THEOREM:
    Universal Phase Safety on the collapsed autonomous [W]-map implies that
    Machine 1 ([#70770]) NEVER HALTS from the blank tape [c0] under BusyCoq's
    raw Turing machine semantics. *)
Theorem universal_W_safety_implies_nonhalting :
  Universal_W_Phase_Safety -> ~ halts tm c0.
Proof.
  intros Hsafe [steps [h [Hms Hh]]].
  destruct (progress_to_multistep _ _ blank_reaches_cfg_1_39) as [k [Hk Hmk]].
  destruct (multistep_drop_evstep k steps _ _ h Hmk Hh Hms) as [m [_ Hm]].
  refine (inf_progress_no_halt
    (fun c => exists t n, SafeOrbitState t n /\ c = evalSeg (seg_of t n))
    _ (evalSeg (seg_1 39%nat)) _ _).
  - intros c [t [n [Hst ->]]].
    destruct (emap_preserves_SafeOrbitState t n Hsafe Hst) as [t' [n' [Hstep Hst']]].
    exists (evalSeg (seg_of t' n')); split.
    + apply (emap_step_sound t n t' n'); [| exact Hstep].
      destruct t as [|kt|kt|kt]; cbn [SafeOrbitState W_of] in Hst;
        [lia | destruct Hst as [_ [HW _]]; lia | destruct Hst as [_ [HW _]]; lia
             | destruct Hst as [Hkt [_ Hn]]; split; assumption].
    + exists t', n'; split; [exact Hst' | reflexivity].
  - exists T1, 39%nat; split; [cbn [SafeOrbitState]; lia | reflexivity].
  - exists m, h; split; [exact Hm | exact Hh].
Qed.

(* ================================================================== *)
(* 9. Nonlinear Lyapunov Bound, D-Step Guard Barrier, and Complete    *)
(*    Büchi-Arithmetic / Base-2 Automatic Invariant Obstruction       *)
(* ================================================================== *)

(** 9.1 Exact Integer Nonlinear Lyapunov Invariant:
    [(W - 7)^7 / (k + 6)^2] is monotonically non-decreasing along EVERY
    branch of [W_step] (exponent [2/7 = 0.2857], 98.4% of the exact
    [log_{3/2}(9/8) = 0.2905] ceiling). *)
Lemma W_step_k_growth W k W' k' :
  W_step W k = WCont W' k' ->
  2 * (k' + 6) <= 3 * (k + 6).
Proof.
  unfold W_step.
  pose proof (Nat.div_mod W 8 ltac:(lia)) as Hdm8.
  pose proof (Nat.mod_upper_bound W 8 ltac:(lia)) as Hub8.
  destruct (W mod 8) as [|[|[|[|[|[|[|[|?]]]]]]]] eqn:Hs; try lia; intro H.
  - destruct k as [|[|k'']]; [inversion H; lia | discriminate | inversion H; lia].
  - destruct k as [|k'']; [discriminate | inversion H; lia].
  - inversion H; lia.
  - destruct k as [|k'']; [discriminate | inversion H; lia].
  - inversion H; lia.
  - inversion H; lia.
  - destruct (Nat.even k) eqn:Hev; [| discriminate].
    inversion H; subst.
    apply Nat.even_spec in Hev; destruct Hev as [q Hq]; subst k.
    replace (2 * q) with (q * 2) by lia.
    rewrite Nat.div_mul by lia; lia.
  - inversion H; lia.
Qed.

Local Lemma pow_le_mono_l a b c d p :
  a <= b -> c <= d ->
  a ^ p * c <= b ^ p * d.
Proof.
  intros Hab Hcd; apply Nat.mul_le_mono; [apply Nat.pow_le_mono_l; exact Hab | exact Hcd].
Qed.

Lemma W_lyapunov_step W k W' k' :
  7 <= W ->
  W_step W k = WCont W' k' ->
  (W - 7) ^ 7 * (k' + 6) ^ 2 <= (W' - 7) ^ 7 * (k + 6) ^ 2.
Proof.
  intros HW Hst.
  pose proof (W_step_W_lower W k W' k' HW Hst) as Hw.
  pose proof (W_step_k_growth W k W' k' Hst) as Hk.
  assert (H7 : 9 ^ 7 * (W - 7) ^ 7 <= 8 ^ 7 * (W' - 7) ^ 7).
  { rewrite <- !Nat.pow_mul_l; apply Nat.pow_le_mono_l; exact Hw. }
  assert (H2 : 2 ^ 2 * (k' + 6) ^ 2 <= 3 ^ 2 * (k + 6) ^ 2).
  { rewrite <- !Nat.pow_mul_l; apply Nat.pow_le_mono_l; exact Hk. }
  assert (Hprod : (9 ^ 7 * (W - 7) ^ 7) * (2 ^ 2 * (k' + 6) ^ 2) <=
                  (8 ^ 7 * (W' - 7) ^ 7) * (3 ^ 2 * (k + 6) ^ 2))
    by (apply Nat.mul_le_mono; assumption).
  assert (Hconst : 8 ^ 7 * 3 ^ 2 <= 9 ^ 7 * 2 ^ 2).
  { replace (8 ^ 7) with (8 ^ 3 * (8 ^ 2 * 8 ^ 2)) by (rewrite <- !Nat.pow_add_r; reflexivity).
    replace (9 ^ 7) with (9 ^ 3 * (9 ^ 2 * 9 ^ 2)) by (rewrite <- !Nat.pow_add_r; reflexivity).
    change (8 ^ 3) with 512%nat; change (8 ^ 2) with 64%nat; change (3 ^ 2) with 9%nat;
    change (9 ^ 3) with 729%nat; change (9 ^ 2) with 81%nat; change (2 ^ 2) with 4%nat; lia. }
  assert (Hpos : 0 < 8 ^ 7 * 3 ^ 2) by (apply Nat.mul_pos_pos; apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  (* Rearrange cleanly *)
  assert (H1 : (8 ^ 7 * 3 ^ 2) * ((W - 7) ^ 7 * (k' + 6) ^ 2) <=
               (9 ^ 7 * 2 ^ 2) * ((W - 7) ^ 7 * (k' + 6) ^ 2))
    by (apply Nat.mul_le_mono_r; exact Hconst).
  assert (H3 : (9 ^ 7 * 2 ^ 2) * ((W - 7) ^ 7 * (k' + 6) ^ 2) <=
               (8 ^ 7 * 3 ^ 2) * ((W' - 7) ^ 7 * (k + 6) ^ 2)) by lia.
  eapply Nat.mul_le_mono_pos_l; [exact Hpos | lia].
Qed.

Theorem W_lyapunov_monotone steps W0 k0 W k :
  7 <= W0 ->
  W_run steps W0 k0 = WCont W k ->
  (W0 - 7) ^ 7 * (k + 6) ^ 2 <= (W - 7) ^ 7 * (k0 + 6) ^ 2.
Proof.
  revert W0 k0; induction steps as [|steps IH]; intros W0 k0 HW0 Hrun; cbn [W_run] in Hrun.
  - inversion Hrun; subst; lia.
  - destruct (W_step W0 k0) as [W1 k1 | | ] eqn:Hst; try discriminate.
    destruct (W_step_cont_props W0 k0 W1 k1 Hst) as [_ [_ [_ [_ [Haff _]]]]].
    assert (HW1 : 7 <= W1) by lia.
    pose proof (W_lyapunov_step W0 k0 W1 k1 HW0 Hst) as Hs1.
    pose proof (IH W1 k1 HW1 Hrun) as Hs2.
    assert (Hmul : ((W0 - 7) ^ 7 * (k1 + 6) ^ 2) * ((W1 - 7) ^ 7 * (k + 6) ^ 2) <=
                   ((W1 - 7) ^ 7 * (k0 + 6) ^ 2) * ((W - 7) ^ 7 * (k1 + 6) ^ 2))
      by (apply Nat.mul_le_mono; assumption).
    destruct (Nat.eq_dec W0 7) as [-> | Hneq].
    + replace (7 - 7) with 0%nat by lia; change (0 ^ 7) with 0%nat; lia.
    + assert (HW1gt : 7 < W1) by lia.
      assert (Hpos1 : 0 < (W1 - 7) ^ 7) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
      assert (Hpos2 : 0 < (k1 + 6) ^ 2) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
      assert (Hpos : 0 < (W1 - 7) ^ 7 * (k1 + 6) ^ 2) by (apply Nat.mul_pos_pos; assumption).
      eapply Nat.mul_le_mono_pos_l; [exact Hpos | nia].
Qed.

Local Lemma mod_mul_add q r d : 0 < d -> (q * d + r) mod d = r mod d.
Proof. intro Hd; rewrite Nat.add_comm, Nat.Div0.mod_add; reflexivity. Qed.

Local Lemma div_mul_add q r d : 0 < d -> (q * d + r) / d = q + r / d.
Proof. intro Hd; rewrite Nat.add_comm, Nat.div_add by lia; lia. Qed.

(** 9.2 Exact closed-form orbits for [s = 7] runs and [s = 6] bursts! *)
Lemma W_run_s7_orbit T M :
  W_run T (7 + 8 ^ T * M) O = WCont (7 + 9 ^ T * M) T.
Proof.
  assert (Hgen : forall t k M0,
    W_run t (7 + 8 ^ t * M0) k = WCont (7 + 9 ^ t * M0) (k + t)).
  { induction t as [|t IH]; intros k M0; cbn [W_run].
    - replace (8 ^ 0) with 1%nat by reflexivity; replace (9 ^ 0) with 1%nat by reflexivity; f_equal; lia.
    - assert (Hstep : W_step (7 + 8 ^ S t * M0) k = WCont (7 + 9 * (8 ^ t * M0)) (S k)).
      { unfold W_step.
        replace (8 ^ S t) with (8 * 8 ^ t) by (rewrite Nat.pow_succ_r'; reflexivity).
        replace (7 + 8 * 8 ^ t * M0) with ((8 ^ t * M0) * 8 + 7) by lia.
        rewrite mod_mul_add by lia; change (7 mod 8) with 7%nat.
        rewrite div_mul_add by lia; change (7 / 8) with 0%nat.
        f_equal; lia. }
      rewrite Hstep.
      replace (7 + 9 * (8 ^ t * M0)) with (7 + 8 ^ t * (9 * M0)) by lia.
      rewrite IH; f_equal; [rewrite Nat.pow_succ_r'; lia | lia]. }
  rewrite Hgen; reflexivity.
Qed.

Lemma W_run_s6_burst D A B :
  1 <= A ->
  6 <= 2 ^ D * B ->
  W_run D (8 ^ D * A - 2) (2 ^ D * B - 6) = WCont (9 ^ D * A - 2) (3 ^ D * B - 6).
Proof.
  revert A B; induction D as [|D IH]; intros A B HA HB; cbn [W_run].
  - change (8 ^ 0) with 1%nat; change (9 ^ 0) with 1%nat; change (2 ^ 0) with 1%nat; change (3 ^ 0) with 1%nat; f_equal; lia.
  - assert (Hpow8 : 8 ^ S D = 8 * 8 ^ D) by (rewrite Nat.pow_succ_r'; reflexivity).
    assert (Hpow9 : 9 ^ S D = 9 * 9 ^ D) by (rewrite Nat.pow_succ_r'; reflexivity).
    assert (Hpow2 : 2 ^ S D = 2 * 2 ^ D) by (rewrite Nat.pow_succ_r'; reflexivity).
    assert (Hpow3 : 3 ^ S D = 3 * 3 ^ D) by (rewrite Nat.pow_succ_r'; reflexivity).
    assert (Hp8pos : 1 <= 8 ^ D) by (pose proof (Nat.pow_nonzero 8 D ltac:(lia)); lia).
    assert (Hp2pos : 1 <= 2 ^ D) by (pose proof (Nat.pow_nonzero 2 D ltac:(lia)); lia).
    assert (HBge : 3 <= 2 ^ D * B) by lia.
    assert (Hstep : W_step (8 ^ S D * A - 2) (2 ^ S D * B - 6) =
                    WCont (8 ^ D * (9 * A) - 2) (2 ^ D * (3 * B) - 6)).
    { unfold W_step.
      assert (Hdecomp : 8 ^ S D * A - 2 = (8 ^ D * A - 1) * 8 + 6) by nia.
      rewrite Hdecomp, mod_mul_add by lia; change (6 mod 8) with 6%nat.
      rewrite div_mul_add by lia; change (6 / 8) with 0%nat.
      assert (Hev : Nat.even (2 ^ S D * B - 6) = true).
      { apply Nat.even_spec; exists (2 ^ D * B - 3); lia. }
      rewrite Hev; f_equal; [nia |].
      replace (2 ^ S D * B - 6) with ((2 ^ D * B - 3) * 2) by lia.
      rewrite Nat.div_mul by lia; lia. }
    rewrite Hstep.
    rewrite (IH (9 * A) (3 * B) ltac:(lia) ltac:(lia)).
    f_equal; [rewrite Hpow9; nia | rewrite Hpow3; nia].
Qed.

(** Instant corollary: arbitrary [D]-step finite-window linear/ratio guard obstruction!
    For EVERY [D >= 1], [A >= 1], [B], there is a [ModInv]-valid [(TX k0, n0)]
    above [A * k0 + B] whose [D]-step [X_7]-burst shrinks [W / k] by [(3/4)^D]
    and exits directly into bad-[Z]! *)
Lemma pow_4_gt_3_mul2 m :
  2 ^ m * 3 ^ (3 * m) <= 4 ^ (3 * m).
Proof.
  induction m as [|m IH].
  - vm_compute; lia.
  - replace (3 * S m) with (3 + 3 * m) by lia.
    rewrite Nat.pow_succ_r', !Nat.pow_add_r.
    assert (H64 : 2 * 3 ^ 3 <= 4 ^ 3) by (vm_compute; lia).
    nia.
Qed.

(** 9.3 Hensel lifting: every odd integer has a multiplicative inverse mod [2^L]. *)
Lemma odd_inv_mod_pow2 L a :
  Nat.odd a = true ->
  exists x, (a * x) mod 2 ^ L = 1 mod 2 ^ L.
Proof.
  intro Ha; apply Nat.odd_spec in Ha; destruct Ha as [r Hr].
  induction L as [|L [x Hx]].
  - exists 0%nat; vm_compute; reflexivity.
  - assert (Hp : 1 <= 2 ^ L) by (pose proof (Nat.pow_nonzero 2 L ltac:(lia)); lia).
    destruct (Nat.eq_dec L 0) as [-> | HL].
    + exists 1%nat; change (2 ^ 1) with 2%nat; replace (a * 1) with (r * 2 + 1) by lia.
      rewrite mod_mul_add by lia; reflexivity.
    + assert (Hp2 : 2 <= 2 ^ L).
      { destruct L as [|L']; [lia |].
        rewrite Nat.pow_succ_r'; pose proof (Nat.pow_nonzero 2 L' ltac:(lia)); lia. }
      rewrite (Nat.mod_small 1 (2 ^ L) ltac:(lia)) in Hx.
      pose proof (Nat.div_mod (a * x) (2 ^ L) ltac:(lia)) as Hdm.
      rewrite Hx in Hdm.
      set (c := (a * x) / 2 ^ L) in *.
      assert (HpowS : 2 ^ S L = 2 * 2 ^ L) by (rewrite Nat.pow_succ_r'; reflexivity).
      rewrite (Nat.mod_small 1 (2 ^ S L) ltac:(lia)).
      destruct (Nat.even c) eqn:Hc.
      * apply Nat.even_spec in Hc; destruct Hc as [q Hq].
        exists x; replace (a * x) with (q * (2 ^ S L) + 1) by lia.
        rewrite mod_mul_add by lia; apply Nat.mod_small; lia.
      * rewrite <- Nat.negb_odd, negb_false_iff in Hc; apply Nat.odd_spec in Hc; destruct Hc as [q Hq].
        exists (x + 2 ^ L).
        replace (a * (x + 2 ^ L)) with ((q + r + 1) * (2 ^ S L) + 1) by nia.
        rewrite mod_mul_add by lia; apply Nat.mod_small; lia.
Qed.

Lemma odd_pow9 t : Nat.odd (9 ^ t) = true.
Proof.
  induction t as [|t IH]; [reflexivity |].
  rewrite Nat.pow_succ_r', Nat.odd_mul, IH; reflexivity.
Qed.

(** 9.4 Complete Büchi-Arithmetic / Synchronous Base-2 DFA Obstruction!
    Formal model of ANY synchronous LSB-first base-2 deterministic finite
    automaton over pairs [(W, k) : nat * nat]. By Büchi-Bruyère's theorem,
    every relation definable in Büchi arithmetic [FO(N, +, V_2)] (combining
    Presburger linear inequalities, arbitrary modular congruences, and exact
    2-adic valuations) is recognized by such a DFA. *)

Fixpoint dfa_run (delta : nat -> bool -> bool -> nat) (q L W k : nat) : nat :=
  match L with
  | O => q
  | S L' => dfa_run delta (delta q (Nat.odd W) (Nat.odd k)) L' (W / 2) (k / 2)
  end.

Lemma dfa_run_add delta q L1 L2 W k :
  dfa_run delta q (L1 + L2) W k =
  dfa_run delta (dfa_run delta q L1 W k) L2 (W / 2 ^ L1) (k / 2 ^ L1).
Proof.
  revert q W k; induction L1 as [|L1 IH]; intros q W k; cbn [Nat.add dfa_run].
  - change (2 ^ 0) with 1%nat; rewrite !Nat.div_1_r; reflexivity.
  - rewrite IH, !Nat.Div0.div_div.
    rewrite <- Nat.pow_succ_r'; reflexivity.
Qed.

Lemma dfa_run_mod_pow2 delta q L W1 W2 k :
  W1 mod 2 ^ L = W2 mod 2 ^ L ->
  dfa_run delta q L W1 k = dfa_run delta q L W2 k.
Proof.
  revert q W1 W2 k; induction L as [|L IH]; intros q W1 W2 k Hmod; cbn [dfa_run]; [reflexivity |].
  assert (HpowS : 2 ^ S L = 2 * 2 ^ L) by (rewrite Nat.pow_succ_r'; reflexivity).
  assert (Hp : 1 <= 2 ^ L) by (pose proof (Nat.pow_nonzero 2 L ltac:(lia)); lia).
  pose proof (Nat.div_mod W1 (2 ^ S L) ltac:(lia)) as Hd1.
  pose proof (Nat.div_mod W2 (2 ^ S L) ltac:(lia)) as Hd2.
  pose proof (Nat.div_mod W1 2 ltac:(lia)) as H12.
  pose proof (Nat.div_mod W2 2 ltac:(lia)) as H22.
  pose proof (Nat.mod_upper_bound W1 2 ltac:(lia)) as Hu1.
  pose proof (Nat.mod_upper_bound W2 2 ltac:(lia)) as Hu2.
  assert (Hbit : W1 mod 2 = W2 mod 2).
  { assert (H1 : W1 mod 2 = (W1 mod 2 ^ S L) mod 2).
    { rewrite Hd1 at 1; replace (2 ^ S L * (W1 / 2 ^ S L) + W1 mod 2 ^ S L)
        with ((2 ^ L * (W1 / 2 ^ S L)) * 2 + W1 mod 2 ^ S L) by lia; rewrite mod_mul_add by lia; reflexivity. }
    assert (H2 : W2 mod 2 = (W2 mod 2 ^ S L) mod 2).
    { rewrite Hd2 at 1; replace (2 ^ S L * (W2 / 2 ^ S L) + W2 mod 2 ^ S L)
        with ((2 ^ L * (W2 / 2 ^ S L)) * 2 + W2 mod 2 ^ S L) by lia; rewrite mod_mul_add by lia; reflexivity. }
    rewrite H1, H2, Hmod; reflexivity. }
  assert (Hodd : Nat.odd W1 = Nat.odd W2).
  { destruct (Nat.odd W1) eqn:Ho1, (Nat.odd W2) eqn:Ho2; try reflexivity.
    - apply Nat.odd_spec in Ho1; destruct Ho1 as [a Ha].
      rewrite <- Nat.negb_even, negb_false_iff in Ho2; apply Nat.even_spec in Ho2; destruct Ho2 as [b Hb]; lia.
    - apply Nat.odd_spec in Ho2; destruct Ho2 as [a Ha].
      rewrite <- Nat.negb_even, negb_false_iff in Ho1; apply Nat.even_spec in Ho1; destruct Ho1 as [b Hb]; lia. }
  rewrite Hodd; apply IH.
  (* (W1 / 2) mod 2^L = (W2 / 2) mod 2^L *)
  assert (Hdiv1 : (W1 / 2) mod 2 ^ L = (W1 mod 2 ^ S L) / 2).
  { rewrite Hd1 at 1; replace (2 ^ S L * (W1 / 2 ^ S L) + W1 mod 2 ^ S L)
      with ((2 ^ L * (W1 / 2 ^ S L)) * 2 + W1 mod 2 ^ S L) by lia.
    rewrite div_mul_add by lia.
    replace (2 ^ L * (W1 / 2 ^ S L) + W1 mod 2 ^ S L / 2)
      with ((W1 / 2 ^ S L) * 2 ^ L + W1 mod 2 ^ S L / 2) by lia.
    rewrite mod_mul_add by lia.
    apply Nat.mod_small.
    pose proof (Nat.mod_upper_bound W1 (2 ^ S L) ltac:(lia)).
    pose proof (Nat.div_mod (W1 mod 2 ^ S L) 2 ltac:(lia)); lia. }
  assert (Hdiv2 : (W2 / 2) mod 2 ^ L = (W2 mod 2 ^ S L) / 2).
  { rewrite Hd2 at 1; replace (2 ^ S L * (W2 / 2 ^ S L) + W2 mod 2 ^ S L)
      with ((2 ^ L * (W2 / 2 ^ S L)) * 2 + W2 mod 2 ^ S L) by lia.
    rewrite div_mul_add by lia.
    replace (2 ^ L * (W2 / 2 ^ S L) + W2 mod 2 ^ S L / 2)
      with ((W2 / 2 ^ S L) * 2 ^ L + W2 mod 2 ^ S L / 2) by lia.
    rewrite mod_mul_add by lia.
    apply Nat.mod_small.
    pose proof (Nat.mod_upper_bound W2 (2 ^ S L) ltac:(lia)).
    pose proof (Nat.div_mod (W2 mod 2 ^ S L) 2 ltac:(lia)); lia. }
  rewrite Hdiv1, Hdiv2, Hmod; reflexivity.
Qed.

(** Pigeonhole principle on [Q] states in [{0, ..., Q - 1}]. *)
Local Lemma pigeonhole_nat (f : nat -> nat) (Q : nat) :
  (forall i, i <= Q -> f i < Q) ->
  exists i j, i < j /\ j <= Q /\ f i = f j.
Proof.
  revert f; induction Q as [|Q IH]; intros f Hf.
  - specialize (Hf O ltac:(lia)); lia.
  - (* Check if any i <= Q has f i = Q *)
    assert (Hdec : (exists i, i <= Q /\ f i = Q) \/ (forall i, i <= Q -> f i < Q)).
    { clear IH.
      assert (Haux : forall n, (exists i, i <= n /\ f i = Q) \/ (forall i, i <= n -> f i <> Q)).
      { induction n as [|n IHn].
        - destruct (Nat.eq_dec (f O) Q) as [Heq | Hne];
            [left; exists O; split; [lia | exact Heq] | right; intros i Hi; replace i with O by lia; exact Hne].
        - destruct IHn as [[i [Hi Heq]] | Hall].
          + left; exists i; split; [lia | exact Heq].
          + destruct (Nat.eq_dec (f (S n)) Q) as [Heq | Hne].
            * left; exists (S n); split; [lia | exact Heq].
            * right; intros i Hi; destruct (Nat.eq_dec i (S n)) as [-> | Hni]; [exact Hne | apply Hall; lia]. }
      destruct (Haux Q) as [Hex | Hne]; [left; exact Hex |].
      right; intros i Hi; specialize (Hf i ltac:(lia)); specialize (Hne i Hi); lia. }
    destruct Hdec as [[i0 [Hi0 Hfi0]] | HltQ].
    + (* Check if another j <> i0 with j <= S Q has f j = Q *)
      assert (Hdec2 : forall n, (exists j, j <= n /\ j <> i0 /\ f j = Q) \/ (forall j, j <= n -> j <> i0 -> f j <> Q)).
      { induction n as [|n IHn].
        - destruct (Nat.eq_dec O i0) as [<- | Hne0];
            [right; intros j Hj Hnj; lia |].
          destruct (Nat.eq_dec (f O) Q) as [Heq | Hne];
            [left; exists O; repeat split; try lia; assumption | right; intros j Hj Hnj; replace j with O by lia; exact Hne].
        - destruct IHn as [[j [Hj [Hnj Heq]]] | Hall].
          + left; exists j; repeat split; try lia; assumption.
          + destruct (Nat.eq_dec (S n) i0) as [Heqi | Hnei].
            * right; intros j Hj Hnj; apply Hall; lia.
            * destruct (Nat.eq_dec (f (S n)) Q) as [Heq | Hne].
              -- left; exists (S n); repeat split; try lia; assumption.
              -- right; intros j Hj Hnj; destruct (Nat.eq_dec j (S n)) as [-> | Hns]; [exact Hne | apply Hall; lia]. }
      destruct (Hdec2 (S Q)) as [[j0 [Hj0 [Hne Hfj0]]] | Huniq].
      * destruct (Nat.lt_total i0 j0) as [Hlt | [Heq | Hgt]]; [| lia |].
        -- exists i0, j0; repeat split; lia.
        -- exists j0, i0; repeat split; lia.
      * (* Remove i0: g(k) = if k <? i0 then f k else f (S k) maps {0..Q} -> {0..Q-1}! *)
        set (g := fun k => if k <? i0 then f k else f (S k)).
        assert (Hg : forall k, k <= Q -> g k < Q).
        { intros k Hk; unfold g; destruct (k <? i0) eqn:Hlt.
          - apply Nat.ltb_lt in Hlt; pose proof (Hf k ltac:(lia)); pose proof (Huniq k ltac:(lia) ltac:(lia)); lia.
          - apply Nat.ltb_ge in Hlt; pose proof (Hf (S k) ltac:(lia)); pose proof (Huniq (S k) ltac:(lia) ltac:(lia)); lia. }
        destruct (IH g Hg) as [i [j [Hij [HjQ Heq]]]].
        unfold g in Heq.
        destruct (i <? i0) eqn:Hi, (j <? i0) eqn:Hj.
        -- apply Nat.ltb_lt in Hi; apply Nat.ltb_lt in Hj; exists i, j; repeat split; lia.
        -- apply Nat.ltb_lt in Hi; apply Nat.ltb_ge in Hj; exists i, (S j); repeat split; lia.
        -- apply Nat.ltb_ge in Hi; apply Nat.ltb_lt in Hj; lia.
        -- apply Nat.ltb_ge in Hi; apply Nat.ltb_ge in Hj; exists (S i), (S j); repeat split; lia.
    + destruct (IH f HltQ) as [i [j [Hij [HjQ Heq]]]].
      exists i, j; repeat split; lia.
Qed.

(** With exact MSB condition [2 ^ (m - 1) <= hi < 2 ^ m], [top = hi / 2 ^ j >= 1]
    whenever [j <= m - 1], which holds since [j <= Q <= m - 1]! *)
Local Lemma dfa_shorten_hi Q delta (Hdel : forall q b1 b2, q < Q -> delta q b1 b2 < Q) :
  forall m q hi qacc,
    q < Q ->
    1 <= m ->
    2 ^ (m - 1) <= hi ->
    hi < 2 ^ m ->
    dfa_run delta q m hi O = qacc ->
    exists m' hi', 1 <= m' /\ m' <= Q /\ 2 ^ (m' - 1) <= hi' /\ hi' < 2 ^ m' /\ dfa_run delta q m' hi' O = qacc.
Proof.
  assert (Hrun_lt : forall n q x y, q < Q -> dfa_run delta q n x y < Q).
  { induction n as [|n IH]; intros q x y Hq; cbn [dfa_run]; [exact Hq | apply IH, Hdel; exact Hq]. }
  assert (Hdiv0 : forall n, O / 2 ^ n = O).
  { intro n; apply Nat.Div0.div_0_l. }
  induction m as [m IH] using lt_wf_ind; intros q hi qacc Hq Hm1 Hhi_lo Hhi_hi Hacc.
  destruct (Nat.le_gt_cases m Q) as [Hle | Hgt].
  - exists m, hi; repeat split; assumption.
  - set (f := fun i => dfa_run delta q i hi O).
    assert (Hf : forall i, i <= Q -> f i < Q) by (intros i _; apply Hrun_lt; exact Hq).
    destruct (pigeonhole_nat f Q Hf) as [i [j [Hij [HjQ Heqf]]]].
    (* Since j <= Q <= m - 1, top = hi / 2^j >= 2^(m - 1 - j) >= 1! *)
    set (m' := m - (j - i)).
    set (lo := hi mod 2 ^ i).
    set (top := hi / 2 ^ j).
    set (hi' := lo + 2 ^ i * top).
    assert (Hpi : 1 <= 2 ^ i) by (pose proof (Nat.pow_nonzero 2 i ltac:(lia)); lia).
    assert (Hpj : 1 <= 2 ^ j) by (pose proof (Nat.pow_nonzero 2 j ltac:(lia)); lia).
    assert (Hlo : lo < 2 ^ i) by (apply Nat.mod_upper_bound; lia).
    assert (Hpow_split : 2 ^ (m - 1) = 2 ^ j * 2 ^ (m - 1 - j)).
    { rewrite <- Nat.pow_add_r; f_equal; lia. }
    assert (Hpow_split2 : 2 ^ m = 2 ^ j * 2 ^ (m - j)).
    { rewrite <- Nat.pow_add_r; f_equal; lia. }
    assert (Htop_lo : 2 ^ (m - 1 - j) <= top).
    { unfold top; pose proof (Nat.div_mod hi (2 ^ j) ltac:(lia));
      pose proof (Nat.mod_upper_bound hi (2 ^ j) ltac:(lia)); nia. }
    assert (Htop_hi : top < 2 ^ (m - j)).
    { unfold top; pose proof (Nat.div_mod hi (2 ^ j) ltac:(lia)); nia. }
    assert (Hhi'_lo : 2 ^ (m' - 1) <= hi').
    { replace (m' - 1) with (i + (m - 1 - j)) by lia; rewrite Nat.pow_add_r; unfold hi'; nia. }
    assert (Hhi'_hi : hi' < 2 ^ m').
    { replace m' with (i + (m - j)) by lia; rewrite Nat.pow_add_r; unfold hi'; nia. }
    assert (Hhi'_mod : hi' mod 2 ^ i = hi mod 2 ^ i).
    { unfold hi'; replace (lo + 2 ^ i * top) with (top * 2 ^ i + lo) by lia.
      rewrite mod_mul_add by lia; apply Nat.mod_small; exact Hlo. }
    assert (Hhi'_div : hi' / 2 ^ i = top).
    { unfold hi'; replace (lo + 2 ^ i * top) with (top * 2 ^ i + lo) by lia.
      rewrite div_mul_add by lia; rewrite (Nat.div_small lo (2 ^ i) Hlo); lia. }
    assert (Hacc' : dfa_run delta q m' hi' O = qacc).
    { replace m' with (i + (m - j)) by lia.
      rewrite dfa_run_add, Hdiv0, Hhi'_div.
      rewrite (dfa_run_mod_pow2 delta q i hi' hi O Hhi'_mod).
      fold (f i); rewrite Heqf; unfold f, top.
      pose proof (dfa_run_add delta q j (m - j) hi O) as Htmp; rewrite Hdiv0 in Htmp; rewrite <- Htmp.
      replace (j + (m - j)) with m by lia; exact Hacc. }
    exact (IH m' ltac:(lia) q hi' qacc Hq ltac:(lia) Hhi'_lo Hhi'_hi Hacc').
Qed.

(** Canonical LSB-first synchronous base-2 acceptance:
    [dfa_accepts_canon delta acc W k] holds iff reading [(W, k)] for the exact
    bit-length [L] of [max W k] ([2^(L-1) <= max W k < 2^L] when [max W k >= 1])
    lands in an accepting state. (This strictly generalizes padded acceptance!) *)
Definition dfa_accepts_canon (delta : nat -> bool -> bool -> nat) (q0 : nat) (acc : nat -> bool) (W k : nat) : Prop :=
  exists L, (W = O /\ k = O /\ L = O \/ (1 <= L /\ 2 ^ (L - 1) <= Nat.max W k /\ Nat.max W k < 2 ^ L)) /\
            acc (dfa_run delta q0 L W k) = true.

(** UNCONDITIONAL BÜCHI-ARITHMETIC / BASE-2 AUTOMATIC OBSTRUCTION THEOREM:
    NO finite-state synchronous base-2 deterministic automaton (with any number
    of states [Q >= 1]) can define an inductive invariant [R(W, k)] that:
      1. contains all [ModInv]-valid phase-entry states [(W0, 0)] ([W0 >= 124, W0 mod 9 = 7]),
      2. is closed under [W_step] on [ModInv]-valid states, and
      3. avoids bad-[Z] exits ([W <= 48 * k + 46]).

    By Büchi-Bruyère's theorem, this simultaneously rules out EVERY formula in
    Büchi arithmetic [FO(N, +, V_2)] — i.e., every combination of Presburger
    linear inequalities, arbitrary modular congruences, and exact 2-adic
    valuations [v_2]! *)
Theorem no_base2_dfa_invariant
  (Q q0 : nat) (delta : nat -> bool -> bool -> nat) (acc : nat -> bool) :
  1 <= Q ->
  q0 < Q ->
  (forall q b1 b2, q < Q -> delta q b1 b2 < Q) ->
  let R W k := dfa_accepts_canon delta q0 acc W k in
  (forall W0, 124 <= W0 -> W0 mod 9 = 7%nat -> R W0 O) ->
  (forall W k W' k', (W mod 9 = 7%nat \/ W mod 9 = O) -> R W k -> W_step W k = WCont W' k' -> R W' k') ->
  (forall W k k' n', (W mod 9 = 7%nat \/ W mod 9 = O) -> R W k -> W_step W k = WExitZ k' n' -> 12 * k' + 12 <= n') ->
  False.
Proof.
  intros HQ Hq0 Hdel R Hinit Hclosed Hsafe.
  (* Product DFA with W mod 9 (9 states) so shortening preserves W mod 9 = 7!
     Wait: even simpler — we track (q, W mod 9) using 9 * Q states?
     WAIT: W mod 9 in LSB-first base 2 requires tracking (2^i mod 9) as well (period 6)!
     Total product states: Q' = Q * 9 * 6 = 54 * Q!
     Let's encode state (q, rem9, p9) with q < Q, rem9 < 9, p9 < 6 (representing 2^i mod 9)! *)
  set (pow2_mod9 := fun p =>
    match p with
    | O => 1%nat | 1%nat => 2%nat | 2%nat => 4%nat | 3%nat => 8%nat | 4%nat => 7%nat | _ => 5%nat
    end).
  set (Q' := 54 * Q).
  set (enc := fun q r p => (q * 9 + r) * 6 + p).
  set (delta' := fun st b1 b2 =>
    let p := st mod 6 in
    let qr := st / 6 in
    let r := qr mod 9 in
    let q := qr / 9 in
    let q' := delta q b1 b2 in
    let r' := (r + (if b1 then pow2_mod9 p else O)) mod 9 in
    let p' := (p + 1) mod 6 in
    enc q' r' p').
  assert (Hdel' : forall st b1 b2, st < Q' -> delta' st b1 b2 < Q').
  { intros st b1 b2 Hst; unfold delta', enc, Q' in *.
    pose proof (Nat.div_mod st 6 ltac:(lia)); pose proof (Nat.mod_upper_bound st 6 ltac:(lia)).
    pose proof (Nat.div_mod (st / 6) 9 ltac:(lia)); pose proof (Nat.mod_upper_bound (st / 6) 9 ltac:(lia)).
    assert (Hqlt : st / 6 / 9 < Q) by lia.
    pose proof (Hdel (st / 6 / 9) b1 b2 Hqlt).
    pose proof (Nat.mod_upper_bound (st / 6 mod 9 + (if b1 then pow2_mod9 (st mod 6) else 0)) 9 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (st mod 6 + 1) 6 ltac:(lia)).
    lia. }
  assert (Hrun' : forall L q r p W k,
    q < Q -> r < 9 -> p < 6 ->
    dfa_run delta' (enc q r p) L W k =
    enc (dfa_run delta q L W k)
        ((r + (W mod 2 ^ L) * pow2_mod9 p) mod 9)
        ((p + L) mod 6)).
  { induction L as [|L IH]; intros q r p W k Hq Hr Hp; cbn [dfa_run].
    - change (2 ^ 0) with 1%nat; rewrite Nat.mod_1_r, Nat.add_0_r, Nat.mod_small by lia.
      rewrite Nat.add_0_r, Nat.mod_small by lia; reflexivity.
    - assert (Hdec : delta' (enc q r p) (Nat.odd W) (Nat.odd k) =
                     enc (delta q (Nat.odd W) (Nat.odd k))
                         ((r + (if Nat.odd W then pow2_mod9 p else O)) mod 9)
                         ((p + 1) mod 6)).
      { unfold delta', enc.
        replace (((q * 9 + r) * 6 + p) mod 6) with p
          by (symmetry; rewrite mod_mul_add by lia; apply Nat.mod_small; lia).
        replace (((q * 9 + r) * 6 + p) / 6) with (q * 9 + r)
          by (rewrite div_mul_add by lia; rewrite Nat.div_small by lia; lia).
        replace ((q * 9 + r) mod 9) with r
          by (symmetry; rewrite mod_mul_add by lia; apply Nat.mod_small; lia).
        replace ((q * 9 + r) / 9) with q
          by (rewrite div_mul_add by lia; rewrite Nat.div_small by lia; lia).
        reflexivity. }
      rewrite Hdec, IH; try (apply Hdel; exact Hq); try (apply Nat.mod_upper_bound; lia).
      f_equal.
      + (* Mod 9 algebra: r + (W mod 2^(S L)) * 2^p = r + (W mod 2)*2^p + ((W/2) mod 2^L) * 2^(p+1) mod 9 *)
        assert (HpL : 1 <= 2 ^ L) by (pose proof (Nat.pow_nonzero 2 L ltac:(lia)); lia).
        assert (HpowS : 2 ^ S L = 2 * 2 ^ L) by (rewrite Nat.pow_succ_r'; reflexivity).
        assert (Hb : W mod 2 = if Nat.odd W then 1%nat else O).
        { destruct (Nat.odd W) eqn:Ho.
          - apply Nat.odd_spec in Ho; destruct Ho as [x ->]; replace (2 * x + 1) with (x * 2 + 1) by lia; rewrite mod_mul_add by lia; reflexivity.
          - rewrite <- Nat.negb_even, negb_false_iff in Ho; apply Nat.even_spec in Ho; destruct Ho as [x ->]; replace (2 * x) with (x * 2) by lia; rewrite Nat.Div0.mod_mul; reflexivity. }
        assert (Hmod_split : W mod 2 ^ S L = W mod 2 + 2 * ((W / 2) mod 2 ^ L)).
        { pose proof (Nat.div_mod W 2 ltac:(lia)) as H1.
          pose proof (Nat.mod_upper_bound W 2 ltac:(lia)) as H2.
          pose proof (Nat.div_mod (W / 2) (2 ^ L) ltac:(lia)) as H3.
          pose proof (Nat.mod_upper_bound (W / 2) (2 ^ L) ltac:(lia)) as H4.
          rewrite H1 at 1; rewrite H3 at 1.
          replace (2 * (2 ^ L * (W / 2 / 2 ^ L) + W / 2 mod 2 ^ L) + W mod 2)
            with ((W / 2 / 2 ^ L) * 2 ^ S L + (W mod 2 + 2 * (W / 2 mod 2 ^ L))) by lia.
          rewrite mod_mul_add by lia; apply Nat.mod_small; lia. }
        assert (Hp_mul : (2 * pow2_mod9 p) mod 9 = pow2_mod9 ((p + 1) mod 6)).
        { destruct p as [|[|[|[|[|[|?]]]]]]; try lia; reflexivity. }
        rewrite Nat.Div0.add_mod_idemp_l.
        rewrite Hmod_split, Hb.
        rewrite Nat.mul_add_distr_r, Nat.add_assoc.
        rewrite (Nat.Div0.add_mod (_ + _) (_ * _) 9).
        rewrite (Nat.Div0.add_mod (_ + _) (_ * _) 9).
        f_equal; f_equal.
        * f_equal; f_equal; destruct (Nat.odd W); [rewrite Nat.mul_1_l; reflexivity | rewrite Nat.mul_0_l; reflexivity].
        * rewrite <- Hp_mul.
          replace (2 * (W / 2 mod 2 ^ L) * pow2_mod9 p)
             with ((W / 2 mod 2 ^ L) * (2 * pow2_mod9 p)) by lia.
          rewrite Nat.Div0.mul_mod_idemp_r; reflexivity.
      + rewrite Nat.Div0.add_mod_idemp_l; f_equal; lia. }
  (* Now pick D = 3 * (Q' + 1), T = (2^(4*D) + 1) * 2^D - 6, L_k = 5*D + 1 *)
  set (D := 3 * (Q' + 1)).
  set (T := (2 ^ (4 * D) + 1) * 2 ^ D - 6).
  set (Lk := 5 * D + 1).
  assert (HD : 3 <= D) by (unfold D, Q'; lia).
  assert (H2D : 8 <= 2 ^ D).
  { change 8%nat with (2 ^ 3). apply Nat.pow_le_mono_r; lia. }
  assert (H24D : 1 <= 2 ^ (4 * D)) by (pose proof (Nat.pow_nonzero 2 (4 * D) ltac:(lia)); lia).
  assert (HT_add : T + 6 = (2 ^ (4 * D) + 1) * 2 ^ D) by (unfold T; nia).
  assert (HT_lt : T < 2 ^ Lk).
  { unfold Lk; replace (5 * D + 1) with (1 + (4 * D + D)) by lia.
    rewrite !Nat.pow_add_r; change (2 ^ 1) with 2%nat; nia. }
  assert (HLk_ge : 3 * (D + 1) <= Lk) by (unfold Lk; lia).
  (* Solve 9^T * M' ≡ 2^Lk - 1 (mod 2^Lk) via odd_inv_mod_pow2 *)
  destruct (odd_inv_mod_pow2 Lk (9 ^ T) (odd_pow9 T)) as [inv9 Hinv9].
  set (M' := (inv9 * (2 ^ Lk - 1)) mod 2 ^ Lk + 2 ^ Lk).
  set (W0 := 7 + 8 ^ T * (9 * M')).
  assert (H2Lk : 16 <= 2 ^ Lk).
  { change 16%nat with (2 ^ 4); apply Nat.pow_le_mono_r; unfold Lk; lia. }
  assert (HM'pos : 2 ^ Lk <= M') by (unfold M'; lia).
  assert (HW0_ge : 124 <= W0).
  { unfold W0; pose proof (Nat.pow_nonzero 8 T ltac:(lia)); nia. }
  assert (HW0_mod9 : W0 mod 9 = 7%nat).
  { unfold W0; replace (7 + 8 ^ T * (9 * M')) with ((8 ^ T * M') * 9 + 7) by lia.
    rewrite mod_mul_add by lia; reflexivity. }
  (* Run W_step T times from (W0, 0) -> (WT, T) with WT = 7 + 9^T * (9 * M') *)
  set (WT := 7 + 9 ^ T * (9 * M')).
  assert (HR_WT : R WT T).
  { assert (Hgen : forall t W k W' k',
      (W mod 9 = 7%nat \/ W mod 9 = O) -> R W k -> W_run t W k = WCont W' k' -> R W' k').
    { induction t as [|t IHt]; intros W k W' k' Hw9 HRw Hrun; cbn [W_run] in Hrun.
      - inversion Hrun; subst; exact HRw.
      - destruct (W_step W k) as [W1 k1 | | ] eqn:Hst; try discriminate.
        destruct (W_step_cont_props W k W1 k1 Hst) as [Hw19 _].
        exact (IHt W1 k1 W' k' Hw19 (Hclosed W k W1 k1 Hw9 HRw Hst) Hrun). }
    exact (Hgen T W0 O WT T (or_introl HW0_mod9) (Hinit W0 HW0_ge HW0_mod9) (W_run_s7_orbit T (9 * M'))). }
  (* Check WT mod 2^Lk = 2^Lk - 2 and WT >= 2^Lk *)
  assert (HWT_ge : 2 ^ Lk <= WT).
  { unfold WT; pose proof (Nat.pow_nonzero 9 T ltac:(lia)); nia. }
  assert (HWT_mod9 : WT mod 9 = 7%nat).
  { unfold WT; replace (7 + 9 ^ T * (9 * M')) with ((9 ^ T * M') * 9 + 7) by lia.
    rewrite mod_mul_add by lia; reflexivity. }
  assert (HWT_mod2 : WT mod 2 ^ Lk = 2 ^ Lk - 2).
  { unfold WT.
    assert (H9inv : (9 ^ T * M') mod 2 ^ Lk = 2 ^ Lk - 1).
    { unfold M'.
      rewrite Nat.mul_add_distr_l, Nat.Div0.add_mod.
      replace (9 ^ T * 2 ^ Lk) with (9 ^ T * 2 ^ Lk) by reflexivity.
      rewrite Nat.Div0.mod_mul; rewrite Nat.add_0_r, Nat.Div0.mod_mod.
      rewrite Nat.Div0.mul_mod_idemp_r.
      rewrite Nat.mul_assoc, Nat.Div0.mul_mod.
      rewrite Hinv9, Nat.mod_small with (a := 1%nat) by lia.
      rewrite Nat.mul_1_l, Nat.Div0.mod_mod; rewrite Nat.mod_small by lia; reflexivity. }
    replace (7 + 9 ^ T * (9 * M')) with (7 + 9 * (9 ^ T * M')) by lia.
    rewrite Nat.Div0.add_mod, Nat.Div0.mul_mod, H9inv.
    rewrite (Nat.mod_small 7 (2 ^ Lk) ltac:(lia)), (Nat.mod_small 9 (2 ^ Lk) ltac:(lia)).
    assert (H9m : (9 * (2 ^ Lk - 1)) mod 2 ^ Lk = 2 ^ Lk - 9).
    { replace (9 * (2 ^ Lk - 1)) with (8 * 2 ^ Lk + (2 ^ Lk - 9)) by lia.
      rewrite mod_mul_add by lia; apply Nat.mod_small; lia. }
    rewrite H9m.
    replace (7 + (2 ^ Lk - 9)) with (2 ^ Lk - 2) by lia.
    apply Nat.mod_small; lia. }
  (* Unpack R WT T and shorten WT's high bits above Lk in the product DFA! *)
  destruct HR_WT as [LW [[[Hwt0 [_ _]] | [HLW1 [HLW_lo HLW_hi]]] Hacc_WT]]; [lia |].
  assert (Hmax_WT : Nat.max WT T = WT) by (apply Nat.max_l; lia).
  rewrite Hmax_WT in HLW_lo, HLW_hi.
  assert (HLW_gt : Lk < LW).
  { destruct (Nat.le_gt_cases LW Lk) as [Hle | Hgt]; [| exact Hgt].
    assert (Hpow_le : 2 ^ LW <= 2 ^ Lk) by (apply Nat.pow_le_mono_r; lia); lia. }
  set (hi := WT / 2 ^ Lk).
  set (m_hi := LW - Lk).
  assert (Hm_hi1 : 1 <= m_hi) by lia.
  assert (Hhi_lo : 2 ^ (m_hi - 1) <= hi).
  { unfold hi; assert (Hs : 2 ^ (LW - 1) = 2 ^ Lk * 2 ^ (m_hi - 1))
      by (rewrite <- Nat.pow_add_r; f_equal; lia).
    pose proof (Nat.div_mod WT (2 ^ Lk) ltac:(lia)) as Hd.
    pose proof (Nat.mod_upper_bound WT (2 ^ Lk) ltac:(lia)) as Hu.
    clear -HLW_lo Hs Hd Hu; nia. }
  assert (Hhi_hi : hi < 2 ^ m_hi).
  { unfold hi; assert (Hs : 2 ^ LW = 2 ^ Lk * 2 ^ m_hi)
      by (rewrite <- Nat.pow_add_r; f_equal; lia).
    pose proof (Nat.div_mod WT (2 ^ Lk) ltac:(lia)) as Hd.
    clear -HLW_hi Hs Hd; nia. }
  (* Run product DFA from enc q0 0 0 for LW = Lk + m_hi steps *)
  set (st_mid := dfa_run delta' (enc q0 O O) Lk WT T).
  set (st_end := dfa_run delta' (enc q0 O O) LW WT T).
  assert (Henc0_lt : enc q0 O O < Q') by (unfold enc, Q'; lia).
  assert (Hst_mid_lt : st_mid < Q').
  { unfold st_mid; clear -Hdel' Henc0_lt.
    assert (H : forall n s x y, s < Q' -> dfa_run delta' s n x y < Q')
      by (induction n; intros s x y Hs; cbn; [exact Hs | apply IHn, Hdel'; exact Hs]).
    apply H; exact Henc0_lt. }
  assert (Hst_end_eq : dfa_run delta' st_mid m_hi hi O = st_end).
  { unfold st_end, st_mid, hi; replace LW with (Lk + m_hi) by lia.
    rewrite dfa_run_add, (Nat.div_small T (2 ^ Lk) HT_lt); reflexivity. }
  (* Shorten hi -> hi' of length m' <= Q' in product DFA! *)
  destruct (dfa_shorten_hi Q' delta' Hdel' m_hi st_mid hi st_end Hst_mid_lt Hm_hi1 Hhi_lo Hhi_hi Hst_end_eq)
    as [m' [hi' [Hm'1 [Hm'Q [Hhi'_lo [Hhi'_hi Hacc']]]]]].
  set (WT' := (2 ^ Lk - 2) + 2 ^ Lk * hi').
  set (LW' := Lk + m').
  assert (HWT'_mod2 : WT' mod 2 ^ Lk = 2 ^ Lk - 2).
  { unfold WT'; replace (2 ^ Lk - 2 + 2 ^ Lk * hi') with (hi' * 2 ^ Lk + (2 ^ Lk - 2)) by lia.
    rewrite mod_mul_add by lia; apply Nat.mod_small; lia. }
  assert (HWT'_div : WT' / 2 ^ Lk = hi').
  { unfold WT'; replace (2 ^ Lk - 2 + 2 ^ Lk * hi') with (hi' * 2 ^ Lk + (2 ^ Lk - 2)) by lia.
    rewrite div_mul_add by lia; rewrite Nat.div_small by lia; lia. }
  assert (HWT'_lo : 2 ^ (LW' - 1) <= WT').
  { unfold WT', LW'; replace (Lk + m' - 1) with (Lk + (m' - 1)) by lia; rewrite Nat.pow_add_r; clear -Hhi'_lo H2Lk; nia. }
  assert (HWT'_hi : WT' < 2 ^ LW').
  { unfold WT', LW'; rewrite Nat.pow_add_r; clear -Hhi'_hi H2Lk; nia. }
  (* Show product DFA reaches the EXACT same st_end on (WT', T) in LW' steps! *)
  assert (Hprod_same : dfa_run delta' (enc q0 O O) LW' WT' T = st_end).
  { unfold LW'; rewrite dfa_run_add, HWT'_div, (Nat.div_small T (2 ^ Lk) HT_lt).
    rewrite (dfa_run_mod_pow2 delta' (enc q0 O O) Lk WT' WT T ltac:(rewrite HWT'_mod2, HWT_mod2; reflexivity)).
    exact Hacc'. }
  (* Decode st_end via Hrun' on BOTH (WT, T) and (WT', T) -> same q AND same W mod 9! *)
  assert (Hrun_WT : st_end = enc (dfa_run delta q0 LW WT T) (WT mod 9) (LW mod 6)).
  { unfold st_end; rewrite (Hrun' LW q0 O O WT T Hq0 ltac:(lia) ltac:(lia)).
    cbn [pow2_mod9]; rewrite Nat.mul_1_r, !Nat.add_0_l, (Nat.mod_small WT (2 ^ LW) HLW_hi); reflexivity. }
  assert (Hrun_WT' : dfa_run delta' (enc q0 O O) LW' WT' T = enc (dfa_run delta q0 LW' WT' T) (WT' mod 9) (LW' mod 6)).
  { rewrite (Hrun' LW' q0 O O WT' T Hq0 ltac:(lia) ltac:(lia)).
    cbn [pow2_mod9]; rewrite Nat.mul_1_r, !Nat.add_0_l, (Nat.mod_small WT' (2 ^ LW') HWT'_hi); reflexivity. }
  rewrite Hrun_WT, Hrun_WT' in Hprod_same.
  assert (Henc_inj : forall q1 r1 p1 q2 r2 p2,
    r1 < 9 -> p1 < 6 -> r2 < 9 -> p2 < 6 ->
    enc q1 r1 p1 = enc q2 r2 p2 -> q1 = q2 /\ r1 = r2 /\ p1 = p2).
  { unfold enc; intros; lia. }
  destruct (Henc_inj _ _ _ _ _ _
    (Nat.mod_upper_bound WT' 9 ltac:(lia)) (Nat.mod_upper_bound LW' 6 ltac:(lia))
    (Nat.mod_upper_bound WT 9 ltac:(lia)) (Nat.mod_upper_bound LW 6 ltac:(lia))
    Hprod_same) as [Hq_eq [Hmod9_eq _]].
  assert (HWT'_mod9 : WT' mod 9 = 7%nat) by lia.
  assert (HWT'_ge_T : T <= WT').
  { unfold WT'; assert (Hhi'1 : 1 <= hi') by (pose proof (Nat.pow_nonzero 2 (m' - 1) ltac:(lia)); lia); clear -HT_lt H2Lk Hhi'1; nia. }
  assert (HR_WT' : R WT' T).
  { exists LW'; split.
    - right; rewrite (Nat.max_l WT' T HWT'_ge_T); repeat split; lia.
    - rewrite Hq_eq; exact Hacc_WT. }
  (* Now run D consecutive s = 6 steps from (WT', T) -> (W_fin, k_fin) in R! *)
  assert (Hdiv8 : (WT' + 2) mod (8 ^ (D + 1)) = O).
  { assert (H2pow : 2 ^ Lk = 2 ^ (Lk - 3 * (D + 1)) * 8 ^ (D + 1)).
    { replace (8 ^ (D + 1)) with (2 ^ (3 * (D + 1)))
        by (rewrite Nat.pow_mul_r; reflexivity).
      rewrite <- Nat.pow_add_r; f_equal; lia. }
    assert (Hwt2 : WT' + 2 = (hi' + 1) * 2 ^ (Lk - 3 * (D + 1)) * 8 ^ (D + 1)).
    { unfold WT'; clear -H2pow H2Lk; nia. }
    rewrite Hwt2, Nat.Div0.mod_mul; reflexivity. }
  pose proof (Nat.div_mod (WT' + 2) (8 ^ (D + 1)) ltac:(apply Nat.pow_nonzero; lia)) as Hdm_fin.
  rewrite Hdiv8, Nat.add_0_r in Hdm_fin.
  set (A0 := (WT' + 2) / 8 ^ (D + 1)); fold A0 in Hdm_fin.
  assert (HA0 : 1 <= A0).
  { assert (Hpos : 1 <= WT' + 2) by lia.
    destruct A0; [rewrite Nat.mul_0_r in Hdm_fin; lia | lia]. }
  assert (HWT'_eq : WT' = 8 ^ D * (8 * A0) - 2).
  { replace (8 ^ (D + 1)) with (8 ^ D * 8) in Hdm_fin
      by (rewrite Nat.pow_add_r, Nat.pow_1_r; reflexivity).
    lia. }
  set (B0 := 2 ^ (4 * D) + 1).
  assert (H2DB0 : 6 <= 2 ^ D * B0).
  { unfold B0; clear -H2D H24D; nia. }
  assert (Hburst : W_run D WT' T = WCont (9 ^ D * (8 * A0) - 2) (3 ^ D * B0 - 6)).
  { rewrite HWT'_eq; replace T with (2 ^ D * B0 - 6) by (unfold B0; clear -HT_add; lia).
    exact (W_run_s6_burst D (8 * A0) B0 ltac:(lia) H2DB0). }
  set (Wfin := 9 ^ D * (8 * A0) - 2).
  set (kfin := 3 ^ D * B0 - 6).
  assert (HR_fin : R Wfin kfin /\ (Wfin mod 9 = 7%nat \/ Wfin mod 9 = O)).
  { assert (Hgen : forall t W k W' k',
      (W mod 9 = 7%nat \/ W mod 9 = O) -> R W k -> W_run t W k = WCont W' k' ->
      R W' k' /\ (W' mod 9 = 7%nat \/ W' mod 9 = O)).
    { induction t as [|t IHt]; intros W k W' k' Hw9 HRw Hrun; cbn [W_run] in Hrun.
      - inversion Hrun; subst W' k'; split; assumption.
      - destruct (W_step W k) as [W1 k1 | | ] eqn:Hst; try discriminate.
        destruct (W_step_cont_props W k W1 k1 Hst) as [Hw19 _].
        exact (IHt W1 k1 W' k' Hw19 (Hclosed W k W1 k1 Hw9 HRw Hst) Hrun). }
    exact (Hgen D WT' T Wfin kfin (or_introl HWT'_mod9) HR_WT' Hburst). }
  (* Step D+1: Wfin mod 8 = 6 and kfin is ODD -> WExitZ with n' < 12*k' + 12! *)
  assert (HWfin_s6 : Wfin mod 8 = 6%nat).
  { unfold Wfin; pose proof (Nat.pow_nonzero 9 D ltac:(lia)) as Hp9.
    replace (9 ^ D * (8 * A0) - 2) with ((9 ^ D * A0 - 1) * 8 + 6) by (clear -HA0 Hp9; nia).
    rewrite mod_mul_add by lia; reflexivity. }
  assert (Hkfin_odd : Nat.even kfin = false).
  { rewrite <- Nat.negb_odd, negb_false_iff; apply Nat.odd_spec.
    assert (H3odd : forall d, Nat.odd (3 ^ d) = true).
    { induction d as [|d IH]; [reflexivity | rewrite Nat.pow_succ_r', Nat.odd_mul, IH; reflexivity]. }
    assert (HBodd : Nat.odd B0 = true).
    { unfold B0; replace (4 * D) with (S (4 * D - 1)) by lia; rewrite Nat.pow_succ_r'.
      apply Nat.odd_spec; exists (2 ^ (4 * D - 1)); lia. }
    assert (Hprod_odd : Nat.odd (3 ^ D * B0) = true) by (rewrite Nat.odd_mul, H3odd, HBodd; reflexivity).
    apply Nat.odd_spec in Hprod_odd; destruct Hprod_odd as [u Hu].
    assert (H3B : 6 <= 3 ^ D * B0).
    { assert (H3ge : 27 <= 3 ^ D) by (change 27%nat with (3 ^ 3); apply Nat.pow_le_mono_r; lia).
      unfold B0; clear -H3ge H24D; nia. }
    exists (u - 3); unfold kfin; lia. }
  assert (Hexit : W_step Wfin kfin = WExitZ ((3 * kfin + 1) / 2) (3 * (Wfin / 8) + 2)).
  { unfold W_step; rewrite HWfin_s6, Hkfin_odd; reflexivity. }
  pose proof (Hsafe Wfin kfin _ _ (proj2 HR_fin) (proj1 HR_fin) Hexit) as Hgood.
  pose proof (proj2 (W_step_badZ_iff Wfin kfin _ _ Hexit)) as Hbad_iff.
  (* Prove Wfin <= 48 * kfin + 46 (in fact Wfin + 2 < kfin + 6!) -> contradiction! *)
  assert (Hsmall : Wfin <= 48 * kfin + 46).
  { assert (Hwt2_lt : WT' + 2 <= 2 ^ LW').
    { unfold WT', LW'; rewrite Nat.pow_add_r; clear -Hhi'_hi H2Lk; nia. }
    assert (H9A_bound : 8 ^ D * (Wfin + 2) <= 9 ^ D * 2 ^ LW').
    { unfold Wfin; pose proof (Nat.pow_nonzero 9 D ltac:(lia)) as Hp9.
      replace (9 ^ D * (8 * A0) - 2 + 2) with (9 ^ D * (8 * A0)) by (clear -HA0 Hp9; nia).
      replace (8 ^ D * (9 ^ D * (8 * A0))) with (9 ^ D * (8 ^ (D + 1) * A0))
        by (rewrite Nat.pow_add_r, Nat.pow_1_r; clear; nia).
      rewrite <- Hdm_fin; apply Nat.mul_le_mono_l; exact Hwt2_lt. }
    assert (H8D : 8 ^ D = 2 ^ (3 * D)) by (rewrite Nat.pow_mul_r; reflexivity).
    assert (HLW'_le : LW' <= 5 * D + 1 + Q') by (unfold LW', Lk; lia).
    assert (H2LW' : 2 ^ LW' <= 2 ^ (5 * D + 1 + Q')) by (apply Nat.pow_le_mono_r; lia).
    assert (Hsplit : 2 ^ (5 * D + 1 + Q') = 2 ^ (3 * D) * (2 ^ (2 * D) * 2 ^ (Q' + 1))).
    { rewrite <- !Nat.pow_add_r; f_equal; lia. }
    assert (HWfin_ub : Wfin + 2 <= 9 ^ D * 2 ^ (2 * D) * 2 ^ (Q' + 1)).
    { assert (Hmul : 2 ^ (3 * D) * (Wfin + 2) <= 2 ^ (3 * D) * (9 ^ D * 2 ^ (2 * D) * 2 ^ (Q' + 1))).
      { rewrite <- H8D; eapply Nat.le_trans; [exact H9A_bound |].
        eapply Nat.le_trans; [apply Nat.mul_le_mono_l; exact H2LW' |].
        rewrite Hsplit, H8D.
        replace (9 ^ D * (2 ^ (3 * D) * (2 ^ (2 * D) * 2 ^ (Q' + 1))))
           with (2 ^ (3 * D) * (9 ^ D * 2 ^ (2 * D) * 2 ^ (Q' + 1))) by lia; apply Nat.le_refl. }
      exact (proj2 (Nat.mul_le_mono_pos_l _ _ (2 ^ (3 * D)) (proj1 (Nat.neq_0_lt_0 _) (Nat.pow_nonzero 2 (3 * D) ltac:(discriminate)))) Hmul). }
    (* Compare 9^D * 2^(2D) * 2^(Q'+1) <= 3^D * 2^(4D) < kfin + 6 *)
    assert (Hkey : 2 ^ (Q' + 1) * 3 ^ D <= 4 ^ D).
    { unfold D; exact (pow_4_gt_3_mul2 (Q' + 1)). }
    assert (H4D : 4 ^ D = 2 ^ (2 * D)) by (rewrite Nat.pow_mul_r; reflexivity).
    assert (H9D : 9 ^ D = 3 ^ D * 3 ^ D) by (rewrite <- Nat.pow_mul_l; reflexivity).
    assert (H24D_eq : 2 ^ (4 * D) = 2 ^ (2 * D) * 2 ^ (2 * D)) by (rewrite <- Nat.pow_add_r; f_equal; lia).
    assert (Hcmp : 9 ^ D * 2 ^ (2 * D) * 2 ^ (Q' + 1) <= 3 ^ D * 2 ^ (4 * D)).
    { rewrite H9D, H24D_eq, <- H4D.
      replace (3 ^ D * 3 ^ D * 4 ^ D * 2 ^ (Q' + 1)) with (3 ^ D * 4 ^ D * (2 ^ (Q' + 1) * 3 ^ D)) by lia.
      replace (3 ^ D * (4 ^ D * 4 ^ D)) with (3 ^ D * 4 ^ D * 4 ^ D) by lia.
      apply Nat.mul_le_mono_l; exact Hkey. }
    assert (Hkfin_lb : 3 ^ D * 2 ^ (4 * D) < kfin + 6).
    { unfold kfin, B0.
      assert (H3ge : 27 <= 3 ^ D) by (change 27%nat with (3 ^ 3); apply Nat.pow_le_mono_r; lia).
      clear -H3ge H24D; nia. }
    lia. }
  specialize (Hbad_iff Hsmall); lia.
Qed.

(* ================================================================== *)
(* 10. Infinite 2-Pass ModInv & Mod-729-Valid Raw-TM Halting Family   *)
(* ================================================================== *)

Local Lemma b_mod2_B1 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (2%nat, false)] ++ Lrest, [O; O; O; O; 1%nat; 1%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; O] ++ Rrest).
Proof. prove_bounce_TT 17%positive. Qed.

Local Lemma b_mod2_B2 Lrest Rrest :
  evalSeg (mCR, [(3%nat, false); (1%nat, false); (O, false); (2%nat, false)] ++ Lrest, [O; O; 2%nat] ++ Rrest) -->*
  evalSeg (mCR, [(3%nat, false); (O, false); (O, false)] ++ Lrest, [O; O; 2%nat; O; 1%nat; 1%nat] ++ Rrest).
Proof. prove_bounce_TT 73%positive. Qed.

Local Lemma mod2_pass1_end b e :
  1 <= b -> 2 <= e ->
  evalSeg (mCR, (3%nat, false) :: repeat (O, false) 12 ++ (2%nat, false) :: repeat (O, false) b,
                [O; O; O; 4%nat] ++ repeat 1%nat e ++ [4%nat]) -->*
  evalSeg (mEL, [], 5%nat :: repeat 1%nat (b + 19) ++ O :: repeat 1%nat e ++ [O]).
Proof.
  intros Hb He.
  replace 12%nat with (4 + 8) by lia.
  replace e with ((e - 2) + 2) by lia.
  eapply evstep_trans; [exact (tz_pass_v 4%nat (e - 2) (repeat (O, false) b) 2%nat (or_intror eq_refl)) |].
  eapply evstep_trans; [replace 4%nat with (2 + 2) by lia;
    exact (zh_piece1 2%nat (repeat (O, false) 9 ++ repeat (O, false) b) 2%nat (repeat 1%nat ((e - 2) + 2) ++ [2%nat]) (or_intror eq_refl)) |].
  eapply evstep_trans; [replace 2%nat with (0 + 2) by lia;
    exact (zh_piece1 O (repeat (O, false) 3 ++ repeat (O, false) 9 ++ repeat (O, false) b) O (repeat 1%nat ((e - 2) + 2) ++ [2%nat]) (or_introl eq_refl)) |].
  replace (repeat (O, false) 3 ++ repeat (O, false) 3 ++ repeat (O, false) 9 ++ repeat (O, false) b)
     with (repeat (O, false) (b + 15))
    by (rewrite !app_assoc, <- !repeat_add; f_equal; lia).
  cbn [repeat app].
  replace ((e - 2) + 2) with (2 + (e - 2)) at 1 by lia.
  rewrite (repeat_add 1%nat 2%nat (e - 2)), <- !app_assoc; cbn [repeat app].
  eapply evstep_trans; [exact (b_mod2_B1 (repeat (O, false) (b + 15)) (repeat 1%nat (e - 2) ++ [2%nat])) |].
  cbn [app].
  eapply evstep_trans; [exact (seg_loop_right_k (e - 2) ((1%nat, false) :: (O, false) :: (2%nat, false) :: repeat (O, false) (b + 15)) [2%nat]) |].
  eapply evstep_trans; [exact (tz_pass_v_right (e - 2) ((O, false) :: (2%nat, false) :: repeat (O, false) (b + 15)) O (or_introl eq_refl)) |].
  cbn [app].
  eapply evstep_trans; [exact (b_mod2_B2 (repeat (O, false) (b + 15)) (repeat 1%nat (e - 2) ++ [O])) |].
  cbn [app].
  replace ((O, false) :: (O, false) :: repeat (O, false) (b + 15)) with (repeat (O, false) (b + 17))
    by (replace (b + 17) with (2 + (b + 15)) by lia; rewrite repeat_add; reflexivity).
  eapply evstep_trans; [exact (finish_left_k (b + 17) O (O :: 1%nat :: 1%nat :: repeat 1%nat (e - 2) ++ [O]) ltac:(lia)) |].
  replace (b + 17 + 0 + 2) with (b + 19) by lia.
  replace (1%nat :: 1%nat :: repeat 1%nat (e - 2) ++ [O]) with (repeat 1%nat ((e - 2) + 2) ++ [O])
    by (replace ((e - 2) + 2) with (2 + (e - 2)) by lia; rewrite (repeat_add 1%nat 2%nat (e - 2)), <- app_assoc; reflexivity).
  apply evstep_refl.
Qed.

Local Lemma mod2_pass2_halts j :
  halts tm (evalSeg (mEL, [], 5%nat :: repeat 1%nat (24 * j + 48) ++ O :: repeat 1%nat (2 * j + 4) ++ [O])).
Proof.
  replace (24 * j + 48) with ((24 * j + 44) + 4) by lia.
  eapply halts_evstep; [| apply progress_evstep; exact (zh_init_gen_plus (24 * j + 44) (O :: repeat 1%nat (2 * j + 4) ++ [O]))].
  replace (24 * j + 44) with ((24 * j + 43) + 1) by lia.
  replace (2 * j + 4) with ((2 * j + 2) + 2) by lia.
  eapply halts_evstep; [| exact (zh_piece2 (24 * j + 43) (2 * j + 2) [(2%nat, false); (O, false); (O, false)] [O])].
  replace (2 * j + 2) with (2 + 2 * j) by lia; rewrite (repeat_add (O, false) 2%nat (2 * j)), <- app_assoc; cbn [repeat app].
  eapply halts_evstep; [| exact (b_R_0_end (repeat (O, false) (2 * j) ++ (1%nat, false) :: repeat (O, false) (24 * j + 43 + 2) ++ [(2%nat, false); (O, false); (O, false)]))].
  cbn [app].
  eapply halts_evstep; [| exact (seg_loop_left_k (2 * j) ((1%nat, false) :: repeat (O, false) (24 * j + 43 + 2) ++ [(2%nat, false); (O, false); (O, false)]) [4%nat])].
  replace (24 * j + 43 + 2) with (3 + (24 * j + 42)) by lia; rewrite (repeat_add (O, false) 3%nat (24 * j + 42)), <- app_assoc; cbn [repeat app].
  eapply halts_evstep; [| exact (b_L_1F (repeat (O, false) (24 * j + 42) ++ [(2%nat, false); (O, false); (O, false)]) (repeat 1%nat (2 * j) ++ [4%nat]))].
  cbn [app].
  eapply halts_evstep; [| exact (seg_loop_left_k (24 * j + 42) [(2%nat, false); (O, false); (O, false)] (4%nat :: 1%nat :: 1%nat :: repeat 1%nat (2 * j) ++ [4%nat]))].
  replace (24 * j + 42) with (2 + (24 * j + 40)) by lia; rewrite (repeat_add 1%nat 2%nat (24 * j + 40)), <- app_assoc; cbn [repeat app].
  eapply halts_evstep; [| exact (b_L_2F [(O, false); (O, false)] (repeat 1%nat (24 * j + 40) ++ 4%nat :: 1%nat :: 1%nat :: repeat 1%nat (2 * j) ++ [4%nat]))].
  cbn [app].
  eapply halts_evstep; [| exact (seg_loop_right_k (24 * j + 40) [(2%nat, false); (O, false); (O, false); (O, false); (O, false); (O, false)] (4%nat :: 1%nat :: 1%nat :: repeat 1%nat (2 * j) ++ [4%nat]))].
  replace (1%nat :: 1%nat :: repeat 1%nat (2 * j) ++ [4%nat])
     with (repeat 1%nat (2 * j + 2) ++ [4%nat])
    by (replace (2 * j + 2) with (2 + 2 * j) by lia; rewrite (repeat_add 1%nat 2%nat (2 * j)); reflexivity).
  replace [(2%nat, false); (O, false); (O, false); (O, false); (O, false); (O, false)]
     with ([(2%nat, false); (O, false); (O, false)] ++ repeat (O, false) 3) by reflexivity.
  exact (zh_loop_halts j (repeat (O, false) 3)).
Qed.

(** UNCONDITIONAL INFINITE 2-PASS MOD-ALL HALTING FAMILY:
    For EVERY [m : nat], the [ModInv]-valid bad-[Z] configuration
    [cfg_Z (306 * m + 143) (1728 * m + 809)] HALTS on the raw Turing machine! *)
Theorem infinite_mod_all_Z_family_halts (m : nat) :
  halts tm (cfg_Z (306 * m + 143) (1728 * m + 809)).
Proof.
  unfold cfg_Z, seg_Z.
  replace (1728 * m + 809 - 1) with ((12 + 24 * (72 * m + 33)) + 4) by lia.
  replace (306 * m + 143 - 1) with ((162 * m + 76) + 2 * (72 * m + 33)) by lia.
  eapply halts_evstep; [| apply progress_evstep; exact (zh_init_gen_plus (12 + 24 * (72 * m + 33)) (4%nat :: repeat 1%nat ((162 * m + 76) + 2 * (72 * m + 33)) ++ [4%nat]))].
  replace [(2%nat, false); (O, false); (O, false)] with ((2%nat, false) :: repeat (O, false) 2) by reflexivity.
  eapply halts_evstep; [| exact (tz_loop_24 (72 * m + 33) 12%nat (162 * m + 76) 2%nat)].
  eapply halts_evstep; [| exact (mod2_pass1_end (2 + 27 * (72 * m + 33)) (162 * m + 76) ltac:(lia) ltac:(lia))].
  replace (2 + 27 * (72 * m + 33) + 19) with (24 * (81 * m + 36) + 48) by lia.
  replace (162 * m + 76) with (2 * (81 * m + 36) + 4) by lia.
  exact (mod2_pass2_halts (81 * m + 36)).
Qed.

(** Every [X]-predecessor [cfg_X (204 * m + 95) (1536 * m + 719)] steps in 1 pass
    to [cfg_Z (306 * m + 143) (1728 * m + 809)] and HALTS on the raw Turing machine! *)
Theorem infinite_mod_all_X_family_halts (m : nat) :
  halts tm (cfg_X (204 * m + 95) (1536 * m + 719)).
Proof.
  unfold cfg_X.
  assert (Hstep : emap_step (TX (204 * m + 95)) (1536 * m + 719) = Some (TZ (306 * m + 143), 1728 * m + 809)).
  { cbn [emap_step].
    replace ((1536 * m + 719) mod 8) with 7%nat
      by (symmetry; replace (1536 * m + 719) with ((192 * m + 89) * 8 + 7) by lia; rewrite mod_mul_add by lia; reflexivity).
    unfold mult_tail.
    assert (Hodd : Nat.even (204 * m + 95) = false)
      by (rewrite <- Nat.negb_odd, negb_false_iff; apply Nat.odd_spec; exists (102 * m + 47); lia).
    rewrite Hodd; f_equal; f_equal; [f_equal |].
    - replace (3 * (204 * m + 95) + 1) with ((306 * m + 143) * 2) by lia; rewrite Nat.div_mul by lia; reflexivity.
    - replace (9 * (1536 * m + 719) + 1) with ((1728 * m + 809) * 8) by lia; rewrite Nat.div_mul by lia; reflexivity. }
  pose proof (emap_TX_sound (204 * m + 95) (1536 * m + 719) (TZ (306 * m + 143)) (1728 * m + 809) ltac:(lia) Hstep) as Hreach.
  cbn [seg_of] in Hreach.
  eapply halts_evstep; [| apply progress_evstep; exact Hreach].
  exact (infinite_mod_all_Z_family_halts m).
Qed.

(** Every member satisfies [ModInv], and the infinite sub-family [m = 81 * r]
    fixes [(k mod 9, W mod 729) = (5, 700)] strictly inside the exact refined
    [k >= 1] 3-adic attractor! *)
Corollary infinite_mod_all_family_congruences (r : nat) :
  let m := 81 * r in
  let kx := 204 * m + 95 in
  let nx := 1536 * m + 719 in
  ModInv (TX kx) nx /\
  ModInv (TZ (306 * m + 143)) (1728 * m + 809) /\
  kx mod 9 = 5%nat /\
  (3 * nx + 1) mod 729 = 700%nat.
Proof.
  cbv zeta; cbn [ModInv]; repeat split; [mod_arith | mod_arith | right; mod_arith | mod_arith | mod_arith].
Qed.

Print Assumptions blank_halt_requires_mCR_100.
Print Assumptions emap_preserves_ModInv.
Print Assumptions fresh_Z_avoids_zh.
Print Assumptions X7_breaks_linear_guard.
Print Assumptions mod_all_Z_witness_halts.
Print Assumptions mod_all_X_witness_halts.
Print Assumptions infinite_zh_family_halts.
Print Assumptions W_step_equiv_emap.
Print Assumptions W_step_badZ_iff.
Print Assumptions emap_preserves_ModInv3.
Print Assumptions T1_entry_W0_mod27.
Print Assumptions basin_closed_under_W_safety.
Print Assumptions universal_W_safety_implies_emap_never_badZ.
Print Assumptions surv_residues_bound.
Print Assumptions badZ_power_saving_list.
Print Assumptions badZ_power_saving_horizon.
Print Assumptions emap_step_sound.
Print Assumptions blank_reaches_cfg_1_39.
Print Assumptions universal_W_safety_implies_nonhalting.
Print Assumptions W_lyapunov_monotone.
Print Assumptions no_base2_dfa_invariant.
Print Assumptions infinite_mod_all_Z_family_halts.
Print Assumptions infinite_mod_all_X_family_halts.
Print Assumptions infinite_mod_all_family_congruences.
