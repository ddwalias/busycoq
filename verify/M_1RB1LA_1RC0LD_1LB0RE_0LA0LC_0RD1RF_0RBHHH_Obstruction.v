(** Structural analysis and obstruction theorems for the BB(6) holdout
    [1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---] (bbchallenge #162730).

    Summary of machine-checked results (zero axioms, zero Admitted):
    1. Exact [<{{C}}] / [{{E}}>] macro sweep calculus for arbitrary active-defect
       stacks [active runs wall], yielding generic [nod_lift], [round_lift], and
       [birth_lift] rules, plus symbolic [drift_nod_countdown], [nod_launch],
       [drift_countdown], [fast_countdown], and [pass1_rule].
    2. Exact mod-5 drift phase invariant [PR m b := (b + if m then 2 else 0) mod 5],
       proved preserved by [drift_one] and [drift_zero] (and reset to 3 by passage).
    3. Unconditional obstruction to local wall-template, monotonicity, Bellman-Ford,
       and mod-5 invariants: [monotonic_family_halts] proves that for EVERY left
       tape prefix [L] -- in particular for the exact blank-tape generator prefix
       [gen_prefix m] = [0inf << 1 0 t^1 1 0 1 0 [t^13 D]^m] -- the clean,
       strictly monotonic ([13 < 16 < 24 < 51 < 81]), [PR = 3], [z mod 5 = 1],
       zero-[11]/zero-[00] configuration
         [L ++ t^6 1 t^16 D t^24 D [t^51 D]^2 t^81 0 t^2 {{E}}> 0inf]
       evolves through 3 births (5,311 rounds; 91,562,912 raw TM steps) to freeze
       [1 1], place an odd-distance marker [t^25 0], trigger fast [1 0], and HALT
       in state F reading 1. *)

From BusyCoq Require Import Individual62.
From Coq Require Import Lia PeanoNat String List.
Import ListNotations.

Local Set Default Goal Selector "!".

Definition tm := Eval compute in
  (TM_from_str "1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---"%string).

Local Notation "x -->* y" := (x -[tm]->* y) (at level 40).
Local Notation "x -->+ y" := (x -[tm]->+ y) (at level 40).

Local Lemma blocks_next (w : list sym) n (s : side) :
  w^^(S n) *> s = w^^n *> w *> s.
Proof. now rewrite lpow_S, Str_app_assoc, lpow_shift'. Qed.

Local Ltac go H :=
  first
    [ eapply progress_evstep_trans; [apply H |]
    | eapply evstep_trans; [apply progress_evstep; apply H |]
    | eapply evstep_trans; [apply H |] ].

(* ================================================================== *)
(* 0. Certified Local Directed Runner (vm_compute gadget checker)      *)
(* ================================================================== *)

Definition dcfg (d : dir) (q : Q) (ls rs : list sym) (l r : side) :=
  match d with
  | L => (ls *> l) <{{q}} (rs *> r)
  | R => (ls *> l) {{q}}> (rs *> r)
  end.

Definition strip0_r (rb : bool) (rs : list sym) : list sym :=
  if rb then
    match rs with
    | [S0] => []
    | _ => rs
    end
  else rs.

Definition drun1 (rb : bool) (d : dir) (q : Q) (ls rs : list sym)
  : option (dir * Q * list sym * list sym) :=
  match d with
  | L =>
      match ls with
      | [] => None
      | s :: ls' =>
          match tm (q, s) with
          | None => None
          | Some (w, L, q') => Some (L, q', ls', strip0_r rb (w :: rs))
          | Some (w, R, q') => Some (R, q', w :: ls', rs)
          end
      end
  | R =>
      match rs with
      | [] =>
          if rb then
            match tm (q, 0) with
            | None => None
            | Some (w, L, q') => Some (L, q', ls, strip0_r true [w])
            | Some (w, R, q') => Some (R, q', w :: ls, [])
            end
          else None
      | s :: rs' =>
          match tm (q, s) with
          | None => None
          | Some (w, L, q') => Some (L, q', ls, strip0_r rb (w :: rs'))
          | Some (w, R, q') => Some (R, q', w :: ls, rs')
          end
      end
  end.

Fixpoint drun (rb : bool) (n : nat) (d : dir) (q : Q) (ls rs : list sym)
  : option (dir * Q * list sym * list sym) :=
  match n with
  | O => Some (d, q, ls, rs)
  | S n' =>
      match drun1 rb d q ls rs with
      | None => None
      | Some (d1, q1, ls1, rs1) => drun rb n' d1 q1 ls1 rs1
      end
  end.

Local Lemma strip0_r_sound rs : strip0_r true rs *> 0inf = rs *> 0inf.
Proof.
  destruct rs as [| [|] [| ? ?]]; try reflexivity.
  cbn [strip0_r Str_app]. rewrite <- const_unfold. reflexivity.
Qed.

Local Lemma drun1_sound rb d q ls1 rs1 d' q' ls2 rs2 l r :
  (rb = true -> r = 0inf) ->
  drun1 rb d q ls1 rs1 = Some (d', q', ls2, rs2) ->
  dcfg d q ls1 rs1 l r -[tm]-> dcfg d' q' ls2 rs2 l r.
Proof.
  intros Hrb H.
  destruct d; unfold drun1 in H.
  - destruct ls1 as [| s ls1']; [discriminate|].
    destruct (tm (q, s)) as [[[w d1] q1]|] eqn:Htm; [|discriminate].
    destruct d1; inversion H; subst; unfold dcfg.
    + destruct rb.
      * rewrite Hrb by reflexivity; rewrite strip0_r_sound; cbn [Str_app hd tl].
        exact (step_left Htm).
      * cbn [strip0_r Str_app hd tl]; exact (step_left Htm).
    + cbn [Str_app hd tl]; exact (step_right Htm).
  - destruct rs1 as [| s rs1'].
    + destruct rb; [|discriminate].
      destruct (tm (q, 0)) as [[[w d1] q1]|] eqn:Htm; [|discriminate].
      specialize (Hrb eq_refl); subst r.
      destruct d1; inversion H; subst; unfold dcfg.
      * destruct w; cbn [strip0_r Str_app hd tl].
        -- change ((ls2 *> l) {{q}}> 0inf) with (q;; (ls2 *> l) {{0}} 0inf).
           replace (ls2 *> l <{{q'}} 0inf) with (q';; move_left ((ls2 *> l) {{0}} 0inf)).
           { exact (step_left Htm). }
           cbn [move_left]; rewrite <- const_unfold; reflexivity.
        -- change ((ls2 *> l) {{q}}> 0inf) with (q;; (ls2 *> l) {{0}} 0inf).
           exact (step_left Htm).
      * cbn [Str_app hd tl].
        change ((ls1 *> l) {{q}}> 0inf) with (q;; (ls1 *> l) {{0}} 0inf).
        exact (step_right Htm).
    + destruct (tm (q, s)) as [[[w d1] q1]|] eqn:Htm; [|discriminate].
      destruct d1; inversion H; subst; unfold dcfg.
      * destruct rb.
        -- rewrite Hrb by reflexivity; rewrite strip0_r_sound; cbn [Str_app hd tl].
           exact (step_left Htm).
        -- cbn [strip0_r Str_app hd tl]; exact (step_left Htm).
      * cbn [Str_app hd tl]; exact (step_right Htm).
Qed.

Local Lemma drun_evstep rb n d q ls1 rs1 d' q' ls2 rs2 l r :
  (rb = true -> r = 0inf) ->
  drun rb n d q ls1 rs1 = Some (d', q', ls2, rs2) ->
  dcfg d q ls1 rs1 l r -->* dcfg d' q' ls2 rs2 l r.
Proof.
  intros Hrb. revert d q ls1 rs1.
  induction n as [| n IH]; intros d q ls1 rs1 H; cbn [drun] in H.
  - inversion H; subst; apply evstep_refl.
  - destruct (drun1 rb d q ls1 rs1) as [[[[d1 q1] Lm] Rm]|] eqn:H1; [|discriminate].
    eapply evstep_step.
    + exact (drun1_sound rb d q ls1 rs1 d1 q1 Lm Rm l r Hrb H1).
    + exact (IH d1 q1 Lm Rm H).
Qed.

Local Lemma drun_progress rb n d q ls1 rs1 d' q' ls2 rs2 l r :
  (rb = true -> r = 0inf) ->
  drun rb (S n) d q ls1 rs1 = Some (d', q', ls2, rs2) ->
  dcfg d q ls1 rs1 l r -->+ dcfg d' q' ls2 rs2 l r.
Proof.
  intros Hrb H; cbn [drun] in H.
  destruct (drun1 rb d q ls1 rs1) as [[[[d1 q1] Lm] Rm]|] eqn:H1; [|discriminate].
  eapply progress_intro.
  - exact (drun1_sound rb d q ls1 rs1 d1 q1 Lm Rm l r Hrb H1).
  - exact (drun_evstep rb n d1 q1 Lm Rm d' q' ls2 rs2 l r Hrb H).
Qed.

Local Ltac solve_local n :=
  eapply (drun_progress false n); [discriminate | vm_compute; reflexivity].

Local Ltac solve_right0 n :=
  eapply (drun_progress true n); [intro; reflexivity | vm_compute; reflexivity].

(* ================================================================== *)
(* 1. Basic Blocks and Exact <{{C}} / {{E}}> Sweep Calculus            *)
(* ================================================================== *)

(** Words in head-first order (index 0 closest to the head).
    In physical left-to-right order:
      triplet  = 1 1 0
      r_triplet = 0 0 1
      defect   = 0 110 110 1 0 1 0  (11 cells)
      r_defect = (001)^3 0 1        (11 cells) *)
Definition triplet : list sym := [0; 1; 1].
Definition r_triplet : list sym := [0; 0; 1].
Definition defect : list sym := [0; 1; 0; 1; 0; 1; 1; 0; 1; 1; 0].
Definition r_defect : list sym := [0; 0; 1; 0; 0; 1; 0; 0; 1; 0; 1].

Local Notation "l <C r" := (l <{{C}} r) (at level 35).
Local Notation "l E> r" := (l {{E}}> r) (at level 35).

Fixpoint active (runs : list nat) (l : side) : side :=
  match runs with
  | [] => defect *> l
  | w :: rest => defect *> triplet^^(S (S w)) *> active rest l
  end.

Fixpoint swept (runs : list nat) (r : side) : side :=
  match runs with
  | [] => r_defect *> r
  | w :: rest => swept rest (r_triplet^^(S (S w)) *> r_defect *> r)
  end.

Definition nod_cfg (l : side) := l E> 0inf.
Definition snap (runs : list nat) (c : nat) (wall : side) :=
  (triplet^^c *> active runs wall) E> 0inf.

Lemma open_round l : l E> 0inf -->+ l <C (r_triplet *> 0inf).
Proof. unfold r_triplet; cbn [Str_app]; start_progress. Qed.

Lemma c_left_triplet l r : (triplet *> l) <C r -->+ l <C (r_triplet *> r).
Proof. unfold triplet, r_triplet; cbn [Str_app]; start_progress. Qed.

Lemma e_right_triplet l r : l E> (r_triplet *> r) -->+ (triplet *> l) E> r.
Proof. unfold triplet, r_triplet; cbn [Str_app]; start_progress. Qed.

Lemma c_left_run n l r : (triplet^^n *> l) <C r -->* l <C (r_triplet^^n *> r).
Proof.
  revert r; induction n as [|n IH]; intro r.
  - apply evstep_refl.
  - rewrite lpow_S, Str_app_assoc.
    go c_left_triplet.
    rewrite blocks_next.
    apply IH.
Qed.

Lemma e_right_run n l r : l E> (r_triplet^^n *> r) -->* (triplet^^n *> l) E> r.
Proof.
  revert l; induction n as [|n IH]; intro l.
  - apply evstep_refl.
  - rewrite lpow_S, Str_app_assoc.
    go e_right_triplet.
    rewrite blocks_next.
    apply IH.
Qed.

Lemma c_left_defect l r : (defect *> l) <C r -->+ l <C (r_defect *> r).
Proof.
  change (dcfg L C defect [] l r -->+ dcfg L C [] r_defect l r).
  solve_local 22.
Qed.

Lemma e_right_defect l r :
  l E> (r_defect *> r_triplet^^2 *> r) -->+ (defect *> triplet^^2 *> l) E> r.
Proof.
  change (dcfg R E [] (r_defect ++ r_triplet^^2) l r -->+
          dcfg R E (defect ++ triplet^^2) [] l r).
  solve_local 44.
Qed.

Lemma c_left_active runs l r : (active runs l) <C r -->* l <C (swept runs r).
Proof.
  revert r; induction runs as [|w rest IH]; intro r; cbn [active swept].
  - apply progress_evstep, c_left_defect.
  - go c_left_defect.
    follow (c_left_run (S (S w))).
    apply IH.
Qed.

Lemma e_right_active runs l r :
  l E> (swept runs (r_triplet^^2 *> r)) -->* (active runs (triplet^^2 *> l)) E> r.
Proof.
  revert r; induction runs as [|w rest IH]; intro r; cbn [active swept].
  - apply progress_evstep, e_right_defect.
  - rewrite <- (lpow_add' r_triplet 2 w).
    follow (IH (r_triplet^^w *> r_defect *> r_triplet^^2 *> r)).
    follow (e_right_run w).
    rewrite <- (lpow_add' triplet 2 w).
    apply progress_evstep, e_right_defect.
Qed.

(** Generic 0-defect round lift: any local gadget [wall <C r -->* wall' E> r]
    lifts to a full round, appending 1 triplet at the right end. *)
Lemma nod_lift wall wall' :
  (forall r, wall <C r -->* wall' E> r) ->
  nod_cfg wall -->+ nod_cfg (triplet *> wall').
Proof.
  intro Hw; unfold nod_cfg.
  go open_round.
  follow Hw.
  apply progress_evstep, e_right_triplet.
Qed.

(** Generic active-defect round lift for arbitrary [runs : list nat]:
    consumes 1 reservoir triplet and adds 2 triplets to the left of the active
    defects. *)
Lemma round_lift runs c wall wall' :
  (forall r, wall <C r -->* wall' E> r) ->
  snap runs (S c) wall -->+ snap runs c (triplet^^2 *> wall').
Proof.
  intro Hw; unfold snap.
  go open_round.
  follow (c_left_run (S c)).
  replace (r_triplet^^(S c) *> r_triplet *> 0inf)
     with (r_triplet^^2 *> r_triplet^^c *> 0inf).
  - follow c_left_active.
    follow Hw.
    follow e_right_active.
    apply e_right_run.
  - rewrite <- blocks_next.
    replace (S (S c)) with (2 + c) by lia.
    apply lpow_add'.
Qed.

(** Birth right-edge lemmas (reservoir c = 0, rightmost gap z + 2 >= 4). *)
Lemma birth_bounce l :
  (triplet^^2 *> l) E> (r_defect *> r_triplet *> 0inf) -->+
  (triplet^^2 *> l) <C (r_triplet^^5 *> [0; 1] *> 0inf).
Proof.
  change (dcfg R E (triplet^^2) (r_defect ++ r_triplet) l 0inf -->+
          dcfg L C (triplet^^2) (r_triplet^^5 ++ [0; 1]) l 0inf).
  solve_right0 72.
Qed.

Lemma birth_close l :
  (triplet^^2 *> l) E> ([0; 1] *> 0inf) -->+
  (triplet^^2 *> (0 >> triplet *> l)) E> 0inf.
Proof.
  change (dcfg R E (triplet^^2) [0; 1] l 0inf -->+
          dcfg R E (triplet^^2 ++ [0] ++ triplet) [] l 0inf).
  solve_right0 25.
Qed.

(** Generic birth lift: when reservoir reaches 0 with rightmost active gap
    [z + 4] ([runs = (z + 2) :: rest]), one round applies TWO wall gadgets
    [wall -> wall1 -> wall2], adds 2 triplets after each, freezes all remaining
    active defects and a new [0] marker, and enters a 0-defect round with [t^2]. *)
Lemma birth_lift rest z wall wall1 wall2 :
  (forall r, wall <C r -->* wall1 E> r) ->
  (forall r, (triplet^^2 *> wall1) <C r -->* wall2 E> r) ->
  snap ((S (S z)) :: rest) 0 wall -->+
  nod_cfg (triplet^^2 *> (0 >> triplet^^(S (S (S (S z)))) *> active rest (triplet^^2 *> wall2))).
Proof.
  intros Hw1 Hw2; unfold snap, nod_cfg; cbn [lpow app Str_app active].
  go open_round.
  go c_left_defect.
  follow (c_left_run (S (S (S (S z))))).
  follow c_left_active.
  follow Hw1.
  replace (S (S (S (S z)))) with (2 + S (S z)) by lia.
  rewrite <- (lpow_add' r_triplet 2 (S (S z))).
  follow e_right_active.
  follow (e_right_run (S (S z))).
  rewrite <- (lpow_add' triplet 2 z).
  go birth_bounce.
  rewrite (lpow_add' triplet 2 z).
  follow (c_left_run (S (S z))).
  follow c_left_active.
  follow Hw2.
  replace (r_triplet^^(S (S z)) *> r_triplet^^5 *> [0; 1] *> 0inf)
     with (r_triplet^^2 *> r_triplet^^(S (S (S (S (S z))))) *> [0; 1] *> 0inf).
  - follow e_right_active.
    follow (e_right_run (S (S (S (S (S z)))))).
    replace (S (S (S (S (S z))))) with (2 + S (S (S z))) by lia.
    rewrite <- (lpow_add' triplet 2 (S (S (S z)))).
    go birth_close.
    replace (triplet *> triplet^^(S (S (S z))) *> active rest (triplet^^2 *> wall2))
       with (triplet^^(S (S (S (S z)))) *> active rest (triplet^^2 *> wall2)).
    + apply evstep_refl.
    + now rewrite lpow_S, Str_app_assoc.
  - rewrite lpow_add', lpow_add'.
    replace (S (S z) + 5) with (2 + S (S (S (S (S z))))) by lia.
    reflexivity.
Qed.

(* ================================================================== *)
(* 2. Local Wall Gadgets (<{{C}} -> {{E}}>)                            *)
(* ================================================================== *)

Lemma g_1 l r : (1 >> l) <C r -->+ (0 >> l) E> r.
Proof. start_progress. Qed.

Lemma g_t1_0 l r : (0 >> triplet *> l) <C r -->+ (triplet *> (1 >> l)) E> r.
Proof. unfold triplet; cbn [Str_app]; start_progress. Qed.

Lemma g_D_0 l r :
  (0 >> defect *> l) <C r -->+ (triplet *> [0; 1] *> triplet^^2 *> (0 >> l)) E> r.
Proof. unfold defect, triplet; cbn [lpow app Str_app]; start_progress. Qed.

Lemma g_0_t2_10 l r :
  ([0; 1] *> triplet^^2 *> (0 >> l)) <C r -->+ (triplet^^2 *> [0; 1; 0] *> l) E> r.
Proof.
  change (dcfg L C ([0; 1] ++ triplet^^2 ++ [0]) [] l r -->+
          dcfg R E (triplet^^2 ++ [0; 1; 0]) [] l r).
  solve_local 18.
Qed.

Lemma g_t1_010 l r :
  (triplet *> [0; 1; 0] *> triplet *> l) <C r -->+
  ([0; 1; 0; 1] *> triplet *> [0; 1] *> l) E> r.
Proof.
  change (dcfg L C (triplet ++ [0; 1; 0] ++ triplet) [] l r -->+
          dcfg R E ([0; 1; 0; 1] ++ triplet ++ [0; 1]) [] l r).
  solve_local 20.
Qed.

Lemma g_pass_r5 l r :
  (triplet^^2 *> [0; 1; 0; 1] *> triplet *> [0; 1] *> triplet^^7 *> l) <C r -->+
  (defect *> [1; 1] *> triplet^^7 *> [0; 1] *> l) E> r.
Proof.
  change (dcfg L C (triplet^^2 ++ [0; 1; 0; 1] ++ triplet ++ [0; 1] ++ triplet^^7) [] l r -->+
          dcfg R E (defect ++ [1; 1] ++ triplet^^7 ++ [0; 1]) [] l r).
  solve_local 250.
Qed.

Lemma g_spawn_D l r :
  (triplet^^2 *> defect *> [1; 1] *> triplet^^7 *> [0; 1] *> l) <C r -->+
  (defect *> triplet^^2 *> [0; 1] *> triplet^^7 *> [0; 1] *> l) E> r.
Proof.
  change (dcfg L C (triplet^^2 ++ defect ++ [1; 1] ++ triplet^^7 ++ [0; 1]) [] l r -->+
          dcfg R E (defect ++ triplet^^2 ++ [0; 1] ++ triplet^^7 ++ [0; 1]) [] l r).
  solve_local 74.
Qed.

Lemma g_fast l r :
  ([0; 1] *> triplet^^2 *> l) <C r -->+ (triplet^^2 *> [0; 1] *> l) E> r.
Proof.
  change (dcfg L C ([0; 1] ++ triplet^^2) [] l r -->+
          dcfg R E (triplet^^2 ++ [0; 1]) [] l r).
  solve_local 18.
Qed.

Lemma g_annih l r :
  ([0; 1] *> triplet *> [0; 1] *> l) <C r -->+ (triplet^^2 *> (0 >> l)) E> r.
Proof.
  change (dcfg L C ([0; 1] ++ triplet ++ [0; 1]) [] l r -->+
          dcfg R E (triplet^^2 ++ [0]) [] l r).
  solve_local 18.
Qed.

Lemma g_0_0 l r :
  (0 >> 0 >> l) <C r -->+ ([0; 1] *> l) E> r.
Proof. cbn [Str_app]; start_progress. Qed.

Lemma g_halt_11 l r :
  ([0; 1] *> triplet *> [1; 1] *> triplet *> l) <C r -->+
  (F;; [1; 0; 1; 1; 0; 1] *> l {{1}} [0; 0; 1] *> r).
Proof.
  change (dcfg L C ([0; 1] ++ triplet ++ [1; 1] ++ triplet) [] l r -->+
          dcfg R F [1; 0; 1; 1; 0; 1] [1; 0; 0; 1] l r).
  solve_local 16.
Qed.

(** Helper: lifting a local gadget past [b] wall triplets. *)
Lemma wrap_b b w w' :
  (forall r, w <C r -->* w' E> r) ->
  forall r, (triplet^^b *> w) <C r -->* (triplet^^b *> w') E> r.
Proof.
  intros Hw r.
  follow (c_left_run b).
  follow Hw.
  apply e_right_run.
Qed.

(* ================================================================== *)
(* 3. Mod-5 Drift Phase Invariant and Macro Laws                       *)
(* ================================================================== *)

Definition PR (m : sym) (b : nat) : nat :=
  (b + match m with S0 => 0 | S1 => 2 end) mod 5.

Definition marked (l : side) (a b : nat) (m : sym) : side :=
  triplet^^b *> (m >> triplet^^a *> l).

Lemma drift_one runs c a b l :
  snap runs (S c) (marked l a b 1) -->+ snap runs c (marked l a (2 + b) 0).
Proof.
  unfold marked.
  rewrite <- (lpow_add' triplet 2 b).
  apply round_lift; apply wrap_b; intro r.
  apply progress_evstep, g_1.
Qed.

Lemma drift_zero runs c a b l :
  snap runs (S c) (marked l (S a) b 0) -->+ snap runs c (marked l a (3 + b) 1).
Proof.
  unfold marked.
  replace (3 + b) with (2 + (b + 1)) by lia.
  rewrite <- (lpow_add' triplet 2 (b + 1)).
  apply round_lift; intro r.
  follow (c_left_run b).
  rewrite lpow_S, Str_app_assoc.
  go g_t1_0.
  rewrite <- (lpow_add' triplet b 1).
  apply e_right_run.
Qed.

(** Exact mod-5 drift phase invariance (unconditional). *)
Lemma PR_drift_one b : PR 0 (2 + b) = PR 1 b.
Proof. unfold PR; f_equal; lia. Qed.

Lemma PR_drift_zero b : PR 1 (3 + b) = PR 0 b.
Proof.
  unfold PR.
  replace (3 + b + 2) with (b + 1 * 5) by lia.
  rewrite Nat.Div0.mod_add.
  f_equal; lia.
Qed.

Lemma drift_countdown_0 runs l k a b c :
  snap runs (2 * k + c) (marked l (k + a) b 0) -->*
  snap runs c (marked l a (5 * k + b) 0).
Proof.
  revert b; induction k as [|k IH]; intro b.
  - apply evstep_refl.
  - replace (2 * S k + c) with (S (S (2 * k + c))) by lia.
    replace (S k + a) with (S (k + a)) by lia.
    go drift_zero.
    go drift_one.
    replace (5 * S k + b) with (5 * k + (2 + (3 + b))) by lia.
    apply IH.
Qed.

Lemma drift_countdown_1 runs l k a b c :
  snap runs (2 * k + c) (marked l (k + a) b 1) -->*
  snap runs c (marked l a (5 * k + b) 1).
Proof.
  revert b; induction k as [|k IH]; intro b.
  - apply evstep_refl.
  - replace (2 * S k + c) with (S (S (2 * k + c))) by lia.
    replace (S k + a) with (S (k + a)) by lia.
    go drift_one.
    go drift_zero.
    replace (5 * S k + b) with (5 * k + (3 + (2 + b))) by lia.
    apply IH.
Qed.

(** 0-defect drift countdown: consumes [k] triplets on the left of [0], adding
    [3 * k] triplets on the right in [2 * k] rounds. *)
Lemma drift_nod_step l a b :
  nod_cfg (marked l (S a) b 0) -->+ nod_cfg (marked l a (3 + b) 0).
Proof.
  unfold marked.
  mid10 (nod_cfg (triplet^^(2 + b) *> (1 >> triplet^^a *> l))).
  - replace (triplet^^(2 + b) *> (1 >> triplet^^a *> l))
       with (triplet *> (triplet^^(b + 1) *> (1 >> triplet^^a *> l))).
    + apply nod_lift; intro r.
      follow (c_left_run b).
      rewrite lpow_S, Str_app_assoc.
      go g_t1_0.
      rewrite <- (lpow_add' triplet b 1).
      apply e_right_run.
    + replace (2 + b) with (1 + (b + 1)) by lia.
      rewrite <- (lpow_add' triplet 1 (b + 1)); reflexivity.
  - replace (3 + b) with (1 + (2 + b)) by lia.
    rewrite <- (lpow_add' triplet 1 (2 + b)).
    apply progress_evstep, nod_lift; apply wrap_b; intro r.
    apply progress_evstep, g_1.
Qed.

Lemma drift_nod_countdown l k a b :
  nod_cfg (marked l (k + a) b 0) -->* nod_cfg (marked l a (3 * k + b) 0).
Proof.
  revert b; induction k as [|k IH]; intro b.
  - apply evstep_refl.
  - replace (S k + a) with (S (k + a)) by lia.
    go drift_nod_step.
    replace (3 * S k + b) with (3 * k + (3 + b)) by lia.
    apply IH.
Qed.

(** Fast [1 0] drift countdown (active defects present). *)
Lemma fast_step runs c a b l :
  snap runs (S c) (triplet^^b *> [0; 1] *> triplet^^(S (S a)) *> l) -->+
  snap runs c (triplet^^(4 + b) *> [0; 1] *> triplet^^a *> l).
Proof.
  replace (4 + b) with (2 + (b + 2)) by lia.
  rewrite <- (lpow_add' triplet 2 (b + 2)).
  apply round_lift; intro r.
  follow (c_left_run b).
  replace (S (S a)) with (2 + a) by lia.
  rewrite <- (lpow_add' triplet 2 a).
  go g_fast.
  rewrite <- (lpow_add' triplet b 2).
  apply e_right_run.
Qed.

Lemma fast_countdown runs l k a b c :
  snap runs (k + c) (triplet^^b *> [0; 1] *> triplet^^(2 * k + a) *> l) -->*
  snap runs c (triplet^^(4 * k + b) *> [0; 1] *> triplet^^a *> l).
Proof.
  revert b; induction k as [|k IH]; intro b.
  - apply evstep_refl.
  - replace (S k + c) with (S (k + c)) by lia.
    replace (2 * S k + a) with (S (S (2 * k + a))) by lia.
    go fast_step.
    replace (4 * S k + b) with (4 * k + (4 + b)) by lia.
    apply IH.
Qed.

Local Lemma t_cons n l : triplet *> (triplet^^n *> l) = triplet^^(S n) *> l.
Proof. now rewrite lpow_S, Str_app_assoc. Qed.

Local Lemma t_add a b l : triplet^^a *> (triplet^^b *> l) = triplet^^(a + b) *> l.
Proof. apply lpow_add'. Qed.

Local Lemma t_eq a b l : a = b -> triplet^^a *> l = triplet^^b *> l.
Proof. intros ->; reflexivity. Qed.

Local Lemma wrap_b_add1 b w w' :
  (forall r, w <C r -->* (triplet *> w') E> r) ->
  forall r, (triplet^^b *> w) <C r -->* (triplet^^(b + 1) *> w') E> r.
Proof.
  intros Hw r.
  follow (c_left_run b).
  follow Hw.
  rewrite <- (t_add b 1).
  apply e_right_run.
Qed.

Local Lemma wrap_b_add2 b w w' :
  (forall r, w <C r -->* (triplet^^2 *> w') E> r) ->
  forall r, (triplet^^b *> w) <C r -->* (triplet^^(b + 2) *> w') E> r.
Proof.
  intros Hw r.
  follow (c_left_run b).
  follow Hw.
  rewrite <- (t_add b 2).
  apply e_right_run.
Qed.

(** 0-defect launch across [t^(x+8) D t^1 0 t^(b+5)]: 11 rounds producing
    1 active defect [D], reservoir [b + 7], and [t^x 0 t^18 D]. *)
Lemma nod_launch l x b :
  nod_cfg (triplet^^(b + 5) *> (0 >> triplet *> defect *> triplet^^(x + 8) *> l)) -->+
  snap [] (b + 7) (triplet^^18 *> (0 >> triplet^^x *> l)).
Proof.
  mid10 (nod_cfg (triplet *> (triplet^^(b + 5 + 1) *> (1 >> defect *> triplet^^(x + 8) *> l)))).
  - apply nod_lift, wrap_b_add1; intro r; apply progress_evstep, g_t1_0.
  - (* Round 2: D 1 -> D 0 *)
    rewrite t_cons, (t_eq (S (b + 5 + 1)) (b + 7) _ ltac:(lia)).
    go (nod_lift _ (triplet^^(b + 7) *> (0 >> defect *> triplet^^(x + 8) *> l))
      (wrap_b (b + 7) _ _ (fun r => progress_evstep _ _ _ (g_1 _ r)))).
    (* Round 3: D 0 -> 0 t^2 1 0 t^1 *)
    rewrite t_cons, (t_eq (S (b + 7)) (b + 8) _ ltac:(lia)).
    go (nod_lift _ (triplet^^(b + 8 + 1) *> [0; 1] *> triplet^^2 *> (0 >> triplet^^(x + 8) *> l))
      (wrap_b_add1 (b + 8) _ _ (fun r => progress_evstep _ _ _ (g_D_0 _ r)))).
    (* Round 4: 0 t^2 1 0 -> 0 1 0 t^2 *)
    rewrite t_cons, (t_eq (S (b + 8 + 1)) (b + 10) _ ltac:(lia)).
    go (nod_lift _ (triplet^^(b + 10 + 2) *> [0; 1; 0] *> triplet^^(x + 8) *> l)
      (wrap_b_add2 (b + 10) _ _ (fun r => progress_evstep _ _ _ (g_0_t2_10 _ r)))).
    (* Round 5: g_t1_010 *)
    rewrite t_cons, (t_eq (S (b + 10 + 2)) ((b + 12) + 1) _ ltac:(lia)), <- (t_add (b + 12) 1).
    rewrite (t_eq (x + 8) (1 + (x + 7)) _ ltac:(lia)), <- (t_add 1 (x + 7)).
    go (nod_lift _ (triplet^^(b + 12) *> [0; 1; 0; 1] *> triplet *> [0; 1] *> triplet^^(x + 7) *> l)
      (wrap_b (b + 12) _ _ (fun r => progress_evstep _ _ _ (g_t1_010 _ r)))).
    (* Round 6: g_pass_r5 *)
    rewrite t_cons, (t_eq (S (b + 12)) ((b + 11) + 2) _ ltac:(lia)), <- (t_add (b + 11) 2).
    rewrite (t_eq (x + 7) (7 + x) _ ltac:(lia)), <- (t_add 7 x).
    go (nod_lift _ (triplet^^(b + 11) *> defect *> [1; 1] *> triplet^^7 *> [0; 1] *> triplet^^x *> l)
      (wrap_b (b + 11) _ _ (fun r => progress_evstep _ _ _ (g_pass_r5 _ r)))).
    (* Round 7: g_spawn_D -> produces active defect D with c = b + 11! *)
    rewrite t_cons, (t_eq (S (b + 11)) ((b + 10) + 2) _ ltac:(lia)), <- (t_add (b + 10) 2).
    go (nod_lift _ (triplet^^(b + 10) *> defect *> triplet^^2 *> [0; 1] *> triplet^^7 *> [0; 1] *> triplet^^x *> l)
      (wrap_b (b + 10) _ _ (fun r => progress_evstep _ _ _ (g_spawn_D _ r)))).
    (* Now we are at snap [] (b + 11) (triplet^^2 *> [0; 1] *> triplet^^7 *> [0; 1] *> triplet^^x *> l)! *)
    rewrite t_cons, (t_eq (S (b + 10)) (3 + (b + 8)) _ ltac:(lia)).
    replace (nod_cfg (triplet^^(3 + (b + 8)) *> defect *> triplet^^2 *> [0; 1] *> triplet^^7 *> [0; 1] *> triplet^^x *> l))
       with (snap [] (3 + (b + 8)) (triplet^^2 *> [0; 1] *> triplet^^(2 * 3 + 1) *> [0; 1] *> triplet^^x *> l))
       by reflexivity.
    follow (fast_countdown [] ([0; 1] *> triplet^^x *> l) 3 1 2 (b + 8)).
    replace (4 * 3 + 2) with 14 by lia.
    replace (b + 8) with (S (b + 7)) by lia.
    replace (triplet^^18 *> (0 >> triplet^^x *> l))
       with (triplet^^2 *> triplet^^(14 + 2) *> (0 >> triplet^^x *> l))
       by (rewrite t_add; reflexivity).
    apply progress_evstep, round_lift, wrap_b_add2; intro r; apply progress_evstep, g_annih.
Qed.

(** Note on list order: [active runs wall] places the RIGHTMOST defect at the
    head of [runs], so crossing a frozen wall defect on the LEFT appends its
    new gap to the END of [runs] (via [runs ++ [w]]). *)
Lemma active_snoc runs w l :
  active (runs ++ [w]) l = active runs (triplet^^(S (S w)) *> defect *> l).
Proof.
  induction runs as [|u rest IH]; cbn [app active].
  - reflexivity.
  - now rewrite IH.
Qed.

(** Active-defect passage across a single frozen [t^(x+8) D] (11 rounds,
    valid for ANY active stack [runs], any [x], [b], [c]). *)
Lemma pass1_rule runs l x b c :
  snap runs (11 + c) (triplet^^b *> (0 >> triplet *> defect *> triplet^^(x + 8) *> l)) -->+
  snap (runs ++ [b + 11]) c (triplet^^18 *> (0 >> triplet^^x *> l)).
Proof.
  mid10 (snap runs (10 + c) (marked (defect *> triplet^^(x + 8) *> l) 0 (3 + b) 1)).
  - replace (11 + c) with (S (10 + c)) by lia.
    exact (drift_zero runs (10 + c) 0 b (defect *> triplet^^(x + 8) *> l)).
  - replace (10 + c) with (S (9 + c)) by lia.
    go (drift_one runs (9 + c) 0 (3 + b) (defect *> triplet^^(x + 8) *> l)).
    unfold marked; cbn [lpow app Str_app].
    replace (9 + c) with (S (8 + c)) by lia.
    go (round_lift runs (8 + c) _ (triplet^^((2 + (3 + b)) + 1) *> [0; 1] *> triplet^^2 *> (0 >> triplet^^(x + 8) *> l))
      (wrap_b_add1 (2 + (3 + b)) _ _ (fun r => progress_evstep _ _ _ (g_D_0 _ r)))).
    replace (8 + c) with (S (7 + c)) by lia.
    rewrite t_add, (t_eq (2 + ((2 + (3 + b)) + 1)) (8 + b) _ ltac:(lia)).
    go (round_lift runs (7 + c) _ (triplet^^((8 + b) + 2) *> [0; 1; 0] *> triplet^^(x + 8) *> l)
      (wrap_b_add2 (8 + b) _ _ (fun r => progress_evstep _ _ _ (g_0_t2_10 _ r)))).
    replace (7 + c) with (S (6 + c)) by lia.
    rewrite t_add, (t_eq (2 + ((8 + b) + 2)) ((11 + b) + 1) _ ltac:(lia)), <- (t_add (11 + b) 1).
    rewrite (t_eq (x + 8) (1 + (x + 7)) _ ltac:(lia)), <- (t_add 1 (x + 7)).
    go (round_lift runs (6 + c) _ (triplet^^(11 + b) *> [0; 1; 0; 1] *> triplet *> [0; 1] *> triplet^^(x + 7) *> l)
      (wrap_b (11 + b) _ _ (fun r => progress_evstep _ _ _ (g_t1_010 _ r)))).
    replace (6 + c) with (S (5 + c)) by lia.
    rewrite t_add, (t_eq (2 + (11 + b)) ((11 + b) + 2) _ ltac:(lia)), <- (t_add (11 + b) 2).
    rewrite (t_eq (x + 7) (7 + x) _ ltac:(lia)), <- (t_add 7 x).
    go (round_lift runs (5 + c) _ (triplet^^(11 + b) *> defect *> [1; 1] *> triplet^^7 *> [0; 1] *> triplet^^x *> l)
      (wrap_b (11 + b) _ _ (fun r => progress_evstep _ _ _ (g_pass_r5 _ r)))).
    replace (5 + c) with (S (4 + c)) by lia.
    rewrite t_add, (t_eq (2 + (11 + b)) ((11 + b) + 2) _ ltac:(lia)), <- (t_add (11 + b) 2).
    go (round_lift runs (4 + c) _ (triplet^^(11 + b) *> defect *> triplet^^2 *> [0; 1] *> triplet^^7 *> [0; 1] *> triplet^^x *> l)
      (wrap_b (11 + b) _ _ (fun r => progress_evstep _ _ _ (g_spawn_D _ r)))).
    rewrite t_add, (t_eq (2 + (11 + b)) (S (S (b + 11))) _ ltac:(lia)).
    replace (snap runs (4 + c) (triplet^^(S (S (b + 11))) *> defect *> triplet^^2 *> [0; 1] *> triplet^^7 *> [0; 1] *> triplet^^x *> l))
       with (snap (runs ++ [b + 11]) (3 + S c) (triplet^^2 *> [0; 1] *> triplet^^(2 * 3 + 1) *> [0; 1] *> triplet^^x *> l)).
    2:{ unfold snap; rewrite active_snoc.
        replace (4 + c) with (3 + S c) by lia; reflexivity. }
    follow (fast_countdown (runs ++ [b + 11]) ([0; 1] *> triplet^^x *> l) 3 1 2 (S c)).
    replace (4 * 3 + 2) with 14 by lia.
    replace (triplet^^18 *> (0 >> triplet^^x *> l))
       with (triplet^^2 *> triplet^^(14 + 2) *> (0 >> triplet^^x *> l))
       by (rewrite t_add; reflexivity).
    apply progress_evstep, round_lift, wrap_b_add2; intro r; apply progress_evstep, g_annih.
Qed.

(** Merging two adjacent zeros [0 t^1 0] into fast [1 0] (3 rounds). *)
Lemma merge_0_t1_0 runs c b l :
  snap runs (3 + c) (triplet^^b *> (0 >> triplet *> (0 >> l))) -->+
  snap runs c (triplet^^(7 + b) *> [0; 1] *> l).
Proof.
  eapply evstep_progress_trans.
  - apply progress_evstep.
    replace (3 + c) with (S (2 + c)) by lia.
    exact (drift_zero runs (2 + c) 0 b (0 >> l)).
  - replace (2 + c) with (S (1 + c)) by lia.
    go (drift_one runs (1 + c) 0 (3 + b) (0 >> l)).
    unfold marked; cbn [lpow app Str_app].
    replace (1 + c) with (S c) by lia.
    replace (7 + b) with (2 + (5 + b)) by lia.
    rewrite <- (lpow_add' triplet 2 (5 + b)).
    apply progress_evstep, round_lift.
    replace (2 + (3 + b)) with (5 + b) by lia.
    apply wrap_b; intro r; apply progress_evstep, g_0_0.
Qed.

(** Direct halt from [1 1 t^1 1 0] for ANY active stack [runs] and reservoir [c]. *)
Lemma close_markers_halt runs c b l :
  halts tm (snap runs c (triplet^^b *> [0; 1] *> triplet *> [1; 1] *> triplet *> l)).
Proof.
  eapply halts_evstep; cycle 1.
  - unfold snap.
    go open_round.
    follow (c_left_run c).
    follow c_left_active.
    follow (c_left_run b).
    apply progress_evstep, g_halt_11.
  - apply halted_halts; reflexivity.
Qed.

(* ================================================================== *)
(* 4. Unconditional Strictly Monotonic Halting Family (91.56M steps)   *)
(* ================================================================== *)

(** In physical left-to-right order, for ANY left tape prefix [L]:
      L  t^6 1  t^16 D  t^24 D  [t^51 D]^2  t^81 0 t^2  E> 0inf
    Every gap is strictly increasing (16 < 24 < 51 < 81; and 13 < 16 when
    [L = gen_prefix m]), [PR 1 16 = 3], [81 mod 5 = 1], and there is NO [1 1]
    or [0 0] anywhere on the tape. *)
Definition monotonic_witness (L : side) :=
  nod_cfg
    (triplet^^2 *> (0 >> triplet^^81 *> defect *> triplet^^51 *> defect *>
     triplet^^51 *> defect *> triplet^^24 *> defect *> triplet^^16 *>
     (1 >> triplet^^6 *> L))).

(** The exact real generator prefix from blank tape with [m] standard [t^13 D]
    units: in physical order [0inf 1 0 t^1 1 0 1 0 [t^13 D]^m]. *)
Fixpoint units13 (m : nat) (l : side) : side :=
  match m with
  | O => l
  | S m' => defect *> triplet^^13 *> units13 m' l
  end.

Definition gen_prefix (m : nat) : side :=
  units13 m ([0; 1; 0; 1] *> triplet *> [0; 1] *> 0inf).

(** Exact verification of the clean properties of the witness. *)
Lemma witness_properties :
  13 < 16 /\ 16 < 24 /\ 24 < 51 /\ 51 < 81 /\
  PR 1 16 = 3 /\ 81 mod 5 = 1%nat.
Proof. unfold PR; repeat split; try lia; reflexivity. Qed.

(** Birth 1 (rounds 0 -> 416): freezes exact [1 1] at [t^6 1 1 t^56 D ...]. *)
Lemma witness_birth_1 L :
  monotonic_witness L -->*
  nod_cfg
    (triplet^^2 *> (0 >> triplet^^241 *> defect *> triplet^^241 *> defect *>
     triplet^^106 *> defect *> triplet^^56 *> [1; 1] *> triplet^^6 *> L)).
Proof.
  unfold monotonic_witness.
  set (W0 := defect *> triplet^^51 *> defect *> triplet^^51 *> defect *>
             triplet^^24 *> defect *> triplet^^16 *> (1 >> triplet^^6 *> L)).
  eapply evstep_trans; [exact (drift_nod_countdown W0 80 1 2) |].
  subst W0; unfold marked.
  eapply evstep_trans; [apply progress_evstep; exact (nod_launch _ 43 237) |].
  set (W1 := defect *> triplet^^51 *> defect *> triplet^^24 *> defect *>
             triplet^^16 *> (1 >> triplet^^6 *> L)).
  eapply evstep_trans; [exact (drift_countdown_0 [] W1 42 1 18 160) |].
  subst W1; unfold marked.
  eapply evstep_trans; [apply progress_evstep; exact (pass1_rule [] _ 43 228 149) |]; cbn [app].
  set (W2 := defect *> triplet^^24 *> defect *> triplet^^16 *> (1 >> triplet^^6 *> L)).
  eapply evstep_trans; [exact (drift_countdown_0 [239] W2 42 1 18 65) |].
  subst W2; unfold marked.
  eapply evstep_trans; [apply progress_evstep; exact (pass1_rule [239] _ 16 228 54) |]; cbn [app].
  set (W3 := defect *> triplet^^16 *> (1 >> triplet^^6 *> L)).
  eapply evstep_trans; [exact (drift_countdown_0 [239; 239] W3 15 1 18 24) |].
  subst W3; unfold marked.
  eapply evstep_trans; [apply progress_evstep; exact (pass1_rule [239; 239] _ 8 93 13) |]; cbn [app].
  set (W4 := 1 >> triplet^^6 *> L).
  eapply evstep_trans; [exact (drift_countdown_0 [239; 239; 104] W4 6 2 18 1) |].
  eapply evstep_trans; [apply progress_evstep; exact (drift_zero [239; 239; 104] 0 1 48 W4) |].
  subst W4; unfold marked.
  eapply evstep_trans.
  - apply progress_evstep.
    exact (birth_lift [239; 104] 237 _
      (triplet^^51 *> (0 >> triplet *> (1 >> triplet^^6 *> L)))
      (triplet^^54 *> [1; 1] *> triplet^^6 *> L)
      (wrap_b 51 _ _ (fun r => progress_evstep _ _ _ (g_1 _ r)))
      (fun r => ltac:(
        rewrite (t_add 2 51);
        exact (wrap_b_add1 53 _ _ (fun r' => progress_evstep _ _ _ (g_t1_0 _ r')) r)))).
  - unfold nod_cfg; cbn [active].
    rewrite (t_add 2 54).
    apply evstep_refl.
Qed.

(** Birth 2 (rounds 416 -> 1,632): freezes an odd-distance marker [t^25 0]
    right of [1 1], yielding [t^6 1 1 t^25 0 t^133 D t^516 D t^1191 0 t^2]. *)
Lemma witness_birth_2 L :
  nod_cfg
    (triplet^^2 *> (0 >> triplet^^241 *> defect *> triplet^^241 *> defect *>
     triplet^^106 *> defect *> triplet^^56 *> [1; 1] *> triplet^^6 *> L)) -->*
  nod_cfg
    (triplet^^2 *> (0 >> triplet^^1191 *> defect *> triplet^^516 *> defect *>
     triplet^^133 *> (0 >> triplet^^25 *> [1; 1] *> triplet^^6 *> L))).
Proof.
  set (W0 := defect *> triplet^^241 *> defect *> triplet^^106 *> defect *>
             triplet^^56 *> [1; 1] *> triplet^^6 *> L).
  eapply evstep_trans; [exact (drift_nod_countdown W0 240 1 2) |].
  subst W0; unfold marked.
  eapply evstep_trans; [apply progress_evstep; exact (nod_launch _ 233 717) |].
  set (W1 := defect *> triplet^^106 *> defect *> triplet^^56 *> [1; 1] *> triplet^^6 *> L).
  eapply evstep_trans; [exact (drift_countdown_0 [] W1 232 1 18 260) |].
  subst W1; unfold marked.
  eapply evstep_trans; [apply progress_evstep; exact (pass1_rule [] _ 98 1178 249) |]; cbn [app].
  set (W2 := defect *> triplet^^56 *> [1; 1] *> triplet^^6 *> L).
  eapply evstep_trans; [exact (drift_countdown_0 [1189] W2 97 1 18 55) |].
  subst W2; unfold marked.
  eapply evstep_trans; [apply progress_evstep; exact (pass1_rule [1189] _ 48 503 44) |]; cbn [app].
  set (W3 := [1; 1] *> triplet^^6 *> L).
  eapply evstep_trans; [exact (drift_countdown_0 [1189; 514] W3 22 26 18 0) |].
  subst W3; unfold marked.
  eapply evstep_trans.
  - apply progress_evstep.
    exact (birth_lift [514] 1187
      (triplet^^128 *> (0 >> triplet^^26 *> [1; 1] *> triplet^^6 *> L))
      (triplet^^129 *> (1 >> triplet^^25 *> [1; 1] *> triplet^^6 *> L))
      (triplet^^131 *> (0 >> triplet^^25 *> [1; 1] *> triplet^^6 *> L))
      (fun r => ltac:(
        rewrite (t_eq 26 (1 + 25) _ ltac:(lia)), <- (t_add 1 25);
        exact (wrap_b_add1 128 _ _ (fun r' => progress_evstep _ _ _ (g_t1_0 _ r')) r)))
      (fun r => ltac:(
        rewrite (t_add 2 129);
        exact (wrap_b 131 _ _ (fun r' => progress_evstep _ _ _ (g_1 _ r')) r)))).
  - unfold nod_cfg; cbn [active].
    rewrite (t_add 2 131).
    apply evstep_refl.
Qed.

(** Birth 3 (rounds 1,632 -> 5,311): hits [t^25 0], merges [0 t^1 0 -> 1 0],
    fast-zips across 24 triplets to [t^6 1 1 t^1 1 0], and HALTS! *)
Lemma witness_birth_3_halts L :
  halts tm
    (nod_cfg
      (triplet^^2 *> (0 >> triplet^^1191 *> defect *> triplet^^516 *> defect *>
       triplet^^133 *> (0 >> triplet^^25 *> [1; 1] *> triplet^^6 *> L)))).
Proof.
  eapply halts_evstep; cycle 1.
  - set (W0 := defect *> triplet^^516 *> defect *> triplet^^133 *>
               (0 >> triplet^^25 *> [1; 1] *> triplet^^6 *> L)).
    eapply evstep_trans; [exact (drift_nod_countdown W0 1190 1 2) |].
    subst W0; unfold marked.
    eapply evstep_trans; [apply progress_evstep; exact (nod_launch _ 508 3567) |].
    set (W1 := defect *> triplet^^133 *> (0 >> triplet^^25 *> [1; 1] *> triplet^^6 *> L)).
    eapply evstep_trans; [exact (drift_countdown_0 [] W1 507 1 18 2560) |].
    subst W1; unfold marked.
    eapply evstep_trans; [apply progress_evstep; exact (pass1_rule [] _ 125 2553 2549) |]; cbn [app].
    set (W2 := 0 >> triplet^^25 *> [1; 1] *> triplet^^6 *> L).
    eapply evstep_trans; [exact (drift_countdown_0 [2564] W2 124 1 18 2301) |].
    subst W2; unfold marked.
    eapply evstep_trans; [apply progress_evstep; exact (merge_0_t1_0 [2564] 2298 638 _) |].
    eapply evstep_trans; [exact (fast_countdown [2564] ([1; 1] *> triplet^^6 *> L) 12 1 645 2286) |].
    rewrite (t_eq 6 (1 + 5) _ ltac:(lia)), <- (t_add 1 5).
    apply evstep_refl.
  - apply (close_markers_halt [2564] 2286 693 (triplet^^5 *> L)).
Qed.

(** MAIN UNCONDITIONAL THEOREM (Machine 2):
    For EVERY left tape prefix [L], the clean, strictly monotonic, [PR = 3],
    [z mod 5 = 1], zero-[11]/zero-[00] configuration [monotonic_witness L]
    HALTS on the raw Turing machine [1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---]. *)
Theorem monotonic_family_halts L : halts tm (monotonic_witness L).
Proof.
  eapply halts_evstep; [| apply witness_birth_1].
  eapply halts_evstep; [| apply witness_birth_2].
  apply witness_birth_3_halts.
Qed.

(** Instantiated on the exact blank-tape generator prefix with [m] standard
    [t^13 D] units (for [m = 6], independently checked cell-for-cell on the raw
    Turing machine: halts at exact step 91,562,912). *)
Corollary monotonic_gen_halts m : halts tm (monotonic_witness (gen_prefix m)).
Proof. apply monotonic_family_halts. Qed.

Print Assumptions monotonic_family_halts.
Print Assumptions monotonic_gen_halts.
