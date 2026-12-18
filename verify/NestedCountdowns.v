(** Countdown rules for two BB(6) holdouts. The rules are local in the
    left tape and can be iterated until their respective counters expire. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Lia PeanoNat String.

Local Set Default Goal Selector "!".

Local Notation a0 l r := (A;; l {{0}} r).
Local Notation c0_at l r := (C;; l {{0}} r).

Local Lemma blocks_next (w : list sym) n (s : side) :
  w^^(S n) *> s = w^^n *> w *> s.
Proof. now rewrite lpow_S, Str_app_assoc, lpow_shift'. Qed.

Module First.

Definition tm := Eval compute in
  (TM_from_str "1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD"%string).

Local Notation "x -->* y" := (x -[tm]->* y) (at level 40).
Local Notation "x -->+ y" := (x -[tm]->+ y) (at level 40).
Local Notation pairsL l n := (l <* [1; 0]^^n).
Local Notation pairsR n r := ([0; 1]^^n *> r).
Local Notation mark l := (l << 0 << 0 << 0 << 1).

Lemma launch l :
  a0 (l << 0 << 1 << 0 << 0 << 0) 0inf -->+
  a0 (l << 0 << 1 << 0 << 0) (0 >> 0 >> 1 >> 0inf).
Proof. start_progress. Qed.

Lemma collect_one l r :
  a0 (l << 0 << 1 << 0 << 1 << 0 << 0) (0 >> 0 >> 1 >> r) -->+
  a0 (l << 0 << 1 << 0 << 0) (0 >> 0 >> 1 >> 0 >> 1 >> r).
Proof. start_progress. Qed.

Lemma collect n l r :
  a0 (pairsL l (S n) << 0 << 0) (0 >> 0 >> 1 >> r) -->*
  a0 (l << 0 << 1 << 0 << 0) (0 >> 0 >> 1 >> pairsR n r).
Proof.
  revert r; induction n as [|n IH]; intro r.
  - apply evstep_refl.
  - change (a0 (pairsL l n << 0 << 1 << 0 << 1 << 0 << 0)
      (0 >> 0 >> 1 >> r) -->*
      a0 (l << 0 << 1 << 0 << 0) (0 >> 0 >> 1 >> pairsR (S n) r)).
    follow100 collect_one.
    pose proof (IH ([0; 1] *> r)) as H.
    now rewrite <- blocks_next in H.
Qed.

Lemma move_marker l r :
  a0 (mark l << 0 << 0) (0 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> r) -->+
  a0 (mark (pairsL l 3) << 0 << 0 << 0) r.
Proof. cbn [lpow app Str_app]; start_progress. Qed.

Lemma restore_one l r :
  a0 (l << 0 << 0 << 0) (0 >> 1 >> r) -->+
  a0 (l << 0 << 1 << 0 << 0 << 0) r.
Proof. start_progress. Qed.

Lemma restore n l r :
  a0 (l << 0 << 0 << 0) (pairsR n r) -->*
  a0 (pairsL l n << 0 << 0 << 0) r.
Proof.
  revert l; induction n as [|n IH]; intro l.
  - apply evstep_refl.
  - rewrite lpow_S, Str_app_assoc.
    follow100 restore_one.
    pose proof (IH ([1; 0] *> l)) as H.
    now rewrite <- blocks_next in H.
Qed.

Definition wave l a b :=
  a0 (pairsL (mark (pairsL (l << 1) a)) b << 0 << 0 << 0) 0inf.

(** Move the marker three pairs right and consume two pairs of its
    countdown. The untouched left context is arbitrary. *)
Lemma wave_step l a b : wave l a (S (S b)) -->+ wave l (3 + a) b.
Proof.
  unfold wave.
  rewrite lpow_S, Str_app_assoc at 1.
  follow10 launch.
  assert (Hleft : forall n, pairsL (mark (pairsL (l << 1) a)) n =
      pairsL (pairsL (l << 1) a << 0 << 0) (S n)).
  { intro n; symmetry; apply blocks_next. }
  change (a0 (pairsL (mark (pairsL (l << 1) a)) (S (S b)) << 0 << 0)
    (0 >> 0 >> 1 >> 0inf) -->*
    a0 (pairsL (mark (pairsL (l << 1) (3 + a))) b << 0 << 0 << 0) 0inf).
  rewrite Hleft.
  follow (collect (S (S b)) (pairsL (l << 1) a << 0 << 0) 0inf).
  cbn [lpow app Str_app].
  follow100 move_marker.
  follow (restore b).
  finish.
Qed.

Lemma countdown l k a b :
  wave l a (2 * k + b) -->* wave l (3 * k + a) b.
Proof.
  revert a; induction k as [|k IH]; intro a.
  - apply evstep_refl.
  - replace (2 * S k + b) with (S (S (2 * k + b))) by lia.
    follow100 wave_step.
    replace (3 * S k + a) with (3 * k + (3 + a)) by lia.
    apply IH.
Qed.

Lemma finish_even l a :
  wave l a 0 -->+ a0 (pairsL (l << 1) (4 + a) << 0) 0inf.
Proof. unfold wave; cbn [Nat.add lpow app Str_app]; start_progress. Qed.

Lemma finish_odd l a :
  wave l a 1 -->+
  a0 (pairsL (l << 1) (3 + a) << 0 << 0 << 0 << 0 << 0) 0inf.
Proof. unfold wave; cbn [Nat.add lpow app Str_app]; start_progress. Qed.

Definition pure n z :=
  a0 (pairsL (mark 0inf) n <* [0]^^z) 0inf.

Local Lemma blank_marker : mark 0inf = 0inf << 1.
Proof. solve_const0_eq. Qed.

Lemma launch_pure l :
  a0 (l << 1 << 0 << 1 << 0 << 1 << 0 << 0) 0inf -->+
  a0 (l << 1 << 0 << 1 << 0 << 0) (0 >> 0 >> 1 >> 0inf).
Proof. start_progress. Qed.

Lemma pure_to_wave b : pure (3 + b) 2 -->+ wave 0inf 2 b.
Proof.
  unfold pure, wave.
  cbn [Nat.add lpow app Str_app].
  follow10 launch_pure.
  assert (Hleft : forall n, pairsL (mark 0inf) n =
      pairsL (0inf << 0 << 0) (S n)).
  { intro n; symmetry; apply blocks_next. }
  change (a0 (pairsL (mark 0inf) (S (S b)) << 0 << 0)
    (0 >> 0 >> 1 >> 0inf) -->*
    a0 (pairsL (mark (pairsL (0inf << 1) 2)) b << 0 << 0 << 0) 0inf).
  rewrite Hleft.
  follow (collect (S (S b)) (0inf << 0 << 0) 0inf).
  cbn [lpow app Str_app].
  follow100 (move_marker 0inf).
  replace (pairsL 0inf 3) with (pairsL (0inf << 1) 2) by solve_const0_eq.
  apply restore.
Qed.

Lemma pure_even k : pure (3 + 2 * k) 2 -->+ pure (6 + 3 * k) 1.
Proof.
  follow10 pure_to_wave.
  pose proof (countdown 0inf k 2 0) as H.
  rewrite Nat.add_0_r in H.
  follow H.
  apply progress_evstep.
  pose proof (finish_even 0inf (3 * k + 2)) as Hout.
  replace (6 + 3 * k) with (4 + (3 * k + 2)) by lia.
  unfold pure.
  now rewrite blank_marker.
Qed.

Lemma pure_odd k : pure (4 + 2 * k) 2 -->+ pure (5 + 3 * k) 5.
Proof.
  replace (4 + 2 * k) with (3 + (2 * k + 1)) by lia.
  follow10 pure_to_wave.
  follow (countdown 0inf k 2 1).
  apply progress_evstep.
  pose proof (finish_odd 0inf (3 * k + 2)) as Hout.
  replace (5 + 3 * k) with (3 + (3 * k + 2)) by lia.
  unfold pure.
  now rewrite blank_marker.
Qed.

Lemma pure_turn_one n : pure (S n) 1 -->+ pure n 4.
Proof. unfold pure; cbn [lpow app Str_app]; start_progress. Qed.

Lemma pure_turn_five n : pure (S n) 5 -->+ pure (5 + n) 2.
Proof. unfold pure; cbn [Nat.add lpow app Str_app]; start_progress. Qed.

Lemma blank_reaches_wave : c0 -->* wave 0inf 2 9.
Proof.
  refine (cconfig_evstep_dec_spec tm ([], [], 0, A)
    ([0; 0; 0] ++ [1; 0]^^9 ++ [1; 0; 0; 0] ++ [1; 0]^^2 ++ [1],
     [], 0, A) 1831 _).
  vm_compute; reflexivity.
Qed.

Lemma blank_reaches_four_zero_gap : c0 -->* pure 32 4.
Proof.
  follow blank_reaches_wave.
  follow (countdown 0inf 4 2 1).
  follow100 finish_odd.
  rewrite <- blank_marker.
  follow100 (pure_turn_five 16).
  follow100 (pure_even 9).
  apply progress_evstep, pure_turn_one.
Qed.

(** Alternation with an unrestricted trailing gap does not imply safety. *)
Lemma wider_gap_halts : halts tm (pure 19 8).
Proof.
  eapply halts_evstep; cycle 1.
  - refine (cconfig_evstep_dec_spec tm
      ([0]^^8 ++ [1; 0]^^19 ++ [1; 0; 0; 0], [], 0, A)
      ([0; 1]^^37, [], 1, A) (22 * 1000 + 190) _).
    vm_compute; reflexivity.
  - apply halted_halts; reflexivity.
Qed.

(** Arithmetic of the E-event map in the explainer's [Map.lean].
    The X7 and Y2 branches are the two ways to enter Z from a non-Z tail.
    The immediate halt line in [ZMap.lean] is [n = 12*k + 9] for odd [k]. *)
Lemma fresh_Z_avoids_immediate_halt q j n k :
  (n = 9 * q + 2 \/ n = 9 * q + 8) -> k = 3 * j + 2 ->
  k mod 3 = 2 /\ n <> 12 * k + 9.
Proof.
  intros Hn ->; split.
  - rewrite Nat.Div0.add_mod.
    rewrite Nat.mul_comm, Nat.Div0.mod_mul.
    reflexivity.
  - destruct Hn; lia.
Qed.

(** Two X7 passes send [(64*m+63, 4*m)] through X at
    [(72*m+71, 6*m+3)] to Z at [(81*m+80, 9*m+5)] for [m >= 1].
    The ordinary Z guard is lost even though it held numerically at both Xs. *)
Lemma X7_X7_loses_large_Z_guard m :
  1 <= m ->
  12 * (4 * m) + 12 <= 64 * m + 63 /\
  12 * (6 * m + 3) + 12 <= 72 * m + 71 /\
  81 * m + 80 < 12 * (9 * m + 5) + 12.
Proof. lia. Qed.

End First.

Module Second.

Definition tm := Eval compute in
  (TM_from_str "1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---"%string).

Local Notation "x -->* y" := (x -[tm]->* y) (at level 40).
Local Notation "x -->+ y" := (x -[tm]->+ y) (at level 40).
Local Notation tripletsL l n := (l <* [1; 1; 0]^^n).
Local Notation tripletsR n r := ([0; 0; 1]^^n *> r).
Local Notation restored l n := (l <* [0; 1; 1]^^n).

Lemma collect_one l r :
  c0_at (l << 0 << 1 << 1) r -->+
  c0_at l (0 >> 0 >> 1 >> r).
Proof. start_progress. Qed.

Lemma collect n l r :
  c0_at (tripletsL l n) r -->* c0_at l (tripletsR n r).
Proof.
  revert r; induction n as [|n IH]; intro r.
  - apply evstep_refl.
  - rewrite lpow_S, Str_app_assoc.
    follow100 collect_one.
    pose proof (IH ([0; 0; 1] *> r)) as H.
    now rewrite <- blocks_next in H.
Qed.

Lemma restore_one l r :
  a0 l (0 >> 1 >> 0 >> 0 >> 1 >> r) -->+
  a0 (l << 1 << 1 << 0) (0 >> 1 >> r).
Proof. start_progress. Qed.

Lemma restore n l r :
  a0 l (0 >> 1 >> tripletsR n r) -->*
  a0 (restored l n) (0 >> 1 >> r).
Proof.
  revert l; induction n as [|n IH]; intro l.
  - apply evstep_refl.
  - rewrite lpow_S, Str_app_assoc.
    follow100 restore_one.
    pose proof (IH ([0; 1; 1] *> l)) as H.
    now rewrite <- blocks_next in H.
Qed.

Lemma bounce_at_ones l r :
  c0_at (l << 1 << 1 << 1) r -->+
  a0 (l << 0) (0 >> 1 >> r).
Proof. start_progress. Qed.

Lemma bounce_at_zero l r :
  c0_at (l << 0) (0 >> 0 >> 1 >> r) -->+
  a0 (l << 1 << 0) (0 >> 1 >> r).
Proof. start_progress. Qed.

Lemma right_edge l :
  a0 l (0 >> 1 >> 0inf) -->+
  c0_at (l << 1 << 1 << 0 << 1 << 1) 0inf.
Proof. start_progress. Qed.

Lemma right_edge_restored n l :
  a0 (restored (l << 0) n) (0 >> 1 >> 0inf) -->+
  c0_at (tripletsL l (S (S n))) 0inf.
Proof.
  follow10 right_edge.
  apply evstep_refl'.
  exact (f_equal (fun s => c0_at (1 >> 1 >> 0 >> 1 >> 1 >> s) 0inf)
    (eq_sym (lpow_unrotate_3 n 0 1 1 l))).
Qed.

(** In physical tape order the ending is
    [111 (011)^(S b)] before the head. The prefix ends in [0 (110)^a]. *)
Definition wave l a b :=
  c0_at (tripletsL (restored (l << 0) a << 1 << 1 << 1) (S b)) 0inf.

(** After the two sweeps the zero to the left of the marker becomes a one. *)
Lemma wave_cycle l b :
  c0_at (tripletsL (l << 0 << 1 << 1 << 1) (S b)) 0inf -->+
  c0_at (tripletsL (l << 1) (4 + b)) 0inf.
Proof.
  eapply evstep_progress_trans.
  - apply collect.
  - follow10 bounce_at_ones.
    follow (restore (S b)).
    follow100 right_edge_restored.
    follow (collect (S (S (S b)))).
    cbn [lpow app Str_app].
    follow100 bounce_at_zero.
    follow (restore (S (S b))).
    apply progress_evstep, right_edge_restored.
Qed.

(** Consume one triplet to the left of the marker and add three on the right. *)
Lemma wave_step l a b : wave l (S a) b -->+ wave l a (3 + b).
Proof. exact (wave_cycle (restored (l << 0) a << 1 << 1) b). Qed.

Lemma countdown l k a b :
  wave l (k + a) b -->* wave l a (3 * k + b).
Proof.
  revert b; induction k as [|k IH]; intro b.
  - apply evstep_refl.
  - follow100 wave_step.
    replace (3 * S k + b) with (3 * k + (3 + b)) by lia.
    apply IH.
Qed.

Lemma finish l b :
  wave l 0 b -->+ c0_at (tripletsL (l << 1) (4 + b)) 0inf.
Proof. apply wave_cycle. Qed.

Definition seed_prefix := 0inf << 1 << 0 << 1 << 1 << 0 << 1.

Lemma blank_reaches_wave : c0 -->* wave seed_prefix 6 0.
Proof.
  refine (cconfig_evstep_dec_spec tm ([], [], 0, A)
    ([1; 1; 0] ++ [1; 1; 1] ++ [0; 1; 1]^^6 ++ [0; 1; 0; 1; 1; 0; 1],
     [], 0, C) 413 _).
  vm_compute; reflexivity.
Qed.

Lemma blank_reaches_return :
  c0 -->* c0_at (tripletsL (seed_prefix << 1) 22) 0inf.
Proof.
  follow blank_reaches_wave.
  follow (countdown seed_prefix 6 0 0).
  apply progress_evstep, finish.
Qed.

(** The left context matters once the left countdown is exhausted. *)
Lemma exhausted_wave_can_halt :
  halts tm (wave (0inf << 1 << 1 << 1 << 1 << 0) 0 0).
Proof.
  eapply halts_evstep; cycle 1.
  - refine (cconfig_evstep_dec_spec tm
      ([1; 1; 0; 1; 1; 1; 0; 0; 1; 1; 1; 1], [], 0, C)
      ([1; 0; 1; 1; 0; 1], [0; 0; 1]^^5, 1, F) 84 _).
    vm_compute; reflexivity.
  - apply halted_halts; reflexivity.
Qed.

(** A sweep can cross arbitrarily many active defects. The words below are
    written in order from the head, as in the explainer's [Many.lean]. *)
Local Notation triplet := ([0; 1; 1] : list sym).
Local Notation swept_triplet := ([0; 1; 0] : list sym).
Local Notation defect := ([0; 1; 0; 1; 0; 1; 1; 0; 1; 1; 0] : list sym).
Local Notation swept_defect := ([0; 1; 0; 0; 1; 0; 0; 1; 0; 1; 0] : list sym).

Fixpoint active (runs : list nat) (l : side) : side :=
  match runs with
  | [] => defect *> l
  | w :: rest => defect *> triplet^^(S (S w)) *> active rest l
  end.

Fixpoint swept (runs : list nat) (r : side) : side :=
  match runs with
  | [] => swept_defect *> r
  | w :: rest => swept rest (swept_triplet^^(S (S w)) *> swept_defect *> r)
  end.

Local Notation d1 l r := (D;; l {{1}} r).
Local Notation d0_right l r := ((0 >> l) {{D}}> r).

Lemma sweep_left_triplet l r :
  d1 (triplet *> l) r -->+ d1 l (swept_triplet *> r).
Proof. cbn [Str_app]; start_progress. Qed.

Lemma sweep_right_triplet l r :
  d0_right l (swept_triplet *> r) -->+ d0_right (triplet *> l) r.
Proof. cbn [Str_app]; start_progress. Qed.

Lemma sweep_left_run n l r :
  d1 (triplet^^n *> l) r -->* d1 l (swept_triplet^^n *> r).
Proof.
  revert r; induction n as [|n IH]; intro r.
  - apply evstep_refl.
  - rewrite lpow_S, Str_app_assoc.
    follow100 sweep_left_triplet.
    rewrite blocks_next.
    apply IH.
Qed.

Lemma sweep_right_run n l r :
  d0_right l (swept_triplet^^n *> r) -->* d0_right (triplet^^n *> l) r.
Proof.
  revert l; induction n as [|n IH]; intro l.
  - apply evstep_refl.
  - rewrite lpow_S, Str_app_assoc.
    follow100 sweep_right_triplet.
    rewrite blocks_next.
    apply IH.
Qed.

Lemma sweep_left_defect l r :
  d1 (defect *> l) r -->+ d1 l (swept_defect *> r).
Proof. cbn [Str_app]; start_progress. Qed.

Lemma sweep_right_defect l r :
  d0_right l (swept_defect *> swept_triplet^^2 *> r) -->+
  d0_right (defect *> triplet^^2 *> l) r.
Proof. cbn [lpow app Str_app]; start_progress. Qed.

Lemma sweep_left_active runs l r :
  d1 (active runs l) r -->* d1 l (swept runs r).
Proof.
  revert r; induction runs as [|w rest IH]; intro r; cbn [active swept].
  - apply progress_evstep, sweep_left_defect.
  - follow100 sweep_left_defect.
    follow (sweep_left_run (S (S w))).
    apply IH.
Qed.

Lemma sweep_right_active runs l r :
  d0_right l (swept runs (swept_triplet^^2 *> r)) -->*
  d0_right (active runs (triplet^^2 *> l)) r.
Proof.
  revert r; induction runs as [|w rest IH]; intro r; cbn [active swept].
  - apply progress_evstep, sweep_right_defect.
  - rewrite <- (lpow_add' swept_triplet 2 w).
    follow (IH (swept_triplet^^w *> swept_defect *> swept_triplet^^2 *> r)).
    follow (sweep_right_run w).
    rewrite <- (lpow_add' triplet 2 w).
    apply progress_evstep, sweep_right_defect.
Qed.

Definition snapshot runs c wall := E;; triplet^^c *> active runs wall {{0}} 0inf.

Lemma open_round l : (E;; l {{0}} 0inf) -->+ d1 l (0 >> 1 >> 0inf).
Proof. start_progress. Qed.

Lemma close_round l :
  d0_right l (0 >> 1 >> 0inf) -->+ (E;; triplet *> l {{0}} 0inf).
Proof. cbn [Str_app]; start_progress. Qed.

Lemma round_lift runs c wall wall' :
  (forall r, d1 wall r -->* d0_right wall' r) ->
  snapshot runs (S (S c)) wall -->+
  snapshot runs (S c) (triplet^^2 *> wall').
Proof.
  intro Hwall; unfold snapshot.
  follow10 open_round.
  follow (sweep_left_run (S (S c))).
  rewrite <- (lpow_add' swept_triplet 2 c).
  follow sweep_left_active.
  follow Hwall.
  follow sweep_right_active.
  follow (sweep_right_run c).
  rewrite lpow_S, Str_app_assoc.
  apply progress_evstep, close_round.
Qed.

Definition marked_wall l a b (s : sym) := triplet^^b *> (s >> triplet^^a *> l).

Lemma turn_at_one l r :
  d1 (1 >> triplet *> l) r -->+ d0_right (0 >> triplet *> l) r.
Proof. cbn [Str_app]; start_progress. Qed.

Lemma turn_at_zero l r :
  d1 (0 >> triplet *> l) r -->+ d0_right (triplet *> (1 >> l)) r.
Proof. cbn [Str_app]; start_progress. Qed.

Lemma drift_one runs c a b l :
  snapshot runs (S (S c)) (marked_wall l (S a) b 1) -->+
  snapshot runs (S c) (marked_wall l (S a) (2 + b) 0).
Proof.
  unfold marked_wall.
  rewrite <- (lpow_add' triplet 2 b).
  apply round_lift; intro r.
  follow (sweep_left_run b).
  rewrite lpow_S, Str_app_assoc.
  follow100 turn_at_one.
  apply sweep_right_run.
Qed.

Lemma drift_zero runs c a b l :
  snapshot runs (S (S c)) (marked_wall l (S a) b 0) -->+
  snapshot runs (S c) (marked_wall l a (3 + b) 1).
Proof.
  unfold marked_wall.
  replace (3 + b) with (2 + (b + 1)) by lia.
  rewrite <- (lpow_add' triplet 2 (b + 1)).
  apply round_lift; intro r.
  follow (sweep_left_run b).
  rewrite lpow_S, Str_app_assoc.
  follow100 turn_at_zero.
  rewrite <- (lpow_add' triplet b 1).
  apply sweep_right_run.
Qed.

(** Each pair of rounds spends one frozen triplet and two reservoir triplets.
    The lengths separating active defects stay fixed. *)
Lemma drift_countdown runs l k a b c :
  snapshot runs (2 * k + S c) (marked_wall l (k + a) b 1) -->*
  snapshot runs (S c) (marked_wall l a (5 * k + b) 1).
Proof.
  revert b; induction k as [|k IH]; intro b.
  - apply evstep_refl.
  - replace (2 * S k + S c) with (S (S (2 * k + S c))) by lia.
    follow100 drift_one.
    replace (S (2 * k + S c)) with (S (S (2 * k + c))) by lia.
    follow100 drift_zero.
    replace (S (2 * k + c)) with (2 * k + S c) by lia.
    replace (5 * S k + b) with (5 * k + (3 + (2 + b))) by lia.
    apply IH.
Qed.

Definition close_markers l :=
  triplet *> [0; 1] *> triplet *> [1; 1] *> triplet *> l.

Lemma close_markers_sweep l r :
  d1 (close_markers l) r -->+
  (F;; [1; 0; 1; 1; 0; 1] *> l {{1}} [0; 0; 1; 0; 0; 1; 0] *> r).
Proof. cbn [close_markers Str_app]; start_progress. Qed.

(** Allowing unrestricted frozen wall shapes and separations admits a halt.
    In physical order the offending wall ends in [110 11 110 10 110]. *)
Lemma close_markers_halt runs c l : halts tm (snapshot runs c (close_markers l)).
Proof.
  eapply halts_evstep; cycle 1.
  - unfold snapshot.
    follow100 open_round.
    follow (sweep_left_run c).
    follow sweep_left_active.
    apply progress_evstep, close_markers_sweep.
  - apply halted_halts; reflexivity.
Qed.

End Second.
