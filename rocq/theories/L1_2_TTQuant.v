(* SPDX-License-Identifier: MIT *)
(* ========================================================================== *)
(* Layer 1 Rocq Proofs: L1_2_TTQuant                                          *)
(*                                                                            *)
(* Scope:                                                                     *)
(*   - Orthogonal-projector TT-SVD truncation tail bounds                     *)
(*   - Uniform b-bit dyadic core quantization and 0.85x lossless fallback     *)
(*                                                                            *)
(* Mathematical attribution:                                                  *)
(*   Proves error bounds for classical truncated Tensor-Train SVD             *)
(*   (Oseledets, 2011, Theorem 2.2) combined with b-bit uniform dyadic core   *)
(*   quantization and exact rational 17/20 = 0.85x anti-bloat fallback.       *)
(*   Bipartition cut-price ordering (sum_S log2 r_eps(S)) is conceptual       *)
(*   framing.                                                                 *)
(* ========================================================================== *)

From Stdlib Require Import Utf8 Reals ZArith Lra Lia List Bool.
Import ListNotations.
Open Scope R_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Finite-Dimensional Frobenius / Weighted Norms & Inequalities            *)
(* -------------------------------------------------------------------------- *)

Fixpoint v_inner (a b : list R) : R :=
  match a, b with
  | x :: xs, y :: ys => x * y + v_inner xs ys
  | _, _ => 0
  end.

Fixpoint v_sub (a b : list R) : list R :=
  match a, b with
  | x :: xs, y :: ys => (x - y) :: v_sub xs ys
  | _, _ => []
  end.

Fixpoint v_add (a b : list R) : list R :=
  match a, b with
  | x :: xs, y :: ys => (x + y) :: v_add xs ys
  | _, _ => []
  end.

Definition normF_sq (a : list R) : R := v_inner a a.
Definition normF (a : list R) : R := sqrt (normF_sq a).

Fixpoint w_inner (w a b : list R) : R :=
  match w, a, b with
  | wi :: wr, x :: xs, y :: ys => wi * x * y + w_inner wr xs ys
  | _, _, _ => 0
  end.

Definition w_normF_sq (w a : list R) : R := w_inner w a a.
Definition w_normF (w a : list R) : R := sqrt (w_normF_sq w a).

Lemma normF_sq_nonneg : ∀ a, 0 <= normF_sq a.
Proof.
  unfold normF_sq. induction a as [|x xs IH]; simpl; [lra|nra].
Qed.

Lemma w_normF_sq_nonneg : ∀ w a, Forall (Rlt 0) w → 0 <= w_normF_sq w a.
Proof.
  unfold w_normF_sq. induction w as [|wi wr IH]; intros [|x xs] Hw; simpl; try lra.
  inversion Hw; subst. specialize (IH xs ltac:(assumption)). nra.
Qed.

Lemma v_sub_eq_nil_self : ∀ a, normF_sq (v_sub a a) = 0.
Proof.
  unfold normF_sq. induction a as [|x xs IH]; simpl; [lra|rewrite IH; ring].
Qed.

Lemma normF_self_zero : ∀ a, normF (v_sub a a) = 0.
Proof.
  intro a. unfold normF. rewrite v_sub_eq_nil_self. exact sqrt_0.
Qed.

Lemma normF_sq_add_orthogonal :
  ∀ a b,
    length a = length b →
    v_inner a b = 0 →
    normF_sq (v_add a b) = normF_sq a + normF_sq b.
Proof.
  unfold normF_sq.
  intros a b Hlen Horth.
  assert (Hexp : ∀ x y, length x = length y →
    v_inner (v_add x y) (v_add x y) = v_inner x x + v_inner y y + 2 * v_inner x y).
  { induction x as [|xi xs IH]; intros [|yi ys] Hl; simpl in *; try lia; [ring|].
    inversion Hl. rewrite (IH ys ltac:(assumption)). ring. }
  rewrite (Hexp a b Hlen), Horth. ring.
Qed.

Lemma w_normF_sq_add_orthogonal :
  ∀ w a b,
    length w = length a →
    length a = length b →
    w_inner w a b = 0 →
    w_normF_sq w (v_add a b) = w_normF_sq w a + w_normF_sq w b.
Proof.
  unfold w_normF_sq.
  intros w a b H1 H2 Horth.
  assert (Hexp : ∀ ws x y, length ws = length x → length x = length y →
    w_inner ws (v_add x y) (v_add x y) = w_inner ws x x + w_inner ws y y + 2 * w_inner ws x y).
  { induction ws as [|wi wr IH]; intros [|xi xs] [|yi ys] Hl1 Hl2; simpl in *; try lia; try ring.
    inversion Hl1; inversion Hl2.
    rewrite (IH xs ys ltac:(assumption) ltac:(assumption)). ring. }
  rewrite (Hexp w a b H1 H2), Horth. ring.
Qed.

Lemma cauchy_schwarz_R :
  ∀ a b,
    length a = length b →
    (v_inner a b) * (v_inner a b) <= normF_sq a * normF_sq b.
Proof.
  unfold normF_sq.
  induction a as [|x xs IH]; intros [|y ys] Hl; simpl in *; try lia; [lra|].
  inversion Hl as [Hl'].
  specialize (IH ys Hl').
  assert (Hnnx : 0 <= v_inner xs xs) by apply normF_sq_nonneg.
  assert (Hnny : 0 <= v_inner ys ys) by apply normF_sq_nonneg.
  assert (Hcs : Rabs (v_inner xs ys) <= sqrt (v_inner xs xs) * sqrt (v_inner ys ys)).
  { rewrite <- (Rabs_right (sqrt (v_inner xs xs) * sqrt (v_inner ys ys)))
      by (apply Rle_ge, Rmult_le_pos; apply sqrt_pos).
    apply Rsqr_le_abs_0. unfold Rsqr.
    replace (sqrt (v_inner xs xs) * sqrt (v_inner ys ys) * (sqrt (v_inner xs xs) * sqrt (v_inner ys ys)))
      with ((sqrt (v_inner xs xs) * sqrt (v_inner xs xs)) * (sqrt (v_inner ys ys) * sqrt (v_inner ys ys))) by ring.
    rewrite !sqrt_sqrt by assumption.
    exact IH. }
  assert (Hcs' : - (sqrt (v_inner xs xs) * sqrt (v_inner ys ys)) <= v_inner xs ys <=
                 sqrt (v_inner xs xs) * sqrt (v_inner ys ys)).
  { unfold Rabs in Hcs. destruct (Rcase_abs (v_inner xs ys)); split; lra. }
  assert (Hsq1 : sqrt (v_inner xs xs) * sqrt (v_inner xs xs) = v_inner xs xs) by (apply sqrt_sqrt; exact Hnnx).
  assert (Hsq2 : sqrt (v_inner ys ys) * sqrt (v_inner ys ys) = v_inner ys ys) by (apply sqrt_sqrt; exact Hnny).
  set (sx := sqrt (v_inner xs xs)) in *.
  set (sy := sqrt (v_inner ys ys)) in *.
  assert (Hxy_amgm : 2 * x * y * v_inner xs ys <= x * x * (sy * sy) + y * y * (sx * sx)).
  { assert (H1 : 0 <= (x * sy - y * sx) * (x * sy - y * sx)) by (apply Rle_0_sqr).
    assert (H2 : 0 <= (x * sy + y * sx) * (x * sy + y * sx)) by (apply Rle_0_sqr).
    destruct (Rle_or_lt 0 (x * y)); nra. }
  nra.
Qed.

Lemma normF_triangle :
  ∀ a b,
    length a = length b →
    normF (v_add a b) <= normF a + normF b.
Proof.
  intros a b Hlen. unfold normF.
  assert (Hna : 0 <= normF_sq a) by apply normF_sq_nonneg.
  assert (Hnb : 0 <= normF_sq b) by apply normF_sq_nonneg.
  assert (Hexp : normF_sq (v_add a b) = normF_sq a + normF_sq b + 2 * v_inner a b).
  { unfold normF_sq. clear -Hlen. revert b Hlen.
    induction a as [|x xs IH]; intros [|y ys] Hl; simpl in *; try lia; [ring|].
    inversion Hl. rewrite (IH ys ltac:(assumption)). ring. }
  apply Rsqr_incr_0_var; [|apply Rplus_le_le_0_compat; apply sqrt_pos].
  unfold Rsqr. rewrite sqrt_sqrt by apply normF_sq_nonneg.
  replace ((sqrt (normF_sq a) + sqrt (normF_sq b)) * (sqrt (normF_sq a) + sqrt (normF_sq b)))
    with (normF_sq a + normF_sq b + 2 * (sqrt (normF_sq a) * sqrt (normF_sq b))).
  - rewrite Hexp.
    pose proof (cauchy_schwarz_R a b Hlen) as Hcs.
    assert (Hv : v_inner a b <= sqrt (normF_sq a) * sqrt (normF_sq b)).
    { assert (Hs : (sqrt (normF_sq a) * sqrt (normF_sq b)) * (sqrt (normF_sq a) * sqrt (normF_sq b))
                   = normF_sq a * normF_sq b).
      { replace (sqrt (normF_sq a) * sqrt (normF_sq b) * (sqrt (normF_sq a) * sqrt (normF_sq b)))
          with ((sqrt (normF_sq a) * sqrt (normF_sq a)) * (sqrt (normF_sq b) * sqrt (normF_sq b))) by ring.
        rewrite !sqrt_sqrt by assumption.
    reflexivity. }
      assert (0 <= sqrt (normF_sq a) * sqrt (normF_sq b)) by (apply Rmult_le_pos; apply sqrt_pos).
      nra. }
    lra.
  - replace ((sqrt (normF_sq a) + sqrt (normF_sq b)) * (sqrt (normF_sq a) + sqrt (normF_sq b)))
      with ((sqrt (normF_sq a) * sqrt (normF_sq a)) + (sqrt (normF_sq b) * sqrt (normF_sq b))
            + 2 * (sqrt (normF_sq a) * sqrt (normF_sq b))) by ring.
    rewrite !sqrt_sqrt by assumption.
    reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Oseledets (2011) Theorem 2.2 — Orthogonal-Projector TT-SVD Tail         *)
(* -------------------------------------------------------------------------- *)

Fixpoint sum_sq (xs : list R) : R :=
  match xs with
  | [] => 0
  | d :: rest => d * d + sum_sq rest
  end.

Lemma sum_sq_nonneg : ∀ xs, 0 <= sum_sq xs.
Proof. induction xs as [|d rest IH]; simpl; [lra|nra]. Qed.

Lemma v_inner_self_sub_eq :
  ∀ x, v_inner (v_sub x x) x = 0.
Proof. induction x as [|a xs IH]; simpl; [ring|rewrite IH; ring]. Qed.

Lemma v_inner_sub_l :
  ∀ a b c,
    length a = length b → length b = length c →
    v_inner (v_sub a b) c = v_inner a c - v_inner b c.
Proof.
  induction a as [|x xs IH]; intros [|y ys] [|z zs] H1 H2; simpl in *; try lia; [ring|].
  inversion H1; inversion H2.
  rewrite (IH ys zs ltac:(assumption) ltac:(assumption)). ring.
Qed.

Lemma v_inner_sub_r :
  ∀ a b c,
    length a = length b → length b = length c →
    v_inner a (v_sub b c) = v_inner a b - v_inner a c.
Proof.
  induction a as [|x xs IH]; intros [|y ys] [|z zs] H1 H2; simpl in *; try lia; [ring|].
  inversion H1; inversion H2.
  rewrite (IH ys zs ltac:(assumption) ltac:(assumption)). ring.
Qed.

(* Orthogonal projector on R^n: linear on differences, idempotent, self-adjoint. *)
Record is_orth_projector (P : list R → list R) (n : nat) : Prop := mkOrthProj {
  op_len  : ∀ x, length x = n → length (P x) = n;
  op_sub  : ∀ x y, length x = n → length y = n → P (v_sub x y) = v_sub (P x) (P y);
  op_idem : ∀ x, length x = n → P (P x) = P x;
  op_sym  : ∀ x y, length x = n → length y = n → v_inner (P x) y = v_inner x (P y);
}.

(* Core geometric lemma of Oseledets (2011) Theorem 2.2:
   For any orthogonal projector P, the discarded component (I - P) T is
   orthogonal to (P T - T_hat) whenever T_hat lies in range(P). *)
Lemma orth_projector_error_orthogonal :
  ∀ (P : list R → list R) (n : nat) (T T_hat : list R),
    is_orth_projector P n →
    length T = n →
    length T_hat = n →
    P T_hat = T_hat →
    v_inner (v_sub T (P T)) (v_sub (P T) T_hat) = 0.
Proof.
  intros P n T T_hat HP HT HT_hat Hfix.
  assert (HPT_len : length (P T) = n) by exact (op_len P n HP T HT).
  assert (Hsub_len : length (v_sub (P T) T_hat) = n).
  { clear -HPT_len HT_hat.
    assert (Hlen_s : ∀ a b, length a = length b → length (v_sub a b) = length a).
    { induction a as [|x xs IH]; intros [|y ys] H; simpl in *; try lia.
      f_equal. apply IH. lia. }
    rewrite Hlen_s by lia. exact HPT_len. }
  assert (HPsub : P (v_sub (P T) T_hat) = v_sub (P T) T_hat).
  { rewrite (op_sub P n HP (P T) T_hat HPT_len HT_hat).
    rewrite (op_idem P n HP T HT), Hfix. reflexivity. }
  rewrite (v_inner_sub_l T (P T) (v_sub (P T) T_hat) ltac:(lia) ltac:(lia)).
  rewrite (op_sym P n HP T (v_sub (P T) T_hat) HT Hsub_len).
  rewrite HPsub. ring.
Qed.

Lemma v_sub_add_telescope :
  ∀ a b c,
    length a = length b → length b = length c →
    v_sub a c = v_add (v_sub a b) (v_sub b c).
Proof.
  induction a as [|x xs IH]; intros [|y ys] [|z zs] H1 H2; simpl in *; try lia; [reflexivity|].
  f_equal; [ring|apply IH; lia].
Qed.

Lemma v_sub_len :
  ∀ a b, length a = length b → length (v_sub a b) = length a.
Proof.
  induction a as [|x xs IH]; intros [|y ys] H; simpl in *; try lia.
  f_equal. apply IH. lia.
Qed.

(* Sequential orthogonal-projector chain: orthogonality is DERIVED, never assumed! *)
Inductive tt_svd_proj_chain (n : nat) : list R → list R → list R → Prop :=
  | tt_proj_base : ∀ T, length T = n → tt_svd_proj_chain n T T []
  | tt_proj_step : ∀ (P : list R → list R) (T_prev T_end : list R) (delta : R) (deltas : list R),
      0 <= delta →
      length T_prev = n →
      length T_end = n →
      is_orth_projector P n →
      P T_end = T_end →
      normF (v_sub T_prev (P T_prev)) <= delta →
      tt_svd_proj_chain n (P T_prev) T_end deltas →
      tt_svd_proj_chain n T_prev T_end (delta :: deltas).

Theorem tt_svd_eckart_young_tail :
  ∀ n T_orig T_hat deltas,
    tt_svd_proj_chain n T_orig T_hat deltas →
    normF_sq (v_sub T_orig T_hat) <= sum_sq deltas ∧
    normF (v_sub T_orig T_hat) <= sqrt (sum_sq deltas).
Proof.
  intros n T_orig T_hat deltas Hchain.
  assert (Hsq : normF_sq (v_sub T_orig T_hat) <= sum_sq deltas).
  { induction Hchain as [T HT | P T_prev T_end delta deltas Hd Hlp Hle HP Hfix Hstep _ IH]; simpl.
    - rewrite v_sub_eq_nil_self. lra.
    - assert (HPT_len : length (P T_prev) = n) by exact (op_len P n HP T_prev Hlp).
      assert (Htel : v_sub T_prev T_end = v_add (v_sub T_prev (P T_prev)) (v_sub (P T_prev) T_end))
        by (apply v_sub_add_telescope; lia).
      assert (Hlen_eq : length (v_sub T_prev (P T_prev)) = length (v_sub (P T_prev) T_end))
        by (rewrite !v_sub_len by lia; lia).
      assert (Horth : v_inner (v_sub T_prev (P T_prev)) (v_sub (P T_prev) T_end) = 0)
        by (exact (orth_projector_error_orthogonal P n T_prev T_end HP Hlp Hle Hfix)).
      rewrite Htel.
      rewrite (normF_sq_add_orthogonal _ _ Hlen_eq Horth).
      assert (Hstep_sq : normF_sq (v_sub T_prev (P T_prev)) <= delta * delta).
      { assert (Hs := normF_sq_nonneg (v_sub T_prev (P T_prev))).
        unfold normF in Hstep.
        apply Rle_trans with (sqrt (normF_sq (v_sub T_prev (P T_prev))) * sqrt (normF_sq (v_sub T_prev (P T_prev)))).
        - rewrite sqrt_sqrt by exact Hs. lra.
        - apply Rmult_le_compat; try apply sqrt_pos; exact Hstep. }
      lra. }
  split; [exact Hsq|unfold normF; apply sqrt_le_1_alt; exact Hsq].
Qed.

(* Weighted orthogonal projector for `compress_weighted` (positive diagonal weights W > 0). *)
Record is_w_orth_projector (W : list R) (P : list R → list R) (n : nat) : Prop := mkWOrthProj {
  wop_len  : ∀ x, length x = n → length (P x) = n;
  wop_sub  : ∀ x y, length x = n → length y = n → P (v_sub x y) = v_sub (P x) (P y);
  wop_idem : ∀ x, length x = n → P (P x) = P x;
  wop_sym  : ∀ x y, length x = n → length y = n → w_inner W (P x) y = w_inner W x (P y);
}.

Lemma w_inner_sub_l :
  ∀ W a b c,
    length W = length a → length a = length b → length b = length c →
    w_inner W (v_sub a b) c = w_inner W a c - w_inner W b c.
Proof.
  induction W as [|w ws IH]; intros [|x xs] [|y ys] [|z zs] H1 H2 H3; simpl in *; try lia; [ring|].
  rewrite (IH xs ys zs ltac:(lia) ltac:(lia) ltac:(lia)). ring.
Qed.

Lemma w_orth_projector_error_orthogonal :
  ∀ (W : list R) (P : list R → list R) (n : nat) (T T_hat : list R),
    length W = n →
    is_w_orth_projector W P n →
    length T = n →
    length T_hat = n →
    P T_hat = T_hat →
    w_inner W (v_sub T (P T)) (v_sub (P T) T_hat) = 0.
Proof.
  intros W P n T T_hat HW HP HT HT_hat Hfix.
  assert (HPT_len : length (P T) = n) by exact (wop_len W P n HP T HT).
  assert (Hsub_len : length (v_sub (P T) T_hat) = n) by (rewrite v_sub_len by lia; exact HPT_len).
  assert (HPsub : P (v_sub (P T) T_hat) = v_sub (P T) T_hat).
  { rewrite (wop_sub W P n HP (P T) T_hat HPT_len HT_hat).
    rewrite (wop_idem W P n HP T HT), Hfix. reflexivity. }
  rewrite (w_inner_sub_l W T (P T) (v_sub (P T) T_hat) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite (wop_sym W P n HP T (v_sub (P T) T_hat) HT Hsub_len).
  rewrite HPsub. ring.
Qed.

Inductive tt_svd_weighted_chain (W : list R) (n : nat) : list R → list R → list R → Prop :=
  | ttw_proj_base : ∀ T, length T = n → tt_svd_weighted_chain W n T T []
  | ttw_proj_step : ∀ (P : list R → list R) (T_prev T_end : list R) (delta : R) (deltas : list R),
      0 <= delta →
      length T_prev = n →
      length T_end = n →
      is_w_orth_projector W P n →
      P T_end = T_end →
      w_normF W (v_sub T_prev (P T_prev)) <= delta →
      tt_svd_weighted_chain W n (P T_prev) T_end deltas →
      tt_svd_weighted_chain W n T_prev T_end (delta :: deltas).

Theorem tt_svd_weighted_eckart_young_tail :
  ∀ W n T_orig T_hat deltas,
    length W = n →
    Forall (Rlt 0) W →
    tt_svd_weighted_chain W n T_orig T_hat deltas →
    w_normF W (v_sub T_orig T_hat) <= sqrt (sum_sq deltas).
Proof.
  intros W n T_orig T_hat deltas HWlen HW Hchain.
  unfold w_normF. apply sqrt_le_1_alt.
  induction Hchain as [T HT | P T_prev T_end delta deltas Hd Hlp Hle HP Hfix Hstep _ IH]; simpl.
  - assert (Hz : w_normF_sq W (v_sub T T) = 0).
    { unfold w_normF_sq. clear. revert T.
      induction W as [|wi wr IH]; intros [|x xs]; simpl; [lra|lra|lra|rewrite IH; ring]. }
    lra.
  - assert (HPT_len : length (P T_prev) = n) by exact (wop_len W P n HP T_prev Hlp).
    assert (Htel : v_sub T_prev T_end = v_add (v_sub T_prev (P T_prev)) (v_sub (P T_prev) T_end))
      by (apply v_sub_add_telescope; lia).
    assert (Hlen_eq : length (v_sub T_prev (P T_prev)) = length (v_sub (P T_prev) T_end))
      by (rewrite !v_sub_len by lia; lia).
    assert (Hwlen : length W = length (v_sub T_prev (P T_prev))) by (rewrite v_sub_len by lia; lia).
    assert (Horth : w_inner W (v_sub T_prev (P T_prev)) (v_sub (P T_prev) T_end) = 0)
      by (exact (w_orth_projector_error_orthogonal W P n T_prev T_end HWlen HP Hlp Hle Hfix)).
    rewrite Htel.
    rewrite (w_normF_sq_add_orthogonal W _ _ Hwlen Hlen_eq Horth).
    assert (Hs : 0 <= w_normF_sq W (v_sub T_prev (P T_prev))) by (apply w_normF_sq_nonneg; exact HW).
    assert (Hstep_sq : w_normF_sq W (v_sub T_prev (P T_prev)) <= delta * delta).
    { unfold w_normF in Hstep.
      apply Rle_trans with (sqrt (w_normF_sq W (v_sub T_prev (P T_prev))) * sqrt (w_normF_sq W (v_sub T_prev (P T_prev)))).
      - rewrite sqrt_sqrt by exact Hs. lra.
      - apply Rmult_le_compat; try apply sqrt_pos; exact Hstep. }
    lra.
Qed.

(* Concrete projector instantiation: orthogonal truncation to the first k coords. *)
Definition proj_first_k (k n : nat) (x : list R) : list R :=
  firstn k x ++ repeat 0 (n - k).

Lemma v_sub_app :
  ∀ a1 a2 b1 b2,
    length a1 = length b1 →
    v_sub (a1 ++ a2) (b1 ++ b2) = v_sub a1 b1 ++ v_sub a2 b2.
Proof.
  induction a1 as [|x xs IH]; intros a2 [|y ys] b2 H; simpl in *; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

Lemma firstn_v_sub :
  ∀ k a b,
    firstn k (v_sub a b) = v_sub (firstn k a) (firstn k b).
Proof.
  induction k as [|k' IH]; intros [|x xs] [|y ys]; simpl; try reflexivity.
  f_equal. apply IH.
Qed.

Lemma v_sub_repeat_zero :
  ∀ m, v_sub (repeat 0 m) (repeat 0 m) = repeat 0 m.
Proof.
  induction m as [|m' IH]; simpl; [reflexivity|].
  rewrite Rminus_diag. f_equal. exact IH.
Qed.

Lemma v_inner_app :
  ∀ a1 a2 b1 b2,
    length a1 = length b1 →
    v_inner (a1 ++ a2) (b1 ++ b2) = v_inner a1 b1 + v_inner a2 b2.
Proof.
  induction a1 as [|x xs IH]; intros a2 [|y ys] b2 H; simpl in *; try lia; [ring|].
  rewrite (IH a2 ys b2 ltac:(lia)). ring.
Qed.

Lemma v_inner_repeat_0_l : ∀ m y, v_inner (repeat 0 m) y = 0.
Proof.
  induction m as [|m' IH]; intros [|yh ys]; simpl; try reflexivity.
  rewrite IH. ring.
Qed.

Lemma v_inner_repeat_0_r : ∀ x m, v_inner x (repeat 0 m) = 0.
Proof.
  induction x as [|xh xs IH]; intros [|m']; simpl; try reflexivity.
  rewrite IH. ring.
Qed.

Lemma w_inner_app :
  ∀ w1 w2 a1 a2 b1 b2,
    length w1 = length a1 →
    length a1 = length b1 →
    w_inner (w1 ++ w2) (a1 ++ a2) (b1 ++ b2) =
    w_inner w1 a1 b1 + w_inner w2 a2 b2.
Proof.
  induction w1 as [|wh ws IH]; intros w2 [|x xs] a2 [|y ys] b2 H1 H2;
    simpl in *; try lia; [ring|].
  rewrite (IH w2 xs a2 ys b2 ltac:(lia) ltac:(lia)). ring.
Qed.

Lemma w_inner_repeat_0_l : ∀ w m y, w_inner w (repeat 0 m) y = 0.
Proof.
  induction w as [|wh ws IH]; intros [|m'] [|yh ys]; simpl; try reflexivity.
  rewrite IH. ring.
Qed.

Lemma w_inner_repeat_0_r : ∀ w x m, w_inner w x (repeat 0 m) = 0.
Proof.
  induction w as [|wh ws IH]; intros [|xh xs] [|m']; simpl; try reflexivity.
  rewrite IH. ring.
Qed.

(* Non-vacuity witness: proj_first_k satisfies every field of is_orth_projector. *)
Theorem proj_first_k_is_orth_projector :
  ∀ k n, (k <= n)%nat → is_orth_projector (proj_first_k k n) n.
Proof.
  intros k n Hkn. constructor.
  - intros x Hx. unfold proj_first_k.
    rewrite length_app, length_firstn, repeat_length. lia.
  - intros x y Hx Hy. unfold proj_first_k.
    rewrite firstn_v_sub.
    rewrite v_sub_app by (rewrite !length_firstn; lia).
    rewrite v_sub_repeat_zero. reflexivity.
  - intros x Hx. unfold proj_first_k.
    rewrite firstn_app, length_firstn.
    replace (Nat.min k (length x)) with k by lia.
    replace (k - k)%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r, firstn_firstn, Nat.min_id.
    reflexivity.
  - intros x y Hx Hy. unfold proj_first_k.
    replace x with (firstn k x ++ skipn k x) at 2 by (apply firstn_skipn).
    replace y with (firstn k y ++ skipn k y) at 1 by (apply firstn_skipn).
    rewrite !v_inner_app by (rewrite !length_firstn; lia).
    rewrite v_inner_repeat_0_l, v_inner_repeat_0_r. ring.
Qed.

(* Non-vacuity witness: proj_first_k satisfies is_w_orth_projector for any W. *)
Theorem proj_first_k_is_w_orth_projector :
  ∀ W k n, length W = n → (k <= n)%nat → is_w_orth_projector W (proj_first_k k n) n.
Proof.
  intros W k n HW Hkn. constructor.
  - intros x Hx. unfold proj_first_k.
    rewrite length_app, length_firstn, repeat_length. lia.
  - intros x y Hx Hy. unfold proj_first_k.
    rewrite firstn_v_sub.
    rewrite v_sub_app by (rewrite !length_firstn; lia).
    rewrite v_sub_repeat_zero. reflexivity.
  - intros x Hx. unfold proj_first_k.
    rewrite firstn_app, length_firstn.
    replace (Nat.min k (length x)) with k by lia.
    replace (k - k)%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r, firstn_firstn, Nat.min_id.
    reflexivity.
  - intros x y Hx Hy. unfold proj_first_k.
    replace W with (firstn k W ++ skipn k W) by (apply firstn_skipn).
    replace x with (firstn k x ++ skipn k x) at 2 by (apply firstn_skipn).
    replace y with (firstn k y ++ skipn k y) at 1 by (apply firstn_skipn).
    rewrite !w_inner_app by (rewrite !length_firstn; lia).
    rewrite w_inner_repeat_0_l, w_inner_repeat_0_r. ring.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Uniform b-bit Dyadic Core Quantization & Combined Error Bound           *)
(* -------------------------------------------------------------------------- *)

Lemma dyadic_quant_vec_bound :
  ∀ (xs qxs : list R) (step : R),
    0 <= step →
    length xs = length qxs →
    Forall2 (λ x q, Rabs (x - q) <= step / 2) xs qxs →
    normF_sq (v_sub xs qxs) <= INR (length xs) * ((step / 2) * (step / 2)) ∧
    normF (v_sub xs qxs) <= (step / 2) * sqrt (INR (length xs)).
Proof.
  intros xs qxs step Hstep Hlen Hall.
  assert (Hsq : normF_sq (v_sub xs qxs) <= INR (length xs) * ((step / 2) * (step / 2))).
  { unfold normF_sq. induction Hall as [|x q xr qr Hxq Hrest IH]; [simpl; lra|].
    cbn [v_sub v_inner length]. rewrite S_INR.
    assert (He : (x - q) * (x - q) <= (step / 2) * (step / 2)).
    { assert (Habs : Rabs (x - q) * Rabs (x - q) = (x - q) * (x - q)).
      { rewrite <- Rabs_mult. apply Rabs_right, Rle_ge, Rle_0_sqr. }
      rewrite <- Habs.
      apply Rmult_le_compat; try apply Rabs_pos; exact Hxq. }
    simpl in Hlen. inversion Hlen as [Hlen'].
    specialize (IH Hlen'). lra. }
  split; [exact Hsq|].
  unfold normF.
  apply Rle_trans with (sqrt (INR (length xs) * ((step / 2) * (step / 2)))).
  - apply sqrt_le_1_alt. exact Hsq.
  - rewrite sqrt_mult by (try apply pos_INR; nra).
    rewrite sqrt_square by lra.
    lra.
Qed.

Fixpoint sum_R (xs : list R) : R :=
  match xs with
  | [] => 0
  | x :: rest => x + sum_R rest
  end.

(* Explicit matrix-vector contraction and submultiplicativity from Cauchy-Schwarz. *)
Definition mat_vec (M : list (list R)) (v : list R) : list R :=
  map (λ row, v_inner row v) M.

Definition mat_normF_sq (M : list (list R)) : R :=
  sum_R (map normF_sq M).

Definition mat_normF (M : list (list R)) : R :=
  sqrt (mat_normF_sq M).

Lemma mat_vec_normF_le :
  ∀ (M : list (list R)) (v : list R),
    Forall (λ row, length row = length v) M →
    normF (mat_vec M v) <= mat_normF M * normF v.
Proof.
  intros M v Hall.
  unfold normF, mat_normF, mat_vec, mat_normF_sq.
  assert (Hsq : normF_sq (map (λ row, v_inner row v) M)
                <= sum_R (map normF_sq M) * normF_sq v).
  { induction M as [|row rest IH]; simpl; [unfold normF_sq; simpl; lra|].
    inversion Hall as [|? ? Hrow Hrest]; subst.
    specialize (IH Hrest).
    pose proof (cauchy_schwarz_R row v Hrow) as Hcs.
    cbn [normF_sq v_inner].
    unfold normF_sq in Hcs, IH |- *. lra. }
  assert (Hm_nn : 0 <= sum_R (map normF_sq M)).
  { clear -M. induction M as [|r rs IHr]; simpl; [lra|pose proof (normF_sq_nonneg r); lra]. }
  assert (Hv_nn : 0 <= normF_sq v) by apply normF_sq_nonneg.
  rewrite <- sqrt_mult by assumption.
  apply sqrt_le_1_alt. exact Hsq.
Qed.

(* Orthonormal core contraction preserves Frobenius norm identically. *)
Definition is_orthonormal_core (U : list (list R)) (m : nat) : Prop :=
  ∀ v, length v = m → normF (mat_vec U v) = normF v.

(* Multilinear telescoping bound for a d-core TT reconstruction directly wired
   through `dyadic_quant_vec_bound` (and instantiable by `mat_vec_normF_le` /
   `is_orthonormal_core`!). Each entry of `specs` is `(step_k, core_len_k, gain_k)`. *)
Inductive tt_core_quant_chain (n : nat) : list R → list R → list (R * nat * R) → Prop :=
  | ttq_base : ∀ T, length T = n → tt_core_quant_chain n T T []
  | ttq_step : ∀ (T_prev T_cur T_end : list R)
                 (core_k qcore_k : list R) (step_k gain_k : R)
                 (specs : list (R * nat * R)),
      0 <= step_k →
      0 <= gain_k →
      length T_prev = n →
      length T_cur = n →
      length T_end = n →
      length core_k = length qcore_k →
      Forall2 (λ x q, Rabs (x - q) <= step_k / 2) core_k qcore_k →
      normF (v_sub T_prev T_cur) <= gain_k * normF (v_sub core_k qcore_k) →
      tt_core_quant_chain n T_cur T_end specs →
      tt_core_quant_chain n T_prev T_end ((step_k, length core_k, gain_k) :: specs).

Definition core_quant_budget (specs : list (R * nat * R)) : R :=
  sum_R (map (λ '(step_k, len_k, gain_k), gain_k * (step_k / 2) * sqrt (INR len_k)) specs).

Theorem tt_dyadic_core_quantization_bound :
  ∀ (n : nat) (T_orig T_svd T_quant : list R)
    (deltas : list R) (specs : list (R * nat * R)),
    length T_orig = n →
    length T_svd = n →
    length T_quant = n →
    tt_svd_proj_chain n T_orig T_svd deltas →
    tt_core_quant_chain n T_svd T_quant specs →
    normF (v_sub T_orig T_quant) <= sqrt (sum_sq deltas) + core_quant_budget specs.
Proof.
  intros n T_orig T_svd T_quant deltas specs Ho Hs Hq Hsvd Hquant.
  assert (Htel : v_sub T_orig T_quant = v_add (v_sub T_orig T_svd) (v_sub T_svd T_quant))
    by (apply v_sub_add_telescope; lia).
  assert (Hlen : length (v_sub T_orig T_svd) = length (v_sub T_svd T_quant))
    by (rewrite !v_sub_len by lia; lia).
  rewrite Htel.
  eapply Rle_trans; [apply (normF_triangle _ _ Hlen)|].
  apply Rplus_le_compat.
  - exact (proj2 (tt_svd_eckart_young_tail _ _ _ _ Hsvd)).
  - clear -Hquant. induction Hquant as [T HT | Tp Tc Te ck qk stepk gaink sp Hstep Hgain Hlp Hlc Hle Hcl Hq2 Hlip _ IH].
    + unfold core_quant_budget; simpl. rewrite normF_self_zero. lra.
    + unfold core_quant_budget in *; simpl.
      assert (Htel' : v_sub Tp Te = v_add (v_sub Tp Tc) (v_sub Tc Te))
        by (apply v_sub_add_telescope; lia).
      assert (Hlen' : length (v_sub Tp Tc) = length (v_sub Tc Te))
        by (rewrite !v_sub_len by lia; lia).
      rewrite Htel'.
      eapply Rle_trans; [apply (normF_triangle _ _ Hlen')|].
      apply Rplus_le_compat; [|exact IH].
      pose proof (proj2 (dyadic_quant_vec_bound ck qk stepk Hstep Hcl Hq2)) as Hdy.
      eapply Rle_trans; [exact Hlip|].
      replace (gaink * (stepk / 2) * sqrt (INR (length ck)))
        with (gaink * ((stepk / 2) * sqrt (INR (length ck)))) by ring.
      apply Rmult_le_compat_l; [exact Hgain|exact Hdy].
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. Exact Rational 17/20 = 0.85x Anti-Bloat Fallback (C42 / C45)            *)
(* -------------------------------------------------------------------------- *)

(* Exact rational check: 20 * tt_params <= 17 * dense_params (0.85x threshold). *)
Definition passes_anti_bloat_ratio (tt_params dense_params : nat) : bool :=
  Nat.ltb 0 dense_params && Nat.leb (tt_params * 20) (dense_params * 17).

Inductive CodecPayload :=
  | PayloadTT : list R → CodecPayload
  | PayloadDense : list R → CodecPayload.

(* Selects TT representation only when it achieves at least 15% savings. *)
Definition encode_with_fallback (tt_params dense_params : nat) (T_orig T_tt : list R) : CodecPayload :=
  if passes_anti_bloat_ratio tt_params dense_params
  then PayloadTT T_tt
  else PayloadDense T_orig.

Definition decode_payload (p : CodecPayload) : list R :=
  match p with
  | PayloadTT t => t
  | PayloadDense t => t
  end.

(* When the 0.85x ratio fails or dense_params = 0, fallback is exact lossless. *)
Theorem anti_bloat_fallback_exact :
  ∀ (tt_params dense_params : nat) (T_orig T_tt : list R),
    (dense_params = 0%nat ∨ (tt_params * 20 > dense_params * 17)%nat) →
    let p := encode_with_fallback tt_params dense_params T_orig T_tt in
    decode_payload p = T_orig ∧
    normF (v_sub T_orig (decode_payload p)) = 0.
Proof.
  intros tt_params dense_params T_orig T_tt Hfail.
  unfold encode_with_fallback, passes_anti_bloat_ratio.
  assert (Hfalse : (Nat.ltb 0 dense_params && Nat.leb (tt_params * 20) (dense_params * 17)) = false).
  { destruct Hfail as [->|Hgt].
    - reflexivity.
    - destruct (Nat.ltb 0 dense_params); simpl; [|reflexivity].
      apply Nat.leb_gt. lia. }
  rewrite Hfalse. simpl.
  split; [reflexivity|apply normF_self_zero].
Qed.
