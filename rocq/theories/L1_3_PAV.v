(* SPDX-License-Identifier: MIT *)
(* ========================================================================== *)
(* Layer 1 Rocq Proofs: L1_3_PAV                                              *)
(*                                                                            *)
(* Scope:                                                                     *)
(*   - Weighted Pool Adjacent Violators (PAV) stack algorithm                 *)
(*   - Variational inequality, L2 optimality, and firm non-expansiveness      *)
(*                                                                            *)
(* Mathematical attribution:                                                  *)
(*   Proves the classical Pool Adjacent Violators (PAV) isotonic regression   *)
(*   theorem (Barlow et al., 1972) on the closed convex cone                  *)
(*   C = { z in R^n | z_0 <= z_1 <= ... <= z_{n-1} } in weighted L2 norm.     *)
(* ========================================================================== *)

From Stdlib Require Import Utf8 Reals Lra Lia List.
Import ListNotations.
Open Scope R_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Weighted Vector Operations & Monotone Cone                              *)
(* -------------------------------------------------------------------------- *)

Fixpoint w_sum (ws : list R) : R :=
  match ws with
  | [] => 0
  | w :: rest => w + w_sum rest
  end.

Fixpoint w_weighted_sum (xs ws : list R) : R :=
  match xs, ws with
  | x :: xrest, w :: wrest => w * x + w_weighted_sum xrest wrest
  | _, _ => 0
  end.

Fixpoint v_sub (a b : list R) : list R :=
  match a, b with
  | x :: xs, y :: ys => (x - y) :: v_sub xs ys
  | _, _ => []
  end.

Fixpoint w_inner (a b ws : list R) : R :=
  match a, b, ws with
  | x :: xs, y :: ys, w :: wrest => w * x * y + w_inner xs ys wrest
  | _, _, _ => 0
  end.

Definition w_norm2_sq (a ws : list R) : R := w_inner a a ws.
Definition w_norm2 (a ws : list R) : R := sqrt (w_norm2_sq a ws).

Inductive monotone_nondec : list R → Prop :=
  | mono_nil : monotone_nondec []
  | mono_single : ∀ x, monotone_nondec [x]
  | mono_cons : ∀ x y rest,
      x <= y → monotone_nondec (y :: rest) → monotone_nondec (x :: y :: rest).

Lemma monotone_nondec_repeat :
  ∀ (v : R) (n : nat), monotone_nondec (repeat v n).
Proof.
  intros v n. induction n as [|n' IH]; simpl; [constructor|].
  destruct n' as [|n'']; simpl in *; [constructor|].
  constructor; [lra|exact IH].
Qed.

Lemma monotone_nondec_app_connect :
  ∀ a b v1 v2,
    monotone_nondec a →
    monotone_nondec b →
    (∀ x, In x a → x <= v1) →
    (∀ y, In y b → v2 <= y) →
    v1 <= v2 →
    monotone_nondec (a ++ b).
Proof.
  induction a as [|x xs IH]; intros b v1 v2 Ha Hb Hle1 Hle2 H12.
  - simpl. exact Hb.
  - destruct xs as [|x' xs'].
    + simpl. destruct b as [|y ys]; [constructor|].
      constructor; [|exact Hb].
      specialize (Hle1 x (or_introl eq_refl)).
      specialize (Hle2 y (or_introl eq_refl)).
      lra.
    + simpl. inversion Ha as [| |? ? ? Hxx' Htail]; subst.
      constructor; [exact Hxx'|].
      apply (IH b v1 v2 Htail Hb).
      * intros z Hz. apply Hle1. right. exact Hz.
      * exact Hle2.
      * exact H12.
Qed.

Lemma monotone_nondec_head_le_all :
  ∀ x xs,
    monotone_nondec (x :: xs) →
    Forall (λ z, x <= z) xs.
Proof.
  intros x xs. revert x.
  induction xs as [|y ys IH]; intros x H; [constructor|].
  inversion H as [| |? ? ? Hxy Htail]; subst.
  constructor; [exact Hxy|].
  eapply Forall_impl; [|apply (IH y Htail)].
  intros z Hz. lra.
Qed.

Lemma monotone_nondec_app_l :
  ∀ a b, monotone_nondec (a ++ b) → monotone_nondec a.
Proof.
  induction a as [|x xs IH]; intros b H; [constructor|].
  destruct xs as [|x' xs']; [constructor|].
  simpl in H. inversion H; subst.
  constructor; [assumption|]. apply (IH b). assumption.
Qed.

Lemma monotone_nondec_app_r :
  ∀ a b, monotone_nondec (a ++ b) → monotone_nondec b.
Proof.
  induction a as [|x xs IH]; intros b H; simpl in H; [exact H|].
  apply IH. inversion H as [| |? ? ? _ Htail]; subst;
    [destruct xs; simpl in *; [exact mono_nil|discriminate]|exact Htail].
Qed.

Lemma w_sum_pos :
  ∀ ws, ws ≠ [] → Forall (Rlt 0) ws → 0 < w_sum ws.
Proof.
  induction ws as [|w rest IH]; intros Hne Hpos; [contradiction|].
  inversion Hpos; subst. simpl.
  destruct rest as [|w' rest'].
  - simpl. lra.
  - assert (0 < w_sum (w' :: rest')) by (apply IH; [discriminate|assumption]).
    lra.
Qed.

Lemma w_sum_nonneg :
  ∀ ws, Forall (Rlt 0) ws → 0 <= w_sum ws.
Proof.
  intros ws Hpos. induction Hpos; simpl; lra.
Qed.

Lemma w_sum_app :
  ∀ a b, w_sum (a ++ b) = w_sum a + w_sum b.
Proof.
  induction a as [|x xs IH]; intro b; simpl; [lra|rewrite IH; lra].
Qed.

Lemma w_weighted_sum_app :
  ∀ x1 x2 w1 w2,
    length x1 = length w1 →
    w_weighted_sum (x1 ++ x2) (w1 ++ w2) =
    w_weighted_sum x1 w1 + w_weighted_sum x2 w2.
Proof.
  induction x1 as [|x xs IH]; intros x2 [|w ws] w2 Hlen; simpl in *; try lia.
  - lra.
  - inversion Hlen as [Hlen']. rewrite (IH x2 ws w2 Hlen'). lra.
Qed.

Lemma w_inner_app :
  ∀ a1 a2 b1 b2 w1 w2,
    length a1 = length b1 → length b1 = length w1 →
    w_inner (a1 ++ a2) (b1 ++ b2) (w1 ++ w2) =
    w_inner a1 b1 w1 + w_inner a2 b2 w2.
Proof.
  induction a1 as [|x xs IH]; intros a2 [|y ys] b2 [|w ws] w2 H1 H2; simpl in *; try lia.
  - lra.
  - inversion H1; inversion H2. rewrite (IH a2 ys b2 ws w2 ltac:(assumption) ltac:(assumption)). lra.
Qed.

Lemma v_sub_app :
  ∀ a1 a2 b1 b2,
    length a1 = length b1 →
    v_sub (a1 ++ a2) (b1 ++ b2) = v_sub a1 b1 ++ v_sub a2 b2.
Proof.
  induction a1 as [|x xs IH]; intros a2 [|y ys] b2 Hlen; simpl in *; try lia.
  - reflexivity.
  - inversion Hlen as [Hlen']. f_equal. apply IH. assumption.
Qed.

Lemma v_sub_length :
  ∀ a b, length a = length b → length (v_sub a b) = length a.
Proof.
  induction a as [|x xs IH]; intros [|y ys] Hlen; simpl in *; try lia.
  inversion Hlen as [Hlen']. f_equal. apply IH. assumption.
Qed.

Lemma w_inner_comm :
  ∀ a b ws, w_inner a b ws = w_inner b a ws.
Proof.
  induction a as [|x xs IH]; intros [|y ys] [|w ws]; simpl; try lra.
  rewrite IH. ring.
Qed.

Lemma w_norm2_sq_nonneg :
  ∀ a ws, Forall (Rlt 0) ws → 0 <= w_norm2_sq a ws.
Proof.
  unfold w_norm2_sq.
  induction a as [|x xs IH]; intros [|w ws] Hw; simpl; try lra.
  inversion Hw; subst.
  specialize (IH ws ltac:(assumption)). nra.
Qed.

(* Pythagorean / variational identity for weighted L2 norm:
   ||x - y||^2 = ||p - y||^2 + ||x - p||^2 + 2 <x - p, p - y>_w. *)
Lemma w_norm2_sq_pythagoras :
  ∀ x p y ws,
    length x = length p →
    length p = length y →
    length y = length ws →
    w_norm2_sq (v_sub x y) ws =
    w_norm2_sq (v_sub p y) ws + w_norm2_sq (v_sub x p) ws
    - 2 * w_inner (v_sub x p) (v_sub y p) ws.
Proof.
  unfold w_norm2_sq.
  induction x as [|xi xs IH]; intros [|pi ps] [|yi ys] [|wi ws] H1 H2 H3;
    simpl in *; try lia.
  - ring.
  - inversion H1; inversion H2; inversion H3.
    rewrite (IH ps ys ws ltac:(assumption) ltac:(assumption) ltac:(assumption)).
    ring.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Weighted Deviation & Abel Summation-by-Parts Lemma                      *)
(* -------------------------------------------------------------------------- *)

Definition w_dev (xs ws : list R) (v : R) : R :=
  w_weighted_sum xs ws - v * w_sum ws.

Lemma w_dev_app :
  ∀ x1 x2 w1 w2 v,
    length x1 = length w1 →
    w_dev (x1 ++ x2) (w1 ++ w2) v = w_dev x1 w1 v + w_dev x2 w2 v.
Proof.
  intros x1 x2 w1 w2 v Hlen. unfold w_dev.
  rewrite (w_weighted_sum_app x1 x2 w1 w2 Hlen), w_sum_app. lra.
Qed.

Definition prefix_dev_nonneg (xs ws : list R) (v : R) : Prop :=
  ∀ k : nat, w_dev (firstn k xs) (firstn k ws) v >= 0.

(* Clean suffix-sum form of Abel summation:
   If every suffix (skipn k) has weighted deviation <= 0 and y is non-decreasing,
   then sum w_j (x_j - v)(y_j - base) <= 0 for any base <= y_0! *)
Lemma abel_suffix_le_0 :
  ∀ (xs ys ws : list R) (v base : R),
    length xs = length ys →
    length ys = length ws →
    monotone_nondec ys →
    (∀ z, In z ys → base <= z) →
    (∀ k : nat, w_dev (skipn k xs) (skipn k ws) v <= 0) →
    w_inner (v_sub xs (repeat v (length xs))) (v_sub ys (repeat base (length ys))) ws <= 0.
Proof.
  induction xs as [|x xs' IH]; intros [|y ys'] [|w ws'] v base H1 H2 Hm Hb Hs;
    simpl in *; try lia.
  - lra.
  - inversion H1 as [H1']; inversion H2 as [H2'].
    assert (Hby : base <= y) by (apply Hb; left; reflexivity).
    assert (Hfull : w_dev (x :: xs') (w :: ws') v <= 0) by (exact (Hs O)).
    simpl in Hfull. unfold w_dev in Hfull. simpl in Hfull.
    assert (Htail_mono : monotone_nondec ys') by (inversion Hm; [constructor|assumption]).
    assert (Htail_ge_y : ∀ z, In z ys' → y <= z).
    { intros z Hz. pose proof (monotone_nondec_head_le_all y ys' Hm) as HF.
      rewrite Forall_forall in HF. exact (HF z Hz). }
    assert (Htail_suf : ∀ k : nat, w_dev (skipn k xs') (skipn k ws') v <= 0).
    { intro k. exact (Hs (S k)). }
    specialize (IH ys' ws' v y H1' H2' Htail_mono Htail_ge_y Htail_suf).
    assert (Hshift : w_inner (v_sub xs' (repeat v (length xs')))
                             (v_sub ys' (repeat base (length ys'))) ws'
                     = w_inner (v_sub xs' (repeat v (length xs')))
                               (v_sub ys' (repeat y (length ys'))) ws'
                       + (y - base) * w_dev xs' ws' v).
    { clear -H1' H2'. revert ys' ws' H1' H2'.
      induction xs' as [|a as' IHa]; intros [|b bs'] [|cw cws'] Ha1 Ha2;
        simpl in *; try lia.
      - unfold w_dev. simpl. ring.
      - inversion Ha1 as [Ha1']; inversion Ha2 as [Ha2'].
        specialize (IHa bs' cws' Ha1' Ha2').
        rewrite Ha1' in IHa |- *.
        unfold w_dev in IHa |- *. simpl in IHa |- *. lra. }
    rewrite <- H1' in Hshift.
    rewrite Hshift.
    assert (Hwx : w * (x - v) * (y - base) = (y - base) * (w * x - v * w)) by ring.
    rewrite Hwx.
    assert (Htot : (y - base) * (w * x - v * w) + (y - base) * w_dev xs' ws' v
                   = (y - base) * (w * x - v * w + w_dev xs' ws' v)) by ring.
    assert (Hneg : w * x - v * w + w_dev xs' ws' v <= 0).
    { unfold w_dev in Hfull |- *. lra. }
    assert (Hprod : (y - base) * (w * x - v * w + w_dev xs' ws' v) <= 0).
    { apply Ropp_le_cancel. rewrite Ropp_0.
      replace (- ((y - base) * (w * x - v * w + w_dev xs' ws' v)))
        with ((y - base) * (- (w * x - v * w + w_dev xs' ws' v))) by ring.
      apply Rmult_le_pos; lra. }
    rewrite <- Htot in Hprod.
    rewrite <- H1' in IH.
    lra.
Qed.

Lemma abel_block_variational :
  ∀ (xs ys ws : list R) (v : R),
    length xs = length ys →
    length ys = length ws →
    monotone_nondec ys →
    w_dev xs ws v = 0 →
    prefix_dev_nonneg xs ws v →
    w_inner (v_sub xs (repeat v (length xs))) (v_sub ys (repeat v (length ys))) ws <= 0.
Proof.
  intros xs ys ws v Hxy Hyw Hmono Hfull Hpref.
  destruct ys as [|y0 ys'].
  - destruct xs; [simpl; lra|simpl in Hxy; lia].
  - assert (Hshift : w_inner (v_sub xs (repeat v (length xs)))
                             (v_sub (y0 :: ys') (repeat v (length (y0 :: ys')))) ws
                     = w_inner (v_sub xs (repeat v (length xs)))
                               (v_sub (y0 :: ys') (repeat y0 (length (y0 :: ys')))) ws
                       + (y0 - v) * w_dev xs ws v).
    { clear -Hxy Hyw.
      assert (Hgen : ∀ (a b c : list R) (base1 base2 : R),
        length a = length b → length b = length c →
        w_inner (v_sub a (repeat v (length a))) (v_sub b (repeat base1 (length b))) c =
        w_inner (v_sub a (repeat v (length a))) (v_sub b (repeat base2 (length b))) c
        + (base2 - base1) * w_dev a c v).
      { induction a as [|aa as' IHa]; intros [|bb bs'] [|cc cs'] b1 b2 Ha Hb;
          simpl in *; try lia.
        - unfold w_dev. simpl. ring.
        - inversion Ha as [Ha']; inversion Hb as [Hb'].
          specialize (IHa bs' cs' b1 b2 Ha' Hb').
          rewrite Ha' in IHa |- *.
          unfold w_dev in IHa |- *. simpl in IHa |- *. lra. }
      apply Hgen; assumption. }
    rewrite Hshift, Hfull, Rmult_0_r, Rplus_0_r.
    apply abel_suffix_le_0; try assumption.
    + intros z [<-|Hz]; [lra|].
      pose proof (monotone_nondec_head_le_all y0 ys' Hmono) as HF.
      rewrite Forall_forall in HF. exact (HF z Hz).
    + intro k.
      assert (Hsplit : w_dev xs ws v = w_dev (firstn k xs) (firstn k ws) v
                                       + w_dev (skipn k xs) (skipn k ws) v).
      { rewrite <- (firstn_skipn k xs) at 1.
        rewrite <- (firstn_skipn k ws) at 1.
        apply w_dev_app. rewrite !length_firstn. lia. }
      specialize (Hpref k). lra.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. PAV Block Representation & Merge Invariant                              *)
(* -------------------------------------------------------------------------- *)

Record pav_block := mkBlock {
  blk_xs : list R;
  blk_ws : list R;
}.

Definition blk_wtot (b : pav_block) : R := w_sum (blk_ws b).
Definition blk_wsum (b : pav_block) : R := w_weighted_sum (blk_xs b) (blk_ws b).
Definition blk_val (b : pav_block) : R := blk_wsum b / blk_wtot b.

Definition block_ok (b : pav_block) : Prop :=
  blk_xs b ≠ [] ∧
  length (blk_xs b) = length (blk_ws b) ∧
  Forall (Rlt 0) (blk_ws b) ∧
  prefix_dev_nonneg (blk_xs b) (blk_ws b) (blk_val b).

Definition merge_block (a b : pav_block) : pav_block :=
  mkBlock (blk_xs a ++ blk_xs b) (blk_ws a ++ blk_ws b).

Lemma w_dev_full_zero :
  ∀ b, blk_wtot b ≠ 0 → w_dev (blk_xs b) (blk_ws b) (blk_val b) = 0.
Proof.
  intros b Hne. unfold w_dev, blk_val, blk_wsum, blk_wtot. field. exact Hne.
Qed.

Lemma merge_block_val_bounds :
  ∀ a b,
    block_ok a → block_ok b →
    blk_val b <= blk_val a →
    blk_val b <= blk_val (merge_block a b) ∧
    blk_val (merge_block a b) <= blk_val a.
Proof.
  intros a b [Hnea [Hla [Hpa _]]] [Hneb [Hlb [Hpb _]]] Hle.
  assert (Hwa : 0 < blk_wtot a) by (apply w_sum_pos; [intro H; apply Hnea; apply length_zero_iff_nil; rewrite Hla, H; reflexivity|exact Hpa]).
  assert (Hwb : 0 < blk_wtot b) by (apply w_sum_pos; [intro H; apply Hneb; apply length_zero_iff_nil; rewrite Hlb, H; reflexivity|exact Hpb]).
  unfold blk_val, merge_block, blk_wsum, blk_wtot in *. simpl.
  rewrite (w_weighted_sum_app _ _ _ _ Hla), w_sum_app.
  set (sa := w_weighted_sum (blk_xs a) (blk_ws a)) in *.
  set (sb := w_weighted_sum (blk_xs b) (blk_ws b)) in *.
  set (wa := w_sum (blk_ws a)) in *.
  set (wb := w_sum (blk_ws b)) in *.
  split.
  - apply Rmult_le_reg_r with (wa + wb); [lra|].
    assert (H1 : (sa + sb) / (wa + wb) * (wa + wb) = sa + sb) by (field; lra).
    assert (H2 : sb / wb * (wa + wb) = sb / wb * wa + sb) by (field; lra).
    assert (Hsa_eq : sa / wa * wa = sa) by (field; lra).
    assert (Hsb : sb / wb * wa <= sa).
    { rewrite <- Hsa_eq. apply Rmult_le_compat_r; lra. }
    lra.
  - apply Rmult_le_reg_r with (wa + wb); [lra|].
    assert (H1 : (sa + sb) / (wa + wb) * (wa + wb) = sa + sb) by (field; lra).
    assert (H2 : sa / wa * (wa + wb) = sa + sa / wa * wb) by (field; lra).
    assert (Hsb_eq : sb / wb * wb = sb) by (field; lra).
    assert (Hsa : sb <= sa / wa * wb).
    { rewrite <- Hsb_eq. apply Rmult_le_compat_r; lra. }
    lra.
Qed.

Lemma forall_firstn_R :
  ∀ (P : R → Prop) k (l : list R), Forall P l → Forall P (firstn k l).
Proof.
  intros P k l H. revert k. induction H; intros [|k']; simpl; constructor; try assumption; auto.
Qed.

Lemma forall_skipn_R :
  ∀ (P : R → Prop) k (l : list R), Forall P l → Forall P (skipn k l).
Proof.
  intros P k l H. revert k. induction H; intros [|k']; simpl; try constructor; try assumption; auto.
Qed.

Lemma merge_block_ok :
  ∀ a b,
    block_ok a → block_ok b →
    blk_val b <= blk_val a →
    block_ok (merge_block a b).
Proof.
  intros a b Ha Hb Hle.
  pose proof (merge_block_val_bounds a b Ha Hb Hle) as [Hlo Hhi].
  destruct Ha as [Hnea [Hla [Hpa Hda]]].
  destruct Hb as [Hneb [Hlb [Hpb Hdb]]].
  assert (Hwa : 0 < blk_wtot a) by (apply w_sum_pos; [intro H; apply Hnea; apply length_zero_iff_nil; rewrite Hla, H; reflexivity|exact Hpa]).
  assert (Hwb : 0 < blk_wtot b) by (apply w_sum_pos; [intro H; apply Hneb; apply length_zero_iff_nil; rewrite Hlb, H; reflexivity|exact Hpb]).
  set (v := blk_val (merge_block a b)) in *.
  set (va := blk_val a) in *.
  set (vb := blk_val b) in *.
  split; [simpl; intro H; apply app_eq_nil in H; tauto|].
  split; [simpl; rewrite !length_app, Hla, Hlb; reflexivity|].
  split; [simpl; apply Forall_app; split; assumption|].
  intro k. simpl.
  set (na := length (blk_xs a)).
  destruct (Nat.le_gt_cases k na) as [Hk|Hk].
  - rewrite firstn_app, firstn_app.
    replace (k - na)%nat with O by lia.
    replace (k - length (blk_xs a))%nat with O by lia.
    replace (k - length (blk_ws a))%nat with O by lia.
    simpl. rewrite !app_nil_r.
    specialize (Hda k).
    fold va in Hda. fold v.
    unfold w_dev in *.
    assert (Hwk : 0 <= w_sum (firstn k (blk_ws a))).
    { apply w_sum_nonneg. apply forall_firstn_R. exact Hpa. }
    assert (Hpos_d : 0 <= (va - v) * w_sum (firstn k (blk_ws a))).
    { apply Rmult_le_pos; lra. }
    assert (Hdist : (va - v) * w_sum (firstn k (blk_ws a))
                    = va * w_sum (firstn k (blk_ws a)) - v * w_sum (firstn k (blk_ws a))) by ring.
    lra.
  - rewrite firstn_app, firstn_app.
    replace (firstn k (blk_xs a)) with (blk_xs a) by (symmetry; apply firstn_all2; lia).
    replace (firstn k (blk_ws a)) with (blk_ws a) by (symmetry; apply firstn_all2; lia).
    replace (k - length (blk_xs a))%nat with (k - na)%nat by lia.
    replace (k - length (blk_ws a))%nat with (k - na)%nat by lia.
    rewrite (w_dev_app _ _ _ _ v Hla).
    assert (Hsum_ab : w_dev (blk_xs a) (blk_ws a) v + w_dev (blk_xs b) (blk_ws b) v = 0).
    { rewrite <- (w_dev_app _ _ _ _ v Hla).
      exact (w_dev_full_zero (merge_block a b) ltac:(unfold blk_wtot in *; simpl; rewrite w_sum_app; lra)). }
    assert (Hdev_b_part : w_dev (firstn (k - na) (blk_xs b)) (firstn (k - na) (blk_ws b)) v
                          = w_dev (firstn (k - na) (blk_xs b)) (firstn (k - na) (blk_ws b)) vb
                            + (vb - v) * w_sum (firstn (k - na) (blk_ws b))).
    { unfold w_dev. ring. }
    assert (Hdev_b_full : w_dev (blk_xs b) (blk_ws b) v = (vb - v) * blk_wtot b).
    { unfold w_dev, vb, blk_val, blk_wsum, blk_wtot in *. field; lra. }
    assert (Hwk_le : w_sum (firstn (k - na) (blk_ws b)) <= blk_wtot b).
    { unfold blk_wtot.
      rewrite <- (firstn_skipn (k - na) (blk_ws b)) at 2.
      rewrite w_sum_app.
      assert (0 <= w_sum (skipn (k - na) (blk_ws b))).
      { apply w_sum_nonneg. apply forall_skipn_R. exact Hpb. }
      lra. }
    specialize (Hdb (k - na)%nat).
    assert (Hpos_b : 0 <= (v - vb) * (blk_wtot b - w_sum (firstn (k - na) (blk_ws b)))).
    { apply Rmult_le_pos; lra. }
    assert (Halg : (v - vb) * (blk_wtot b - w_sum (firstn (k - na) (blk_ws b)))
                   = - (vb - v) * blk_wtot b + (vb - v) * w_sum (firstn (k - na) (blk_ws b))) by ring.
    lra.
Qed.

Lemma singleton_block_ok :
  ∀ x w, 0 < w → block_ok (mkBlock [x] [w]).
Proof.
  intros x w Hw.
  repeat split; try discriminate; try reflexivity.
  - constructor; [exact Hw|constructor].
  - intro k. destruct k as [|k']; simpl.
    + unfold w_dev. simpl. lra.
    + unfold w_dev, blk_val, blk_wsum, blk_wtot.
      rewrite !firstn_nil. cbn. rewrite !Rplus_0_r.
      field_simplify; lra.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. Stack-Based PAV Algorithm                                               *)
(* -------------------------------------------------------------------------- *)

(* Stack is stored top-first (most recent block at the head), strictly increasing
   mean from bottom to top. *)
Fixpoint pav_stack_ok (st : list pav_block) : Prop :=
  match st with
  | [] => True
  | b :: rest =>
    block_ok b ∧
    pav_stack_ok rest ∧
    match rest with
    | [] => True
    | prev :: _ => blk_val prev < blk_val b
    end
  end.

Fixpoint pav_collapse (top : pav_block) (rest : list pav_block) : list pav_block :=
  match rest with
  | [] => [top]
  | prev :: rest' =>
    if Rle_dec (blk_val top) (blk_val prev)
    then pav_collapse (merge_block prev top) rest'
    else top :: prev :: rest'
  end.

Fixpoint pav_run (xs ws : list R) (st : list pav_block) : list pav_block :=
  match xs, ws with
  | x :: xrest, w :: wrest =>
    pav_run xrest wrest (pav_collapse (mkBlock [x] [w]) st)
  | _, _ => st
  end.

Fixpoint blocks_xs (bs : list pav_block) : list R :=
  match bs with
  | [] => []
  | b :: rest => blk_xs b ++ blocks_xs rest
  end.

Fixpoint blocks_ws (bs : list pav_block) : list R :=
  match bs with
  | [] => []
  | b :: rest => blk_ws b ++ blocks_ws rest
  end.

Fixpoint blocks_expand (bs : list pav_block) : list R :=
  match bs with
  | [] => []
  | b :: rest => repeat (blk_val b) (length (blk_xs b)) ++ blocks_expand rest
  end.

Definition pav_blocks (xs ws : list R) : list pav_block :=
  rev (pav_run xs ws []).

Definition pav (xs ws : list R) : list R :=
  blocks_expand (pav_blocks xs ws).

Lemma blocks_xs_app :
  ∀ a b, blocks_xs (a ++ b) = blocks_xs a ++ blocks_xs b.
Proof.
  induction a as [|x xs IH]; intro b; simpl; [reflexivity|rewrite IH, app_assoc; reflexivity].
Qed.

Lemma blocks_ws_app :
  ∀ a b, blocks_ws (a ++ b) = blocks_ws a ++ blocks_ws b.
Proof.
  induction a as [|x xs IH]; intro b; simpl; [reflexivity|rewrite IH, app_assoc; reflexivity].
Qed.

Lemma blocks_expand_length :
  ∀ bs, length (blocks_expand bs) = length (blocks_xs bs).
Proof.
  induction bs as [|b rest IH]; simpl; [reflexivity|].
  rewrite !length_app, repeat_length, IH. reflexivity.
Qed.

Lemma pav_collapse_ok :
  ∀ rest top,
    block_ok top →
    pav_stack_ok rest →
    pav_stack_ok (pav_collapse top rest).
Proof.
  induction rest as [|prev rest' IH]; intros top Htop Hst; simpl.
  - split; [exact Htop | split; exact I].
  - destruct Hst as [Hprev [Hrest' Hprev_lt]].
    destruct (Rle_dec (blk_val top) (blk_val prev)) as [Hle|Hgt].
    + apply IH; [apply merge_block_ok; assumption|exact Hrest'].
    + simpl. split; [exact Htop | split; [split; [exact Hprev | split; [exact Hrest' | exact Hprev_lt]]|lra]].
Qed.

Lemma pav_collapse_xs_ws :
  ∀ rest top,
    blocks_xs (rev (pav_collapse top rest)) = blocks_xs (rev rest) ++ blk_xs top ∧
    blocks_ws (rev (pav_collapse top rest)) = blocks_ws (rev rest) ++ blk_ws top.
Proof.
  induction rest as [|prev rest' IH]; intros top; simpl.
  - split; rewrite app_nil_r; reflexivity.
  - destruct (Rle_dec (blk_val top) (blk_val prev)).
    + destruct (IH (merge_block prev top)) as [Hx Hw].
      split.
      * rewrite Hx. simpl. rewrite blocks_xs_app. simpl.
        rewrite app_nil_r, app_assoc. reflexivity.
      * rewrite Hw. simpl. rewrite blocks_ws_app. simpl.
        rewrite app_nil_r, app_assoc. reflexivity.
    + simpl. rewrite !blocks_xs_app, !blocks_ws_app. simpl.
      split; rewrite !app_nil_r; reflexivity.
Qed.

Lemma pav_run_ok :
  ∀ xs ws st,
    length xs = length ws →
    Forall (Rlt 0) ws →
    pav_stack_ok st →
    pav_stack_ok (pav_run xs ws st).
Proof.
  induction xs as [|x xrest IH]; intros [|w wrest] st Hlen Hpos Hst; simpl in *; try lia; try exact Hst.
  inversion Hpos; subst. inversion Hlen.
  apply IH; [assumption|assumption|].
  apply pav_collapse_ok; [apply singleton_block_ok; assumption|exact Hst].
Qed.

Lemma pav_run_xs_ws :
  ∀ xs ws st,
    length xs = length ws →
    blocks_xs (rev (pav_run xs ws st)) = blocks_xs (rev st) ++ xs ∧
    blocks_ws (rev (pav_run xs ws st)) = blocks_ws (rev st) ++ ws.
Proof.
  induction xs as [|x xrest IH]; intros [|w wrest] st Hlen; simpl in *; try lia.
  - split; rewrite app_nil_r; reflexivity.
  - inversion Hlen as [Hlen'].
    destruct (IH wrest (pav_collapse (mkBlock [x] [w]) st) Hlen') as [Hx Hw].
    destruct (pav_collapse_xs_ws st (mkBlock [x] [w])) as [Cxs Cws].
    split.
    + rewrite Hx, Cxs. simpl. rewrite <- app_assoc. reflexivity.
    + rewrite Hw, Cws. simpl. rewrite <- app_assoc. reflexivity.
Qed.

(* Convert top-first stack invariant to bottom-to-top ascending invariant. *)
Fixpoint blocks_inc (bs : list pav_block) : Prop :=
  match bs with
  | [] => True
  | b :: rest =>
    block_ok b ∧
    blocks_inc rest ∧
    match rest with
    | [] => True
    | nxt :: _ => blk_val b < blk_val nxt
    end
  end.

Lemma blocks_inc_snoc :
  ∀ bs b,
    blocks_inc bs →
    block_ok b →
    (∀ prev, last bs (mkBlock [] []) = prev → bs ≠ [] → blk_val prev < blk_val b) →
    blocks_inc (bs ++ [b]).
Proof.
  induction bs as [|a rest IH]; intros b Hinc Hb Hlast; simpl.
  - split; [exact Hb | split; exact I].
  - destruct Hinc as [Ha [Hrest Hpair]].
    destruct rest as [|a' rest'].
    + simpl in *.
      split; [exact Ha | split; [split; [exact Hb | split; exact I] | apply (Hlast a); [reflexivity|discriminate]]].
    + simpl. split; [exact Ha | split; [|exact Hpair]].
      apply IH; try assumption.
      intros prev Hp _. apply (Hlast prev); [exact Hp|discriminate].
Qed.

Lemma pav_stack_ok_to_blocks_inc :
  ∀ st, pav_stack_ok st → blocks_inc (rev st).
Proof.
  induction st as [|b rest IH]; intro H; simpl; [exact I|].
  destruct H as [Hb [Hrest Hlt]].
  apply blocks_inc_snoc; [apply IH; exact Hrest|exact Hb|].
  intros prev Hp Hne.
  destruct rest as [|p rest']; [simpl in Hne; contradiction|].
  simpl in Hp. rewrite last_last in Hp. subst prev. exact Hlt.
Qed.

Lemma blocks_inc_first_le_all :
  ∀ b rest,
    blocks_inc (b :: rest) →
    ∀ c, In c rest → blk_val b < blk_val c.
Proof.
  intros b rest. revert b.
  induction rest as [|a rest' IH]; intros b Hinc c Hc; [contradiction|].
  destruct Hinc as [_ [Hrest Hlt]].
  destruct Hc as [<-|Hc']; [exact Hlt|].
  eapply Rlt_trans; [exact Hlt|].
  apply (IH a Hrest c Hc').
Qed.

Lemma blocks_expand_monotone :
  ∀ bs, blocks_inc bs → monotone_nondec (blocks_expand bs).
Proof.
  induction bs as [|b rest IH]; intro Hinc; simpl; [constructor|].
  destruct Hinc as [Hb [Hrest Hlt]].
  apply monotone_nondec_app_connect with (v1 := blk_val b) (v2 := blk_val b).
  - apply monotone_nondec_repeat.
  - apply IH. exact Hrest.
  - intros x Hx. apply repeat_spec in Hx. lra.
  - intros y Hy.
    destruct rest as [|nxt rest']; [simpl in Hy; contradiction|].
    assert (Hall : ∀ c, In c (nxt :: rest') → blk_val b < blk_val c).
    { intros c Hc. apply (blocks_inc_first_le_all b (nxt :: rest'));
        [split; [exact Hb | split; [exact Hrest | exact Hlt]]|exact Hc]. }
    assert (Hmem : ∃ c, In c (nxt :: rest') ∧ y = blk_val c).
    { clear -Hy. induction (nxt :: rest') as [|h t IHt]; [contradiction|].
      simpl in Hy. apply in_app_or in Hy as [Hh|Ht].
      - exists h. split; [left; reflexivity|apply repeat_spec in Hh; exact Hh].
      - destruct (IHt Ht) as [c [Hct ->]]. exists c. split; [right; exact Hct|reflexivity]. }
    destruct Hmem as [c [Hc ->]].
    specialize (Hall c Hc). lra.
  - lra.
Qed.

Lemma pav_collapse_range :
  ∀ rest top lo hi,
    Forall (λ x, lo <= x <= hi) (blk_xs top) →
    Forall (λ b, Forall (λ x, lo <= x <= hi) (blk_xs b)) rest →
    Forall (λ b, Forall (λ x, lo <= x <= hi) (blk_xs b)) (pav_collapse top rest).
Proof.
  induction rest as [|prev rest' IH]; intros top lo hi Ht Hr; simpl.
  - constructor; [exact Ht|constructor].
  - inversion Hr as [|? ? Hp Hr']; subst.
    destruct (Rle_dec (blk_val top) (blk_val prev)).
    + apply IH; [simpl; apply Forall_app; split; assumption|exact Hr'].
    + constructor; [exact Ht|constructor; assumption].
Qed.

Lemma pav_run_range :
  ∀ xs ws st lo hi,
    Forall (λ x, lo <= x <= hi) xs →
    Forall (λ b, Forall (λ x, lo <= x <= hi) (blk_xs b)) st →
    Forall (λ b, Forall (λ x, lo <= x <= hi) (blk_xs b)) (pav_run xs ws st).
Proof.
  induction xs as [|x xrest IH]; intros [|w wrest] st lo hi Hx Hst; simpl; try exact Hst.
  inversion Hx as [|? ? Hxh Hxt]; subst.
  apply IH; [exact Hxt|].
  apply pav_collapse_range; [constructor; [exact Hxh|constructor]|exact Hst].
Qed.

Lemma block_val_in_range :
  ∀ b lo hi,
    block_ok b →
    Forall (λ x, lo <= x <= hi) (blk_xs b) →
    lo <= blk_val b <= hi.
Proof.
  intros b lo hi [Hne [Hlen [Hpos _]]] Hr.
  assert (Hw : 0 < blk_wtot b).
  { apply w_sum_pos; [intro H; apply Hne; apply length_zero_iff_nil; rewrite Hlen, H; reflexivity|exact Hpos]. }
  assert (Hbnd : ∀ xs ws,
    length xs = length ws →
    Forall (Rlt 0) ws →
    Forall (λ x, lo <= x <= hi) xs →
    lo * w_sum ws <= w_weighted_sum xs ws <= hi * w_sum ws).
  { induction xs as [|x xs' IH]; intros [|w ws'] Hl Hp Hrx; simpl in *; try lia.
    - lra.
    - inversion Hp; inversion Hrx; subst.
      specialize (IH ws' ltac:(lia) ltac:(assumption) ltac:(assumption)).
      split; nra. }
  specialize (Hbnd (blk_xs b) (blk_ws b) Hlen Hpos Hr).
  unfold blk_val, blk_wsum, blk_wtot in *.
  split.
  - apply Rmult_le_reg_r with (w_sum (blk_ws b)); [exact Hw|].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
  - apply Rmult_le_reg_r with (w_sum (blk_ws b)); [exact Hw|].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. Headline Theorems (Zero Admitted)                                       *)
(* -------------------------------------------------------------------------- *)

(* Output length matches input length for matched weight vectors. *)
Theorem pav_length :
  ∀ xs ws,
    length xs = length ws →
    length (pav xs ws) = length xs.
Proof.
  intros xs ws Hlen. unfold pav, pav_blocks.
  rewrite blocks_expand_length.
  destruct (pav_run_xs_ws xs ws [] Hlen) as [Hx _].
  rewrite Hx. reflexivity.
Qed.

(* PAV output lies inside the monotone non-decreasing cone for positive w. *)
Theorem pav_in_monotone_cone :
  ∀ xs ws,
    length xs = length ws →
    Forall (Rlt 0) ws →
    monotone_nondec (pav xs ws).
Proof.
  intros xs ws Hlen Hpos. unfold pav, pav_blocks.
  apply blocks_expand_monotone.
  apply pav_stack_ok_to_blocks_inc.
  apply pav_run_ok; [exact Hlen|exact Hpos|exact I].
Qed.

(* Weighted block averages preserve any box interval [lo, hi] on inputs. *)
Theorem pav_preserves_range_clamp :
  ∀ xs ws lo hi,
    length xs = length ws →
    Forall (Rlt 0) ws →
    Forall (λ x, lo <= x <= hi) xs →
    Forall (λ v, lo <= v <= hi) (pav xs ws).
Proof.
  intros xs ws lo hi Hlen Hpos Hr.
  unfold pav, pav_blocks.
  assert (Hinc : blocks_inc (rev (pav_run xs ws []))).
  { apply pav_stack_ok_to_blocks_inc, pav_run_ok; [exact Hlen|exact Hpos|exact I]. }
  assert (Hbr : Forall (λ b, Forall (λ x, lo <= x <= hi) (blk_xs b))
                       (rev (pav_run xs ws []))).
  { apply Forall_rev. apply pav_run_range; [exact Hr|constructor]. }
  clear -Hinc Hbr.
  induction (rev (pav_run xs ws [])) as [|b rest IH]; simpl; [constructor|].
  destruct Hinc as [Hb [Hrest _]].
  inversion Hbr as [|? ? Hbx Hbr']; subst.
  apply Forall_app; split.
  - pose proof (block_val_in_range b lo hi Hb Hbx) as Hvb.
    apply Forall_forall. intros v Hv. apply repeat_spec in Hv. subst. exact Hvb.
  - apply IH; assumption.
Qed.

(* First-order optimality (variational inequality) for projection onto cone C. *)
Theorem pav_variational_inequality :
  ∀ xs ys ws,
    length xs = length ws →
    length ys = length xs →
    Forall (Rlt 0) ws →
    monotone_nondec ys →
    w_inner (v_sub xs (pav xs ws)) (v_sub ys (pav xs ws)) ws <= 0.
Proof.
  intros xs ys ws Hlen Hylen Hpos Hmono.
  unfold pav, pav_blocks.
  set (bs := rev (pav_run xs ws [])).
  assert (Hinc : blocks_inc bs).
  { apply pav_stack_ok_to_blocks_inc, pav_run_ok; [exact Hlen|exact Hpos|exact I]. }
  destruct (pav_run_xs_ws xs ws [] Hlen) as [Hxs Hws].
  simpl in Hxs, Hws.
  replace xs with (blocks_xs bs) by exact Hxs.
  replace ws with (blocks_ws bs) by exact Hws.
  assert (Hys_len : length ys = length (blocks_xs bs)) by (rewrite Hylen; exact (f_equal (@length R) (eq_sym Hxs))).
  clear -Hinc Hmono Hys_len.
  revert ys Hmono Hys_len.
  induction bs as [|b rest IH]; intros ys Hmono Hys_len; simpl in *.
  - lra.
  - destruct Hinc as [[Hne [Hbl [Hbp Hbd]]] [Hrest _]].
    set (nb := length (blk_xs b)).
    set (y1 := firstn nb ys).
    set (y2 := skipn nb ys).
    assert (Hy_eq : ys = y1 ++ y2) by (symmetry; apply firstn_skipn).
    assert (Hy1_len : length y1 = nb) by (unfold y1; rewrite length_firstn; rewrite Hys_len, length_app; lia).
    assert (Hy2_len : length y2 = length (blocks_xs rest)).
    { unfold y2. rewrite length_skipn, Hys_len, length_app. lia. }
    assert (Hbw : 0 < blk_wtot b).
    { apply w_sum_pos; [intro H; apply Hne; apply length_zero_iff_nil; rewrite Hbl, H; reflexivity|exact Hbp]. }
    rewrite Hy_eq in Hmono |- *.
    rewrite (v_sub_app (blk_xs b) (blocks_xs rest) (repeat (blk_val b) nb) (blocks_expand rest))
      by (rewrite repeat_length; reflexivity).
    rewrite (v_sub_app y1 y2 (repeat (blk_val b) nb) (blocks_expand rest))
      by (rewrite repeat_length, Hy1_len; reflexivity).
    rewrite w_inner_app.
    + assert (Hhead : w_inner (v_sub (blk_xs b) (repeat (blk_val b) nb))
                              (v_sub y1 (repeat (blk_val b) nb)) (blk_ws b) <= 0).
      { replace nb with (length y1) at 2 by exact Hy1_len.
        unfold nb.
        apply abel_block_variational;
          [ unfold nb in Hy1_len; lia
          | unfold nb in Hy1_len; lia
          | eapply monotone_nondec_app_l; exact Hmono
          | apply w_dev_full_zero; lra
          | exact Hbd ]. }
      assert (Htail : w_inner (v_sub (blocks_xs rest) (blocks_expand rest))
                              (v_sub y2 (blocks_expand rest)) (blocks_ws rest) <= 0).
      { apply IH; [exact Hrest|eapply monotone_nondec_app_r; exact Hmono|exact Hy2_len]. }
      lra.
    + rewrite !v_sub_length; try rewrite repeat_length; lia.
    + rewrite v_sub_length; try rewrite repeat_length; lia.
Qed.

(* Distance to any monotone target y never increases under PAV projection. *)
Theorem pav_cone_nonexpansive :
  ∀ xs ys ws,
    length xs = length ws →
    length ys = length xs →
    Forall (Rlt 0) ws →
    monotone_nondec ys →
    w_norm2_sq (v_sub (pav xs ws) ys) ws <= w_norm2_sq (v_sub xs ys) ws ∧
    w_norm2 (v_sub (pav xs ws) ys) ws <= w_norm2 (v_sub xs ys) ws.
Proof.
  intros xs ys ws Hlen Hylen Hpos Hmono.
  assert (Hplen : length (pav xs ws) = length xs) by (apply pav_length; exact Hlen).
  pose proof (w_norm2_sq_pythagoras xs (pav xs ws) ys ws
                (eq_sym Hplen)
                (eq_trans Hplen (eq_sym Hylen))
                (eq_trans Hylen Hlen)) as Hpyth.
  pose proof (pav_variational_inequality xs ys ws Hlen Hylen Hpos Hmono) as Hvi.
  assert (Hdiff_nn : 0 <= w_norm2_sq (v_sub xs (pav xs ws)) ws).
  { apply w_norm2_sq_nonneg. exact Hpos. }
  assert (Hsq : w_norm2_sq (v_sub (pav xs ws) ys) ws <= w_norm2_sq (v_sub xs ys) ws) by lra.
  split; [exact Hsq|unfold w_norm2; apply sqrt_le_1_alt; exact Hsq].
Qed.

(* Weighted L2 optimality: P_C(x) uniquely minimizes ||x - y||_w over the monotone cone C. *)
Theorem pav_l2_optimal :
  ∀ xs ys ws,
    length xs = length ws →
    length ys = length xs →
    Forall (Rlt 0) ws →
    monotone_nondec ys →
    w_norm2_sq (v_sub xs (pav xs ws)) ws <= w_norm2_sq (v_sub xs ys) ws ∧
    w_norm2 (v_sub xs (pav xs ws)) ws <= w_norm2 (v_sub xs ys) ws.
Proof.
  intros xs ys ws Hlen Hylen Hpos Hmono.
  assert (Hplen : length (pav xs ws) = length xs) by (apply pav_length; exact Hlen).
  pose proof (w_norm2_sq_pythagoras xs (pav xs ws) ys ws
                (eq_sym Hplen)
                (eq_trans Hplen (eq_sym Hylen))
                (eq_trans Hylen Hlen)) as Hpyth.
  pose proof (pav_variational_inequality xs ys ws Hlen Hylen Hpos Hmono) as Hvi.
  assert (Hpy_nn : 0 <= w_norm2_sq (v_sub (pav xs ws) ys) ws)
    by (apply w_norm2_sq_nonneg; exact Hpos).
  assert (Hsq : w_norm2_sq (v_sub xs (pav xs ws)) ws <= w_norm2_sq (v_sub xs ys) ws) by lra.
  split; [exact Hsq|unfold w_norm2; apply sqrt_le_1_alt; exact Hsq].
Qed.

Lemma w_cauchy_schwarz :
  ∀ a b ws,
    length a = length b →
    length b = length ws →
    Forall (Rlt 0) ws →
    (w_inner a b ws) * (w_inner a b ws) <= w_norm2_sq a ws * w_norm2_sq b ws.
Proof.
  unfold w_norm2_sq.
  induction a as [|x xs IH]; intros [|y ys] [|w wrest] H1 H2 Hw; simpl in *; try lia; [lra|].
  inversion H1 as [H1']; inversion H2 as [H2']; inversion Hw as [|? ? Hw0 Hwr]; subst.
  specialize (IH ys wrest H1' H2' Hwr).
  assert (Hna : 0 <= w_inner xs xs wrest) by (apply w_norm2_sq_nonneg; exact Hwr).
  assert (Hnb : 0 <= w_inner ys ys wrest) by (apply w_norm2_sq_nonneg; exact Hwr).
  set (sa := sqrt (w_inner xs xs wrest)) in *.
  set (sb := sqrt (w_inner ys ys wrest)) in *.
  assert (Hsqa : sa * sa = w_inner xs xs wrest) by (apply sqrt_sqrt; exact Hna).
  assert (Hsqb : sb * sb = w_inner ys ys wrest) by (apply sqrt_sqrt; exact Hnb).
  assert (Hcs : Rabs (w_inner xs ys wrest) <= sa * sb).
  { rewrite <- (Rabs_right (sa * sb)) by (apply Rle_ge, Rmult_le_pos; apply sqrt_pos).
    apply Rsqr_le_abs_0. unfold Rsqr.
    replace (sa * sb * (sa * sb)) with ((sa * sa) * (sb * sb)) by ring.
    rewrite Hsqa, Hsqb. exact IH. }
  assert (Hcs' : - (sa * sb) <= w_inner xs ys wrest <= sa * sb)
    by (unfold Rabs in Hcs; destruct (Rcase_abs (w_inner xs ys wrest)); split; lra).
  assert (Hxy_amgm : 2 * (w * x * y) * w_inner xs ys wrest
                     <= w * (x * x) * (sb * sb) + w * (y * y) * (sa * sa)).
  { assert (Hsq1 : 0 <= (x * sb - y * sa) * (x * sb - y * sa)) by apply Rle_0_sqr.
    assert (Hsq2 : 0 <= (x * sb + y * sa) * (x * sb + y * sa)) by apply Rle_0_sqr.
    assert (Hcore : 2 * x * y * w_inner xs ys wrest <= x * x * (sb * sb) + y * y * (sa * sa))
      by (destruct (Rle_or_lt 0 (x * y)); nra).
    nra. }
  nra.
Qed.

Lemma w_inner_sub_lin_l :
  ∀ a b c d ws,
    length a = length b → length b = length c → length c = length d → length d = length ws →
    w_inner (v_sub a b) (v_sub c d) ws + w_inner (v_sub b a) (v_sub c d) ws = 0.
Proof.
  induction a as [|xa as' IH]; intros [|xb bs'] [|xc cs'] [|xd ds'] [|w ws'] H1 H2 H3 H4;
    simpl in *; try lia; [lra|].
  inversion H1; inversion H2; inversion H3; inversion H4.
  specialize (IH bs' cs' ds' ws' ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)).
  lra.
Qed.

(* Global firm non-expansiveness for ALL x1, x2 in R^n (not restricted to C!):
   ||P_C(x1) - P_C(x2)||_w^2 <= <x1 - x2, P_C(x1) - P_C(x2)>_w,
   hence ||P_C(x1) - P_C(x2)||_w <= ||x1 - x2||_w. *)
Theorem pav_firmly_nonexpansive :
  ∀ x1 x2 ws,
    length x1 = length ws →
    length x2 = length ws →
    Forall (Rlt 0) ws →
    let p1 := pav x1 ws in
    let p2 := pav x2 ws in
    w_norm2_sq (v_sub p1 p2) ws <= w_inner (v_sub x1 x2) (v_sub p1 p2) ws ∧
    w_norm2 (v_sub p1 p2) ws <= w_norm2 (v_sub x1 x2) ws.
Proof.
  intros x1 x2 ws Hl1 Hl2 Hpos p1 p2.
  assert (Hp1l : length p1 = length x1) by (apply pav_length; exact Hl1).
  assert (Hp2l : length p2 = length x2) by (apply pav_length; exact Hl2).
  assert (Hm1 : monotone_nondec p1) by (apply pav_in_monotone_cone; assumption).
  assert (Hm2 : monotone_nondec p2) by (apply pav_in_monotone_cone; assumption).
  assert (Hv1 : w_inner (v_sub x1 p1) (v_sub p2 p1) ws <= 0)
    by (apply pav_variational_inequality; [exact Hl1|lia|exact Hpos|exact Hm2]).
  assert (Hv2 : w_inner (v_sub x2 p2) (v_sub p1 p2) ws <= 0)
    by (apply pav_variational_inequality; [exact Hl2|lia|exact Hpos|exact Hm1]).
  assert (Hcombine : w_norm2_sq (v_sub p1 p2) ws - w_inner (v_sub x1 x2) (v_sub p1 p2) ws
                     = w_inner (v_sub x1 p1) (v_sub p2 p1) ws
                       + w_inner (v_sub x2 p2) (v_sub p1 p2) ws).
  { assert (Hgen : ∀ a1 a2 b1 b2 w0,
      length a1 = length w0 → length a2 = length w0 → length b1 = length a1 → length b2 = length a2 →
      w_norm2_sq (v_sub b1 b2) w0 - w_inner (v_sub a1 a2) (v_sub b1 b2) w0
      = w_inner (v_sub a1 b1) (v_sub b2 b1) w0 + w_inner (v_sub a2 b2) (v_sub b1 b2) w0).
    { unfold w_norm2_sq.
      induction a1 as [|u1 r1 IH]; intros [|u2 r2] [|v1 q1] [|v2 q2] [|w wr] H1 H2 H3 H4;
        simpl in *; try lia; [ring|].
      inversion H1; inversion H2; inversion H3; inversion H4.
      assert (Hih := IH r2 q1 q2 wr ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)).
      lra. }
    exact (Hgen x1 x2 p1 p2 ws Hl1 Hl2 Hp1l Hp2l). }
  assert (Hfirm : w_norm2_sq (v_sub p1 p2) ws <= w_inner (v_sub x1 x2) (v_sub p1 p2) ws) by lra.
  split; [exact Hfirm|].
  unfold w_norm2.
  apply sqrt_le_1_alt.
  assert (Hcs := w_cauchy_schwarz (v_sub x1 x2) (v_sub p1 p2) ws
                   ltac:(rewrite !v_sub_length; lia)
                   ltac:(rewrite v_sub_length; lia)
                   Hpos).
  assert (Hn1 : 0 <= w_norm2_sq (v_sub p1 p2) ws) by (apply w_norm2_sq_nonneg; exact Hpos).
  assert (Hn2 : 0 <= w_norm2_sq (v_sub x1 x2) ws) by (apply w_norm2_sq_nonneg; exact Hpos).
  destruct (Req_dec (w_norm2_sq (v_sub p1 p2) ws) 0) as [-> | Hnz]; [exact Hn2|].
  assert (Hsq : w_norm2_sq (v_sub p1 p2) ws * w_norm2_sq (v_sub p1 p2) ws
                <= w_norm2_sq (v_sub x1 x2) ws * w_norm2_sq (v_sub p1 p2) ws) by nra.
  nra.
Qed.
