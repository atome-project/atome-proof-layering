(* SPDX-License-Identifier: MIT *)
(* ========================================================================== *)
(* Layer 1 Rocq Proofs: L1_4_WilksScreen                                      *)
(*                                                                            *)
(* Scope:                                                                     *)
(*   - Disjoint pilot / verified / screened role partition                    *)
(*   - Conditional deterministic order-statistic exactness & risk union bound *)
(*                                                                            *)
(* CRITICAL STATISTICAL RIGOR RULE:                                           *)
(*   A heuristic `+-3 * LOO` screening interval is PROBABILISTIC (~99.7% per  *)
(*   point under Gaussian residuals), NOT an unconditional deterministic      *)
(*   proof! Exactness theorems below hold ONLY under explicit certified       *)
(*   deterministic residual bounds, and probabilistic soundness is stated via *)
(*   an explicit Bonferroni union-bound miscoverage budget `alpha_per_rep`.   *)
(* ========================================================================== *)

From Stdlib Require Import Utf8 Reals Lra Lia List Bool Sorting Permutation Classical_Prop.
From Stdlib Require ClassicalDedekindReals.
Import ListNotations.
Open Scope R_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Disjoint Role Partition (pilot / verified / screened interior)          *)
(* -------------------------------------------------------------------------- *)

(* Disjoint integer tags for screened, pilot, and verified sample roles. *)
Definition ROLE_SCREENED_INTERIOR : nat := 0%nat.
Definition ROLE_EXACT_PILOT       : nat := 1%nat.
Definition ROLE_EXACT_VERIFIED    : nat := 2%nat.

Definition valid_role_code (r : nat) : Prop :=
  r = ROLE_SCREENED_INTERIOR ∨ r = ROLE_EXACT_PILOT ∨ r = ROLE_EXACT_VERIFIED.

(* Valid partition: pilot prefix is exact; tail is screened or verified. *)
Definition is_valid_screen_partition (roles : list nat) (n_pilot : nat) : Prop :=
  (n_pilot <= length roles)%nat ∧
  (∀ i, (i < n_pilot)%nat → nth i roles 99%nat = ROLE_EXACT_PILOT) ∧
  (∀ i, (n_pilot <= i < length roles)%nat →
     nth i roles 99%nat = ROLE_SCREENED_INTERIOR ∨ nth i roles 99%nat = ROLE_EXACT_VERIFIED).

Definition count_role (roles : list nat) (target : nat) : nat :=
  length (filter (λ r, Nat.eqb r target) roles).

Lemma count_roles_sum_valid :
  ∀ roles,
    Forall valid_role_code roles →
    (count_role roles ROLE_EXACT_PILOT
     + count_role roles ROLE_EXACT_VERIFIED
     + count_role roles ROLE_SCREENED_INTERIOR = length roles)%nat.
Proof.
  induction roles as [|r rs IH]; intro Hall; [reflexivity|].
  inversion Hall as [|? ? Hr Hrs]; subst.
  specialize (IH Hrs).
  unfold count_role in *. simpl.
  destruct Hr as [Heq|[Heq|Heq]]; rewrite Heq; simpl; lia.
Qed.

(* Every index gets exactly one role and role counts sum to length roles. *)
Theorem wilks_partition_disjoint_cover :
  ∀ roles n_pilot,
    is_valid_screen_partition roles n_pilot →
    (∀ i, (i < length roles)%nat →
       (nth i roles 99%nat = ROLE_EXACT_PILOT ∧ nth i roles 99%nat ≠ ROLE_EXACT_VERIFIED ∧ nth i roles 99%nat ≠ ROLE_SCREENED_INTERIOR)
       ∨ (nth i roles 99%nat = ROLE_EXACT_VERIFIED ∧ nth i roles 99%nat ≠ ROLE_EXACT_PILOT ∧ nth i roles 99%nat ≠ ROLE_SCREENED_INTERIOR)
       ∨ (nth i roles 99%nat = ROLE_SCREENED_INTERIOR ∧ nth i roles 99%nat ≠ ROLE_EXACT_PILOT ∧ nth i roles 99%nat ≠ ROLE_EXACT_VERIFIED)) ∧
    (count_role roles ROLE_EXACT_PILOT
     + count_role roles ROLE_EXACT_VERIFIED
     + count_role roles ROLE_SCREENED_INTERIOR = length roles)%nat.
Proof.
  intros roles n_pilot [Hle [Hp Htail]].
  split.
  - intros i Hi.
    destruct (Nat.lt_ge_cases i n_pilot) as [Hlt|Hge].
    + left. rewrite (Hp i Hlt). unfold ROLE_EXACT_PILOT, ROLE_EXACT_VERIFIED, ROLE_SCREENED_INTERIOR. lia.
    + destruct (Htail i (conj Hge Hi)) as [H0|H2].
      * right; right. rewrite H0. unfold ROLE_EXACT_PILOT, ROLE_EXACT_VERIFIED, ROLE_SCREENED_INTERIOR. lia.
      * right; left. rewrite H2. unfold ROLE_EXACT_PILOT, ROLE_EXACT_VERIFIED, ROLE_SCREENED_INTERIOR. lia.
  - apply count_roles_sum_valid.
    apply Forall_nth. intros i d Hi.
    rewrite (nth_indep roles d 99%nat Hi).
    destruct (Nat.lt_ge_cases i n_pilot) as [Hlt|Hge].
    + right; left. exact (Hp i Hlt).
    + destruct (Htail i (conj Hge Hi)) as [H0|H2]; [left; exact H0|right; right; exact H2].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Conditional Exactness of Order Statistics (Handles Arbitrary Ties)      *)
(* -------------------------------------------------------------------------- *)

Definition is_sorted_asc (l : list R) : Prop :=
  StronglySorted Rle l.

(* Order-statistic characterization without assuming strict distinctness:
   `B` is the element at 0-based index `idx` of a sorted permutation of `xs` iff:
   (1) B appears in xs,
   (2) strictly fewer than (idx + 1) elements of xs are < B,
   (3) at least (idx + 1) elements of xs are <= B. *)
Definition count_lt (xs : list R) (B : R) : nat :=
  length (filter (λ x, if Rlt_dec x B then true else false) xs).

Definition count_le (xs : list R) (B : R) : nat :=
  length (filter (λ x, if Rle_dec x B then true else false) xs).

Definition count_ge (xs : list R) (B : R) : nat :=
  length (filter (λ x, if Rle_dec B x then true else false) xs).

Definition count_gt (xs : list R) (B : R) : nat :=
  length (filter (λ x, if Rlt_dec B x then true else false) xs).

Lemma permutation_filter_len :
  ∀ (A : Type) (f : A → bool) (xs ys : list A),
    Permutation xs ys → length (filter f xs) = length (filter f ys).
Proof.
  intros A f xs ys Hp. induction Hp; simpl.
  - reflexivity.
  - destruct (f x); simpl; lia.
  - destruct (f x); destruct (f y); simpl; lia.
  - lia.
Qed.

Lemma count_lt_perm :
  ∀ xs ys B, Permutation xs ys → count_lt xs B = count_lt ys B.
Proof. intros; apply permutation_filter_len; assumption. Qed.

Lemma count_le_perm :
  ∀ xs ys B, Permutation xs ys → count_le xs B = count_le ys B.
Proof. intros; apply permutation_filter_len; assumption. Qed.

Lemma count_ge_perm :
  ∀ xs ys B, Permutation xs ys → count_ge xs B = count_ge ys B.
Proof. intros; apply permutation_filter_len; assumption. Qed.

Lemma count_gt_perm :
  ∀ xs ys B, Permutation xs ys → count_gt xs B = count_gt ys B.
Proof. intros; apply permutation_filter_len; assumption. Qed.

Lemma count_lt_ge_sum :
  ∀ xs B, (count_lt xs B + count_ge xs B = length xs)%nat.
Proof.
  induction xs as [|x rest IH]; intro B; [reflexivity|].
  unfold count_lt, count_ge in *. simpl.
  specialize (IH B).
  destruct (Rlt_dec x B); destruct (Rle_dec B x); simpl; try lra; try lia.
Qed.

Lemma count_le_gt_sum :
  ∀ xs B, (count_le xs B + count_gt xs B = length xs)%nat.
Proof.
  induction xs as [|x rest IH]; intro B; [reflexivity|].
  unfold count_le, count_gt in *. simpl.
  specialize (IH B).
  destruct (Rle_dec x B); destruct (Rlt_dec B x); simpl; try lra; try lia.
Qed.

Lemma sorted_count_lt_nth :
  ∀ s idx d,
    is_sorted_asc s →
    (idx < length s)%nat →
    (count_lt s (nth idx s d) <= idx)%nat.
Proof.
  induction s as [|x rest IH]; intros idx d Hs Hi; [simpl in Hi; lia|].
  inversion Hs as [|? ? Hrest Hxall]; subst.
  destruct idx as [|idx'].
  - simpl. unfold count_lt. simpl.
    destruct (Rlt_dec x x); [lra|].
    assert (H0 : filter (λ z, if Rlt_dec z x then true else false) rest = []).
    { clear -Hxall. induction rest as [|y ys IHy]; [reflexivity|].
      inversion Hxall; subst. simpl.
      destruct (Rlt_dec y x); [lra|]. apply IHy. assumption. }
    rewrite H0. simpl. lia.
  - simpl in Hi |- *.
    unfold count_lt in *. simpl.
    assert (Hle : (length (filter (λ z, if Rlt_dec z (nth idx' rest d) then true else false) rest) <= idx')%nat).
    { apply IH; [exact Hrest|lia]. }
    destruct (Rlt_dec x (nth idx' rest d)); simpl; lia.
Qed.

Lemma sorted_count_le_nth :
  ∀ s idx d,
    is_sorted_asc s →
    (idx < length s)%nat →
    (idx + 1 <= count_le s (nth idx s d))%nat.
Proof.
  induction s as [|x rest IH]; intros idx d Hs Hi; [simpl in Hi; lia|].
  inversion Hs as [|? ? Hrest Hxall]; subst.
  destruct idx as [|idx'].
  - simpl. unfold count_le. simpl.
    destruct (Rle_dec x x); [simpl; lia|lra].
  - simpl in Hi |- *. unfold count_le in *. simpl.
    assert (Hinx : In (nth idx' rest d) rest) by (apply nth_In; lia).
    rewrite Forall_forall in Hxall.
    specialize (Hxall _ Hinx).
    destruct (Rle_dec x (nth idx' rest d)); [|lra].
    simpl. specialize (IH idx' d Hrest ltac:(lia)). lia.
Qed.

Lemma count_le_sub_count_lt :
  ∀ s v B, v < B → (count_le s v <= count_lt s B)%nat.
Proof.
  intros s v B Hvlt. unfold count_le, count_lt.
  induction s as [|x xs IH]; [reflexivity|].
  simpl. destruct (Rle_dec x v) as [Hxv|Hxv]; destruct (Rlt_dec x B) as [HxB|HxB]; simpl.
  - apply le_n_S, IH.
  - exfalso. apply HxB. eapply Rle_lt_trans; [exact Hxv|exact Hvlt].
  - apply le_S, IH.
  - exact IH.
Qed.

Lemma sorted_nth_eq_of_counts :
  ∀ s idx d B,
    is_sorted_asc s →
    (idx < length s)%nat →
    (count_lt s B <= idx)%nat →
    (idx + 1 <= count_le s B)%nat →
    nth idx s d = B.
Proof.
  intros s idx d B Hs Hi Hlt Hle.
  set (v := nth idx s d).
  destruct (Rtotal_order v B) as [Hvlt|[Hveq|Hvgt]].
  - pose proof (sorted_count_le_nth s idx d Hs Hi) as Hcv.
    fold v in Hcv.
    pose proof (count_le_sub_count_lt s v B Hvlt) as Hsub.
    lia.
  - exact Hveq.
  - pose proof (sorted_count_lt_nth s idx d Hs Hi) as Hcv.
    fold v in Hcv.
    pose proof (count_le_sub_count_lt s B v Hvgt) as Hsub.
    lia.
Qed.

Lemma order_stat_unique_by_counts :
  ∀ (xs_m xs_t sm st : list R) (idx : nat) (d : R),
    Permutation xs_m sm →
    Permutation xs_t st →
    is_sorted_asc sm →
    is_sorted_asc st →
    (idx < length xs_m)%nat →
    length xs_t = length xs_m →
    let B := nth idx sm d in
    count_lt xs_t B = count_lt xs_m B →
    count_le xs_t B = count_le xs_m B →
    nth idx st d = B.
Proof.
  intros xs_m xs_t sm st idx d Hpm Hpt Hsm Hst Hi Hlen B Hclt Hcle.
  assert (Hlsm : length sm = length xs_m) by (symmetry; apply Permutation_length; exact Hpm).
  assert (Hlst : length st = length xs_t) by (symmetry; apply Permutation_length; exact Hpt).
  apply sorted_nth_eq_of_counts; [exact Hst|lia| |].
  - rewrite <- (count_lt_perm xs_t st B Hpt), Hclt, (count_lt_perm xs_m sm B Hpm).
    apply sorted_count_lt_nth; [exact Hsm|lia].
  - rewrite <- (count_le_perm xs_t st B Hpt), Hcle, (count_le_perm xs_m sm B Hpm).
    apply sorted_count_le_nth; [exact Hsm|lia].
Qed.

(* Map-based preservation of counts when every unverified entry stays strictly below B. *)
Lemma count_pred_map_eq_below :
  ∀ (N : nat) (y_m y_t : nat → R) (is_ex : nat → bool) (B : R) (pred : R → bool),
    (∀ i, (i < N)%nat → is_ex i = true → y_t i = y_m i) →
    (∀ i, (i < N)%nat → is_ex i = false → pred (y_t i) = pred (y_m i)) →
    length (filter pred (map y_t (seq 0 N))) =
    length (filter pred (map y_m (seq 0 N))).
Proof.
  intros N y_m y_t is_ex B pred Hex Hneg.
  assert (Hgen : ∀ l, (∀ i, In i l → (i < N)%nat) →
    length (filter pred (map y_t l)) = length (filter pred (map y_m l))).
  { induction l as [|i rest IH]; intro Hl; [reflexivity|].
    simpl.
    assert (Hi : (i < N)%nat) by (apply Hl; left; reflexivity).
    assert (Hrest : ∀ j, In j rest → (j < N)%nat) by (intros j Hj; apply Hl; right; exact Hj).
    specialize (IH Hrest).
    destruct (is_ex i) eqn:Hie.
    - rewrite (Hex i Hi Hie). destruct (pred (y_m i)); simpl; [f_equal|]; exact IH.
    - rewrite (Hneg i Hi Hie). destruct (pred (y_m i)); simpl; [f_equal|]; exact IH. }
  apply Hgen. intros i Hi. apply in_seq in Hi. lia.
Qed.

(* Concrete merged output vector: verified slots hold exact truth, unverified hold surrogate. *)
Definition merged_val (y_true y_hat : nat → R) (V : nat → bool) (i : nat) : R :=
  if V i then y_true i else y_hat i.

(* Conditional upper-tail Wilks exactness (matches C46 and L1_4 caveat):
   Exactness holds IF every unverified slot has a certified deterministic
   residual bound keeping [y_hat - delta, y_hat + delta] strictly below the
   provisional upper Wilks bound B_hi. *)
Theorem wilks_upper_exact_under_deterministic_residual_bound :
  ∀ (N idx : nat) (y_true y_hat delta : nat → R) (V : nat → bool)
         (s_merged s_true : list R),
    (idx < N)%nat →
    Permutation (map (merged_val y_true y_hat V) (seq 0 N)) s_merged →
    Permutation (map y_true (seq 0 N)) s_true →
    is_sorted_asc s_merged →
    is_sorted_asc s_true →
    let B_hi := nth idx s_merged 0 in
    (∀ i, (i < N)%nat → V i = false →
       Rabs (y_true i - y_hat i) <= delta i ∧
       y_hat i + delta i < B_hi) →
    nth idx s_true 0 = B_hi.
Proof.
  intros N idx y_true y_hat delta V s_merged s_true Hidx Hpm Hpt Hsm Hst B_hi Hbd.
  set (y_merged := merged_val y_true y_hat V) in *.
  assert (Hex : ∀ i, (i < N)%nat → V i = true → y_true i = y_merged i).
  { intros i _ Hv. unfold y_merged, merged_val. rewrite Hv. reflexivity. }
  apply (order_stat_unique_by_counts (map y_merged (seq 0 N)) (map y_true (seq 0 N)) s_merged s_true idx 0);
    try assumption.
  - rewrite length_map, length_seq. exact Hidx.
  - rewrite !length_map. reflexivity.
  - unfold count_lt.
    apply (count_pred_map_eq_below N y_merged y_true V B_hi).
    + exact Hex.
    + intros i Hi Hv.
      destruct (Hbd i Hi Hv) as [Hres Hup_lt].
      assert (Habs : - delta i <= y_true i - y_hat i <= delta i)
        by (unfold Rabs in Hres; destruct (Rcase_abs (y_true i - y_hat i)); split; lra).
      assert (Hym : y_merged i = y_hat i) by (unfold y_merged, merged_val; rewrite Hv; reflexivity).
      rewrite Hym. fold B_hi.
      destruct (Rlt_dec (y_true i) B_hi); destruct (Rlt_dec (y_hat i) B_hi);
        try reflexivity; exfalso; lra.
  - unfold count_le.
    apply (count_pred_map_eq_below N y_merged y_true V B_hi).
    + exact Hex.
    + intros i Hi Hv.
      destruct (Hbd i Hi Hv) as [Hres Hup_lt].
      assert (Habs : - delta i <= y_true i - y_hat i <= delta i)
        by (unfold Rabs in Hres; destruct (Rcase_abs (y_true i - y_hat i)); split; lra).
      assert (Hym : y_merged i = y_hat i) by (unfold y_merged, merged_val; rewrite Hv; reflexivity).
      rewrite Hym. fold B_hi.
      destruct (Rle_dec (y_true i) B_hi); destruct (Rle_dec (y_hat i) B_hi);
        try reflexivity; exfalso; lra.
Qed.

(* Symmetric conditional lower-tail Wilks exactness. *)
Theorem wilks_lower_exact_under_deterministic_residual_bound :
  ∀ (N idx : nat) (y_true y_hat delta : nat → R) (V : nat → bool)
         (s_merged s_true : list R),
    (idx < N)%nat →
    Permutation (map (merged_val y_true y_hat V) (seq 0 N)) s_merged →
    Permutation (map y_true (seq 0 N)) s_true →
    is_sorted_asc s_merged →
    is_sorted_asc s_true →
    let B_lo := nth idx s_merged 0 in
    (∀ i, (i < N)%nat → V i = false →
       Rabs (y_true i - y_hat i) <= delta i ∧
       B_lo < y_hat i - delta i) →
    nth idx s_true 0 = B_lo.
Proof.
  intros N idx y_true y_hat delta V s_merged s_true Hidx Hpm Hpt Hsm Hst B_lo Hbd.
  set (y_merged := merged_val y_true y_hat V) in *.
  assert (Hex : ∀ i, (i < N)%nat → V i = true → y_true i = y_merged i).
  { intros i _ Hv. unfold y_merged, merged_val. rewrite Hv. reflexivity. }
  apply (order_stat_unique_by_counts (map y_merged (seq 0 N)) (map y_true (seq 0 N)) s_merged s_true idx 0);
    try assumption.
  - rewrite length_map, length_seq. exact Hidx.
  - rewrite !length_map. reflexivity.
  - unfold count_lt.
    apply (count_pred_map_eq_below N y_merged y_true V B_lo).
    + exact Hex.
    + intros i Hi Hv.
      destruct (Hbd i Hi Hv) as [Hres Hlo_gt].
      assert (Habs : - delta i <= y_true i - y_hat i <= delta i)
        by (unfold Rabs in Hres; destruct (Rcase_abs (y_true i - y_hat i)); split; lra).
      assert (Hym : y_merged i = y_hat i) by (unfold y_merged, merged_val; rewrite Hv; reflexivity).
      rewrite Hym. fold B_lo.
      destruct (Rlt_dec (y_true i) B_lo); destruct (Rlt_dec (y_hat i) B_lo);
        try reflexivity; exfalso; lra.
  - unfold count_le.
    apply (count_pred_map_eq_below N y_merged y_true V B_lo).
    + exact Hex.
    + intros i Hi Hv.
      destruct (Hbd i Hi Hv) as [Hres Hlo_gt].
      assert (Habs : - delta i <= y_true i - y_hat i <= delta i)
        by (unfold Rabs in Hres; destruct (Rcase_abs (y_true i - y_hat i)); split; lra).
      assert (Hym : y_merged i = y_hat i) by (unfold y_merged, merged_val; rewrite Hv; reflexivity).
      rewrite Hym. fold B_lo.
      destruct (Rle_dec (y_true i) B_lo); destruct (Rle_dec (y_hat i) B_lo);
        try reflexivity; exfalso; lra.
Qed.

(* Combined two-sided conditional exactness theorem. *)
Theorem wilks_two_sided_exact_under_deterministic_residual_bound :
  ∀ (N idx_lo idx_hi : nat) (y_true y_hat delta : nat → R) (V : nat → bool)
         (s_merged s_true : list R),
    (idx_lo < N)%nat →
    (idx_hi < N)%nat →
    Permutation (map (merged_val y_true y_hat V) (seq 0 N)) s_merged →
    Permutation (map y_true (seq 0 N)) s_true →
    is_sorted_asc s_merged →
    is_sorted_asc s_true →
    let B_lo := nth idx_lo s_merged 0 in
    let B_hi := nth idx_hi s_merged 0 in
    (∀ i, (i < N)%nat → V i = false →
       Rabs (y_true i - y_hat i) <= delta i ∧
       B_lo < y_hat i - delta i ∧ y_hat i + delta i < B_hi) →
    nth idx_lo s_true 0 = B_lo ∧ nth idx_hi s_true 0 = B_hi.
Proof.
  intros N idx_lo idx_hi y_true y_hat delta V s_merged s_true Hlo Hhi Hpm Hpt Hsm Hst B_lo B_hi Hbd.
  split.
  - apply (wilks_lower_exact_under_deterministic_residual_bound N idx_lo y_true y_hat delta V s_merged s_true);
      try assumption.
    intros i Hi Hv. destruct (Hbd i Hi Hv) as [Hr [H1 _]]. split; assumption.
  - apply (wilks_upper_exact_under_deterministic_residual_bound N idx_hi y_true y_hat delta V s_merged s_true);
      try assumption.
    intros i Hi Hv. destruct (Hbd i Hi Hv) as [Hr [_ H2]]. split; assumption.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Finite-Union-Bound (Bonferroni) Conformal Screening Risk Budget         *)
(* -------------------------------------------------------------------------- *)

(* Finite probability space interface for Bonferroni union-bound risk. *)
Record ProbSpace := mkProbSpace {
  Omega : Type;
  prob : (Omega → Prop) → R;
  prob_bounds : ∀ E, 0 <= prob E <= 1;
  prob_false : prob (λ _, False) = 0;
  prob_compl : ∀ E, prob (λ w, ¬ E w) = 1 - prob E;
  prob_union_le : ∀ E1 E2, prob (λ w, E1 w ∨ E2 w) <= prob E1 + prob E2;
  prob_mono : ∀ E1 E2, (∀ w, E1 w → E2 w) → prob E1 <= prob E2;
}.

(* Disjunction of bad screening events over the unverified index list U. *)
Fixpoint any_bad (ps : ProbSpace) (bad : nat → Omega ps → Prop) (U : list nat) (w : Omega ps) : Prop :=
  match U with
  | [] => False
  | i :: rest => bad i w ∨ any_bad ps bad rest w
  end.

(* Finite union bound: overall screening failure probability <= |U| * alpha. *)
Theorem wilks_conformal_union_bound_risk :
  ∀ (ps : ProbSpace) (bad : nat → Omega ps → Prop) (U : list nat) (alpha_per_rep : R),
    0 <= alpha_per_rep →
    (∀ i, In i U → prob ps (bad i) <= alpha_per_rep) →
    prob ps (any_bad ps bad U) <= INR (length U) * alpha_per_rep ∧
    prob ps (λ w, ¬ any_bad ps bad U w) >= 1 - INR (length U) * alpha_per_rep.
Proof.
  intros ps bad U alpha_per_rep Halpha Hper.
  assert (Hunion : prob ps (any_bad ps bad U) <= INR (length U) * alpha_per_rep).
  { induction U as [|i rest IH]; cbn [any_bad length].
    - rewrite (prob_false ps). simpl. lra.
    - eapply Rle_trans; [apply (prob_union_le ps)|].
      assert (Hi : prob ps (bad i) <= alpha_per_rep) by (apply Hper; left; reflexivity).
      assert (Hrest : prob ps (any_bad ps bad rest) <= INR (length rest) * alpha_per_rep).
      { apply IH. intros j Hj. apply Hper. right. exact Hj. }
      rewrite S_INR. lra. }
  split; [exact Hunion|].
  rewrite (prob_compl ps). lra.
Qed.

(* Classical decidability using only already-approved stdlib axioms. *)
Lemma lem_dec : ∀ P : Prop, {P} + {¬ P}.
Proof.
  intro P.
  destruct (ClassicalDedekindReals.sig_not_dec P) as [Hnn | Hn].
  - left. apply NNPP. exact Hnn.
  - right. exact Hn.
Qed.

(* Counts elements of a finite sample list satisfying predicate E. *)
Definition count_ev_list (l : list nat) (E : nat → Prop) : nat :=
  length (filter (λ k, if lem_dec (E k) then true else false) l).

Lemma count_ev_list_le : ∀ l E, (count_ev_list l E <= length l)%nat.
Proof.
  intros l E. unfold count_ev_list. apply filter_length_le.
Qed.

Lemma count_ev_list_false : ∀ l, count_ev_list l (λ _, False) = 0%nat.
Proof.
  induction l as [|x xs IH]; unfold count_ev_list in *; simpl; [reflexivity|].
  destruct (lem_dec False) as [Hf|_]; [contradiction|exact IH].
Qed.

Lemma count_ev_list_compl :
  ∀ l E, (count_ev_list l E + count_ev_list l (λ w, ¬ E w) = length l)%nat.
Proof.
  induction l as [|x xs IH]; intro E; unfold count_ev_list in *; simpl; [reflexivity|].
  specialize (IH E).
  destruct (lem_dec (E x)) as [Hx|Hx]; destruct (lem_dec (¬ E x)) as [Hnx|Hnx];
    simpl; try contradiction; lia.
Qed.

Lemma count_ev_list_union_le :
  ∀ l E1 E2,
    (count_ev_list l (λ w, E1 w ∨ E2 w) <= count_ev_list l E1 + count_ev_list l E2)%nat.
Proof.
  induction l as [|x xs IH]; intros E1 E2; unfold count_ev_list in *; simpl; [lia|].
  specialize (IH E1 E2).
  destruct (lem_dec (E1 x ∨ E2 x)) as [H12|H12];
    destruct (lem_dec (E1 x)) as [H1|H1];
    destruct (lem_dec (E2 x)) as [H2|H2];
    simpl; try lia.
  destruct H12; contradiction.
Qed.

Lemma count_ev_list_mono :
  ∀ l E1 E2, (∀ w, E1 w → E2 w) → (count_ev_list l E1 <= count_ev_list l E2)%nat.
Proof.
  induction l as [|x xs IH]; intros E1 E2 Himp; unfold count_ev_list in *; simpl; [lia|].
  specialize (IH E1 E2 Himp).
  destruct (lem_dec (E1 x)) as [H1|H1]; destruct (lem_dec (E2 x)) as [H2|H2];
    simpl; try lia.
  exfalso. apply H2, Himp, H1.
Qed.

(* Uniform probability measure over the finite sample space {0, ..., n - 1}. *)
Definition unif_prob (n : nat) (E : nat → Prop) : R :=
  INR (count_ev_list (seq 0 n) E) / INR n.

(* Non-vacuity witness: finite uniform space satisfies every field of ProbSpace. *)
Definition finite_uniform_prob (n : nat) (Hn : (0 < n)%nat) : ProbSpace.
Proof.
  refine (mkProbSpace nat (unif_prob n) _ _ _ _ _).
  - intro E. unfold unif_prob.
    assert (Hpos : 0 < INR n) by (apply lt_0_INR; exact Hn).
    split.
    + unfold Rdiv. apply Rmult_le_pos; [apply pos_INR|apply Rlt_le, Rinv_0_lt_compat, Hpos].
    + replace 1 with (INR n / INR n) by (field; lra).
      unfold Rdiv. apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat, Hpos|].
      apply le_INR.
      eapply Nat.le_trans; [apply count_ev_list_le|rewrite length_seq; lia].
  - unfold unif_prob. rewrite count_ev_list_false. simpl. field.
    apply not_0_INR. lia.
  - intro E. unfold unif_prob.
    assert (Hne : INR n ≠ 0) by (apply not_0_INR; lia).
    assert (Hsum := count_ev_list_compl (seq 0 n) E).
    rewrite length_seq in Hsum.
    assert (HR : INR (count_ev_list (seq 0 n) E)
                 + INR (count_ev_list (seq 0 n) (λ w, ¬ E w)) = INR n).
    { rewrite <- plus_INR, Hsum. reflexivity. }
    replace (INR (count_ev_list (seq 0 n) (λ w, ¬ E w)))
      with (INR n - INR (count_ev_list (seq 0 n) E)) by lra.
    field. exact Hne.
  - intros E1 E2. unfold unif_prob.
    assert (Hpos : 0 < INR n) by (apply lt_0_INR; exact Hn).
    assert (Hle := count_ev_list_union_le (seq 0 n) E1 E2).
    replace (INR (count_ev_list (seq 0 n) E1) / INR n
             + INR (count_ev_list (seq 0 n) E2) / INR n)
      with ((INR (count_ev_list (seq 0 n) E1)
             + INR (count_ev_list (seq 0 n) E2)) / INR n) by (field; lra).
    apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat, Hpos|].
    rewrite <- plus_INR. apply le_INR. exact Hle.
  - intros E1 E2 Himp. unfold unif_prob.
    assert (Hpos : 0 < INR n) by (apply lt_0_INR; exact Hn).
    apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat, Hpos|].
    apply le_INR, count_ev_list_mono. exact Himp.
Defined.

(* Concrete Bonferroni risk bound instantiated on finite_uniform_prob. *)
Theorem finite_uniform_prob_bonferroni :
  ∀ (n : nat) (Hn : (0 < n)%nat) (bad : nat → nat → Prop) (U : list nat) (alpha_per_rep : R),
    0 <= alpha_per_rep →
    (∀ i, In i U → prob (finite_uniform_prob n Hn) (bad i) <= alpha_per_rep) →
    prob (finite_uniform_prob n Hn) (any_bad (finite_uniform_prob n Hn) bad U)
      <= INR (length U) * alpha_per_rep ∧
    prob (finite_uniform_prob n Hn) (λ w, ¬ any_bad (finite_uniform_prob n Hn) bad U w)
      >= 1 - INR (length U) * alpha_per_rep.
Proof.
  intros n Hn bad U alpha_per_rep Halpha Hper.
  apply wilks_conformal_union_bound_risk; assumption.
Qed.
