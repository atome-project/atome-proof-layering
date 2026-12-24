(* SPDX-License-Identifier: MIT *)
(* ========================================================================== *)
(* M11.2 — Rocq Layer 1 Proofs: L1_7_GpuReductions                            *)
(*                                                                            *)
(* Scope:                                                                     *)
(*   - Two-pass reduction in `opgraph/cpp/kernels/cmfd_resident.cu`           *)
(*   - Unconditional IEEE-754 binary64 tree, sequential pass-2 & SpMV bounds  *)
(*                                                                            *)
(* Purpose:                                                                   *)
(*   Formalizes:                                                              *)
(*   1. SM-count / CTA-schedule independence of fixed-cap two-pass tree sums; *)
(*   2. Exact subnormal-safe binary64 addition relative error bound;          *)
(*   3. Higham binary-tree summation error bound ((1+u)^h - 1 <= gamma_h);    *)
(*   4. Sequential SpMV / dot-product error comparison between fused FMA      *)
(*      (depth d) and non-fused multiply+add (depth d+1).                     *)
(* ========================================================================== *)

From Stdlib Require Import Utf8 Reals ZArith Lra Lia List Sorting Permutation.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Flocq.Prop Require Import Relative Plus_error.
Import ListNotations.
Open Scope R_scope.

(* -------------------------------------------------------------------------- *)
(* 1. IEEE-754 binary64 Addition Error (Valid Even in Subnormal Range!)       *)
(* -------------------------------------------------------------------------- *)

Definition binary64 : Type := binary_float 53 1024.
Definition fexp64 : Z → Z := FLT_exp (-1074) 53.
#[export] Instance prec53_pos : Prec_gt_0 53 := eq_refl.
#[export] Instance prec53_lt_1024 : Prec_lt_emax 53 1024 := eq_refl.
#[export] Instance fexp64_valid : Valid_exp fexp64 := FLT_exp_valid (-1074) 53.

Definition u64 : R := bpow radix2 (-53).
Definition eta64 : R := bpow radix2 (-1075).
Definition fl64 (x : R) : R := round radix2 fexp64 ZnearestE x.

Lemma fl64_error_unconditional :
  ∀ x : R, Rabs (fl64 x - x) <= u64 * Rabs x + eta64.
Proof.
  intro x.
  destruct (error_N_FLT radix2 (-1074) 53 (eq_refl _) (λ n, negb (Z.even n)) x)
    as [eps [eta [Heps [Heta [_ Heq]]]]].
  unfold fl64, fexp64, u64, eta64.
  replace (round radix2 (FLT_exp (-1074) 53) ZnearestE x)
    with (x * (1 + eps) + eta) by (symmetry; exact Heq).
  replace (x * (1 + eps) + eta - x) with (eps * x + eta) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite Rabs_mult.
  apply Rplus_le_compat.
  - apply Rmult_le_compat_r; [apply Rabs_pos|].
    eapply Rle_trans; [exact Heps|].
    change (bpow radix2 (- (53) + 1)) with (bpow radix2 (1 + -53)).
    rewrite bpow_plus. change (bpow radix2 1) with 2. lra.
  - eapply Rle_trans; [exact Heta|].
    replace (/ 2 * bpow radix2 (-1074)) with (bpow radix2 (-1075))
      by (replace (-1075)%Z with (-1 + -1074)%Z by lia; rewrite bpow_plus; change (bpow radix2 (-1)) with (/ 2); field).
    apply Rle_refl.
Qed.

Definition b64_add (x y : binary64) : binary64 :=
  Bplus mode_NE x y.

Lemma b64_plus_rel_error_exact_subnormal :
  ∀ (x y : binary64),
    is_finite x = true →
    is_finite y = true →
    is_finite (b64_add x y) = true →
    Rabs (B2R (b64_add x y) - (B2R x + B2R y)) <= u64 * Rabs (B2R x + B2R y).
Proof.
  intros x y Hfx Hfy Hfs.
  pose proof (Bplus_correct 53 1024 prec53_pos prec53_lt_1024 mode_NE x y Hfx Hfy) as Hp.
  change (Bplus mode_NE x y) with (b64_add x y) in Hp.
  change (SpecFloat.fexp 53 1024) with fexp64 in Hp.
  change (round_mode mode_NE) with ZnearestE in Hp.
  fold (fl64 (B2R x + B2R y)) in Hp.
  assert (Hlt : Rabs (fl64 (B2R x + B2R y)) < bpow radix2 1024).
  { destruct (Rlt_le_dec (Rabs (fl64 (B2R x + B2R y))) (bpow radix2 1024)) as [H|H]; [exact H|].
    rewrite (Rlt_bool_false _ _ H) in Hp.
    destruct Hp as [Hsf _].
    destruct (b64_add x y); simpl in Hsf, Hfs; try discriminate. }
  rewrite (Rlt_bool_true _ _ Hlt) in Hp.
  destruct Hp as [Hval _].
  rewrite Hval.
  destruct (Rle_or_lt (bpow radix2 (-1022)) (Rabs (B2R x + B2R y))) as [Hnorm | Hsub].
  - pose proof (relative_error_N_FLT_ex radix2 (-1074) 53 (eq_refl _) (λ n, negb (Z.even n)) (B2R x + B2R y)) as Hrel.
    assert (Hn' : bpow radix2 (-1074 + 53 - 1) <= Rabs (B2R x + B2R y)).
    { replace (-1074 + 53 - 1)%Z with (-1022)%Z by lia. exact Hnorm. }
    destruct (Hrel Hn') as [eps [Heps Heq]].
    unfold fl64, fexp64.
    replace (round radix2 (FLT_exp (-1074) 53) ZnearestE (B2R x + B2R y))
      with ((B2R x + B2R y) * (1 + eps)) by (symmetry; exact Heq).
    replace ((B2R x + B2R y) * (1 + eps) - (B2R x + B2R y))
      with (eps * (B2R x + B2R y)) by ring.
    rewrite Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos|].
    eapply Rle_trans; [exact Heps|].
    change (bpow radix2 (- (53) + 1)) with (bpow radix2 (1 + -53)).
    rewrite bpow_plus. change (bpow radix2 1) with 2. unfold u64. lra.
  - assert (Hfx_fmt : generic_format radix2 fexp64 (B2R x)) by (apply generic_format_B2R).
    assert (Hfy_fmt : generic_format radix2 fexp64 (B2R y)) by (apply generic_format_B2R).
    assert (Hflt_s : generic_format radix2 fexp64 (B2R x + B2R y)).
    { unfold fexp64. apply FLT_format_plus_small; try assumption.
      - exact prec53_pos.
      - apply Rlt_le. eapply Rlt_le_trans; [exact Hsub|]. apply bpow_le. lia. }
    unfold fl64. rewrite (round_generic radix2 fexp64 ZnearestE _ Hflt_s).
    rewrite Rminus_diag, Rabs_R0.
    apply Rmult_le_pos; [apply bpow_ge_0|apply Rabs_pos].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Fixed-Shape Binary Tree Reduction (SM-Count & Schedule Independence)    *)
(* -------------------------------------------------------------------------- *)

Inductive red_tree :=
  | Leaf : binary64 → red_tree
  | Node : red_tree → red_tree → red_tree.

Fixpoint tree_height (t : red_tree) : nat :=
  match t with
  | Leaf _ => 0
  | Node l r => S (Nat.max (tree_height l) (tree_height r))
  end.

Fixpoint tree_sum_R (t : red_tree) : R :=
  match t with
  | Leaf x => B2R x
  | Node l r => tree_sum_R l + tree_sum_R r
  end.

Fixpoint tree_sum_abs_R (t : red_tree) : R :=
  match t with
  | Leaf x => Rabs (B2R x)
  | Node l r => tree_sum_abs_R l + tree_sum_abs_R r
  end.

Fixpoint tree_sum_f64 (t : red_tree) : binary64 :=
  match t with
  | Leaf x => x
  | Node l r => b64_add (tree_sum_f64 l) (tree_sum_f64 r)
  end.

Fixpoint tree_all_finite (t : red_tree) : Prop :=
  match t with
  | Leaf x => is_finite x = true
  | Node l r =>
    tree_all_finite l ∧
    tree_all_finite r ∧
    is_finite (tree_sum_f64 (Node l r)) = true
  end.

Fixpoint build_balanced_tree (slot_val : nat → binary64) (base : nat) (levels : nat) : red_tree :=
  match levels with
  | O => Leaf (slot_val base)
  | S k => Node (build_balanced_tree slot_val base k)
                (build_balanced_tree slot_val (base + Nat.pow 2 k)%nat k)
  end.

Lemma build_balanced_tree_height :
  ∀ slot_val base levels,
    tree_height (build_balanced_tree slot_val base levels) = levels.
Proof.
  intros slot_val base levels. revert base.
  induction levels as [|k IH]; intro base; simpl; [reflexivity|].
  rewrite !IH, Nat.max_id. reflexivity.
Qed.

(* Two-pass reduction matching `opgraph/cpp/kernels/cmfd_resident.cu` pass-2:
   1. Each CTA reduces its slice via an intra-block balanced binary tree and writes
      `part[bid]` in arbitrary CTA arrival order (`perm`).
   2. The final CTA accumulates `part[0], part[1], ..., part[n_blocks - 1]` sequentially
      in ascending block-index order (depth `n_blocks`, NOT `log2 n_blocks`). *)
Fixpoint scatter_blocks (perm : list nat) (slot : nat → binary64) (buf : nat → binary64)
  : nat → binary64 :=
  match perm with
  | [] => buf
  | bid :: rest =>
    let buf' := λ j, if Nat.eqb j bid then slot bid else buf j in
    scatter_blocks rest slot buf'
  end.

Lemma scatter_blocks_write_present :
  ∀ (perm : list nat) (slot buf : nat → binary64) (bid : nat),
    In bid perm →
    scatter_blocks perm slot buf bid = slot bid.
Proof.
  induction perm as [|h rest IH]; intros slot buf bid Hin; [contradiction|].
  simpl in Hin |- *.
  destruct Hin as [-> | Hin_rest].
  - assert (Hstay : ∀ l b, scatter_blocks l slot b bid = b bid ∨ scatter_blocks l slot b bid = slot bid).
    { clear. induction l as [|x xs IHx]; intro b; [left; reflexivity|].
      simpl. destruct (IHx (λ j, if Nat.eqb j x then slot x else b j)) as [H|H]; [|right; exact H].
      rewrite H. destruct (Nat.eqb bid x) eqn:Heq.
      - apply Nat.eqb_eq in Heq; subst x. right; reflexivity.
      - left; reflexivity. }
    destruct (Hstay rest (λ j, if Nat.eqb j bid then slot bid else buf j)) as [H|H];
      [rewrite H, Nat.eqb_refl; reflexivity | exact H].
  - exact (IH slot (λ j, if Nat.eqb j h then slot h else buf j) bid Hin_rest).
Qed.

Lemma scatter_blocks_perm_exact :
  ∀ (n_blocks : nat) (perm : list nat) (slot init_buf : nat → binary64) (bid : nat),
    Permutation perm (seq 0 n_blocks) →
    (bid < n_blocks)%nat →
    scatter_blocks perm slot init_buf bid = slot bid.
Proof.
  intros n_blocks perm slot init_buf bid Hperm Hlt.
  apply scatter_blocks_write_present.
  eapply Permutation_in; [apply Permutation_sym; exact Hperm|].
  apply in_seq. lia.
Qed.

Fixpoint seq_sum_f64 (acc : binary64) (xs : list binary64) : binary64 :=
  match xs with
  | [] => acc
  | x :: rest => seq_sum_f64 (b64_add acc x) rest
  end.

Fixpoint seq_sum_all_finite (acc : binary64) (xs : list binary64) : Prop :=
  is_finite acc = true ∧
  match xs with
  | [] => True
  | x :: rest => is_finite x = true ∧ seq_sum_all_finite (b64_add acc x) rest
  end.

Fixpoint sum_R (xs : list R) : R :=
  match xs with
  | [] => 0
  | x :: rest => x + sum_R rest
  end.

(* Two-pass reduction: scatter per-block tree sums by slot id, then sum
   sequentially in canonical ascending block order `0..n_blocks-1`. *)
Definition two_pass_sum_f64 (n_blocks : nat) (perm : list nat)
    (block_trees : nat → red_tree) (init_buf : nat → binary64) : binary64 :=
  let part := scatter_blocks perm (λ b, tree_sum_f64 (block_trees b)) init_buf in
  seq_sum_f64 (B754_zero false) (map part (seq 0 n_blocks)).

(* Final binary64 result is bit-identical across all CTA arrival permutations
   and independent of prior scratch buffer contents. *)
Theorem two_pass_reduction_cta_perm_independent :
  ∀ (n_blocks : nat) (perm1 perm2 : list nat)
    (block_trees : nat → red_tree) (init1 init2 : nat → binary64),
    Permutation perm1 (seq 0 n_blocks) →
    Permutation perm2 (seq 0 n_blocks) →
    two_pass_sum_f64 n_blocks perm1 block_trees init1 =
    two_pass_sum_f64 n_blocks perm2 block_trees init2.
Proof.
  intros n_blocks perm1 perm2 block_trees init1 init2 Hp1 Hp2.
  unfold two_pass_sum_f64.
  f_equal.
  apply map_ext_in. intros bid Hin.
  apply in_seq in Hin.
  rewrite (scatter_blocks_perm_exact n_blocks perm1 _ init1 bid Hp1 ltac:(lia)).
  rewrite (scatter_blocks_perm_exact n_blocks perm2 _ init2 bid Hp2 ltac:(lia)).
  reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Higham Binary-Tree Error Bound & gamma_h                                *)
(* -------------------------------------------------------------------------- *)

(* Exact multiplicative rounding factor (1 + u64)^h - 1 and Higham bound. *)
Definition gamma_u (h : nat) : R := (1 + u64) ^ h - 1.
Definition higham_gamma (h : nat) : R := (INR h * u64) / (1 - INR h * u64).

Lemma tree_sum_abs_nonneg : ∀ t, 0 <= tree_sum_abs_R t.
Proof.
  induction t as [x | l IHl r IHr]; simpl; [apply Rabs_pos|lra].
Qed.

Lemma tree_sum_R_le_abs : ∀ t, Rabs (tree_sum_R t) <= tree_sum_abs_R t.
Proof.
  induction t as [x | l IHl r IHr]; simpl; [lra|].
  eapply Rle_trans; [apply Rabs_triang|lra].
Qed.

Lemma gamma_u_nonneg : ∀ h, 0 <= gamma_u h.
Proof.
  intro h. unfold gamma_u, u64.
  assert (H1 : 1 <= (1 + bpow radix2 (-53)) ^ h).
  { induction h as [|h' IH]; [simpl; lra | cbn [pow]; pose proof (bpow_ge_0 radix2 (-53)); nra]. }
  lra.
Qed.

Lemma gamma_u_mono : ∀ h1 h2, (h1 <= h2)%nat → gamma_u h1 <= gamma_u h2.
Proof.
  intros h1 h2 Hle. unfold gamma_u, u64.
  assert (H1 : ∀ k, (1 + bpow radix2 (-53)) ^ k <= (1 + bpow radix2 (-53)) ^ S k).
  { intro k. cbn [pow]. pose proof (bpow_ge_0 radix2 (-53)).
    assert (0 <= (1 + bpow radix2 (-53)) ^ k) by (apply pow_le; lra). nra. }
  induction Hle; [lra|pose proof (H1 m); lra].
Qed.

Lemma gamma_u_le_higham_gamma :
  ∀ h : nat,
    INR h * u64 < 1 →
    gamma_u h <= higham_gamma h.
Proof.
  intros h Hlt. unfold gamma_u, higham_gamma.
  assert (Hu : 0 <= u64) by apply bpow_ge_0.
  assert (Hpow : ∀ k : nat, INR k * u64 < 1 → (1 + u64) ^ k <= / (1 - INR k * u64)).
  { induction k as [|k' IH]; intro Hk; cbn [pow].
    - cbn [INR pow]. rewrite Rmult_0_l, Rminus_0_r, Rinv_1. lra.
    - rewrite S_INR in Hk |- *.
      assert (Hk' : INR k' * u64 < 1) by nra.
      specialize (IH Hk').
      apply Rle_trans with ((1 + u64) * / (1 - INR k' * u64)).
      + apply Rmult_le_compat_l; [lra|exact IH].
      + apply Rmult_le_reg_r with (1 - INR k' * u64); [lra|].
        apply Rmult_le_reg_r with (1 - (INR k' + 1) * u64); [lra|].
        assert (H1 : (1 + u64) * / (1 - INR k' * u64) * (1 - INR k' * u64) * (1 - (INR k' + 1) * u64)
                     = (1 + u64) * (1 - (INR k' + 1) * u64)) by (field; lra).
        assert (H2 : / (1 - (INR k' + 1) * u64) * (1 - INR k' * u64) * (1 - (INR k' + 1) * u64)
                     = 1 - INR k' * u64) by (field; lra).
        rewrite H1, H2.
        assert (Hsq : 0 <= (INR k' + 1) * (u64 * u64))
          by (apply Rmult_le_pos; [pose proof (pos_INR k'); lra | apply Rle_0_sqr]).
        assert (Hexp : (1 + u64) * (1 - (INR k' + 1) * u64)
                       = 1 - INR k' * u64 - (INR k' + 1) * (u64 * u64)) by ring.
        lra. }
  specialize (Hpow h Hlt).
  apply Rle_trans with (/ (1 - INR h * u64) - 1); [lra|].
  assert (Heq : / (1 - INR h * u64) - 1 = (INR h * u64) / (1 - INR h * u64)) by (field; lra).
  lra.
Qed.

(* Binary-tree summation rounding error bounded by gamma_u(height) * sum|x|. *)
Theorem tree_sum_error_bound :
  ∀ (t : red_tree),
    tree_all_finite t →
    Rabs (B2R (tree_sum_f64 t) - tree_sum_R t) <= gamma_u (tree_height t) * tree_sum_abs_R t.
Proof.
  induction t as [x | l IHl r IHr]; intro Hfin; simpl in *.
  - rewrite Rminus_diag, Rabs_R0. unfold gamma_u. simpl. lra.
  - destruct Hfin as [Hfl [Hfr Hfn]].
    specialize (IHl Hfl). specialize (IHr Hfr).
    assert (Hfl_out : is_finite (tree_sum_f64 l) = true).
    { clear -Hfl. destruct l; simpl in *; tauto. }
    assert (Hfr_out : is_finite (tree_sum_f64 r) = true).
    { clear -Hfr. destruct r; simpl in *; tauto. }
    pose proof (b64_plus_rel_error_exact_subnormal (tree_sum_f64 l) (tree_sum_f64 r) Hfl_out Hfr_out Hfn) as Hadd.
    set (sl := B2R (tree_sum_f64 l)) in *.
    set (sr := B2R (tree_sum_f64 r)) in *.
    set (hm := Nat.max (tree_height l) (tree_height r)) in *.
    assert (Hhl : gamma_u (tree_height l) <= gamma_u hm) by (apply gamma_u_mono; lia).
    assert (Hhr : gamma_u (tree_height r) <= gamma_u hm) by (apply gamma_u_mono; lia).
    assert (Hsum_err : Rabs ((sl + sr) - (tree_sum_R l + tree_sum_R r)) <=
                       gamma_u hm * (tree_sum_abs_R l + tree_sum_abs_R r)).
    { replace ((sl + sr) - (tree_sum_R l + tree_sum_R r))
        with ((sl - tree_sum_R l) + (sr - tree_sum_R r)) by ring.
      eapply Rle_trans; [apply Rabs_triang|].
      pose proof (tree_sum_abs_nonneg l). pose proof (tree_sum_abs_nonneg r). nra. }
    assert (Habs_slsr : Rabs (sl + sr) <= (1 + gamma_u hm) * (tree_sum_abs_R l + tree_sum_abs_R r)).
    { replace (sl + sr) with ((tree_sum_R l + tree_sum_R r) + ((sl + sr) - (tree_sum_R l + tree_sum_R r))) by ring.
      eapply Rle_trans; [apply Rabs_triang|].
      pose proof (tree_sum_R_le_abs l). pose proof (tree_sum_R_le_abs r).
      eapply Rle_trans.
      - apply Rplus_le_compat_r. apply Rabs_triang.
      - lra. }
    replace (B2R (b64_add (tree_sum_f64 l) (tree_sum_f64 r)) - (tree_sum_R l + tree_sum_R r))
      with ((B2R (b64_add (tree_sum_f64 l) (tree_sum_f64 r)) - (sl + sr))
            + ((sl + sr) - (tree_sum_R l + tree_sum_R r))) by ring.
    eapply Rle_trans; [apply Rabs_triang|].
    assert (Hu : 0 <= u64) by apply bpow_ge_0.
    unfold gamma_u in *. simpl in *. nra.
Qed.

Lemma sum_R_abs_nonneg :
  ∀ blocks, 0 <= sum_R (map tree_sum_abs_R blocks).
Proof.
  induction blocks as [|t rest IH]; simpl; [lra|].
  pose proof (tree_sum_abs_nonneg t). lra.
Qed.

Lemma seq_sum_f64_error_bound :
  ∀ (blocks : list red_tree) (acc : binary64) (acc_R acc_abs : R) (d_acc h_intra : nat),
    Forall tree_all_finite blocks →
    Forall (λ t, (tree_height t <= h_intra)%nat) blocks →
    seq_sum_all_finite acc (map tree_sum_f64 blocks) →
    0 <= acc_abs →
    Rabs acc_R <= acc_abs →
    Rabs (B2R acc - acc_R) <= gamma_u d_acc * acc_abs →
    Rabs (B2R (seq_sum_f64 acc (map tree_sum_f64 blocks)) - (acc_R + sum_R (map tree_sum_R blocks)))
    <= gamma_u (Nat.max d_acc h_intra + length blocks) * (acc_abs + sum_R (map tree_sum_abs_R blocks)).
Proof.
  induction blocks as [|t rest IH]; intros acc acc_R acc_abs d_acc h_intra Hfin Hht Hseq Hnn Habs Hacc;
    simpl in *.
  - rewrite Rplus_0_r, Rplus_0_r, Nat.add_0_r.
    eapply Rle_trans; [exact Hacc|].
    apply Rmult_le_compat_r; [exact Hnn|apply gamma_u_mono; lia].
  - inversion Hfin as [|? ? Htf Hfin_r]; subst.
    inversion Hht as [|? ? Hht_t Hht_r]; subst.
    destruct Hseq as [Hacc_fin [Ht_fin Hseq_r]].
    assert (Hnext_fin : is_finite (b64_add acc (tree_sum_f64 t)) = true).
    { clear -Hseq_r. destruct rest; simpl in Hseq_r; tauto. }
    pose proof (b64_plus_rel_error_exact_subnormal acc (tree_sum_f64 t) Hacc_fin Ht_fin Hnext_fin) as Hadd.
    pose proof (tree_sum_error_bound t Htf) as Hte.
    pose proof (tree_sum_abs_nonneg t) as Ht_nn.
    pose proof (tree_sum_R_le_abs t) as Ht_le.
    set (d0 := Nat.max d_acc h_intra).
    assert (Hg_acc : gamma_u d_acc <= gamma_u d0) by (apply gamma_u_mono; lia).
    assert (Hg_t : gamma_u (tree_height t) <= gamma_u d0) by (apply gamma_u_mono; lia).
    assert (Hg0_nn : 0 <= gamma_u d0) by apply gamma_u_nonneg.
    assert (Hu : 0 <= u64) by apply bpow_ge_0.
    assert (Hstep_lin : Rabs (B2R acc + B2R (tree_sum_f64 t) - (acc_R + tree_sum_R t))
                        <= gamma_u d0 * (acc_abs + tree_sum_abs_R t)).
    { replace (B2R acc + B2R (tree_sum_f64 t) - (acc_R + tree_sum_R t))
        with ((B2R acc - acc_R) + (B2R (tree_sum_f64 t) - tree_sum_R t)) by ring.
      eapply Rle_trans; [apply Rabs_triang|]. nra. }
    assert (Habs_sum : Rabs (B2R acc + B2R (tree_sum_f64 t))
                       <= (1 + gamma_u d0) * (acc_abs + tree_sum_abs_R t)).
    { replace (B2R acc + B2R (tree_sum_f64 t))
        with ((acc_R + tree_sum_R t) + (B2R acc + B2R (tree_sum_f64 t) - (acc_R + tree_sum_R t))) by ring.
      eapply Rle_trans; [apply Rabs_triang|].
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rabs_triang|]. lra. }
    assert (Hnext_err : Rabs (B2R (b64_add acc (tree_sum_f64 t)) - (acc_R + tree_sum_R t))
                        <= gamma_u (S d0) * (acc_abs + tree_sum_abs_R t)).
    { replace (B2R (b64_add acc (tree_sum_f64 t)) - (acc_R + tree_sum_R t))
        with ((B2R (b64_add acc (tree_sum_f64 t)) - (B2R acc + B2R (tree_sum_f64 t)))
              + (B2R acc + B2R (tree_sum_f64 t) - (acc_R + tree_sum_R t))) by ring.
      eapply Rle_trans; [apply Rabs_triang|].
      unfold gamma_u in *. cbn [pow]. nra. }
    assert (Hih := IH (b64_add acc (tree_sum_f64 t))
                      (acc_R + tree_sum_R t)
                      (acc_abs + tree_sum_abs_R t)
                      (S d0) h_intra Hfin_r Hht_r Hseq_r
                      ltac:(lra)
                      ltac:(eapply Rle_trans; [apply Rabs_triang|lra])
                      Hnext_err).
    replace (acc_R + (tree_sum_R t + sum_R (map tree_sum_R rest)))
      with (acc_R + tree_sum_R t + sum_R (map tree_sum_R rest)) by ring.
    replace (acc_abs + (tree_sum_abs_R t + sum_R (map tree_sum_abs_R rest)))
      with (acc_abs + tree_sum_abs_R t + sum_R (map tree_sum_abs_R rest)) by ring.
    eapply Rle_trans; [exact Hih|].
    apply Rmult_le_compat_r.
    + pose proof (sum_R_abs_nonneg rest). lra.
    + apply gamma_u_mono. unfold d0. lia.
Qed.

(* End-to-end two-pass error bound for intra-block height h_intra and B blocks. *)
Theorem two_pass_block_seq_sum_error_bound :
  ∀ (blocks : list red_tree) (h_intra : nat),
    Forall tree_all_finite blocks →
    Forall (λ t, (tree_height t <= h_intra)%nat) blocks →
    seq_sum_all_finite (B754_zero false) (map tree_sum_f64 blocks) →
    INR (h_intra + length blocks) * u64 < 1 →
    Rabs (B2R (seq_sum_f64 (B754_zero false) (map tree_sum_f64 blocks))
          - sum_R (map tree_sum_R blocks)) <=
      gamma_u (h_intra + length blocks) * sum_R (map tree_sum_abs_R blocks) ∧
    Rabs (B2R (seq_sum_f64 (B754_zero false) (map tree_sum_f64 blocks))
          - sum_R (map tree_sum_R blocks)) <=
      higham_gamma (h_intra + length blocks) * sum_R (map tree_sum_abs_R blocks).
Proof.
  intros blocks h_intra Hfin Hht Hseq Hsmall.
  assert (H0 : Rabs (B2R (B754_zero false : binary64) - 0) <= gamma_u 0%nat * 0).
  { simpl. rewrite Rminus_0_r, Rabs_R0, Rmult_0_r. lra. }
  assert (Hbase := seq_sum_f64_error_bound blocks (B754_zero false) 0 0 0%nat h_intra
                     Hfin Hht Hseq ltac:(lra) ltac:(rewrite Rabs_R0; lra) H0).
  rewrite Rplus_0_l, Rplus_0_l, Nat.max_0_l in Hbase.
  pose proof (sum_R_abs_nonneg blocks) as Hnn.
  assert (Hhg : gamma_u (h_intra + length blocks) <= higham_gamma (h_intra + length blocks))
    by (apply gamma_u_le_higham_gamma; exact Hsmall).
  split; [exact Hbase | nra].
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. SpMV Row Dot Product: Fused FMA (depth d) vs Non-Fused (depth d + 1)    *)
(* -------------------------------------------------------------------------- *)

Fixpoint dot_R (xs ys : list R) : R :=
  match xs, ys with
  | x :: xr, y :: yr => x * y + dot_R xr yr
  | _, _ => 0
  end.

Fixpoint dot_abs_R (xs ys : list R) : R :=
  match xs, ys with
  | x :: xr, y :: yr => Rabs (x * y) + dot_abs_R xr yr
  | _, _ => 0
  end.

Lemma dot_abs_nonneg : ∀ xs ys, 0 <= dot_abs_R xs ys.
Proof.
  induction xs as [|x xr IH]; intros [|y yr]; simpl; try lra.
  specialize (IH yr). pose proof (Rabs_pos (x * y)). lra.
Qed.

(* Unconditional IEEE-754 binary64 FLT bounds (valid on ALL reals, including
   subnormals, via Flocq's `error_N_FLT` — zero impossible rounding hypotheses!). *)
Theorem spmv_row_fma_depth_d_bound :
  ∀ (xs ys : list R) (fma_fold : R → list R → list R → R),
    length xs = length ys →
    (∀ acc, fma_fold acc [] [] = acc) →
    (∀ acc x y xr yr,
       fma_fold acc (x :: xr) (y :: yr) = fma_fold (fl64 (x * y + acc)) xr yr) →
    ∀ (acc0 : R),
      Rabs (fma_fold acc0 xs ys - (acc0 + dot_R xs ys)) <=
      gamma_u (length xs) * (Rabs acc0 + dot_abs_R xs ys)
      + INR (length xs) * (1 + gamma_u (length xs)) * eta64.
Proof.
  intros xs ys fma_fold Hlen Hnil Hstep.
  revert ys Hlen.
  induction xs as [|x xr IH]; intros [|y yr] Hlen acc0; simpl in *; try lia.
  - rewrite Hnil, Rplus_0_r, Rminus_diag, Rabs_R0. unfold gamma_u. simpl. lra.
  - inversion Hlen as [Hlen'].
    rewrite Hstep.
    set (acc1 := fl64 (x * y + acc0)).
    specialize (IH yr Hlen' acc1).
    assert (H1 : Rabs (acc1 - (x * y + acc0)) <= u64 * Rabs (x * y + acc0) + eta64)
      by apply fl64_error_unconditional.
    assert (Htri : Rabs (x * y + acc0) <= Rabs (x * y) + Rabs acc0) by apply Rabs_triang.
    assert (Hu : 0 <= u64) by apply bpow_ge_0.
    assert (Heta : 0 <= eta64) by apply bpow_ge_0.
    assert (H1_rhs : Rabs (acc1 - (x * y + acc0)) <= u64 * (Rabs (x * y) + Rabs acc0) + eta64)
      by nra.
    assert (Habs1 : Rabs acc1 <= (1 + u64) * (Rabs (x * y) + Rabs acc0) + eta64).
    { replace acc1 with ((x * y + acc0) + (acc1 - (x * y + acc0))) by ring.
      eapply Rle_trans; [apply Rabs_triang|lra]. }
    replace (fma_fold acc1 xr yr - (acc0 + (x * y + dot_R xr yr)))
      with ((fma_fold acc1 xr yr - (acc1 + dot_R xr yr)) + (acc1 - (x * y + acc0))) by ring.
    eapply Rle_trans; [apply Rabs_triang|].
    pose proof (dot_abs_nonneg xr yr).
    pose proof (Rabs_pos acc0). pose proof (Rabs_pos (x * y)).
    pose proof (gamma_u_nonneg (length xr)) as Hgnn.
    set (pk := (1 + u64) ^ length xr).
    assert (Hpk_eq : gamma_u (length xr) = pk - 1) by reflexivity.
    assert (Hpk_ge1 : 1 <= pk) by (unfold gamma_u in Hgnn; fold pk in Hgnn; lra).
    assert (Hih_rhs : Rabs (fma_fold acc1 xr yr - (acc1 + dot_R xr yr)) <=
                      (pk - 1) * ((1 + u64) * (Rabs (x * y) + Rabs acc0) + eta64 + dot_abs_R xr yr)
                      + INR (length xr) * pk * eta64).
    { eapply Rle_trans; [exact IH|].
      replace (1 + gamma_u (length xr)) with pk by lra.
      rewrite Hpk_eq.
      apply Rplus_le_compat_r. apply Rmult_le_compat_l; [lra|lra]. }
    replace (gamma_u (S (length xr))) with ((1 + u64) * pk - 1)
      by (unfold gamma_u, pk; cbn [pow]; ring).
    replace (1 + ((1 + u64) * pk - 1)) with ((1 + u64) * pk) by ring.
    assert (Halg_u : (pk - 1) * ((1 + u64) * (Rabs (x * y) + Rabs acc0) + dot_abs_R xr yr)
                     + u64 * (Rabs (x * y) + Rabs acc0)
                     <= ((1 + u64) * pk - 1) * (Rabs acc0 + (Rabs (x * y) + dot_abs_R xr yr))).
    { assert (0 <= u64 * dot_abs_R xr yr) by (apply Rmult_le_pos; assumption). nra. }
    assert (Halg_e : (pk - 1) * eta64 + INR (length xr) * pk * eta64 + eta64
                     <= (match length xr with O => 1 | S _ => INR (length xr) + 1 end) * ((1 + u64) * pk) * eta64).
    { assert (Hm : match length xr with O => 1 | S _ => INR (length xr) + 1 end = INR (length xr) + 1)
        by (destruct (length xr); simpl; ring).
      rewrite Hm.
      assert (Hlen_nn : 0 <= INR (length xr)) by apply pos_INR.
      assert (Hup : 0 <= u64 * pk) by nra.
      assert (Heq_lhs : (pk - 1) * eta64 + INR (length xr) * pk * eta64 + eta64
                        = (INR (length xr) + 1) * pk * eta64) by ring.
      rewrite Heq_lhs.
      assert (Hfac : (INR (length xr) + 1) * ((1 + u64) * pk) * eta64
                     - (INR (length xr) + 1) * pk * eta64
                     = (INR (length xr) + 1) * (u64 * pk * eta64)) by ring.
      assert (Hpos_d : 0 <= (INR (length xr) + 1) * (u64 * pk * eta64)).
      { apply Rmult_le_pos; [lra|apply Rmult_le_pos; [apply Rmult_le_pos; lra|exact Heta]]. }
      lra. }
    lra.
Qed.

(* Unfused multiply-then-add SpMV dot product (depth |xs| + 1, --fmad=false). *)
Theorem spmv_row_nofmad_depth_d1_bound :
  ∀ (xs ys : list R) (nofma_fold : R → list R → list R → R),
    length xs = length ys →
    (∀ acc, nofma_fold acc [] [] = acc) →
    (∀ acc x y xr yr,
       nofma_fold acc (x :: xr) (y :: yr) = nofma_fold (fl64 (fl64 (x * y) + acc)) xr yr) →
    ∀ (acc0 : R),
      Rabs (nofma_fold acc0 xs ys - (acc0 + dot_R xs ys)) <=
      gamma_u (S (length xs)) * (Rabs acc0 + dot_abs_R xs ys)
      + 2 * INR (length xs) * (1 + gamma_u (S (length xs))) * eta64.
Proof.
  intros xs ys nofma_fold Hlen Hnil Hstep.
  assert (Hsharp : ∀ (a b : list R), length a = length b → ∀ acc0,
    Rabs (nofma_fold acc0 a b - (acc0 + dot_R a b)) <=
    gamma_u (length a) * Rabs acc0 + gamma_u (S (length a)) * dot_abs_R a b
    + 2 * INR (length a) * (1 + gamma_u (S (length a))) * eta64).
  { induction a as [|x xr IH]; intros [|y yr] Hl acc0; simpl in *; try lia.
    - rewrite Hnil, Rplus_0_r, Rminus_diag, Rabs_R0.
      unfold gamma_u. cbn [pow]. lra.
    - inversion Hl as [Hl'].
      rewrite Hstep.
      set (p := fl64 (x * y)).
      set (acc1 := fl64 (p + acc0)).
      specialize (IH yr Hl' acc1).
      assert (Hp : Rabs (p - x * y) <= u64 * Rabs (x * y) + eta64) by apply fl64_error_unconditional.
      assert (H1 : Rabs (acc1 - (p + acc0)) <= u64 * Rabs (p + acc0) + eta64) by apply fl64_error_unconditional.
      assert (Hu : 0 <= u64) by apply bpow_ge_0.
      assert (Heta : 0 <= eta64) by apply bpow_ge_0.
      assert (Habs_p : Rabs p <= (1 + u64) * Rabs (x * y) + eta64).
      { replace p with (x * y + (p - x * y)) by ring.
        eapply Rle_trans; [apply Rabs_triang|lra]. }
      assert (Habs_pa : Rabs (p + acc0) <= (1 + u64) * Rabs (x * y) + eta64 + Rabs acc0).
      { eapply Rle_trans; [apply Rabs_triang|lra]. }
      assert (Habs1 : Rabs acc1 <= (1 + u64) * ((1 + u64) * Rabs (x * y) + eta64 + Rabs acc0) + eta64).
      { replace acc1 with ((p + acc0) + (acc1 - (p + acc0))) by ring.
        eapply Rle_trans; [apply Rabs_triang|nra]. }
      replace (nofma_fold acc1 xr yr - (acc0 + (x * y + dot_R xr yr)))
        with ((nofma_fold acc1 xr yr - (acc1 + dot_R xr yr)) + (acc1 - (p + acc0)) + (p - x * y)) by ring.
      eapply Rle_trans; [apply Rabs_triang|].
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rabs_triang|].
      pose proof (dot_abs_nonneg xr yr).
      pose proof (Rabs_pos acc0). pose proof (Rabs_pos (x * y)).
      set (pk := (1 + u64) ^ length xr).
      assert (Hg0 : gamma_u (length xr) = pk - 1) by reflexivity.
      assert (Hg1 : gamma_u (S (length xr)) = (1 + u64) * pk - 1) by (unfold gamma_u, pk; cbn [pow]; ring).
      assert (Hpk_ge1 : 1 <= pk) by (pose proof (gamma_u_nonneg (length xr)); lra).
      assert (Hterm_ih : gamma_u (length xr) * Rabs acc1
                         <= (pk - 1) * ((1 + u64) * ((1 + u64) * Rabs (x * y) + Rabs acc0) + (2 + u64) * eta64))
        by (rewrite Hg0; apply Rmult_le_compat_l; lra).
      assert (Hterm_1 : Rabs (acc1 - (p + acc0))
                        <= u64 * ((1 + u64) * Rabs (x * y) + Rabs acc0) + (1 + u64) * eta64)
        by nra.
      replace (gamma_u (S (S (length xr)))) with ((1 + u64) * ((1 + u64) * pk) - 1)
        by (unfold gamma_u, pk; cbn [pow]; ring).
      replace (1 + ((1 + u64) * ((1 + u64) * pk) - 1)) with ((1 + u64) * ((1 + u64) * pk)) by ring.
      replace (1 + gamma_u (S (length xr))) with ((1 + u64) * pk) by lra.
      assert (Hm_len : match length xr with O => 1 | S _ => INR (length xr) + 1 end = INR (length xr) + 1)
        by (destruct (length xr); simpl; ring).
      rewrite Hm_len.
      assert (Hacc_bd : (((pk - 1) * (1 + u64) + u64) * Rabs acc0)
                        <= ((1 + u64) * pk - 1) * Rabs acc0) by nra.
      assert (Hxy_bd : ((pk - 1) * ((1 + u64) * (1 + u64)) + u64 * (1 + u64) + u64) * Rabs (x * y)
                       <= ((1 + u64) * ((1 + u64) * pk) - 1) * Rabs (x * y)) by nra.
      assert (Hdot_bd : ((1 + u64) * pk - 1) * dot_abs_R xr yr
                        <= ((1 + u64) * ((1 + u64) * pk) - 1) * dot_abs_R xr yr).
      { assert (Hfac : ((1 + u64) * ((1 + u64) * pk) - 1) - ((1 + u64) * pk - 1)
                       = u64 * ((1 + u64) * pk)) by ring.
        assert (Hpos_d : 0 <= u64 * ((1 + u64) * pk) * dot_abs_R xr yr)
          by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact Hu|apply Rmult_le_pos; lra]|assumption]).
        nra. }
      assert (Heta_bd : (pk - 1) * (2 + u64) * eta64 + (1 + u64) * eta64 + eta64
                        + 2 * INR (length xr) * ((1 + u64) * pk) * eta64
                        <= 2 * (INR (length xr) + 1) * ((1 + u64) * ((1 + u64) * pk)) * eta64).
      { assert (Hlen_nn : 0 <= INR (length xr)) by apply pos_INR.
        assert (H1u : (pk - 1) * (2 + u64) + (1 + u64) + 1 = (2 + u64) * pk) by ring.
        assert (H2u : (2 + u64) * pk <= 2 * ((1 + u64) * (1 + u64) * pk)) by nra.
        assert (Hfac : 2 * (INR (length xr) + 1) * ((1 + u64) * ((1 + u64) * pk)) * eta64
                       - ((pk - 1) * (2 + u64) * eta64 + (1 + u64) * eta64 + eta64
                          + 2 * INR (length xr) * ((1 + u64) * pk) * eta64)
                       = ((2 * ((1 + u64) * (1 + u64) * pk) - (2 + u64) * pk)
                          + 2 * INR (length xr) * (u64 * (1 + u64) * pk)) * eta64) by ring.
        assert (Hp_pos : 0 <= ((2 * ((1 + u64) * (1 + u64) * pk) - (2 + u64) * pk)
                               + 2 * INR (length xr) * (u64 * (1 + u64) * pk)) * eta64).
        { apply Rmult_le_pos; [|exact Heta].
          apply Rplus_le_le_0_compat; [lra|].
          apply Rmult_le_pos; [lra|apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra]]. }
        lra. }
      rewrite Hg1 in IH |- *. lra. }
  intro acc0.
  pose proof (Hsharp xs ys Hlen acc0) as Hs.
  pose proof (gamma_u_mono (length xs) (S (length xs)) (Nat.le_succ_diag_r _)) as Hm.
  pose proof (Rabs_pos acc0).
  nra.
Qed.
