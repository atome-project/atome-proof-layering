(* SPDX-License-Identifier: MIT *)
(* ========================================================================== *)
(* M11.2 — Rocq Layer 1 Proofs: L1_5_F32Precond                               *)
(*                                                                            *)
(* Scope:                                                                     *)
(*   - Normal-range binary32 reciprocal and binary64 -> binary32 cast safety  *)
(*   - 2x2 block-Jacobi diagonal preconditioner applied to binary64 residuals *)
(*                                                                            *)
(* Purpose:                                                                   *)
(*   Certifies normal-range IEEE-754 binary32 reciprocal safety, binary64->   *)
(*   binary32 conversion error, and forward error of the mixed-precision      *)
(*   2x2 block-Jacobi preconditioner applied to binary64 residuals.           *)
(* ========================================================================== *)

From Stdlib Require Import Utf8 Reals ZArith Lra Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Flocq.Prop Require Import Relative.
Open Scope R_scope.

(* -------------------------------------------------------------------------- *)
(* 1. IEEE-754 binary32 & binary64 Formats (Single-NaN Model)                 *)
(* -------------------------------------------------------------------------- *)

Definition binary32 : Type := binary_float 24 128.
Definition binary64 : Type := binary_float 53 1024.

Definition fexp32 : Z → Z := FLT_exp (-149) 24.
Definition fexp64 : Z → Z := FLT_exp (-1074) 53.

#[export] Instance prec24_pos : Prec_gt_0 24 := eq_refl.
#[export] Instance prec53_pos : Prec_gt_0 53 := eq_refl.
#[export] Instance prec24_lt_128 : Prec_lt_emax 24 128 := eq_refl.
#[export] Instance prec53_lt_1024 : Prec_lt_emax 53 1024 := eq_refl.
#[export] Instance fexp32_valid : Valid_exp fexp32 := FLT_exp_valid (-149) 24.
#[export] Instance fexp64_valid : Valid_exp fexp64 := FLT_exp_valid (-1074) 53.

Definition u32 : R := bpow radix2 (-24).
Definition u64 : R := bpow radix2 (-53).

Definition fl32 (x : R) : R := round radix2 fexp32 ZnearestE x.
Definition fl64 (x : R) : R := round radix2 fexp64 ZnearestE x.

Definition b32_one : binary32 := Bone.

Lemma b32_one_finite : is_finite b32_one = true.
Proof. reflexivity. Qed.

Lemma b32_one_B2R : B2R b32_one = 1.
Proof. exact (Bone_correct 24 128 eq_refl eq_refl). Qed.

(* Exact IEEE-754 round-to-nearest-even binary64 -> binary32 conversion. *)
Definition b64_to_b32 (m : binary64) : binary32 :=
  match m with
  | B754_zero s => B754_zero s
  | B754_infinity s => B754_infinity s
  | B754_nan => B754_nan
  | B754_finite s mant e _ =>
    binary_normalize 24 128 prec24_pos prec24_lt_128 mode_NE (cond_Zopp s (Zpos mant)) e s
  end.

(* -------------------------------------------------------------------------- *)
(* 2. Normal-Range binary32 Reciprocal Safety                                 *)
(* -------------------------------------------------------------------------- *)

Lemma fl32_relative_error_normal :
  ∀ x : R,
    bpow radix2 (-126) <= Rabs x →
    Rabs (fl32 x - x) <= u32 * Rabs x.
Proof.
  intros x Hx.
  unfold fl32, u32.
  pose proof (relative_error_N_FLT_ex radix2 (-149) 24 (eq_refl _) (λ n, negb (Z.even n)) x) as H.
  assert (Hx' : bpow radix2 (-149 + 24 - 1) <= Rabs x).
  { replace (-149 + 24 - 1)%Z with (-126)%Z by lia. exact Hx. }
  destruct (H Hx') as [eps [Heps Heq]].
  unfold fl32, fexp32.
  replace (round radix2 (FLT_exp (-149) 24) ZnearestE x) with (x * (1 + eps)) by (symmetry; exact Heq).
  replace (x * (1 + eps) - x) with (eps * x) by ring.
  rewrite Rabs_mult.
  apply Rmult_le_compat_r; [apply Rabs_pos|].
  eapply Rle_trans; [exact Heps|].
  change (bpow radix2 (- (24) + 1)) with (bpow radix2 (1 + -24)).
  rewrite bpow_plus. change (bpow radix2 1) with 2. lra.
Qed.

Lemma inv_normal_range :
  ∀ x : R,
    bpow radix2 (-126) <= Rabs x <= bpow radix2 126 →
    bpow radix2 (-126) <= Rabs (/ x) <= bpow radix2 126.
Proof.
  intros x [Hlo Hhi].
  assert (Hxpos : 0 < Rabs x) by (eapply Rlt_le_trans; [apply bpow_gt_0|exact Hlo]).
  assert (Hxne : x ≠ 0) by (intro H; subst; rewrite Rabs_R0 in Hxpos; lra).
  rewrite Rabs_inv by exact Hxne.
  split.
  - apply Rle_trans with (/ bpow radix2 126).
    + rewrite <- bpow_opp. apply bpow_le. lia.
    + apply Rinv_le_contravar; [exact Hxpos|exact Hhi].
  - apply Rle_trans with (/ bpow radix2 (-126)).
    + apply Rinv_le_contravar; [apply bpow_gt_0|exact Hlo].
    + rewrite <- bpow_opp. apply bpow_le. lia.
Qed.

Lemma fl32_preserves_normal_range :
  ∀ x : R,
    bpow radix2 (-126) <= Rabs x <= bpow radix2 126 →
    bpow radix2 (-126) <= Rabs (fl32 x) <= bpow radix2 126.
Proof.
  intros x [Hlo Hhi].
  split.
  - assert (Hfmt_lo : generic_format radix2 fexp32 (bpow radix2 (-126))).
    { apply generic_format_bpow. unfold fexp32, FLT_exp. lia. }
    destruct (Rle_or_lt 0 x) as [Hxpos|Hxneg].
    + rewrite Rabs_right in Hlo by lra.
      assert (Hle : bpow radix2 (-126) <= fl32 x).
      { unfold fl32.
        rewrite <- (round_generic radix2 fexp32 ZnearestE (bpow radix2 (-126)) Hfmt_lo).
        apply round_le; [exact fexp32_valid|apply valid_rnd_N|exact Hlo]. }
      rewrite Rabs_right by (pose proof (bpow_gt_0 radix2 (-126)); lra). exact Hle.
    + rewrite Rabs_left in Hlo by lra.
      assert (Hfmt_nlo : generic_format radix2 fexp32 (- bpow radix2 (-126))).
      { apply generic_format_opp. exact Hfmt_lo. }
      assert (Hle : fl32 x <= - bpow radix2 (-126)).
      { unfold fl32.
        rewrite <- (round_generic radix2 fexp32 ZnearestE (- bpow radix2 (-126)) Hfmt_nlo).
        apply round_le; [exact fexp32_valid|apply valid_rnd_N|lra]. }
      rewrite Rabs_left by (pose proof (bpow_gt_0 radix2 (-126)); lra). lra.
  - assert (Hfmt_hi : generic_format radix2 fexp32 (bpow radix2 126)).
    { apply generic_format_bpow. unfold fexp32, FLT_exp. lia. }
    destruct (Rle_or_lt 0 x) as [Hxpos|Hxneg].
    + rewrite Rabs_right in Hhi by lra.
      assert (Hle : fl32 x <= bpow radix2 126).
      { unfold fl32.
        rewrite <- (round_generic radix2 fexp32 ZnearestE (bpow radix2 126) Hfmt_hi).
        apply round_le; [exact fexp32_valid|apply valid_rnd_N|exact Hhi]. }
      assert (Hnn : 0 <= fl32 x).
      { unfold fl32. rewrite <- (round_0 radix2 fexp32 ZnearestE).
        apply round_le; [exact fexp32_valid|apply valid_rnd_N|exact Hxpos]. }
      rewrite Rabs_right by lra. exact Hle.
    + rewrite Rabs_left in Hhi by lra.
      assert (Hfmt_nhi : generic_format radix2 fexp32 (- bpow radix2 126)).
      { apply generic_format_opp. exact Hfmt_hi. }
      assert (Hle : - bpow radix2 126 <= fl32 x).
      { unfold fl32.
        rewrite <- (round_generic radix2 fexp32 ZnearestE (- bpow radix2 126) Hfmt_nhi).
        apply round_le; [exact fexp32_valid|apply valid_rnd_N|lra]. }
      assert (Hnp : fl32 x <= 0).
      { unfold fl32. rewrite <- (round_0 radix2 fexp32 ZnearestE).
        apply round_le; [exact fexp32_valid|apply valid_rnd_N|lra]. }
      rewrite Rabs_left1 by lra. lra.
Qed.

(* Reciprocal of a normal binary32 in [2^-126, 2^126] stays finite normal
   and achieves relative error <= u32 = 2^-24. *)
Theorem binary32_normal_reciprocal_finite_normal :
  ∀ (d : binary32),
    is_finite d = true →
    bpow radix2 (-126) <= Rabs (B2R d) <= bpow radix2 126 →
    let inv := Bdiv mode_NE b32_one d in
    is_finite inv = true ∧
    bpow radix2 (-126) <= Rabs (B2R inv) <= bpow radix2 126 ∧
    Rabs (B2R inv - / B2R d) <= u32 * Rabs (/ B2R d).
Proof.
  intros d Hfin Hd inv.
  pose proof (inv_normal_range (B2R d) Hd) as Hinv_rng.
  assert (Hd_ne : B2R d ≠ 0).
  { intro H0. rewrite H0, Rabs_R0 in Hd. pose proof (bpow_gt_0 radix2 (-126)). lra. }
  assert (Hfl_rng : bpow radix2 (-126) <= Rabs (fl32 (1 / B2R d)) <= bpow radix2 126).
  { unfold Rdiv. rewrite Rmult_1_l. apply fl32_preserves_normal_range. exact Hinv_rng. }
  assert (Hlt_emax : Rabs (fl32 (B2R b32_one / B2R d)) < bpow radix2 128).
  { rewrite b32_one_B2R. eapply Rle_lt_trans; [exact (proj2 Hfl_rng)|].
    apply bpow_lt. lia. }
  pose proof (Bdiv_correct 24 128 prec24_pos prec24_lt_128 mode_NE b32_one d Hd_ne) as Hdiv.
  change (SpecFloat.fexp 24 128) with fexp32 in Hdiv.
  change (round_mode mode_NE) with ZnearestE in Hdiv.
  fold (fl32 (B2R b32_one / B2R d)) in Hdiv.
  rewrite (Rlt_bool_true _ _ Hlt_emax) in Hdiv.
  destruct Hdiv as [Hval [Hinv_fin _]].
  fold inv in Hval, Hinv_fin.
  rewrite b32_one_B2R in Hval. unfold Rdiv in Hval. rewrite Rmult_1_l in Hval.
  unfold Rdiv in Hfl_rng. rewrite Rmult_1_l in Hfl_rng.
  rewrite b32_one_finite in Hinv_fin.
  repeat split.
  - exact Hinv_fin.
  - rewrite Hval. exact (proj1 Hfl_rng).
  - rewrite Hval. exact (proj2 Hfl_rng).
  - rewrite Hval. apply fl32_relative_error_normal. exact (proj1 Hinv_rng).
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. binary64 -> binary32 Conversion Safety for 2x2 Diagonal Inverse         *)
(* -------------------------------------------------------------------------- *)

(* Rounding a binary64 in {0} union [2^-126, 2^126] to binary32 is finite
   and incurs relative error <= u32 = 2^-24. *)
Theorem binary64_to_binary32_normal_safe :
  ∀ (m : binary64),
    is_finite m = true →
    (B2R m = 0 ∨ bpow radix2 (-126) <= Rabs (B2R m) <= bpow radix2 126) →
    let m32 := b64_to_b32 m in
    is_finite m32 = true ∧
    Rabs (B2R m32 - B2R m) <= u32 * Rabs (B2R m).
Proof.
  intros m Hfin Hrng m32.
  destruct m as [s | s | | s mant e Hvalid]; simpl in Hfin; try discriminate.
  - simpl. rewrite Rminus_diag, Rabs_R0, Rmult_0_r. split; [reflexivity|lra].
  - unfold m32, b64_to_b32.
    assert (Heq_m : B2R (B754_finite s mant e Hvalid) = F2R (Float radix2 (cond_Zopp s (Zpos mant)) e))
      by reflexivity.
    destruct Hrng as [Hz | Hnorm].
    + exfalso. rewrite Heq_m in Hz.
      unfold F2R in Hz. simpl in Hz.
      apply Rmult_integral in Hz as [Hz|Hz].
      * apply eq_IZR in Hz. destruct s; simpl in Hz; discriminate.
      * pose proof (bpow_gt_0 radix2 e). lra.
    + pose proof (fl32_preserves_normal_range (B2R (B754_finite s mant e Hvalid)) Hnorm) as Hfl_rng.
      assert (Hlt : Rabs (fl32 (B2R (B754_finite s mant e Hvalid))) < bpow radix2 128).
      { eapply Rle_lt_trans; [exact (proj2 Hfl_rng)|apply bpow_lt; lia]. }
      pose proof (binary_normalize_correct 24 128 prec24_pos prec24_lt_128 mode_NE (cond_Zopp s (Zpos mant)) e s) as Hbn.
      change (SpecFloat.fexp 24 128) with fexp32 in Hbn.
      change (round_mode mode_NE) with ZnearestE in Hbn.
      cbn zeta in Hbn.
      change (Defs.F2R {| Defs.Fnum := cond_Zopp s (Zpos mant); Defs.Fexp := e |})
        with (B2R (B754_finite s mant e Hvalid)) in Hbn.
      fold (fl32 (B2R (B754_finite s mant e Hvalid))) in Hbn.
      rewrite (Rlt_bool_true _ _ Hlt) in Hbn.
      destruct Hbn as [Hval [Hfin32 _]].
      split; [exact Hfin32|].
      rewrite Hval. apply fl32_relative_error_normal. exact (proj1 Hnorm).
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. Forward Error of Mixed-Precision 2x2 Block-Jacobi Preconditioner        *)
(* -------------------------------------------------------------------------- *)

Definition eta64 : R := bpow radix2 (-1075).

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

(* Forward error bound for one row of a binary32-stored 2x2 diagonal inverse
   applied to a binary64 residual vector in binary64 arithmetic. *)
Lemma row2_precond_f32_f64_err :
  ∀ (m0 m1 a0 a1 r0 r1 M_inf R_inf : R),
    0 <= M_inf → 0 <= R_inf →
    Rabs m0 <= M_inf → Rabs m1 <= M_inf →
    Rabs r0 <= R_inf → Rabs r1 <= R_inf →
    Rabs (a0 - m0) <= u32 * Rabs m0 →
    Rabs (a1 - m1) <= u32 * Rabs m1 →
    let p0 := fl64 (a0 * r0) in
    let p1 := fl64 (a1 * r1) in
    let z  := fl64 (p0 + p1) in
    Rabs (z - (m0 * r0 + m1 * r1)) <=
      2 * (u32 + 2 * u64 + 2 * u32 * u64 + u64 * u64 + u32 * u64 * u64) * M_inf * R_inf
      + 3 * (1 + u64) * eta64.
Proof.
  intros m0 m1 a0 a1 r0 r1 M_inf R_inf HM HR Hm0 Hm1 Hr0 Hr1 Ha0 Ha1 p0 p1 z.
  assert (Hp0 : Rabs (p0 - a0 * r0) <= u64 * Rabs (a0 * r0) + eta64) by apply fl64_error_unconditional.
  assert (Hp1 : Rabs (p1 - a1 * r1) <= u64 * Rabs (a1 * r1) + eta64) by apply fl64_error_unconditional.
  assert (Hz  : Rabs (z - (p0 + p1)) <= u64 * Rabs (p0 + p1) + eta64) by apply fl64_error_unconditional.
  assert (Hu32 : 0 <= u32) by apply bpow_ge_0.
  assert (Hu64 : 0 <= u64) by apply bpow_ge_0.
  assert (Heta : 0 <= eta64) by apply bpow_ge_0.
  assert (Habs_a0 : Rabs a0 <= (1 + u32) * M_inf).
  { replace a0 with (m0 + (a0 - m0)) by ring.
    eapply Rle_trans; [apply Rabs_triang|]. nra. }
  assert (Habs_a1 : Rabs a1 <= (1 + u32) * M_inf).
  { replace a1 with (m1 + (a1 - m1)) by ring.
    eapply Rle_trans; [apply Rabs_triang|]. nra. }
  assert (Habs_p0 : Rabs p0 <= (1 + u64) * (1 + u32) * M_inf * R_inf + eta64).
  { replace p0 with (a0 * r0 + (p0 - a0 * r0)) by ring.
    eapply Rle_trans; [apply Rabs_triang|].
    rewrite Rabs_mult in Hp0 |- *.
    assert (Hprod : Rabs a0 * Rabs r0 <= (1 + u32) * M_inf * R_inf).
    { apply Rmult_le_compat; try apply Rabs_pos; assumption. }
    nra. }
  assert (Habs_p1 : Rabs p1 <= (1 + u64) * (1 + u32) * M_inf * R_inf + eta64).
  { replace p1 with (a1 * r1 + (p1 - a1 * r1)) by ring.
    eapply Rle_trans; [apply Rabs_triang|].
    rewrite Rabs_mult in Hp1 |- *.
    assert (Hprod : Rabs a1 * Rabs r1 <= (1 + u32) * M_inf * R_inf).
    { apply Rmult_le_compat; try apply Rabs_pos; assumption. }
    nra. }
  replace (z - (m0 * r0 + m1 * r1))
    with ((z - (p0 + p1)) + (p0 - a0 * r0) + (p1 - a1 * r1)
          + (a0 - m0) * r0 + (a1 - m1) * r1) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  eapply Rle_trans; [apply Rplus_le_compat_r; apply Rabs_triang|].
  eapply Rle_trans; [apply Rplus_le_compat_r; apply Rplus_le_compat_r; apply Rabs_triang|].
  eapply Rle_trans; [apply Rplus_le_compat_r; apply Rplus_le_compat_r; apply Rplus_le_compat_r; apply Rabs_triang|].
  rewrite !Rabs_mult in Hp0, Hp1 |- *.
  assert (Hp0_err : Rabs (p0 - a0 * r0) <= u64 * (1 + u32) * M_inf * R_inf + eta64).
  { eapply Rle_trans; [exact Hp0|].
    assert (Rabs a0 * Rabs r0 <= (1 + u32) * M_inf * R_inf)
      by (apply Rmult_le_compat; try apply Rabs_pos; assumption).
    nra. }
  assert (Hp1_err : Rabs (p1 - a1 * r1) <= u64 * (1 + u32) * M_inf * R_inf + eta64).
  { eapply Rle_trans; [exact Hp1|].
    assert (Rabs a1 * Rabs r1 <= (1 + u32) * M_inf * R_inf)
      by (apply Rmult_le_compat; try apply Rabs_pos; assumption).
    nra. }
  assert (Hz_bd : Rabs (z - (p0 + p1)) <= 2 * u64 * (1 + u64) * (1 + u32) * M_inf * R_inf + (1 + 2 * u64) * eta64).
  { eapply Rle_trans; [exact Hz|].
    assert (Hpp : Rabs (p0 + p1) <= Rabs p0 + Rabs p1) by apply Rabs_triang.
    nra. }
  assert (Hd0 : Rabs (a0 - m0) * Rabs r0 <= u32 * M_inf * R_inf).
  { assert (Rabs (a0 - m0) <= u32 * M_inf) by nra.
    apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  assert (Hd1 : Rabs (a1 - m1) * Rabs r1 <= u32 * M_inf * R_inf).
  { assert (Rabs (a1 - m1) <= u32 * M_inf) by nra.
    apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  rewrite (Rabs_mult (a1 - m1) r1).
  nra.
Qed.

(* Full 2x2 block-Jacobi mixed-precision forward error bound with eps < 1e-5. *)
Theorem block2x2_diag_precond_f32_rel_err :
  ∀ (m00 m01 m10 m11 : binary64) (r0 r1 : R) (M_inf R_inf : R),
    is_finite m00 = true → is_finite m01 = true →
    is_finite m10 = true → is_finite m11 = true →
    0 <= M_inf → 0 <= R_inf →
    Rabs (B2R m00) <= M_inf → Rabs (B2R m01) <= M_inf →
    Rabs (B2R m10) <= M_inf → Rabs (B2R m11) <= M_inf →
    Rabs r0 <= R_inf → Rabs r1 <= R_inf →
    (B2R m00 = 0 ∨ bpow radix2 (-126) <= Rabs (B2R m00) <= bpow radix2 126) →
    (B2R m01 = 0 ∨ bpow radix2 (-126) <= Rabs (B2R m01) <= bpow radix2 126) →
    (B2R m10 = 0 ∨ bpow radix2 (-126) <= Rabs (B2R m10) <= bpow radix2 126) →
    (B2R m11 = 0 ∨ bpow radix2 (-126) <= Rabs (B2R m11) <= bpow radix2 126) →
    let a00 := B2R (b64_to_b32 m00) in
    let a01 := B2R (b64_to_b32 m01) in
    let a10 := B2R (b64_to_b32 m10) in
    let a11 := B2R (b64_to_b32 m11) in
    let z0 := fl64 (fl64 (a00 * r0) + fl64 (a01 * r1)) in
    let z1 := fl64 (fl64 (a10 * r0) + fl64 (a11 * r1)) in
    let eps := 2 * (u32 + 2 * u64 + 2 * u32 * u64 + u64 * u64 + u32 * u64 * u64) in
    Rabs (z0 - (B2R m00 * r0 + B2R m01 * r1)) <= eps * M_inf * R_inf + 3 * (1 + u64) * eta64 ∧
    Rabs (z1 - (B2R m10 * r0 + B2R m11 * r1)) <= eps * M_inf * R_inf + 3 * (1 + u64) * eta64 ∧
    eps < 1 / 100000.
Proof.
  intros m00 m01 m10 m11 r0 r1 M_inf R_inf
         F00 F01 F10 F11 HM HR B00 B01 B10 B11 Hr0 Hr1
         N00 N01 N10 N11 a00 a01 a10 a11 z0 z1 eps.
  destruct (binary64_to_binary32_normal_safe m00 F00 N00) as [_ E00].
  destruct (binary64_to_binary32_normal_safe m01 F01 N01) as [_ E01].
  destruct (binary64_to_binary32_normal_safe m10 F10 N10) as [_ E10].
  destruct (binary64_to_binary32_normal_safe m11 F11 N11) as [_ E11].
  split.
  - apply row2_precond_f32_f64_err; assumption.
  - split.
    + apply row2_precond_f32_f64_err; assumption.
    + unfold eps, u32, u64.
      assert (H32 : bpow radix2 (-24) = / 16777216) by reflexivity.
      assert (H64 : bpow radix2 (-53) <= bpow radix2 (-24)) by (apply bpow_le; lia).
      assert (Hp32 : 0 <= bpow radix2 (-24)) by apply bpow_ge_0.
      assert (Hp64 : 0 <= bpow radix2 (-53)) by apply bpow_ge_0.
      rewrite H32 in H64, Hp32 |- *.
      nra.
Qed.
