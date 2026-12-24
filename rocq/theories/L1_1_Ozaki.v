(* SPDX-License-Identifier: MIT *)
(* ========================================================================== *)
(* M11.1 — Rocq Layer 1 Proofs: L1_1_Ozaki                                    *)
(*                                                                            *)
(* Scope:                                                                     *)
(*   - Multi-slice INT8 -> i64 -> binary64 dot-product reconstruction bounds  *)
(*   - Tiled mma.sync.m16n8k32 vs. flat __dp4a integer sum equivalence        *)
(*                                                                            *)
(* Mathematical attribution:                                                  *)
(*   Proves the classical Ozaki multi-slice INT8 -> i64 -> FP64 GEMM scheme   *)
(*   (Ozaki et al., 2012; Ootomo et al., 2024). Arithmetic Tensor Geometry's  *)
(*   Two-Error decomposition (Y = Z_b + G_q + L) provides conceptual framing. *)
(*                                                                            *)
(* Explicit hypotheses & caveats preserved in theorem statements:             *)
(*   1. Bounded intra-row dynamic range: |a_{r,j}| <= 2^{e_a} and             *)
(*      |b_{c,j}| <= 2^{e_b}. Rows mixing extreme magnitudes lose mantissa    *)
(*      bits on tiny entries unless further split or equilibrated.            *)
(*   2. Signed slice entries in [-127, 127], width w = 7 bits, 1 <= S <= 8,   *)
(*      triangular pruning s_a + s_b < S, effective precision b = 7*S - 1.    *)
(*   3. Exact binary64 reconstruction via ldexp(fl64(1/127^2), e_a+e_b-7d)    *)
(*      incurs up to 0.5 ulp from rounding 1/127^2.                           *)
(* ========================================================================== *)

From Stdlib Require Import Utf8 ZArith Reals Lra Lia List Bool.
From Flocq Require Import Core.Core.
From Flocq.Prop Require Import Relative.

Import ListNotations.

(* -------------------------------------------------------------------------- *)
(* 1. Ozaki Bit-Budget Constants & Integer Non-Overflow (C43)                 *)
(* -------------------------------------------------------------------------- *)

Module OzakiZ.
Open Scope Z_scope.

Definition OZAKI_SLICE_BITS : Z := 7.
Definition OZAKI_MAX_SLICES : Z := 8.
Definition OZAKI_PROD_BOUND : Z := 16129. (* 127 * 127 *)
Definition OZAKI_MAX_K_I32_SAFE : Z := 133144.

Definition b_eff (S : Z) : Z := OZAKI_SLICE_BITS * S - 1.
Definition q_guard (S : Z) : Z := OZAKI_SLICE_BITS * S + 2.

Theorem ozaki_guard_bits_ge_b_plus_2 :
  ∀ S : Z, 1 <= S <= OZAKI_MAX_SLICES → q_guard S >= b_eff S + 2.
Proof.
  intros S HS. unfold q_guard, b_eff, OZAKI_SLICE_BITS. lia.
Qed.

Theorem ozaki_prod_bound_exact : 127 * 127 = OZAKI_PROD_BOUND.
Proof. reflexivity. Qed.

Fixpoint z_dot (a b : list Z) : Z :=
  match a, b with
  | x :: xs, y :: ys => x * y + z_dot xs ys
  | _, _ => 0
  end.

Lemma z_dot_abs_bound :
  ∀ (a b : list Z),
    length a = length b →
    Forall (λ x, -127 <= x <= 127) a →
    Forall (λ y, -127 <= y <= 127) b →
    Z.abs (z_dot a b) <= Z.of_nat (length a) * OZAKI_PROD_BOUND.
Proof.
  induction a as [|x xs IH]; intros [|y ys] Hlen Ha Hb; simpl in *; try lia.
  - inversion Ha as [|? ? Hx Hxs]; subst.
    inversion Hb as [|? ? Hy Hys]; subst.
    assert (Heq : length xs = length ys) by lia.
    specialize (IH ys Heq Hxs Hys).
    unfold OZAKI_PROD_BOUND in *.
    assert (Hxy : Z.abs (x * y) <= 16129) by nia.
    assert (Hlen_step : Z.of_nat (Datatypes.S (length xs)) = Z.of_nat (length xs) + 1) by lia.
    lia.
Qed.

(* Signed 32-bit dot-product accumulator stays within i32 for k <= 133144. *)
Theorem ozaki_i32_slice_no_overflow :
  ∀ (k : Z) (a b : list Z),
    0 <= k <= OZAKI_MAX_K_I32_SAFE →
    length a = Z.to_nat k →
    length b = Z.to_nat k →
    Forall (λ x, -127 <= x <= 127) a →
    Forall (λ y, -127 <= y <= 127) b →
    -2^31 <= z_dot a b <= 2^31 - 1.
Proof.
  intros k a b Hk Hla Hlb Ha Hb.
    assert (Hlen : length a = length b) by lia.
    pose proof (z_dot_abs_bound a b Hlen Ha Hb) as Hbd.
    rewrite Hla, Z2Nat.id in Hbd by lia.
  unfold OZAKI_MAX_K_I32_SAFE, OZAKI_PROD_BOUND in *.
  lia.
Qed.

(* Sharpness witness: k = 133145 can exceed INT32_MAX = 2^31 - 1. *)
Theorem ozaki_i32_max_k_sharp :
  (OZAKI_MAX_K_I32_SAFE + 1) * OZAKI_PROD_BOUND > 2^31 - 1.
Proof.
  unfold OZAKI_MAX_K_I32_SAFE, OZAKI_PROD_BOUND. lia.
Qed.

(* Anti-diagonal sum of cross-slice integer dot products on diagonal d. *)
Fixpoint z_diag_acc (A B : nat → list Z) (d : nat) : Z :=
  match d with
  | O => z_dot (A O) (B O)
  | S d' => z_dot (A (S d')) (B O) + z_diag_acc A (λ j, B (S j)) d'
  end.

Lemma z_diag_acc_abs_bound :
  ∀ (d k : nat) (A B : nat → list Z),
    (∀ s, (s <= d)%nat → length (A s) = k ∧ Forall (λ x, -127 <= x <= 127) (A s)) →
    (∀ s, (s <= d)%nat → length (B s) = k ∧ Forall (λ y, -127 <= y <= 127) (B s)) →
    Z.abs (z_diag_acc A B d) <= Z.of_nat (S d) * Z.of_nat k * OZAKI_PROD_BOUND.
Proof.
  induction d as [|d' IH]; intros k A B HA HB; cbn [z_diag_acc].
  - destruct (HA O (Nat.le_refl _)) as [Hla Hfa].
    destruct (HB O (Nat.le_refl _)) as [Hlb Hfb].
    pose proof (z_dot_abs_bound (A O) (B O) (eq_trans Hla (eq_sym Hlb)) Hfa Hfb) as Hbd.
    rewrite Hla in Hbd.
    apply Z.le_trans with (Z.of_nat k * OZAKI_PROD_BOUND); [exact Hbd|].
    destruct (Z.of_nat k); simpl; unfold OZAKI_PROD_BOUND; lia.
  - destruct (HA (S d') (Nat.le_refl _)) as [Hla Hfa].
    destruct (HB O (Nat.le_0_l _)) as [Hlb Hfb].
    pose proof (z_dot_abs_bound (A (S d')) (B O) (eq_trans Hla (eq_sym Hlb)) Hfa Hfb) as Hbd.
    rewrite Hla in Hbd.
    assert (IH' := IH k A (λ j, B (S j))).
    assert (spec_HA : ∀ s, (s <= d')%nat → length (A s) = k ∧ Forall (λ x, -127 <= x <= 127) (A s)).
    { intros s Hs. apply HA. lia. }
    assert (spec_HB : ∀ s, (s <= d')%nat → length (B (S s)) = k ∧ Forall (λ y, -127 <= y <= 127) (B (S s))).
    { intros s Hs. apply HB. lia. }
    specialize (IH' spec_HA spec_HB).
    assert (Hstep : Z.of_nat (S (S d')) = Z.of_nat (S d') + 1) by lia.
    eapply Z.le_trans; [apply Z.abs_triangle|].
    rewrite Hstep.
    replace ((Z.of_nat (S d') + 1) * Z.of_nat k * OZAKI_PROD_BOUND)
      with (Z.of_nat k * OZAKI_PROD_BOUND + Z.of_nat (S d') * Z.of_nat k * OZAKI_PROD_BOUND) by ring.
    apply Z.add_le_mono; assumption.
Qed.

(* Signed 64-bit modular wraparound identity: when |x| < 2^62 < 2^63 - 1,
   modular reduction into [-2^63, 2^63 - 1] is the identity (G_q = 0). *)
Definition wrap_i64 (x : Z) : Z :=
  ((x + 2^63) mod 2^64) - 2^63.

Lemma wrap_i64_exact :
  ∀ x : Z, -2^63 <= x <= 2^63 - 1 → wrap_i64 x = x.
Proof.
  intros x Hx. unfold wrap_i64.
  rewrite Z.mod_small; lia.
Qed.

(* Guarantees zero signed 64-bit wraparound across all S cross-slice diagonals. *)
Theorem ozaki_i64_cross_slice_wraparound_free :
  ∀ (S k d : Z) (A B : nat → list Z),
    1 <= S <= OZAKI_MAX_SLICES →
    0 <= k →
    0 <= d < S →
    S * k * OZAKI_PROD_BOUND < 2^62 →
    (∀ s, (s <= Z.to_nat d)%nat →
      length (A s) = Z.to_nat k ∧ Forall (λ x, -127 <= x <= 127) (A s)) →
    (∀ s, (s <= Z.to_nat d)%nat →
      length (B s) = Z.to_nat k ∧ Forall (λ y, -127 <= y <= 127) (B s)) →
    let acc := z_diag_acc A B (Z.to_nat d) in
    Z.abs acc < 2^62 ∧ wrap_i64 acc = acc.
Proof.
  intros S k d A B HS Hk Hd Hlim HA HB.
  simpl.
  pose proof (z_diag_acc_abs_bound (Z.to_nat d) (Z.to_nat k) A B HA HB) as Hbd.
  rewrite Z2Nat.id in Hbd by lia.
  assert (HSd : Z.of_nat (Datatypes.S (Z.to_nat d)) = d + 1) by lia.
  rewrite HSd in Hbd.
  assert (Hmono : (d + 1) * k * OZAKI_PROD_BOUND <= S * k * OZAKI_PROD_BOUND).
  { unfold OZAKI_PROD_BOUND. nia. }
  assert (Habs : Z.abs (z_diag_acc A B (Z.to_nat d)) < 2^62) by lia.
  split; [exact Habs|].
  apply wrap_i64_exact. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Tiled mma.sync.m16n8k32 vs. Flat __dp4a Integer Equivalence             *)
(* -------------------------------------------------------------------------- *)

Definition dp4a_word (pa pb : list Z) (acc : Z) : Z :=
  acc + z_dot pa pb.

Fixpoint flat_dp4a_dot (ws_a ws_b : list (list Z)) (acc : Z) : Z :=
  match ws_a, ws_b with
  | pa :: ras, pb :: rbs => flat_dp4a_dot ras rbs (dp4a_word pa pb acc)
  | _, _ => acc
  end.

Lemma flat_dp4a_dot_shift :
  ∀ (ws_a ws_b : list (list Z)) (acc : Z),
    flat_dp4a_dot ws_a ws_b acc = acc + flat_dp4a_dot ws_a ws_b 0.
Proof.
  induction ws_a as [|pa ras IH]; intros [|pb rbs] acc; simpl; try lia.
  pose proof (IH rbs (dp4a_word pa pb acc)) as H1.
  pose proof (IH rbs (dp4a_word pa pb 0)) as H2.
  unfold dp4a_word in *. simpl in *. lia.
Qed.

Lemma flat_dp4a_dot_app :
  ∀ (a1 a2 b1 b2 : list (list Z)),
    length a1 = length b1 →
    flat_dp4a_dot (a1 ++ a2) (b1 ++ b2) 0 =
    flat_dp4a_dot a1 b1 0 + flat_dp4a_dot a2 b2 0.
Proof.
  induction a1 as [|pa ras IH]; intros a2 [|pb rbs] b2 Hlen; simpl in *; try lia.
  inversion Hlen as [Hlen'].
  rewrite (flat_dp4a_dot_shift (ras ++ a2) (rbs ++ b2)).
  rewrite (flat_dp4a_dot_shift ras rbs).
  rewrite (IH a2 rbs b2 Hlen').
  unfold dp4a_word. lia.
Qed.

(* 8-word (32-byte) tile dot matching `dev_mma_m16n8k32_s8` over Z. *)
Definition mma_tile_dot (ta tb : list (list Z)) : Z :=
  flat_dp4a_dot ta tb 0.

Fixpoint tiled_mma_dot (tiles_a tiles_b : list (list (list Z))) (acc : Z) : Z :=
  match tiles_a, tiles_b with
  | ta :: tas, tb :: tbs => tiled_mma_dot tas tbs (acc + mma_tile_dot ta tb)
  | _, _ => acc
  end.

Lemma tiled_mma_dot_shift :
  ∀ (tas tbs : list (list (list Z))) (acc : Z),
    tiled_mma_dot tas tbs acc = acc + tiled_mma_dot tas tbs 0.
Proof.
  induction tas as [|ta tas' IH]; intros [|tb tbs'] acc; simpl; try lia.
  pose proof (IH tbs' (acc + mma_tile_dot ta tb)) as H1.
  pose proof (IH tbs' (0 + mma_tile_dot ta tb)) as H2.
  simpl in *; lia.
Qed.

(* Zero-padded partial tile preserves integer dot product identically. *)
Theorem ozaki_zero_pad_word_exact :
  ∀ (pa pb z : list Z),
    length pa = length pb →
    Forall (λ x, x = 0) z →
    z_dot (pa ++ z) (pb ++ z) = z_dot pa pb.
Proof.
  induction pa as [|x xs IH]; intros [|y ys] z Heq Hz; simpl in *; try lia.
  - induction z as [|v vs IHz]; simpl; [reflexivity|].
    inversion Hz as [|? ? Hv Hvs]; subst. rewrite (IHz Hvs). lia.
  - inversion Heq as [Heq']. rewrite (IH ys z Heq' Hz). reflexivity.
Qed.

Theorem ozaki_mma_sync_eq_dp4a_integer_sum :
  ∀ (tiles_a tiles_b : list (list (list Z))),
    length tiles_a = length tiles_b →
    (∀ i ta tb, nth_error tiles_a i = Some ta →
                     nth_error tiles_b i = Some tb →
                     length ta = length tb) →
    tiled_mma_dot tiles_a tiles_b 0 =
    flat_dp4a_dot (concat tiles_a) (concat tiles_b) 0.
Proof.
  induction tiles_a as [|ta tas IH]; intros [|tb tbs] Hlen Hmatch; simpl in *; try lia.
  inversion Hlen as [Hlen'].
  assert (Hhead : length ta = length tb).
  { apply (Hmatch O ta tb); reflexivity. }
  pose proof (tiled_mma_dot_shift tas tbs (mma_tile_dot ta tb)) as Hts.
  cbn [tiled_mma_dot concat]. rewrite Hts.
  rewrite (flat_dp4a_dot_app ta (concat tas) tb (concat tbs) Hhead).
  unfold mma_tile_dot.
  rewrite (IH tbs Hlen').
  - lia.
  - intros i ta' tb' Hta Htb.
    apply (Hmatch (Datatypes.S i) ta' tb'); assumption.
Qed.

End OzakiZ.

(* -------------------------------------------------------------------------- *)
(* 3. Real Splitting Recurrence, Triangular Truncation & Flocq binary64 Bound *)
(* -------------------------------------------------------------------------- *)

Module OzakiFP64.
Open Scope R_scope.

Definition fexp64 : Z → Z := FLT_exp (-1074) 53.
#[export] Instance prec53_pos : Prec_gt_0 53 := eq_refl.
#[export] Instance fexp64_valid : Valid_exp fexp64 := FLT_exp_valid (-1074) 53.
#[export] Instance round_ne_valid : Valid_rnd (ZnearestE).
Proof. apply valid_rnd_N. Qed.

Definition fl64 (x : R) : R := round radix2 fexp64 ZnearestE x.
Definition u64 : R := bpow radix2 (-53).
Definition inv127_sq : R := / (127 * 127).

(* Exact scalar Ozaki splitting step matching `PackedOzakiMatrix::from_row_major_f64`. *)
Definition ozaki_q (r : R) : Z := ZnearestE (127 * r).
Definition ozaki_next_rem (r : R) : R := (r - IZR (ozaki_q r) / 127) * 128.

Fixpoint ozaki_rem_at (r0 : R) (s : nat) : R :=
  match s with
  | O => r0
  | S s' => ozaki_next_rem (ozaki_rem_at r0 s')
  end.

Definition ozaki_q_at (r0 : R) (s : nat) : Z := ozaki_q (ozaki_rem_at r0 s).

Lemma znearestE_abs_le_half :
  ∀ x : R, Rabs (x - IZR (ZnearestE x)) <= / 2.
Proof.
  intro x.
  pose proof (Zfloor_lb x) as Hfl_lb.
  pose proof (Zfloor_ub x) as Hfl_ub.
  pose proof (Zceil_ub x) as Hce_ub.
  assert (Hce : Zceil x = (Zfloor x + 1)%Z ∨ Zceil x = Zfloor x).
  { destruct (Z.eq_dec (Zceil x) (Zfloor x)) as [Heq|Hne]; [right; exact Heq|left].
    assert (H1 : (Zfloor x <= Zceil x)%Z) by (apply le_IZR; lra).
    assert (H2 : (Zceil x < Zfloor x + 2)%Z).
    { apply lt_IZR. rewrite plus_IZR.
      assert (IZR (Zceil x) - 1 < x) by (unfold Zceil in *; pose proof (Zfloor_ub (-x)); rewrite opp_IZR in *; lra).
      lra. }
    lia. }
  unfold Znearest.
  destruct (Rcompare _ _) eqn:Hcmp.
  - apply Rcompare_Eq_inv in Hcmp.
    destruct (negb (Z.even (Zfloor x))); [|rewrite Hcmp, Rabs_right; lra].
    destruct Hce as [->|Heq]; [rewrite plus_IZR|rewrite Heq in Hce_ub |- *];
      apply Rabs_le; split; lra.
  - apply Rcompare_Lt_inv in Hcmp. apply Rabs_le. split; lra.
  - apply Rcompare_Gt_inv in Hcmp.
    destruct Hce as [->|Heq]; [rewrite plus_IZR|rewrite Heq in Hce_ub |- *];
      apply Rabs_le; split; lra.
Qed.

Lemma rabs_le_inv : ∀ x a : R, Rabs x <= a → - a <= x <= a.
Proof. intros x a H. unfold Rabs in H. destruct (Rcase_abs x); split; lra. Qed.

Lemma znearestE_bound_Z :
  ∀ (x : R) (M : Z),
    (0 <= M)%Z →
    Rabs x <= IZR M →
    (-M <= ZnearestE x <= M)%Z.
Proof.
  intros x M HM Hx.
  pose proof (znearestE_abs_le_half x) as Hh.
  apply rabs_le_inv in Hx.
  apply rabs_le_inv in Hh.
  assert (Hlo : IZR (-M - 1) < IZR (ZnearestE x)).
  { rewrite minus_IZR, opp_IZR. lra. }
  assert (Hhi : IZR (ZnearestE x) < IZR (M + 1)).
  { rewrite plus_IZR. lra. }
  apply lt_IZR in Hlo. apply lt_IZR in Hhi. lia.
Qed.

Theorem ozaki_step_bounds :
  ∀ r : R,
    Rabs r <= 1 →
    (-127 <= ozaki_q r <= 127)%Z ∧ Rabs (ozaki_next_rem r) <= 64 / 127.
Proof.
  intros r Hr.
  assert (H127 : Rabs (127 * r) <= IZR 127).
  { rewrite Rabs_mult, Rabs_right by lra. simpl. lra. }
  split.
  - unfold ozaki_q. apply (znearestE_bound_Z (127 * r) 127%Z); [lia|exact H127].
  - unfold ozaki_next_rem, ozaki_q.
    pose proof (znearestE_abs_le_half (127 * r)) as Hh.
    replace ((r - IZR (ZnearestE (127 * r)) / 127) * 128)
      with ((127 * r - IZR (ZnearestE (127 * r))) * (128 / 127)) by field.
    rewrite Rabs_mult, (Rabs_right (128 / 127)) by lra.
    lra.
Qed.

Theorem ozaki_splitting_invariant_R :
  ∀ (r0 : R) (s : nat),
    Rabs r0 <= 1 →
    (-127 <= ozaki_q_at r0 s <= 127)%Z ∧
    Rabs (ozaki_rem_at r0 s) <= 1 ∧
    ((1 <= s)%nat → Rabs (ozaki_rem_at r0 s) <= 64 / 127).
Proof.
  intros r0 s Hr0.
  induction s as [|s' IH].
  - simpl. destruct (ozaki_step_bounds r0 Hr0) as [Hq _].
    split; [exact Hq|split; [exact Hr0|intro H; inversion H]].
  - destruct IH as [_ [Hprev _]].
    simpl.
    destruct (ozaki_step_bounds (ozaki_rem_at r0 s') Hprev) as [Hq Hnext].
    assert (Hle1 : Rabs (ozaki_next_rem (ozaki_rem_at r0 s')) <= 1) by lra.
    destruct (ozaki_step_bounds _ Hle1) as [Hq_next _].
    split; [exact Hq_next|split; [exact Hle1|intros _; exact Hnext]].
Qed.

(* Partial sum of the first S Ozaki slices of a normalized scalar r0. *)
Fixpoint ozaki_prefix_R (r0 : R) (S : nat) : R :=
  match S with
  | O => 0
  | S S' => ozaki_prefix_R r0 S'
            + (IZR (ozaki_q_at r0 S') / 127) * bpow radix2 (- (7 * Z.of_nat S'))
  end.

Lemma ozaki_exact_telescoping_R :
  ∀ (r0 : R) (S : nat),
    r0 = ozaki_prefix_R r0 S + ozaki_rem_at r0 S * bpow radix2 (- (7 * Z.of_nat S)).
Proof.
  intros r0 S. induction S as [|S' IH].
  - simpl. change (bpow radix2 0) with 1. ring.
  - rewrite IH at 1. cbn [ozaki_prefix_R ozaki_rem_at].
    unfold ozaki_q_at, ozaki_next_rem.
    replace (- (7 * Z.of_nat (Datatypes.S S')))%Z
      with (- (7 * Z.of_nat S') + -7)%Z by lia.
    rewrite bpow_plus.
    change (bpow radix2 (-7)) with (/ 128).
    field.
Qed.

(* Explicit sum over sa = 0..S-1 with remaining partner slices S - sa. *)
Fixpoint ozaki_triang_aux (x y : R) (S sa_count : nat) : R :=
  match sa_count with
  | O => 0
  | S k =>
    ozaki_triang_aux x y S k
    + (IZR (ozaki_q_at x k) / 127) * bpow radix2 (- (7 * Z.of_nat k))
      * ozaki_prefix_R y (S - k)%nat
  end.

Definition ozaki_triang_R (x y : R) (S : nat) : R :=
  ozaki_triang_aux x y S S.

Lemma ozaki_triang_error_identity :
  ∀ (x y : R) (S : nat),
    x * y - ozaki_triang_R x y S =
    ozaki_rem_at x S * bpow radix2 (- (7 * Z.of_nat S)) * y
    + (fix err_sum (k : nat) : R :=
         match k with
         | O => 0
         | S k' =>
           err_sum k'
           + (IZR (ozaki_q_at x k') / 127) * ozaki_rem_at y (S - k')%nat
             * bpow radix2 (- (7 * Z.of_nat S))
         end) S.
Proof.
  intros x y S.
  unfold ozaki_triang_R.
  assert (Haux : ∀ k : nat, (k <= S)%nat →
    ozaki_prefix_R x k * y - ozaki_triang_aux x y S k =
    (fix err_sum (m : nat) : R :=
       match m with
       | O => 0
       | S m' =>
         err_sum m'
         + (IZR (ozaki_q_at x m') / 127) * ozaki_rem_at y (S - m')%nat
           * bpow radix2 (- (7 * Z.of_nat S))
       end) k).
  { induction k as [|k' IH]; intro Hk; cbn [ozaki_prefix_R ozaki_triang_aux]; [ring|].
    assert (Hle : (k' <= S)%nat) by lia.
    specialize (IH Hle).
    pose proof (ozaki_exact_telescoping_R y (S - k')%nat) as Hy.
    rewrite Rmult_plus_distr_r.
    match goal with
    | |- (?a + ?b) - (?c + ?d) = ?e + ?f =>
      replace ((a + b) - (c + d)) with ((a - c) + (b - d)) by ring
    end.
    rewrite IH.
    f_equal.
    rewrite Hy at 1.
    set (b1 := bpow radix2 (- (7 * Z.of_nat k'))).
    set (b2 := bpow radix2 (- (7 * Z.of_nat (S - k')%nat))).
    set (bS := bpow radix2 (- (7 * Z.of_nat S))).
    assert (Hb : b1 * b2 = bS) by (unfold b1, b2, bS; rewrite <- bpow_plus; f_equal; lia).
    transitivity (IZR (ozaki_q_at x k') / 127 * ozaki_rem_at y (S - k')%nat * (b1 * b2)).
    - ring.
    - rewrite Hb. reflexivity. }
  specialize (Haux S (Nat.le_refl S)).
  pose proof (ozaki_exact_telescoping_R x S) as Hx.
  rewrite Hx at 1. lra.
Qed.

Theorem ozaki_triangular_truncation_bound_R :
  ∀ (x y : R) (S : nat),
    (1 <= S)%nat →
    Rabs x <= 1 →
    Rabs y <= 1 →
    Rabs (x * y - ozaki_triang_R x y S) <=
    bpow radix2 (- (7 * Z.of_nat S)) * (64 / 127) * (INR S + 1).
Proof.
  intros x y S HS Hx Hy.
  rewrite ozaki_triang_error_identity.
  assert (Hsum_bd : ∀ k : nat, (k <= S)%nat →
    Rabs ((fix err_sum (m : nat) : R :=
             match m with
             | O => 0
             | S m' =>
               err_sum m'
               + (IZR (ozaki_q_at x m') / 127) * ozaki_rem_at y (S - m')%nat
                 * bpow radix2 (- (7 * Z.of_nat S))
             end) k) <=
    INR k * (64 / 127) * bpow radix2 (- (7 * Z.of_nat S))).
  { induction k as [|k' IH]; intro Hk; simpl.
    - rewrite Rabs_R0. lra.
    - eapply Rle_trans; [apply Rabs_triang|].
      assert (Hle : (k' <= S)%nat) by lia.
      specialize (IH Hle).
      destruct (ozaki_splitting_invariant_R x k' Hx) as [Hqx _].
      destruct (ozaki_splitting_invariant_R y (S - k')%nat Hy) as [_ [_ Hry]].
      assert (Hge1 : (1 <= S - k')%nat) by lia.
      specialize (Hry Hge1).
      assert (Hqx_R : Rabs (IZR (ozaki_q_at x k') / 127) <= 1).
      { unfold Rdiv. rewrite Rabs_mult, Rabs_inv by lra. rewrite (Rabs_right 127) by lra.
        assert (HabsZ : Rabs (IZR (ozaki_q_at x k')) <= 127).
        { apply Rabs_le.
          pose proof (IZR_le (-127)%Z (ozaki_q_at x k') (proj1 Hqx)).
          pose proof (IZR_le (ozaki_q_at x k') 127%Z (proj2 Hqx)).
          cbn [IZR] in *. lra. }
        lra. }
      assert (Hterm : Rabs ((IZR (ozaki_q_at x k') / 127) * ozaki_rem_at y (S - k')%nat
                            * bpow radix2 (- (7 * Z.of_nat S)))
                      <= (64 / 127) * bpow radix2 (- (7 * Z.of_nat S))).
      { rewrite Rabs_mult.
        rewrite (Rabs_right (bpow radix2 _)) by (apply Rle_ge, bpow_ge_0).
        rewrite Rabs_mult.
        assert (Hbpos : 0 <= bpow radix2 (- (7 * Z.of_nat S))) by apply bpow_ge_0.
        apply Rmult_le_compat_r; [exact Hbpos|].
        eapply Rle_trans; [apply Rmult_le_compat; try apply Rabs_pos; eassumption|lra]. }
      destruct k' as [|k'']; simpl in *; lra. }
  eapply Rle_trans; [apply Rabs_triang|].
  specialize (Hsum_bd S (Nat.le_refl S)).
  destruct (ozaki_splitting_invariant_R x S Hx) as [_ [_ Hrx]].
  specialize (Hrx HS).
  assert (Hfirst : Rabs (ozaki_rem_at x S * bpow radix2 (- (7 * Z.of_nat S)) * y)
                   <= (64 / 127) * bpow radix2 (- (7 * Z.of_nat S))).
  { rewrite Rabs_mult.
    rewrite Rabs_mult.
    rewrite (Rabs_right (bpow radix2 _)) by (apply Rle_ge, bpow_ge_0).
    assert (Hbpos : 0 <= bpow radix2 (- (7 * Z.of_nat S))) by apply bpow_ge_0.
    apply Rle_trans with (((64 / 127) * bpow radix2 (- (7 * Z.of_nat S))) * 1).
    - apply Rmult_le_compat; [apply Rmult_le_pos; [apply Rabs_pos|exact Hbpos]|apply Rabs_pos| |exact Hy].
      apply Rmult_le_compat_r; [exact Hbpos|exact Hrx].
    - lra. }
  lra.
Qed.

(* Per-dot-product bound under explicit bounded intra-row dynamic range. *)
Theorem ozaki_dot_triangular_bound_R :
  ∀ (ea eb : Z) (a b : list R) (S : nat),
    (1 <= S)%nat →
    length a = length b →
    Forall (λ v, Rabs v <= bpow radix2 ea) a →
    Forall (λ v, Rabs v <= bpow radix2 eb) b →
    let sa := bpow radix2 (-ea) in
    let sb := bpow radix2 (-eb) in
    Rabs ((fix rdot (xs ys : list R) : R :=
             match xs, ys with
             | x :: xs', y :: ys' =>
               (x * y - bpow radix2 (ea + eb) * ozaki_triang_R (x * sa) (y * sb) S)
               + rdot xs' ys'
             | _, _ => 0
             end) a b) <=
    INR (length a) * bpow radix2 (ea + eb)
      * bpow radix2 (- (7 * Z.of_nat S)) * (64 / 127) * (INR S + 1).
Proof.
  intros ea eb a b S HS Hlen Ha Hb.
  simpl.
  assert (Hpos_a : 0 < bpow radix2 ea) by apply bpow_gt_0.
  assert (Hpos_b : 0 < bpow radix2 eb) by apply bpow_gt_0.
  assert (Hpos_ab : 0 <= bpow radix2 (ea + eb)) by apply bpow_ge_0.
  revert b Hlen Hb.
  induction a as [|x xs IH]; intros [|y ys] Hlen Hb; simpl in *; try lia.
  - rewrite Rabs_R0. lra.
  - inversion Ha as [|? ? Hx Hxs]; subst.
    inversion Hb as [|? ? Hy Hys]; subst.
    assert (Hlen' : length xs = length ys) by lia.
    specialize (IH Hxs ys Hlen' Hys).
    eapply Rle_trans; [apply Rabs_triang|].
    assert (Hxn : Rabs (x * bpow radix2 (-ea)) <= 1).
    { rewrite Rabs_mult, (Rabs_right (bpow radix2 (-ea))) by (apply Rle_ge, bpow_ge_0).
      apply Rle_trans with (bpow radix2 ea * bpow radix2 (-ea)).
      - apply Rmult_le_compat_r; [apply bpow_ge_0|exact Hx].
      - rewrite <- bpow_plus. replace (ea + -ea)%Z with 0%Z by lia. simpl. lra. }
    assert (Hyn : Rabs (y * bpow radix2 (-eb)) <= 1).
    { rewrite Rabs_mult, (Rabs_right (bpow radix2 (-eb))) by (apply Rle_ge, bpow_ge_0).
      apply Rle_trans with (bpow radix2 eb * bpow radix2 (-eb)).
      - apply Rmult_le_compat_r; [apply bpow_ge_0|exact Hy].
      - rewrite <- bpow_plus. replace (eb + -eb)%Z with 0%Z by lia. simpl. lra. }
    assert (Hxy_eq : x * y = bpow radix2 (ea + eb) * ((x * bpow radix2 (-ea)) * (y * bpow radix2 (-eb)))).
    { rewrite bpow_plus.
      replace (bpow radix2 ea * bpow radix2 eb * (x * bpow radix2 (-ea) * (y * bpow radix2 (-eb))))
        with (x * y * (bpow radix2 ea * bpow radix2 (-ea)) * (bpow radix2 eb * bpow radix2 (-eb))) by ring.
      rewrite <- !bpow_plus.
      replace (ea + -ea)%Z with 0%Z by lia.
      replace (eb + -eb)%Z with 0%Z by lia.
      simpl. ring. }
    assert (Hterm : Rabs (x * y - bpow radix2 (ea + eb) * ozaki_triang_R (x * bpow radix2 (-ea)) (y * bpow radix2 (-eb)) S) <=
                    bpow radix2 (ea + eb) * bpow radix2 (- (7 * Z.of_nat S)) * (64 / 127) * (INR S + 1)).
    { rewrite Hxy_eq.
      rewrite <- Rmult_minus_distr_l.
      rewrite Rabs_mult, Rabs_right by (apply Rle_ge; exact Hpos_ab).
      replace (bpow radix2 (ea + eb) * bpow radix2 (- (7 * Z.of_nat S)) * (64 / 127) * (INR S + 1))
        with (bpow radix2 (ea + eb) * (bpow radix2 (- (7 * Z.of_nat S)) * (64 / 127) * (INR S + 1)))
        by ring.
      apply Rmult_le_compat_l; [exact Hpos_ab|].
      replace ((64 / 127) * (INR S + 1)) with ((INR S + 1) * (64 / 127)) by ring.
      replace (bpow radix2 (- (7 * Z.of_nat S)) * ((INR S + 1) * (64 / 127)))
        with ((INR S + 1) * (64 / 127) * bpow radix2 (- (7 * Z.of_nat S))) by ring.
      apply ozaki_triangular_truncation_bound_R; assumption. }
    destruct (length xs); simpl in *; lra.
Qed.

(* Rounding error of binary64 constant 1 / 127^2 is <= 0.5 ulp <= 2^-53 * (1/127^2). *)
Theorem ozaki_inv_127_sq_f64_err :
  Rabs (fl64 inv127_sq - inv127_sq) <= / 2 * ulp radix2 fexp64 inv127_sq ∧
  Rabs (fl64 inv127_sq - inv127_sq) <= u64 * inv127_sq.
Proof.
  unfold fl64, u64.
  split.
  - apply error_le_half_ulp. exact fexp64_valid.
  - assert (H := relative_error_N_FLT_ex radix2 (-1074) 53 (eq_refl _) (λ n, negb (Z.even n)) inv127_sq).
    assert (Hnorm : bpow radix2 (-1074 + 53 - 1) <= Rabs inv127_sq).
    { unfold inv127_sq. rewrite Rabs_right by lra.
      apply Rle_trans with (bpow radix2 (-14)).
      - apply bpow_le. lia.
      - change (bpow radix2 (-14)) with (/ 16384). lra. }
    destruct (H Hnorm) as [eps [Heps Heq]].
    unfold fexp64.
    replace (round radix2 (FLT_exp (-1074) 53) ZnearestE inv127_sq)
      with (inv127_sq * (1 + eps)) by (symmetry; exact Heq).
    replace (inv127_sq * (1 + eps) - inv127_sq) with (eps * inv127_sq) by ring.
    rewrite Rabs_mult.
    rewrite (Rabs_right inv127_sq) by (unfold inv127_sq; lra).
    apply Rmult_le_compat_r; [unfold inv127_sq; lra|].
    eapply Rle_trans; [exact Heps|].
    change (bpow radix2 (- (53) + 1)) with (bpow radix2 (1 + -53)).
    rewrite bpow_plus. change (bpow radix2 1) with 2. lra.
Qed.

(* Exactness of ldexp(x, shift) = x * 2^shift in binary64 above the subnormal threshold. *)
Theorem ozaki_ldexp_exact_normal :
  ∀ (x : R) (shift : Z),
    generic_format radix2 fexp64 x →
    bpow radix2 (-1022) <= Rabs (x * bpow radix2 shift) →
    fl64 (x * bpow radix2 shift) = x * bpow radix2 shift.
Proof.
  intros x shift Hfmt Hnorm.
  unfold fl64.
  apply round_generic; [apply valid_rnd_N|].
  assert (Hflx_x : generic_format radix2 (FLX_exp 53) x).
  { apply generic_format_FLX_FLT with (-1074)%Z. exact Hfmt. }
  apply FLX_format_generic in Hflx_x; [|apply prec53_pos].
  destruct Hflx_x as [f Hx Hman].
  apply generic_format_FLT_FLX; [exact Hnorm|].
  apply generic_format_FLX.
  apply (FLX_spec radix2 53 _ (Float radix2 (Fnum f) (Fexp f + shift))).
  - unfold F2R. simpl. rewrite bpow_plus, <- Rmult_assoc.
    unfold F2R in Hx. rewrite <- Hx. reflexivity.
  - exact Hman.
Qed.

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

(* Exact real dot product & triangular Ozaki dot product over lists. *)
Fixpoint r_dot (a b : list R) : R :=
  match a, b with
  | x :: xs, y :: ys => x * y + r_dot xs ys
  | _, _ => 0
  end.

Fixpoint ozaki_triang_dot_R (ea eb : Z) (a b : list R) (S : nat) : R :=
  match a, b with
  | x :: xs, y :: ys =>
    bpow radix2 (ea + eb) * ozaki_triang_R (x * bpow radix2 (-ea)) (y * bpow radix2 (-eb)) S
    + ozaki_triang_dot_R ea eb xs ys S
  | _, _ => 0
  end.

(* Concrete S-diagonal binary64 reconstruction loop matching `atg_int8_kernels.cu`. *)
Fixpoint ozaki_f64_reconstruct (ea eb : Z) (diag_Z : nat → Z) (d_count : nat) : R :=
  match d_count with
  | O => 0
  | S d =>
    let acc_prev := ozaki_f64_reconstruct ea eb diag_Z d in
    let term := fl64 (fl64 (IZR (diag_Z d) * fl64 inv127_sq) * bpow radix2 (ea + eb - 7 * Z.of_nat d)) in
    fl64 (acc_prev + term)
  end.

Fixpoint ozaki_exact_diag_sum (ea eb : Z) (diag_Z : nat → Z) (d_count : nat) : R :=
  match d_count with
  | O => 0
  | S d =>
    ozaki_exact_diag_sum ea eb diag_Z d
    + IZR (diag_Z d) * inv127_sq * bpow radix2 (ea + eb - 7 * Z.of_nat d)
  end.

Fixpoint ozaki_abs_diag_sum (ea eb : Z) (diag_Z : nat → Z) (d_count : nat) : R :=
  match d_count with
  | O => 0
  | S d =>
    ozaki_abs_diag_sum ea eb diag_Z d
    + Rabs (IZR (diag_Z d) * inv127_sq * bpow radix2 (ea + eb - 7 * Z.of_nat d))
  end.

(* Algebraic identity linking integer cross-slice diagonal sums `OzakiZ.z_diag_acc`
   directly to the real triangular Ozaki product sum `ozaki_triang_dot_R`. *)
Fixpoint ozaki_scalar_diag_Z (f g : nat → Z) (d : nat) : Z :=
  match d with
  | O => f O * g O
  | S d' => f (S d') * g O + ozaki_scalar_diag_Z f (λ j, g (S j)) d'
  end.

Lemma z_diag_acc_cons :
  ∀ (d : nat) (fx fy : nat → Z) (A B : nat → list Z),
    OzakiZ.z_diag_acc (λ s, fx s :: A s) (λ s, fy s :: B s) d =
    (ozaki_scalar_diag_Z fx fy d + OzakiZ.z_diag_acc A B d)%Z.
Proof.
  induction d as [|d' IH]; intros fx fy A B; simpl; [ring|].
  rewrite (IH fx (λ j, fy (S j)) A (λ j, B (S j))).
  ring.
Qed.

Lemma z_diag_acc_nil :
  ∀ d, OzakiZ.z_diag_acc (λ _, []) (λ _, []) d = 0%Z.
Proof.
  induction d as [|d' IH]; simpl; [reflexivity|exact IH].
Qed.

Fixpoint ozaki_diag_term_sum (fx fy : nat → Z) (d sa_max : nat) : R :=
  match sa_max with
  | O => 0
  | S sa =>
    ozaki_diag_term_sum fx fy d sa
    + (IZR (fx sa) / 127) * (IZR (fy (d - sa)%nat) / 127) * bpow radix2 (- (7 * Z.of_nat d))
  end.

Lemma ozaki_scalar_diag_Z_eq_term_sum :
  ∀ (d : nat) (fx fy : nat → Z) (scale : R),
    IZR (ozaki_scalar_diag_Z fx fy d) * inv127_sq * scale =
    (fix sum_sa (g : nat → Z) (sa_max : nat) : R :=
       match sa_max with
       | O => 0
       | S sa =>
         sum_sa g sa
         + (IZR (fx sa) / 127) * (IZR (g (d - sa)%nat) / 127) * scale
       end) fy (S d).
Proof.
  induction d as [|d' IH]; intros fx fy scale; simpl.
  - unfold inv127_sq. rewrite mult_IZR. field.
  - rewrite plus_IZR, mult_IZR.
    replace ((IZR (fx (S d')) * IZR (fy 0%nat) + IZR (ozaki_scalar_diag_Z fx (λ j, fy (S j)) d')) * inv127_sq * scale)
      with (IZR (ozaki_scalar_diag_Z fx (λ j, fy (S j)) d') * inv127_sq * scale
            + IZR (fx (S d')) * IZR (fy 0%nat) * inv127_sq * scale) by ring.
    rewrite (IH fx (λ j, fy (S j)) scale).
    assert (Hshift : ∀ m, (m <= S d')%nat →
      (fix sum_sa (g : nat → Z) (sa_max : nat) : R :=
         match sa_max with
         | O => 0
         | S sa => sum_sa g sa + (IZR (fx sa) / 127) * (IZR (g (d' - sa)%nat) / 127) * scale
         end) (λ j, fy (S j)) m =
      (fix sum_sa (g : nat → Z) (sa_max : nat) : R :=
         match sa_max with
         | O => 0
         | S sa => sum_sa g sa + (IZR (fx sa) / 127) * (IZR (g (S d' - sa)%nat) / 127) * scale
         end) fy m).
    { induction m as [|m' IHm]; intro Hm; [reflexivity|].
      rewrite (IHm ltac:(lia)).
      replace (S (d' - m'))%nat with (S d' - m')%nat by lia.
      reflexivity. }
    rewrite (Hshift (S d') (Nat.le_refl _)).
    rewrite Nat.sub_diag.
    f_equal. unfold inv127_sq. field.
Qed.

Lemma ozaki_scalar_diag_sum_eq_triang :
  ∀ (S : nat) (x y : R),
    ozaki_exact_diag_sum 0 0 (ozaki_scalar_diag_Z (ozaki_q_at x) (ozaki_q_at y)) S =
    ozaki_triang_R x y S.
Proof.
  intros S x y. unfold ozaki_triang_R.
  induction S as [|S' IH]; [simpl; ring|].
  cbn [ozaki_exact_diag_sum].
  replace (0 + 0 - 7 * Z.of_nat S')%Z with (- (7 * Z.of_nat S'))%Z by lia.
  rewrite IH.
  rewrite (ozaki_scalar_diag_Z_eq_term_sum S' (ozaki_q_at x) (ozaki_q_at y) (bpow radix2 (- (7 * Z.of_nat S')))).
  assert (Hmerge : ∀ m, (m <= S')%nat →
    ozaki_triang_aux x y S' m
    + (fix sum_sa (g : nat → Z) (sa_max : nat) : R :=
         match sa_max with
         | O => 0
         | S sa => sum_sa g sa + (IZR (ozaki_q_at x sa) / 127) * (IZR (g (S' - sa)%nat) / 127)
                                 * bpow radix2 (- (7 * Z.of_nat S'))
         end) (ozaki_q_at y) m
    = ozaki_triang_aux x y (S S') m).
  { induction m as [|m' IHm]; intro Hm; [simpl; ring|].
    cbn [ozaki_triang_aux].
    assert (Hsub : (S S' - m')%nat = S (S' - m')%nat) by lia.
    rewrite Hsub. cbn [ozaki_prefix_R].
    assert (Hb : bpow radix2 (- (7 * Z.of_nat m')) * bpow radix2 (- (7 * Z.of_nat (S' - m')%nat))
                 = bpow radix2 (- (7 * Z.of_nat S'))).
    { rewrite <- bpow_plus. f_equal. lia. }
    assert (HIHm := IHm ltac:(lia)).
    rewrite <- HIHm, <- Hb. ring. }
  cbn [ozaki_triang_aux].
  assert (Hm := Hmerge S' (Nat.le_refl _)).
  assert (Hlast_sub : (S S' - S')%nat = 1%nat) by lia.
  rewrite Hlast_sub. cbn [ozaki_prefix_R].
  rewrite Nat.sub_diag. change (bpow radix2 0) with 1.
  rewrite <- Hm. cbn. ring.
Qed.

Lemma ozaki_exact_diag_sum_scale :
  ∀ (ea eb : Z) (diag_Z : nat → Z) (d : nat),
    ozaki_exact_diag_sum ea eb diag_Z d =
    bpow radix2 (ea + eb) * ozaki_exact_diag_sum 0 0 diag_Z d.
Proof.
  intros ea eb diag_Z d. induction d as [|d' IH]; [simpl; ring|].
  cbn [ozaki_exact_diag_sum]. rewrite IH.
  replace (0 + 0 - 7 * Z.of_nat d')%Z with (- (7 * Z.of_nat d'))%Z by lia.
  replace (ea + eb - 7 * Z.of_nat d')%Z with ((ea + eb) + (- (7 * Z.of_nat d')))%Z by lia.
  rewrite (bpow_plus radix2 (ea + eb) (- (7 * Z.of_nat d'))). ring.
Qed.

Lemma ozaki_exact_diag_sum_add :
  ∀ (ea eb : Z) (f g : nat → Z) (d : nat),
    ozaki_exact_diag_sum ea eb (λ k, (f k + g k)%Z) d =
    ozaki_exact_diag_sum ea eb f d + ozaki_exact_diag_sum ea eb g d.
Proof.
  intros ea eb f g d. induction d as [|d' IH]; simpl; [ring|].
  rewrite IH, plus_IZR. ring.
Qed.

Lemma ozaki_exact_diag_sum_zero :
  ∀ (ea eb : Z) (d : nat),
    ozaki_exact_diag_sum ea eb (λ _, 0%Z) d = 0.
Proof.
  intros ea eb d. induction d as [|d' IH]; simpl; [ring|rewrite IH; simpl; ring].
Qed.

(* Exact algebraic identity linking diagonal-summed `OzakiZ.z_diag_acc`
   directly to `ozaki_triang_dot_R`. *)
Theorem ozaki_diag_acc_eq_triang_dot :
  ∀ (ea eb : Z) (a b : list R) (S : nat),
    length a = length b →
    let A := λ s, map (λ v, ozaki_q_at (v * bpow radix2 (-ea)) s) a in
    let B := λ s, map (λ v, ozaki_q_at (v * bpow radix2 (-eb)) s) b in
    ozaki_exact_diag_sum ea eb (OzakiZ.z_diag_acc A B) S =
    ozaki_triang_dot_R ea eb a b S.
Proof.
  intros ea eb a b S Hlen. simpl.
  revert b Hlen.
  induction a as [|x xs IH]; intros [|y ys] Hlen; simpl in *; try lia.
  - assert (Hz : ∀ k, OzakiZ.z_diag_acc (λ _, []) (λ _, []) k = 0%Z) by exact z_diag_acc_nil.
    induction S as [|S' IHS]; simpl; [reflexivity|rewrite IHS, Hz; simpl; ring].
  - inversion Hlen as [Hlen'].
    assert (Hsplit : ∀ k,
      OzakiZ.z_diag_acc (λ s, ozaki_q_at (x * bpow radix2 (-ea)) s :: map (λ v, ozaki_q_at (v * bpow radix2 (-ea)) s) xs)
                        (λ s, ozaki_q_at (y * bpow radix2 (-eb)) s :: map (λ v, ozaki_q_at (v * bpow radix2 (-eb)) s) ys) k =
      (ozaki_scalar_diag_Z (ozaki_q_at (x * bpow radix2 (-ea))) (ozaki_q_at (y * bpow radix2 (-eb))) k
       + OzakiZ.z_diag_acc (λ s, map (λ v, ozaki_q_at (v * bpow radix2 (-ea)) s) xs)
                           (λ s, map (λ v, ozaki_q_at (v * bpow radix2 (-eb)) s) ys) k)%Z).
    { intro k. apply z_diag_acc_cons. }
    assert (Hext : ozaki_exact_diag_sum ea eb
                     (OzakiZ.z_diag_acc (λ s, ozaki_q_at (x * bpow radix2 (-ea)) s :: map (λ v, ozaki_q_at (v * bpow radix2 (-ea)) s) xs)
                                        (λ s, ozaki_q_at (y * bpow radix2 (-eb)) s :: map (λ v, ozaki_q_at (v * bpow radix2 (-eb)) s) ys)) S =
                   ozaki_exact_diag_sum ea eb
                     (λ k, (ozaki_scalar_diag_Z (ozaki_q_at (x * bpow radix2 (-ea))) (ozaki_q_at (y * bpow radix2 (-eb))) k
                            + OzakiZ.z_diag_acc (λ s, map (λ v, ozaki_q_at (v * bpow radix2 (-ea)) s) xs)
                                                (λ s, map (λ v, ozaki_q_at (v * bpow radix2 (-eb)) s) ys) k)%Z) S).
    { clear -Hsplit. induction S as [|S' IHS]; simpl; [reflexivity|rewrite IHS, Hsplit; reflexivity]. }
    rewrite Hext, ozaki_exact_diag_sum_add.
    rewrite ozaki_exact_diag_sum_scale, ozaki_scalar_diag_sum_eq_triang.
    rewrite (IH ys Hlen'). reflexivity.
Qed.

(* Exact binary64 reconstruction bound over the S diagonals (1 <= S <= 8):
   Directly connects `ozaki_f64_reconstruct` on `OzakiZ.z_diag_acc` through
   `ozaki_diag_acc_eq_triang_dot`, `ozaki_dot_triangular_bound_R`,
   `ozaki_inv_127_sq_f64_err`, and `ozaki_ldexp_exact_normal` to `r_dot a b`! *)
Lemma ozaki_abs_diag_sum_nonneg :
  ∀ ea eb diag_Z k, 0 <= ozaki_abs_diag_sum ea eb diag_Z k.
Proof.
  intros ea eb diag_Z k. induction k as [|k' IH]; [simpl; lra|].
  cbn [ozaki_abs_diag_sum].
  pose proof (Rabs_pos (IZR (diag_Z k') * inv127_sq * bpow radix2 (ea + eb - 7 * Z.of_nat k'))).
  lra.
Qed.

Fixpoint ozaki_scale_sum (ea eb : Z) (d_count : nat) : R :=
  match d_count with
  | O => 0
  | S d => ozaki_scale_sum ea eb d + bpow radix2 (ea + eb - 7 * Z.of_nat d)
  end.

Lemma ozaki_scale_sum_nonneg :
  ∀ ea eb k, 0 <= ozaki_scale_sum ea eb k.
Proof.
  intros ea eb k. induction k as [|k' IH]; [simpl; lra|].
  cbn [ozaki_scale_sum].
  pose proof (bpow_ge_0 radix2 (ea + eb - 7 * Z.of_nat k')). lra.
Qed.

Lemma ozaki_exact_diag_sum_abs_le :
  ∀ ea eb diag_Z k, Rabs (ozaki_exact_diag_sum ea eb diag_Z k) <= ozaki_abs_diag_sum ea eb diag_Z k.
Proof.
  intros ea eb diag_Z k. induction k as [|k' IH]; [simpl; rewrite Rabs_R0; lra|].
  cbn [ozaki_exact_diag_sum ozaki_abs_diag_sum].
  eapply Rle_trans; [apply Rabs_triang|lra].
Qed.

Lemma ozaki_f64_reconstruct_vs_exact_diag :
  ∀ (ea eb : Z) (diag_Z : nat → Z) (d_count : nat),
    (d_count <= 8)%nat →
    (∀ d, (d < d_count)%nat →
      let prod_f := fl64 (IZR (diag_Z d) * fl64 inv127_sq) in
      fl64 (prod_f * bpow radix2 (ea + eb - 7 * Z.of_nat d))
      = prod_f * bpow radix2 (ea + eb - 7 * Z.of_nat d)) →
    Rabs (ozaki_f64_reconstruct ea eb diag_Z d_count
          - ozaki_exact_diag_sum ea eb diag_Z d_count)
    <= ((1 + u64) ^ (d_count + 2) - 1) * ozaki_abs_diag_sum ea eb diag_Z d_count
       + (1 + u64) ^ d_count * (ozaki_scale_sum ea eb d_count + INR d_count) * eta64.
Proof.
  intros ea eb diag_Z d_count _ Hld.
  assert (Hu : 0 <= u64) by apply bpow_ge_0.
  assert (Heta : 0 <= eta64) by apply bpow_ge_0.
  destruct ozaki_inv_127_sq_f64_err as [_ Hinv].
  assert (Hinv_pos : 0 < inv127_sq) by (unfold inv127_sq; lra).
  assert (Hinv_abs : Rabs (fl64 inv127_sq) <= (1 + u64) * inv127_sq).
  { replace (fl64 inv127_sq) with (inv127_sq + (fl64 inv127_sq - inv127_sq)) by ring.
    eapply Rle_trans; [apply Rabs_triang|rewrite (Rabs_right inv127_sq) by lra; lra]. }
  clear -Hu Heta Hinv Hinv_pos Hinv_abs Hld.
  induction d_count as [|k' IH].
  - simpl. rewrite Rminus_diag, Rabs_R0. cbn [pow INR]. nra.
  - assert (Hld' : ∀ d, (d < k')%nat →
      let prod_f := fl64 (IZR (diag_Z d) * fl64 inv127_sq) in
      fl64 (prod_f * bpow radix2 (ea + eb - 7 * Z.of_nat d))
      = prod_f * bpow radix2 (ea + eb - 7 * Z.of_nat d))
      by (intros d Hd; apply Hld; lia).
    specialize (IH Hld').
    cbn [ozaki_f64_reconstruct ozaki_exact_diag_sum ozaki_abs_diag_sum ozaki_scale_sum].
    set (sc := bpow radix2 (ea + eb - 7 * Z.of_nat k')).
    assert (Hsc_pos : 0 < sc) by apply bpow_gt_0.
    set (z := IZR (diag_Z k')).
    set (prod_f := fl64 (z * fl64 inv127_sq)).
    set (term := fl64 (prod_f * sc)).
    set (term_ex := z * inv127_sq * sc).
    set (acc_f := ozaki_f64_reconstruct ea eb diag_Z k').
    set (acc_ex := ozaki_exact_diag_sum ea eb diag_Z k').
    set (abs_ex := ozaki_abs_diag_sum ea eb diag_Z k').
    set (sc_sum := ozaki_scale_sum ea eb k').
    set (pk' := (1 + u64) ^ k').
    assert (Hpk2_eq : (1 + u64) ^ (k' + 2) = pk' * (1 + u64) * (1 + u64)).
    { unfold pk'. replace (k' + 2)%nat with (k' + 1 + 1)%nat by lia.
      rewrite !pow_add. cbn [pow]. ring. }
    assert (HS_eq : (1 + u64) ^ (S k' + 2) = (1 + u64) * pk' * (1 + u64) * (1 + u64)).
    { replace (S k' + 2)%nat with (S (k' + 2)) by lia. cbn [pow]. rewrite Hpk2_eq. ring. }
    assert (Hterm_eq : term = prod_f * sc) by (apply (Hld k' (Nat.lt_succ_diag_r _))).
    assert (Hpf_err : Rabs (prod_f - z * fl64 inv127_sq) <= u64 * Rabs (z * fl64 inv127_sq) + eta64)
      by apply fl64_error_unconditional.
    assert (Hpf_vs_ex : Rabs (prod_f - z * inv127_sq)
                        <= ((1 + u64) * (1 + u64) - 1) * Rabs (z * inv127_sq) + eta64).
    { replace (prod_f - z * inv127_sq)
        with ((prod_f - z * fl64 inv127_sq) + z * (fl64 inv127_sq - inv127_sq)) by ring.
      eapply Rle_trans; [apply Rabs_triang|].
      rewrite (Rabs_mult z (fl64 inv127_sq)) in Hpf_err.
      rewrite (Rabs_mult z (fl64 inv127_sq - inv127_sq)).
      rewrite (Rabs_mult z inv127_sq).
      rewrite (Rabs_right inv127_sq) by lra.
      pose proof (Rabs_pos z) as Hz_nn.
      assert (H1 : Rabs (fl64 inv127_sq) <= (1 + u64) * inv127_sq) by exact Hinv_abs.
      assert (H2 : u64 * (Rabs z * Rabs (fl64 inv127_sq)) + Rabs z * Rabs (fl64 inv127_sq - inv127_sq)
                   <= (u64 * (1 + u64) + u64) * (Rabs z * inv127_sq)).
      { assert (Ha : Rabs z * Rabs (fl64 inv127_sq) <= Rabs z * ((1 + u64) * inv127_sq))
          by (apply Rmult_le_compat_l; assumption).
        assert (Hb : Rabs z * Rabs (fl64 inv127_sq - inv127_sq) <= Rabs z * (u64 * inv127_sq))
          by (apply Rmult_le_compat_l; assumption).
        nra. }
      nra. }
    assert (Hterm_err : Rabs (term - term_ex)
                        <= ((1 + u64) * (1 + u64) - 1) * Rabs term_ex + sc * eta64).
    { rewrite Hterm_eq. unfold term_ex.
      replace (prod_f * sc - z * inv127_sq * sc) with ((prod_f - z * inv127_sq) * sc) by ring.
      rewrite (Rabs_mult (prod_f - z * inv127_sq) sc).
      rewrite (Rabs_mult (z * inv127_sq) sc).
      rewrite (Rabs_right sc) by lra.
      assert (Hm := Rmult_le_compat_r sc _ _ ltac:(lra) Hpf_vs_ex).
      nra. }
    assert (Habs_acc_ex : Rabs acc_ex <= abs_ex) by apply ozaki_exact_diag_sum_abs_le.
    assert (Hadd_err : Rabs (fl64 (acc_f + term) - (acc_f + term))
                       <= u64 * Rabs (acc_f + term) + eta64) by apply fl64_error_unconditional.
    assert (Habs_sum : Rabs (acc_f + term) <= Rabs acc_f + Rabs term) by apply Rabs_triang.
    assert (Habs_af : Rabs acc_f <= pk' * (1 + u64) * (1 + u64) * abs_ex + pk' * (sc_sum + INR k') * eta64).
    { rewrite Hpk2_eq in IH. fold pk' acc_f acc_ex abs_ex sc_sum in IH.
      replace acc_f with (acc_ex + (acc_f - acc_ex)) by ring.
      eapply Rle_trans; [apply Rabs_triang|nra]. }
    assert (Habs_tm : Rabs term <= (1 + u64) * (1 + u64) * Rabs term_ex + sc * eta64).
    { replace term with (term_ex + (term - term_ex)) by ring.
      eapply Rle_trans; [apply Rabs_triang|nra]. }
    assert (Hpk'_ge1 : 1 <= pk').
    { unfold pk'. clear -Hu. induction k'; simpl; [lra|nra]. }
    assert (Habs_ex_nn : 0 <= abs_ex) by apply ozaki_abs_diag_sum_nonneg.
    assert (Hsc_sum_nn : 0 <= sc_sum) by apply ozaki_scale_sum_nonneg.
    assert (Hte_nn : 0 <= Rabs term_ex) by apply Rabs_pos.
    rewrite HS_eq. cbn [pow]. fold pk'. rewrite S_INR.
    rewrite Hpk2_eq in IH. fold pk' acc_f acc_ex abs_ex sc_sum in IH.
    replace (fl64 (acc_f + term) - (acc_ex + term_ex))
      with ((fl64 (acc_f + term) - (acc_f + term)) + (acc_f - acc_ex) + (term - term_ex)) by ring.
    eapply Rle_trans; [apply Rabs_triang|].
    eapply Rle_trans; [apply Rplus_le_compat_r; apply Rabs_triang|].
    assert (C1 : u64 * (pk' * (1 + u64) * (1 + u64)) + (pk' * (1 + u64) * (1 + u64) - 1)
                 = (1 + u64) * pk' * (1 + u64) * (1 + u64) - 1) by ring.
    assert (C2 : u64 * ((1 + u64) * (1 + u64)) + ((1 + u64) * (1 + u64) - 1)
                 <= (1 + u64) * pk' * (1 + u64) * (1 + u64) - 1).
    { assert (Hd : (1 + u64) * pk' * (1 + u64) * (1 + u64) - 1
                   - (u64 * ((1 + u64) * (1 + u64)) + ((1 + u64) * (1 + u64) - 1))
                   = (pk' - 1) * ((1 + u64) * (1 + u64) * (1 + u64))) by ring.
      assert (Hp3 : 0 <= (pk' - 1) * ((1 + u64) * (1 + u64) * (1 + u64)))
        by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra]]).
      lra. }
    assert (C3 : u64 * (pk' * (sc_sum + INR k')) + pk' * (sc_sum + INR k')
                 + (1 + u64) * sc + 1
                 <= (1 + u64) * pk' * (sc_sum + sc + (INR k' + 1))).
    { assert (Hd : (1 + u64) * pk' * (sc_sum + sc + (INR k' + 1))
                   - (u64 * (pk' * (sc_sum + INR k')) + pk' * (sc_sum + INR k')
                      + (1 + u64) * sc + 1)
                   = (pk' - 1) * ((1 + u64) * sc) + ((1 + u64) * pk' - 1)) by ring.
      assert (Hp4 : 0 <= (pk' - 1) * ((1 + u64) * sc))
        by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]).
      assert (Hp5 : 0 <= (1 + u64) * pk' - 1) by nra.
      lra. }
    assert (Hmid1 : Rabs (fl64 (acc_f + term) - (acc_f + term))
                    <= u64 * (pk' * (1 + u64) * (1 + u64)) * abs_ex
                       + u64 * ((1 + u64) * (1 + u64)) * Rabs term_ex
                       + (u64 * (pk' * (sc_sum + INR k')) + u64 * sc + 1) * eta64) by nra.
    assert (Hfin_abs : (u64 * (pk' * (1 + u64) * (1 + u64)) + (pk' * (1 + u64) * (1 + u64) - 1)) * abs_ex
                       <= ((1 + u64) * pk' * (1 + u64) * (1 + u64) - 1) * abs_ex) by (rewrite C1; lra).
    assert (Hfin_te : (u64 * ((1 + u64) * (1 + u64)) + ((1 + u64) * (1 + u64) - 1)) * Rabs term_ex
                      <= ((1 + u64) * pk' * (1 + u64) * (1 + u64) - 1) * Rabs term_ex)
      by (apply Rmult_le_compat_r; [exact Hte_nn|exact C2]).
    assert (Hfin_e : (u64 * (pk' * (sc_sum + INR k')) + pk' * (sc_sum + INR k')
                      + (1 + u64) * sc + 1) * eta64
                     <= (1 + u64) * pk' * (sc_sum + sc + (INR k' + 1)) * eta64)
      by (apply Rmult_le_compat_r; [exact Heta|exact C3]).
    lra.
Qed.

Lemma r_dot_minus_triang_dot :
  ∀ (ea eb : Z) (a b : list R) (S : nat),
    r_dot a b - ozaki_triang_dot_R ea eb a b S =
    (fix rdot (xs ys : list R) : R :=
       match xs, ys with
       | x :: xs', y :: ys' =>
         (x * y - bpow radix2 (ea + eb) * ozaki_triang_R (x * bpow radix2 (-ea)) (y * bpow radix2 (-eb)) S)
         + rdot xs' ys'
       | _, _ => 0
       end) a b.
Proof.
  intros ea eb a b S. revert b.
  induction a as [|x xs IH]; intros [|y ys]; simpl; try ring.
  rewrite <- (IH ys). ring.
Qed.

(* End-to-end binary64 Ozaki reconstruction theorem:
   Composes `OzakiZ.z_diag_acc`, `ozaki_diag_acc_eq_triang_dot`,
   `ozaki_dot_triangular_bound_R`, `ozaki_inv_127_sq_f64_err`,
   `ozaki_ldexp_exact_normal`, and unconditional `error_N_FLT` rounding
   across the actual S-diagonal `ozaki_f64_reconstruct` loop. *)
Theorem ozaki_ldexp_reconstruction_bound :
  ∀ (ea eb : Z) (a b : list R) (S : nat),
    (1 <= S <= 8)%nat →
    length a = length b →
    Forall (λ v, Rabs v <= bpow radix2 ea) a →
    Forall (λ v, Rabs v <= bpow radix2 eb) b →
    let A := λ s, map (λ v, ozaki_q_at (v * bpow radix2 (-ea)) s) a in
    let B := λ s, map (λ v, ozaki_q_at (v * bpow radix2 (-eb)) s) b in
    let diag_Z := OzakiZ.z_diag_acc A B in
    (∀ d, (d < S)%nat →
      bpow radix2 (-1022) <=
      Rabs (fl64 (IZR (diag_Z d) * fl64 inv127_sq) * bpow radix2 (ea + eb - 7 * Z.of_nat d))) →
    Rabs (ozaki_f64_reconstruct ea eb diag_Z S - r_dot a b) <=
      INR (length a) * bpow radix2 (ea + eb) * bpow radix2 (- (7 * Z.of_nat S)) * (64 / 127) * (INR S + 1)
      + ((1 + u64) ^ (S + 2) - 1) * ozaki_abs_diag_sum ea eb diag_Z S
      + (1 + u64) ^ S * (ozaki_scale_sum ea eb S + INR S) * eta64.
Proof.
  intros ea eb a b S [HS1 HS8] Hlen Ha Hb A B diag_Z Hnorm.
  assert (Hld : ∀ d, (d < S)%nat →
    let prod_f := fl64 (IZR (diag_Z d) * fl64 inv127_sq) in
    fl64 (prod_f * bpow radix2 (ea + eb - 7 * Z.of_nat d))
    = prod_f * bpow radix2 (ea + eb - 7 * Z.of_nat d)).
  { intros d Hd prod_f.
    apply ozaki_ldexp_exact_normal.
    - unfold prod_f, fl64. apply generic_format_round; [exact fexp64_valid|apply valid_rnd_N].
    - exact (Hnorm d Hd). }
  assert (Hrec := ozaki_f64_reconstruct_vs_exact_diag ea eb diag_Z S HS8 Hld).
  assert (Heq := ozaki_diag_acc_eq_triang_dot ea eb a b S Hlen).
  change (ozaki_exact_diag_sum ea eb diag_Z S = ozaki_triang_dot_R ea eb a b S) in Heq.
  assert (Htr := ozaki_dot_triangular_bound_R ea eb a b S HS1 Hlen Ha Hb).
  cbv zeta in Htr.
  rewrite <- (r_dot_minus_triang_dot ea eb a b S) in Htr.
  replace (ozaki_f64_reconstruct ea eb diag_Z S - r_dot a b)
    with ((ozaki_f64_reconstruct ea eb diag_Z S - ozaki_exact_diag_sum ea eb diag_Z S)
          + (ozaki_triang_dot_R ea eb a b S - r_dot a b))
    by (rewrite <- Heq; ring).
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite (Rabs_minus_sym (ozaki_triang_dot_R ea eb a b S) (r_dot a b)).
  rewrite Rplus_comm.
  eapply Rle_trans; [apply Rplus_le_compat; [exact Htr | exact Hrec] | lra].
Qed.

End OzakiFP64.
