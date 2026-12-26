(* SPDX-License-Identifier: MIT *)
(* ========================================================================== *)
(* GENERATED FILE -- do not edit by hand.                                     *)
(* Source : opgraph live ExprDag mirrors (export_opgraph_flocq)               *)
(* SHA256 (canonical ExprDag sexprs): bdfff57e98e24f0d66e1a39ce379e07b68549819b819d7e7adca4ee20cb42a3a *)
(* Regenerate via: make export-opgraph-flocq                                  *)
(* ========================================================================== *)

From Stdlib Require Import Reals ZArith Lra Lia List String.
From Flocq Require Import Core.Core Core.Defs IEEE754.BinarySingleNaN IEEE754.Binary IEEE754.Bits.

Import ListNotations.
Open Scope Z_scope.

(* --- ast syntax section --------------------------------------------------- *)

Inductive op_expr : Type :=
  | EVar : string -> op_expr
  | EConst : Z -> Z -> op_expr
  | EAdd : op_expr -> op_expr -> op_expr
  | ESub : op_expr -> op_expr -> op_expr
  | EMul : op_expr -> op_expr -> op_expr
  | EDiv : op_expr -> op_expr -> op_expr
  | ENeg : op_expr -> op_expr
  | EFma : op_expr -> op_expr -> op_expr -> op_expr
  | EAbs : op_expr -> op_expr
  | ESqrt : op_expr -> op_expr
  | EMax : op_expr -> op_expr -> op_expr
  | EMin : op_expr -> op_expr -> op_expr.

(* --- semantics section ---------------------------------------------------- *)

Fixpoint eval_real (env : string -> R) (e : op_expr) : R :=
  match e with
  | EVar s => env s
  | EConst m k => F2R (Float radix2 m k)
  | EAdd a b => (eval_real env a + eval_real env b)%R
  | ESub a b => (eval_real env a - eval_real env b)%R
  | EMul a b => (eval_real env a * eval_real env b)%R
  | EDiv a b => (eval_real env a / eval_real env b)%R
  | ENeg a => (- eval_real env a)%R
  | EFma a b c => (eval_real env a * eval_real env b + eval_real env c)%R
  | EAbs a => Rabs (eval_real env a)
  | ESqrt a => sqrt (eval_real env a)
  | EMax a b => Rmax (eval_real env a) (eval_real env b)
  | EMin a b => Rmin (eval_real env a) (eval_real env b)
  end.

Definition is_dyadic_binary64 (m k : Z) : Prop :=
  generic_format radix2 (FLT_exp (-1074) 53) (F2R (Float radix2 m k)) /\
  Z.abs m < 2 ^ 53 /\
  -1074 <= k <= 971.

Definition rnd64 (x : R) : R :=
  round radix2 (FLT_exp (-1074) 53) ZnearestE x.

(* Real-valued IEEE-754 binary64 rounding semantics matching Layer 1
   `round radix2 (FLT_exp (-1074) 53) ZnearestE`. Preserves single-rounding
   `EFma` (`rnd64 (a * b + c)`) versus unfused `EAdd (EMul a b) c`
   (`rnd64 (rnd64 (a * b) + c)`). *)
Fixpoint eval_rnd (env : string -> R) (e : op_expr) : R :=
  match e with
  | EVar s => env s
  | EConst m k => F2R (Float radix2 m k)
  | EAdd a b => rnd64 (eval_rnd env a + eval_rnd env b)%R
  | ESub a b => rnd64 (eval_rnd env a - eval_rnd env b)%R
  | EMul a b => rnd64 (eval_rnd env a * eval_rnd env b)%R
  | EDiv a b => rnd64 (eval_rnd env a / eval_rnd env b)%R
  | ENeg a => (- eval_rnd env a)%R
  | EFma a b c =>
      rnd64 (eval_rnd env a * eval_rnd env b + eval_rnd env c)%R
  | EAbs a => Rabs (eval_rnd env a)
  | ESqrt a => rnd64 (sqrt (eval_rnd env a))
  | EMax a b => Rmax (eval_rnd env a) (eval_rnd env b)
  | EMin a b => Rmin (eval_rnd env a) (eval_rnd env b)
  end.

Fixpoint op_expr_consts_binary64 (e : op_expr) : Prop :=
  match e with
  | EVar _ => True
  | EConst m k => is_dyadic_binary64 m k
  | EAdd a b | ESub a b | EMul a b | EDiv a b
  | EMax a b | EMin a b =>
      op_expr_consts_binary64 a /\ op_expr_consts_binary64 b
  | EFma a b c =>
      op_expr_consts_binary64 a /\
      op_expr_consts_binary64 b /\
      op_expr_consts_binary64 c
  | ENeg a | EAbs a | ESqrt a =>
      op_expr_consts_binary64 a
  end.

#[local] Definition b64_prec_gt_0 : (0 < 53)%Z := eq_refl.
#[local] Definition b64_prec_lt_emax : (53 < 1024)%Z := eq_refl.

Definition b64_default_nan : binary64 := proj1_sig default_nan_pl64.

Definition b64_const (m k : Z) : binary64 :=
  binary_normalize 53 1024 b64_prec_gt_0 b64_prec_lt_emax mode_NE m k false.

(* IEEE-754 binary64 evaluation under round-to-nearest-even for the core
   algebraic subset (Bplus, Bminus, Bmult, Bdiv, Bfma, Bopp, Babs, Bsqrt). *)
Fixpoint eval_b64 (env : string -> binary64) (e : op_expr) : binary64 :=
  match e with
  | EVar s => env s
  | EConst m k => b64_const m k
  | EAdd a b => b64_plus mode_NE (eval_b64 env a) (eval_b64 env b)
  | ESub a b => b64_minus mode_NE (eval_b64 env a) (eval_b64 env b)
  | EMul a b => b64_mult mode_NE (eval_b64 env a) (eval_b64 env b)
  | EDiv a b => b64_div mode_NE (eval_b64 env a) (eval_b64 env b)
  | ENeg a => b64_opp (eval_b64 env a)
  | EFma a b c =>
      b64_fma mode_NE (eval_b64 env a) (eval_b64 env b) (eval_b64 env c)
  | EAbs a => b64_abs (eval_b64 env a)
  | ESqrt a => b64_sqrt mode_NE (eval_b64 env a)
  | EMax _ _ | EMin _ _ => b64_default_nan
  end.

(* --- exported kernel asts section ----------------------------------------- *)

(* cmfd_scale_copy_mirror (1 lane: alpha, s0) *)
Definition ast_cmfd_scale_copy : op_expr :=
  EMul (EVar "alpha"%string) (EVar "s0"%string).

(* cmfd_fission_mirror (1-cell 2-group fission step, y[0]) *)
Definition ast_cmfd_fission_y0 : op_expr :=
  let n0 := EConst 4503599627370496 (-51) in
  EMul (EVar "emit0"%string) (EMul (EAdd (EAdd (EConst 0 0) (EMul (EVar "prod0"%string) (ESub (EVar "x0"%string) (EMul n0 (EVar "x1"%string))))) (EMul (EVar "prod1"%string) (ESub (EVar "x2"%string) (EMul n0 (EVar "x3"%string))))) (EVar "vol"%string)).

(* cmfd_fission_mirror (1-cell 2-group fission step, y[1]) *)
Definition ast_cmfd_fission_y1 : op_expr :=
  let n0 := EConst 4503599627370496 (-51) in
  EMul (EConst (-4503599627370496) (-51)) (EMul (EVar "emit0"%string) (EMul (EAdd (EAdd (EConst 0 0) (EMul (EVar "prod0"%string) (ESub (EVar "x0"%string) (EMul n0 (EVar "x1"%string))))) (EMul (EVar "prod1"%string) (ESub (EVar "x2"%string) (EMul n0 (EVar "x3"%string))))) (EVar "vol"%string))).

(* Horner FMA step x.fma(x.fma(a, b), c) matching fma_poly_generic *)
Definition ast_fma_horner_step : op_expr :=
  let n0 := EVar "x"%string in
  EFma n0 (EFma n0 (EVar "a"%string) (EVar "b"%string)) (EVar "c"%string).

Definition all_opgraph_asts : list op_expr :=
  [ast_cmfd_scale_copy; ast_cmfd_fission_y0; ast_cmfd_fission_y1; ast_fma_horner_step].

(* --- theorems section ----------------------------------------------------- *)

Lemma is_dyadic_binary64_intro :
  forall m k : Z,
    Z.abs m < 2 ^ 53 ->
    -1074 <= k <= 971 ->
    is_dyadic_binary64 m k.
Proof.
  intros m k Hm Hk.
  unfold is_dyadic_binary64.
  split; [| split; [exact Hm | exact Hk]].
  apply generic_format_FLT.
  apply (FLT_spec _ _ _ _ (Float radix2 m k)).
  - reflexivity.
  - simpl. exact Hm.
  - simpl. lia.
Qed.

Theorem opgraph_flocq_ast_count :
  List.length all_opgraph_asts = 4%nat.
Proof.
  reflexivity.
Qed.

Theorem opgraph_all_consts_binary64_format :
  Forall op_expr_consts_binary64 all_opgraph_asts.
Proof.
  unfold all_opgraph_asts,
    ast_cmfd_scale_copy,
    ast_cmfd_fission_y0,
    ast_cmfd_fission_y1,
    ast_fma_horner_step.
  simpl.
  repeat (exact I || (apply is_dyadic_binary64_intro; lia) || split || constructor).
Qed.

Theorem opgraph_cmfd_scale_copy_real_eq :
  forall env,
    eval_real env ast_cmfd_scale_copy =
    (env "alpha"%string * env "s0"%string)%R.
Proof.
  intro env.
  reflexivity.
Qed.

Theorem opgraph_cmfd_fission_y1_eq_neg2_y0 :
  forall env,
    eval_real env ast_cmfd_fission_y1 =
    (-2 * eval_real env ast_cmfd_fission_y0)%R.
Proof.
  intro env.
  unfold eval_real, ast_cmfd_fission_y1, ast_cmfd_fission_y0, F2R.
  simpl.
  lra.
Qed.

Theorem opgraph_cmfd_scale_copy_rnd_format :
  forall env,
    generic_format radix2 (FLT_exp (-1074) 53)
      (eval_rnd env ast_cmfd_scale_copy).
Proof.
  intro env.
  unfold eval_rnd, ast_cmfd_scale_copy, rnd64.
  apply generic_format_round.
  - apply FLT_exp_valid. exact eq_refl.
  - apply valid_rnd_N.
Qed.

Theorem opgraph_fma_horner_rnd_format :
  forall env,
    generic_format radix2 (FLT_exp (-1074) 53)
      (eval_rnd env ast_fma_horner_step).
Proof.
  intro env.
  unfold eval_rnd, ast_fma_horner_step, rnd64.
  apply generic_format_round.
  - apply FLT_exp_valid. exact eq_refl.
  - apply valid_rnd_N.
Qed.
