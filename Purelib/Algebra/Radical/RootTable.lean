module

import Purelib.Algebra.NatCast
import Purelib.Algebra.Radical.Newton
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Basic
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute
import Purelib.Polynomial.Multivariate.Gaussian.Avoidance
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.RootIsolation.FTA.Squarefree.Basic
import Purelib.RootIsolation.FTA.Squarefree.Build
import Purelib.RootIsolation.FTA.Squarefree.Input
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.State.WindingOne.Raw
import Purelib.RootIsolation.Track.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
public import Purelib.Algebra.Radical.BallValue
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Vieta.Basic

/-!
# Constructive polynomial factorization, root matching, and complete root tables

Provides Ruffini synthetic division in `BallValue`, uniqueness of polynomial
coefficients from evaluations, decidable matching against any pairwise-separated
root table (`findMatchingRoot`), complete `d`-th root tables for nonzero
`BallValue`s (`allDthRoots`), Vieta coefficient evaluation in `BallValue`, and
complete root tables + arbitrarily close Gaussian-rational root sampling for any
monic Gaussian polynomial (`allMonicRoots`, `sampleNearVieta`).
-/

public section

namespace Purelib.Algebra.Radical.RootTable

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_one normSq_mul normSq_neg normSq_pos)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel div_mul_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_iff_direct natCast_lt_direct)
open Purelib.Data.Rat.Fraction.Order.Basic renaming
  le_max_left → rat_le_max_left,
  le_max_right → rat_le_max_right,
  min_le_left → rat_min_le_left,
  min_le_right → rat_min_le_right,
  lt_min → rat_lt_min,
  max_eq_left → rat_max_eq_left,
  min_eq_right → rat_min_eq_right,
  lt_iff_zero_lt_sub → rat_lt_iff_zero_lt_sub
open Purelib.Data.Rat.Fraction.Order.Arithmetic
  (add_le_add_direct mul_nonneg_direct mul_pos_direct mul_le_mul_of_nonneg_left_direct
   mul_le_mul_of_nonneg_right_direct mul_le_mul_direct le_of_sub_nonneg_direct sub_nonneg_direct
   mul_lt_mul_of_pos_right_direct)
open Purelib.Data.Rat.Fraction.Order.Field (div_le_iff_pos le_div_iff_pos inv_pos_direct)
open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.BallValue
  (ApproxEq IsZero NormSqLe NormSqGe ofGaussian zero one add neg sub mul pow ringEval
   approxEq_of_limit approxEq_refl approxEq_symm approxEq_trans isZero_of_not_not
   div_pos_direct mul_div_left_cancel normSq_add_approx_sub normSq_mul_approx_sub
   normSq_sub_comm normSq_add3_le pow_approx_close zero_of_mul_zero_of_ne_zero
   not_isZero_of_normSqGe false_of_normSqLe_and_normSqGe sub_mul)
open Purelib.Algebra.Radical.Newton
  (normSq_approx_ge_of_normSqGe ceilLog4 le_pow_four_ceilLog4 trackStateAt trackStateAt_refines
   trackStateAt_diagonalSq_le ofWindingOneTrack ofWindingOneTrack_in_initial boxSepSq boxSepSq_pos
   boxSepSq_le_normSq_sub ofWindingOneTrack_separated evalDensePoly evalDensePoly_approx_close
   ofWindingOneTrack_eval_zero evalDensePoly_rootPolynomial dMin dMin_pos newtonRadius newtonRadius_pos
   newtonRoot newtonRoot_pow_eq newtonRoot_close_of_res inv mul_inv_cancel_ball unique_dth_root_in_ball)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Basic (Factor factorProduct)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute (decomposeNormalized)
open Purelib.Polynomial.Multivariate.Gaussian.Avoidance (descendingCoeffs powerSum)
open Purelib.Polynomial.Power.Gaussian (rootPolynomial rootPolynomial_eval rootPolynomial_degree)
open Purelib.Polynomial.Vieta (vietaCoeffs vietaStep monicPoly monicCoeff eval_monicPoly)
open Purelib.Polynomial.Winding.Box.Residual (anchor_residual_le_of_quadrupledBoxWinding_ne_zero)
open Purelib.RootIsolation.FTA.Squarefree (AdapterResult)
open Purelib.RootIsolation.FTA.Squarefree.Build.Box (prove)
open Purelib.RootIsolation.Power.Isolation (isolationResult)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

attribute [local irreducible] ceilLog4

/-! ## Finite products and polynomial evaluation in `BallValue` -/

/-- Finite product `∏_{k < m} f k` in `BallValue`. -/
@[expose] def prodFin : {m : Nat} → (Fin m → BallValue) → BallValue
  | 0, _ => one
  | _ + 1, f => mul (f 0) (prodFin fun i => f i.succ)

/-- Pointwise `ApproxEq` congruence for `prodFin`. -/
theorem prodFin_congr : {m : Nat} → {f g : Fin m → BallValue} →
    (∀ k, ApproxEq (f k) (g k)) → ApproxEq (prodFin f) (prodFin g)
  | 0, _, _, _ => approxEq_refl one
  | _ + 1, _, _, h => BallValue.mul_congr (h 0) (prodFin_congr fun i => h i.succ)

/-- If every factor is nonzero, their finite product is nonzero. -/
theorem not_isZero_prodFin : {m : Nat} → {f : Fin m → BallValue} →
    (∀ k, ¬ IsZero (f k)) → ¬ IsZero (prodFin f)
  | 0, _, _ => BallValue.ofGaussian_ne_zero (by decide : (1 : Canonical) ≠ 0)
  | _ + 1, _, hNz => fun hProd =>
      not_isZero_prodFin (fun i => hNz i.succ) (zero_of_mul_zero_of_ne_zero (hNz 0) hProd)

/-- If a finite product is zero and every factor except index `k` is nonzero, then factor `k` is zero. -/
theorem isZero_at_of_prodFin_zero : {m : Nat} → {f : Fin m → BallValue} →
    IsZero (prodFin f) → (k : Fin m) → (∀ j : Fin m, j ≠ k → ¬ IsZero (f j)) → IsZero (f k)
  | 0, _, _, k, _ => Fin.elim0 k
  | m + 1, f, hProd, k, hOthers => by
      refine Fin.cases ?_ ?_ k hOthers
      · intro hO
        have hTailNz : ¬ IsZero (prodFin fun i : Fin m => f i.succ) :=
          not_isZero_prodFin fun i => hO i.succ (fun hEq => Nat.noConfusion (congrArg Fin.val hEq))
        exact zero_of_mul_zero_of_ne_zero hTailNz
          (approxEq_trans (BallValue.mul_comm _ _) hProd)
      · intro k' hO
        have h0Nz : ¬ IsZero (f 0) := hO 0 (fun hEq => Nat.noConfusion (congrArg Fin.val hEq))
        have hTailZ : IsZero (prodFin fun i : Fin m => f i.succ) := zero_of_mul_zero_of_ne_zero h0Nz hProd
        exact isZero_at_of_prodFin_zero hTailZ k' fun j hNe =>
          hO j.succ (fun hEq => hNe (Fin.ext (Nat.succ.inj (congrArg Fin.val hEq))))

/-- Evaluate `∑_{j < m} b j * z ^ j` in `BallValue`. -/
@[expose] def evalPolyBall {m : Nat} (b : Fin m → BallValue) (z : BallValue) : BallValue :=
  ringEval.sumFin fun j : Fin m => mul (b j) (pow z j.val)

/-- Evaluate monic `z ^ m + ∑_{j < m} c j * z ^ j` in `BallValue`. -/
@[expose] def evalMonicBall {m : Nat} (c : Fin m → BallValue) (z : BallValue) : BallValue :=
  add (pow z m) (evalPolyBall c z)

private theorem evalPolyBall_congr {m : Nat} {b1 b2 : Fin m → BallValue} {z1 z2 : BallValue}
    (hb : ∀ j, ApproxEq (b1 j) (b2 j)) (hz : ApproxEq z1 z2) :
    ApproxEq (evalPolyBall b1 z1) (evalPolyBall b2 z2) :=
  ringEval.sumFin_congr fun j => BallValue.mul_congr (hb j) (ringEval.pow_congr hz j.val)

private theorem evalMonicBall_congr {m : Nat} {c1 c2 : Fin m → BallValue} {z1 z2 : BallValue}
    (hc : ∀ j, ApproxEq (c1 j) (c2 j)) (hz : ApproxEq z1 z2) :
    ApproxEq (evalMonicBall c1 z1) (evalMonicBall c2 z2) :=
  BallValue.add_congr (ringEval.pow_congr hz m) (evalPolyBall_congr hc hz)

private theorem evalPolyBall_succ {m : Nat} (b : Fin (m + 1) → BallValue) (z : BallValue) :
    ApproxEq (evalPolyBall b z) (add (b 0) (mul z (evalPolyBall (fun j : Fin m => b j.succ) z))) := by
  change ApproxEq (add (mul (b 0) one) (ringEval.sumFin fun j : Fin m => mul (b j.succ) (mul (pow z j.val) z)))
    (add (b 0) (mul z (ringEval.sumFin fun j : Fin m => mul (b j.succ) (pow z j.val))))
  have hTail : ApproxEq (ringEval.sumFin fun j : Fin m => mul (b j.succ) (mul (pow z j.val) z))
      (mul z (ringEval.sumFin fun j : Fin m => mul (b j.succ) (pow z j.val))) := by
    have h1 : ApproxEq (ringEval.sumFin fun j : Fin m => mul (b j.succ) (mul (pow z j.val) z))
        (ringEval.sumFin fun j : Fin m => mul z (mul (b j.succ) (pow z j.val))) :=
      ringEval.sumFin_congr fun j =>
        approxEq_trans (approxEq_symm (BallValue.mul_assoc (b j.succ) (pow z j.val) z))
          (BallValue.mul_comm (mul (b j.succ) (pow z j.val)) z)
    exact approxEq_trans h1 (ringEval.sumFin_mul_left z _)
  exact BallValue.add_congr (ringEval.mul_one (b 0)) hTail

private theorem evalMonicBall_succ {m : Nat} (c : Fin (m + 1) → BallValue) (z : BallValue) :
    ApproxEq (evalMonicBall c z) (add (c 0) (mul z (evalMonicBall (fun j : Fin m => c j.succ) z))) := by
  have hPoly := evalPolyBall_succ c z
  have hTop : ApproxEq (pow z (m + 1)) (mul z (pow z m)) := BallValue.mul_comm (pow z m) z
  have h1 : ApproxEq (evalMonicBall c z)
      (add (mul z (pow z m)) (add (c 0) (mul z (evalPolyBall (fun j : Fin m => c j.succ) z)))) :=
    BallValue.add_congr hTop hPoly
  have hSwap : ∀ a b d : BallValue, ApproxEq (add a (add b d)) (add b (add a d)) := fun a b d =>
    approxEq_trans (approxEq_symm (BallValue.add_assoc a b d))
      (approxEq_trans (BallValue.add_congr (BallValue.add_comm a b) (approxEq_refl d)) (BallValue.add_assoc b a d))
  exact approxEq_trans h1
    (approxEq_trans (hSwap _ _ _)
      (BallValue.add_congr (approxEq_refl (c 0)) (approxEq_symm (ringEval.arithmetic.left_distrib z _ _))))

private theorem ruffini_step_alg (a b c r z : BallValue) :
    ApproxEq (add a (mul z (add (mul (sub z r) b) c)))
      (add (mul (sub z r) (add c (mul z b))) (add a (mul r c))) := by
  have h1 : ApproxEq (mul z (add (mul (sub z r) b) c)) (add (mul (sub z r) (mul z b)) (mul z c)) :=
    approxEq_trans (ringEval.arithmetic.left_distrib z (mul (sub z r) b) c)
      (BallValue.add_congr
        (approxEq_trans (approxEq_symm (BallValue.mul_assoc z (sub z r) b))
          (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm z (sub z r)) (approxEq_refl b))
            (BallValue.mul_assoc (sub z r) z b)))
        (approxEq_refl (mul z c)))
  have hZC : ApproxEq (mul z c) (add (mul (sub z r) c) (mul r c)) := by
    have hSub := sub_mul z r c
    have hAdd := BallValue.add_congr hSub (approxEq_refl (mul r c))
    have hCancel : ApproxEq (add (sub (mul z c) (mul r c)) (mul r c)) (mul z c) :=
      approxEq_trans (BallValue.add_assoc (mul z c) (neg (mul r c)) (mul r c))
        (approxEq_trans (BallValue.add_congr (approxEq_refl _) (ringEval.arithmetic.neg_add_cancel _))
          (ringEval.add_zero _))
    exact approxEq_symm (approxEq_trans hAdd hCancel)
  have h2 : ApproxEq (add (mul (sub z r) (mul z b)) (mul z c))
      (add (mul (sub z r) (add c (mul z b))) (mul r c)) := by
    have s1 := BallValue.add_congr (approxEq_refl (mul (sub z r) (mul z b))) hZC
    have s2 := approxEq_symm (BallValue.add_assoc (mul (sub z r) (mul z b)) (mul (sub z r) c) (mul r c))
    have s3 : ApproxEq (add (mul (sub z r) (mul z b)) (mul (sub z r) c)) (mul (sub z r) (add c (mul z b))) :=
      approxEq_trans (BallValue.add_comm _ _)
        (approxEq_symm (ringEval.arithmetic.left_distrib (sub z r) c (mul z b)))
    exact approxEq_trans s1 (approxEq_trans s2 (BallValue.add_congr s3 (approxEq_refl (mul r c))))
  have hSwap : ∀ u v w : BallValue, ApproxEq (add u (add v w)) (add v (add u w)) := fun u v w =>
    approxEq_trans (approxEq_symm (BallValue.add_assoc u v w))
      (approxEq_trans (BallValue.add_congr (BallValue.add_comm u v) (approxEq_refl w)) (BallValue.add_assoc v u w))
  exact approxEq_trans (BallValue.add_congr (approxEq_refl a) (approxEq_trans h1 h2)) (hSwap _ _ _)

/-- Structural Ruffini synthetic-division quotient for general `evalPolyBall`. -/
@[expose] def ruffiniPoly : {m : Nat} → (Fin (m + 1) → BallValue) → BallValue → Fin m → BallValue
  | 0, _, _ => Fin.elim0
  | _ + 1, b, r =>
      let tail := fun j => b j.succ
      Fin.cases (evalPolyBall tail r) (ruffiniPoly tail r)

/-- Exact Ruffini remainder identity for `evalPolyBall`. -/
theorem ruffiniPoly_identity : {m : Nat} → (b : Fin (m + 1) → BallValue) → (r z : BallValue) →
    ApproxEq (evalPolyBall b z) (add (mul (sub z r) (evalPolyBall (ruffiniPoly b r) z)) (evalPolyBall b r))
  | 0, b, r, z => by
      change ApproxEq (add (mul (b 0) one) zero) (add (mul (sub z r) zero) (add (mul (b 0) one) zero))
      exact approxEq_symm (approxEq_trans
        (BallValue.add_congr (ringEval.mul_zero (sub z r)) (approxEq_refl _)) (BallValue.zero_add _))
  | m + 1, b, r, z => by
      let tail : Fin (m + 1) → BallValue := fun j => b j.succ
      have ih := ruffiniPoly_identity tail r z
      have hLHS := approxEq_trans (evalPolyBall_succ b z)
        (BallValue.add_congr (approxEq_refl (b 0)) (BallValue.mul_congr (approxEq_refl z) ih))
      have hAlg := ruffini_step_alg (b 0) (evalPolyBall (ruffiniPoly tail r) z) (evalPolyBall tail r) r z
      have hQ : ApproxEq (add (evalPolyBall tail r) (mul z (evalPolyBall (ruffiniPoly tail r) z)))
          (evalPolyBall (ruffiniPoly b r) z) :=
        approxEq_symm (evalPolyBall_succ (ruffiniPoly b r) z)
      have hRem : ApproxEq (add (b 0) (mul r (evalPolyBall tail r))) (evalPolyBall b r) :=
        approxEq_symm (evalPolyBall_succ b r)
      exact approxEq_trans hLHS
        (approxEq_trans hAlg (BallValue.add_congr (BallValue.mul_congr (approxEq_refl _) hQ) hRem))

/-- Structural Ruffini synthetic-division quotient for monic `evalMonicBall`. -/
@[expose] def ruffiniMonic : {m : Nat} → (Fin (m + 1) → BallValue) → BallValue → Fin m → BallValue
  | 0, _, _ => Fin.elim0
  | _ + 1, c, r =>
      let tail := fun j => c j.succ
      Fin.cases (evalMonicBall tail r) (ruffiniMonic tail r)

/-- Exact Ruffini remainder identity for monic polynomials. -/
theorem ruffiniMonic_identity : {m : Nat} → (c : Fin (m + 1) → BallValue) → (r z : BallValue) →
    ApproxEq (evalMonicBall c z) (add (mul (sub z r) (evalMonicBall (ruffiniMonic c r) z)) (evalMonicBall c r))
  | 0, c, r, z => by
      have hL : ApproxEq (evalMonicBall c z) (add (c 0) z) := by
        change ApproxEq (add (mul one z) (add (mul (c 0) one) zero)) (add (c 0) z)
        exact approxEq_trans
          (BallValue.add_congr (BallValue.one_mul z) (approxEq_trans (ringEval.add_zero _) (ringEval.mul_one _)))
          (BallValue.add_comm z (c 0))
      have hR : ApproxEq (evalMonicBall c r) (add (c 0) r) := by
        change ApproxEq (add (mul one r) (add (mul (c 0) one) zero)) (add (c 0) r)
        exact approxEq_trans
          (BallValue.add_congr (BallValue.one_mul r) (approxEq_trans (ringEval.add_zero _) (ringEval.mul_one _)))
          (BallValue.add_comm r (c 0))
      have hM : ApproxEq (evalMonicBall (ruffiniMonic c r) z) one := ringEval.add_zero one
      have h1 : ApproxEq (add (mul (sub z r) (evalMonicBall (ruffiniMonic c r) z)) (evalMonicBall c r))
          (add (sub z r) (add (c 0) r)) :=
        BallValue.add_congr (approxEq_trans (BallValue.mul_congr (approxEq_refl _) hM) (ringEval.mul_one _)) hR
      have h2 : ApproxEq (add (sub z r) (add (c 0) r)) (add (c 0) z) := by
        have s1 : ApproxEq (add (c 0) r) (add r (c 0)) := BallValue.add_comm (c 0) r
        have s2 := BallValue.add_congr (approxEq_refl (sub z r)) s1
        have s3 := approxEq_symm (BallValue.add_assoc (sub z r) r (c 0))
        have s4 : ApproxEq (add (sub z r) r) z :=
          approxEq_trans (BallValue.add_assoc z (neg r) r)
            (approxEq_trans (BallValue.add_congr (approxEq_refl z) (ringEval.arithmetic.neg_add_cancel r))
              (ringEval.add_zero z))
        exact approxEq_trans s2 (approxEq_trans s3 (approxEq_trans (BallValue.add_congr s4 (approxEq_refl (c 0)))
          (BallValue.add_comm z (c 0))))
      exact approxEq_trans hL (approxEq_symm (approxEq_trans h1 h2))
  | m + 1, c, r, z => by
      let tail : Fin (m + 1) → BallValue := fun j => c j.succ
      have ih := ruffiniMonic_identity tail r z
      have hLHS := approxEq_trans (evalMonicBall_succ c z)
        (BallValue.add_congr (approxEq_refl (c 0)) (BallValue.mul_congr (approxEq_refl z) ih))
      have hAlg := ruffini_step_alg (c 0) (evalMonicBall (ruffiniMonic tail r) z) (evalMonicBall tail r) r z
      have hQ : ApproxEq (add (evalMonicBall tail r) (mul z (evalMonicBall (ruffiniMonic tail r) z)))
          (evalMonicBall (ruffiniMonic c r) z) :=
        approxEq_symm (evalMonicBall_succ (ruffiniMonic c r) z)
      have hRem : ApproxEq (add (c 0) (mul r (evalMonicBall tail r))) (evalMonicBall c r) :=
        approxEq_symm (evalMonicBall_succ c r)
      exact approxEq_trans hLHS
        (approxEq_trans hAlg (BallValue.add_congr (BallValue.mul_congr (approxEq_refl _) hQ) hRem))

/-- A monic degree-`m` polynomial with `m` pairwise-distinct roots factors as `∏_{k < m} (z - r k)`. -/
theorem evalMonicBall_eq_prod_of_distinct_roots :
    {m : Nat} → (c : Fin m → BallValue) → (r : Fin m → BallValue) →
    (∀ k : Fin m, IsZero (evalMonicBall c (r k))) →
    (∀ i j : Fin m, i ≠ j → ¬ ApproxEq (r i) (r j)) →
    ∀ z : BallValue, ApproxEq (evalMonicBall c z) (prodFin fun k : Fin m => sub z (r k))
  | 0, _, _, _, _, _ => ringEval.add_zero one
  | m + 1, c, r, hRoots, hDist, z => by
      let q := ruffiniMonic c (r 0)
      have hFac : ∀ u : BallValue, ApproxEq (evalMonicBall c u) (mul (sub u (r 0)) (evalMonicBall q u)) := fun u =>
        approxEq_trans (ruffiniMonic_identity c (r 0) u)
          (approxEq_trans (BallValue.add_congr (approxEq_refl _) (hRoots 0)) (ringEval.add_zero _))
      have hQRoots : ∀ k : Fin m, IsZero (evalMonicBall q (r k.succ)) := fun k => by
        have hSubNz : ¬ IsZero (sub (r k.succ) (r 0)) := fun hz =>
          hDist k.succ 0 (fun hEq => Nat.noConfusion (congrArg Fin.val hEq)) (ringEval.eqv_of_sub_zero hz)
        exact zero_of_mul_zero_of_ne_zero hSubNz (approxEq_trans (approxEq_symm (hFac (r k.succ))) (hRoots k.succ))
      have hQDist : ∀ i j : Fin m, i ≠ j → ¬ ApproxEq (r i.succ) (r j.succ) := fun i j hNe =>
        hDist i.succ j.succ (fun hEq => hNe (Fin.ext (Nat.succ.inj (congrArg Fin.val hEq))))
      have ih := evalMonicBall_eq_prod_of_distinct_roots q (fun k => r k.succ) hQRoots hQDist z
      exact approxEq_trans (hFac z) (BallValue.mul_congr (approxEq_refl (sub z (r 0))) ih)

private theorem coeffs_zero_of_ruffini_zero :
    {m : Nat} → (b : Fin (m + 1) → BallValue) → (r : BallValue) →
    IsZero (evalPolyBall b r) → (∀ j : Fin m, IsZero (ruffiniPoly b r j)) →
    ∀ j : Fin (m + 1), IsZero (b j)
  | 0, b, r, hRem, _, j => by
      have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      subst hj
      exact approxEq_trans (approxEq_symm (approxEq_trans (ringEval.add_zero _) (ringEval.mul_one (b 0)))) hRem
  | m + 1, b, r, hRem, hQ, j => by
      let tail : Fin (m + 1) → BallValue := fun i => b i.succ
      have hTailRem : IsZero (evalPolyBall tail r) := hQ 0
      have hTailQ : ∀ i : Fin m, IsZero (ruffiniPoly tail r i) := fun i => hQ i.succ
      have hTailZ := coeffs_zero_of_ruffini_zero tail r hTailRem hTailQ
      refine Fin.cases ?_ ?_ j
      · have hStep := approxEq_trans (approxEq_symm (evalPolyBall_succ b r)) hRem
        have hMulZ : IsZero (mul r (evalPolyBall tail r)) :=
          approxEq_trans (BallValue.mul_congr (approxEq_refl r) hTailRem) (ringEval.mul_zero r)
        exact approxEq_trans (approxEq_symm (ringEval.add_zero (b 0)))
          (approxEq_trans (BallValue.add_congr (approxEq_refl (b 0)) (approxEq_symm hMulZ)) hStep)
      · intro i; exact hTailZ i

private theorem natCast_canonical_ne_of_lt {t k : Nat} (hlt : t < k) :
    ((k : Nat) : Canonical) - ((t : Nat) : Canonical) ≠ 0 := by
  have hRe : ∀ n : Nat, (((n : Nat) : Canonical).re) = ((n : Nat) : Rational) := fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
        rw [Purelib.Algebra.NatCast.add (R := Canonical) m 1, Purelib.Algebra.NatCast.add (R := Rational) m 1,
          Nat.cast_one, Nat.cast_one]
        change (((m : Nat) : Canonical).re + 1) = ((m : Nat) : Rational) + 1; rw [ih]
  intro h0
  have hReEq := congrArg (fun u : Canonical => u.re) h0
  change ((k : Nat) : Canonical).re - ((t : Nat) : Canonical).re = 0 at hReEq
  rw [hRe k, hRe t] at hReEq
  have hPos : (0 : Rational) < ((k : Nat) : Rational) - ((t : Nat) : Rational) :=
    (rat_lt_iff_zero_lt_sub _ _).mp (natCast_lt_direct hlt)
  rw [hReEq] at hPos
  exact lt_irrefl 0 hPos

/-- Any degree-`< m` `BallValue` polynomial vanishing at all natural numbers `≥ t` has all zero coefficients. -/
theorem evalPolyBall_coeffs_zero :
    {m : Nat} → (b : Fin m → BallValue) → (t : Nat) →
    (∀ k : Nat, t ≤ k → IsZero (evalPolyBall b (ofGaussian ((k : Nat) : Canonical)))) →
    ∀ j : Fin m, IsZero (b j)
  | 0, _, _, _, j => Fin.elim0 j
  | m + 1, b, t, hAll, j => by
      let rt := ofGaussian ((t : Nat) : Canonical)
      have hRem : IsZero (evalPolyBall b rt) := hAll t (Nat.le_refl t)
      have hQAll : ∀ k : Nat, t + 1 ≤ k →
          IsZero (evalPolyBall (ruffiniPoly b rt) (ofGaussian ((k : Nat) : Canonical))) := fun k hk => by
        have hDiffNz : ¬ IsZero (sub (ofGaussian ((k : Nat) : Canonical)) rt) := by
          have hSubEq : ApproxEq (sub (ofGaussian ((k : Nat) : Canonical)) rt)
              (ofGaussian (((k : Nat) : Canonical) - ((t : Nat) : Canonical))) := by
            rw [Gaussian.Basic.sub_eq_add_neg]
            exact approxEq_symm (approxEq_trans
              (BallValue.ofGaussian_add ((k : Nat) : Canonical) (-((t : Nat) : Canonical)))
              (BallValue.add_congr (approxEq_refl _) (BallValue.ofGaussian_neg ((t : Nat) : Canonical))))
          intro hz
          exact BallValue.ofGaussian_ne_zero (natCast_canonical_ne_of_lt (Nat.lt_of_succ_le hk))
            (approxEq_trans (approxEq_symm hSubEq) hz)
        have hId := ruffiniPoly_identity b rt (ofGaussian ((k : Nat) : Canonical))
        have hProdZ : IsZero (mul (sub (ofGaussian ((k : Nat) : Canonical)) rt)
            (evalPolyBall (ruffiniPoly b rt) (ofGaussian ((k : Nat) : Canonical)))) :=
          approxEq_trans (approxEq_symm (ringEval.add_zero _))
            (approxEq_trans (BallValue.add_congr (approxEq_refl _) (approxEq_symm hRem))
              (approxEq_trans (approxEq_symm hId) (hAll k (Nat.le_of_succ_le hk))))
        exact zero_of_mul_zero_of_ne_zero hDiffNz hProdZ
      have hQZ := evalPolyBall_coeffs_zero (ruffiniPoly b rt) (t + 1) hQAll
      exact coeffs_zero_of_ruffini_zero b rt hRem hQZ j

/-! ## Constructive root matching against any pairwise-separated root table -/

private def findIndexAux {m : Nat} (P : Fin m → Bool) : (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
      match findIndexAux P k (Nat.le_of_succ_le hk) with
      | some idx => some idx
      | none => if P ⟨k, hk⟩ then some ⟨k, hk⟩ else none

private theorem findIndexAux_some {m : Nat} (P : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (idx : Fin m), findIndexAux P k hk = some idx → P idx = true
  | 0, _, _, h => by cases h
  | k + 1, hk, idx, h => by
      unfold findIndexAux at h
      cases hPrev : findIndexAux P k (Nat.le_of_succ_le hk) with
      | some prev =>
          rw [hPrev] at h
          have hEq : prev = idx := Option.some.inj h
          subst hEq
          exact findIndexAux_some P k (Nat.le_of_succ_le hk) prev hPrev
      | none =>
          rw [hPrev] at h
          cases hP : P ⟨k, hk⟩ with
          | true =>
              rw [hP] at h
              have hEq : ⟨k, hk⟩ = idx := Option.some.inj h
              subst hEq; exact hP
          | false => rw [hP] at h; cases h

private theorem findIndexAux_none {m : Nat} (P : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m), findIndexAux P k hk = none →
      ∀ j : Fin m, j.val < k → P j = false
  | 0, _, _, _, hLt => False.elim (Nat.not_lt_zero _ hLt)
  | k + 1, hk, h, j, hLt => by
      unfold findIndexAux at h
      cases hPrev : findIndexAux P k (Nat.le_of_succ_le hk) with
      | some prev => rw [hPrev] at h; cases h
      | none =>
          rw [hPrev] at h
          cases hP : P ⟨k, hk⟩ with
          | true => rw [hP] at h; cases h
          | false =>
              by_cases hEq : j.val = k
              · have hJEq : j = ⟨k, hk⟩ := Fin.ext hEq
                subst hJEq; exact hP
              · exact findIndexAux_none P k (Nat.le_of_succ_le hk) hPrev j (by omega0)

/-- Constructively match any root `z` of a monic polynomial `evalMonicBall c` against a complete
pairwise-separated root table `r : Fin m → BallValue` (`NormSqGe (sub (r i) (r j)) sep`, `0 < sep`). -/
def findMatchingRoot {m : Nat} (c : Fin m → BallValue) (r : Fin m → BallValue)
    {sep : Rational} (hSepPos : 0 < sep)
    (hRoots : ∀ k : Fin m, IsZero (evalMonicBall c (r k)))
    (hSep : ∀ i j : Fin m, i ≠ j → NormSqGe (sub (r i) (r j)) sep)
    (z : BallValue) (hz : IsZero (evalMonicBall c z)) :
    { k : Fin m // ApproxEq z (r k) } :=
  let e : Rational := sep / 1024
  have he : 0 < e := div_pos_direct hSepPos (by decide +kernel)
  let pred : Fin m → Bool := fun k => decide (normSq (z.approx e he - (r k).approx e he) ≤ sep / 32)
  have hDist : ∀ i j : Fin m, i ≠ j → ¬ ApproxEq (r i) (r j) := fun i j hNe hEq =>
    not_isZero_of_normSqGe hSepPos (hSep i j hNe)
      (approxEq_trans (BallValue.sub_congr hEq (approxEq_refl (r j))) (BallValue.sub_self (r j)))
  have hProdZ : IsZero (prodFin fun k : Fin m => sub z (r k)) :=
    approxEq_trans (approxEq_symm (evalMonicBall_eq_prod_of_distinct_roots c r hRoots hDist z)) hz
  have h32e : 32 * e = sep / 32 := by
    change 32 * (sep / 1024) = sep / 32
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have hC : (32 : Rational) * (1024 : Rational)⁻¹ = (32 : Rational)⁻¹ := by decide +kernel
    calc 32 * (sep * (1024 : Rational)⁻¹) = sep * (32 * (1024 : Rational)⁻¹) := by ring1
    _ = sep * (32 : Rational)⁻¹ := by rw [hC]
  match hFind : findIndexAux pred m (Nat.le_refl m) with
  | none =>
      False.elim (by
        have hAllNe : ∀ k : Fin m, ¬ IsZero (sub z (r k)) := fun k hZ => by
          have hEq : ApproxEq z (r k) := ringEval.eqv_of_sub_zero hZ
          have hClose : normSq (z.approx e he - (r k).approx e he) ≤ sep / 32 := by
            rw [← h32e]; exact hEq e he
          have hF := findIndexAux_none pred m (Nat.le_refl m) hFind k k.isLt
          have hT : pred k = true := decide_eq_true hClose
          rw [hT] at hF; exact Bool.noConfusion hF
        exact not_isZero_prodFin hAllNe hProdZ)
  | some k =>
      ⟨k, by
        have hPredK : pred k = true := findIndexAux_some pred m (Nat.le_refl m) k hFind
        have hCloseK : normSq (z.approx e he - (r k).approx e he) ≤ sep / 32 := of_decide_eq_true hPredK
        have hOthersNe : ∀ j : Fin m, j ≠ k → ¬ IsZero (sub z (r j)) := fun j hNe hZJ => by
          have hEqJ : ApproxEq z (r j) := ringEval.eqv_of_sub_zero hZJ
          have hCloseJ : normSq (z.approx e he - (r j).approx e he) ≤ sep / 32 := by
            rw [← h32e]; exact hEqJ e he
          have hSplit : (r j).approx e he - (r k).approx e he =
              (z.approx e he - (r k).approx e he) + (-(z.approx e he - (r j).approx e he)) := by ring1
          have hUpper : normSq ((r j).approx e he - (r k).approx e he) ≤ sep / 8 := by
            have h232 : 2 * (sep / 32 + sep / 32) = sep / 8 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              have hC : (2 : Rational) * ((32 : Rational)⁻¹ + (32 : Rational)⁻¹) = (8 : Rational)⁻¹ := by
                decide +kernel
              calc 2 * (sep * (32 : Rational)⁻¹ + sep * (32 : Rational)⁻¹)
                  = (2 * ((32 : Rational)⁻¹ + (32 : Rational)⁻¹)) * sep := by ring1
              _ = (8 : Rational)⁻¹ * sep := by rw [hC]
              _ = sep * (8 : Rational)⁻¹ := by ring1
            rw [hSplit]
            calc
              normSq ((z.approx e he - (r k).approx e he) + (-(z.approx e he - (r j).approx e he)))
                  ≤ 2 * (normSq (z.approx e he - (r k).approx e he) +
                    normSq (-(z.approx e he - (r j).approx e he))) := normSq_add_le_two _ _
              _ = 2 * (normSq (z.approx e he - (r k).approx e he) +
                    normSq (z.approx e he - (r j).approx e he)) := by rw [normSq_neg]
              _ ≤ 2 * (sep / 32 + sep / 32) :=
                  mul_le_mul_of_nonneg_left_direct (add_le_add_direct hCloseK hCloseJ) (by decide +kernel)
              _ = sep / 8 := h232
          have h4e : 0 < 4 * e := mul_pos_direct (by decide +kernel) he
          have h4eLe : 4 * e ≤ sep / 32 := by
            change 4 * (sep / 1024) ≤ sep / 32
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
            have hC : (4 : Rational) * (1024 : Rational)⁻¹ ≤ (32 : Rational)⁻¹ := by decide +kernel
            calc 4 * (sep * (1024 : Rational)⁻¹) = (4 * (1024 : Rational)⁻¹) * sep := by ring1
            _ ≤ (32 : Rational)⁻¹ * sep := mul_le_mul_of_nonneg_right_direct hC hSepPos.le
            _ = sep * (32 : Rational)⁻¹ := by ring1
          have hLower := normSq_approx_ge_of_normSqGe hSepPos (hSep j k hNe) h4e h4eLe
          have h4eDiv : (4 * e) / 4 = e := by
            rw [div_eq_mul_inv_direct]
            have h44 : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
            calc 4 * e * (4 : Rational)⁻¹ = (4 * (4 : Rational)⁻¹) * e := by ring1
            _ = 1 * e := by rw [h44]
            _ = e := by ring1
          have hApproxEq : (sub (r j) (r k)).approx (4 * e) h4e = (r j).approx e he - (r k).approx e he := by
            change (r j).approx ((4 * e) / 4) (div_pos_direct h4e (by decide +kernel)) +
              -((r k).approx ((4 * e) / 4) (div_pos_direct h4e (by decide +kernel))) = _
            rw [← Gaussian.Basic.sub_eq_add_neg,
              BallValue.approx_congr (r j) (div_pos_direct h4e (by decide +kernel)) he h4eDiv,
              BallValue.approx_congr (r k) (div_pos_direct h4e (by decide +kernel)) he h4eDiv]
          rw [hApproxEq] at hLower
          have hLt : sep / 8 < sep / 4 := by
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
            exact mul_lt_mul_of_pos_right_direct (by decide +kernel : (8 : Rational)⁻¹ < (4 : Rational)⁻¹) hSepPos
              |> fun h => by rwa [_root_.mul_comm sep, _root_.mul_comm sep]
          exact not_le_of_gt hLt (hLower.trans hUpper)
        exact ringEval.eqv_of_sub_zero (isZero_at_of_prodFin_zero hProdZ k hOthersNe)⟩

/-! ## Complete `d`-th root table for any nonzero `BallValue` -/

set_option genInjectivity false in
/-- Complete constructive table of all `d` roots of `z ^ d = v` for a nonzero `BallValue` `v`. -/
structure DthRootTable (d : Nat) (v : BallValue) where
  /-- The `d` distinct `d`-th roots of `v`. -/
  roots : Fin d → BallValue
  /-- Every tabulated entry satisfies `(roots k) ^ d ≈ v`. -/
  pow_eq : ∀ k : Fin d, ApproxEq (pow (roots k) d) v
  /-- Explicit positive squared separation between distinct roots. -/
  sep : Rational
  /-- Positivity of `sep`. -/
  sep_pos : 0 < sep
  /-- Pairwise separation of the tabulated roots. -/
  pairwise_sep : ∀ i j : Fin d, i ≠ j → NormSqGe (sub (roots i) (roots j)) sep
  /-- Constructive lookup matching any `d`-th root `z` of `v` to its unique table index. -/
  findRoot : (z : BallValue) → ApproxEq (pow z d) v → { k : Fin d // ApproxEq z (roots k) }

private theorem evalMonicBall_power {d : Nat} (hd : 1 ≤ d) (v z : BallValue) :
    ApproxEq (evalMonicBall (fun j : Fin d => if j.val = 0 then neg v else zero) z) (sub (pow z d) v) := by
  cases d with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hd)
  | succ k =>
      have hTailZero : ∀ m : Nat, ∀ f : Fin m → BallValue, (∀ i, ApproxEq (f i) zero) →
          IsZero (ringEval.sumFin f) := fun m => by
        induction m with
        | zero => intro _ _; exact approxEq_refl zero
        | succ m' ih =>
            intro f hf
            exact approxEq_trans (BallValue.add_congr (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ)))
              (BallValue.zero_add zero)
      have hSum : ApproxEq (evalPolyBall (fun j : Fin (k + 1) => if j.val = 0 then neg v else zero) z) (neg v) := by
        change ApproxEq (add (mul (if (0 : Nat) = 0 then neg v else zero) one)
            (ringEval.sumFin fun i : Fin k => mul (if i.val + 1 = 0 then neg v else zero) (pow z (i.val + 1)))) (neg v)
        have hT : IsZero (ringEval.sumFin fun i : Fin k =>
            mul (if i.val + 1 = 0 then neg v else zero) (pow z (i.val + 1))) :=
          hTailZero k _ fun i => by
            change ApproxEq (mul zero (pow z (i.val + 1))) zero
            exact approxEq_trans (BallValue.mul_comm zero _) (ringEval.mul_zero _)
        exact approxEq_trans (BallValue.add_congr (ringEval.mul_one (neg v)) hT) (ringEval.add_zero (neg v))
      exact BallValue.add_congr (approxEq_refl (pow z (k + 1))) hSum

private theorem pow_four_pos (k : Nat) : (0 : Rational) < (4 : Rational) ^ k := by
  induction k with
  | zero => rw [pow_zero]; decide +kernel
  | succ m ih => rw [pow_succ]; exact mul_pos_direct ih (by decide +kernel)

private theorem div_pow4_ceilLog4_succ_le {num target : Rational} (hNum : 0 < num) (hTarget : 0 < target) :
    num / (4 : Rational) ^ (ceilLog4 (num / target).num.toNat + 1) ≤ target := by
  let q := num / target
  have hqPos : 0 < q := div_pos_direct hNum hTarget
  let k := ceilLog4 q.num.toNat
  have hNumPos : (0 : Int) < q.num := (Rat.Fraction.Order.Basic.zero_lt_iff_num_pos q).mp hqPos
  have hDenGe1 : (1 : Rational) ≤ ((q.den : Nat) : Rational) := natCast_le_iff_direct.mpr q.den_pos
  have hMul : q * ((q.den : Nat) : Rational) = (q.num : Rational) := Rat.Fraction.Cast.representative_mul_den q
  have hCastEq : ((q.num.toNat : Nat) : Rational) = (q.num : Rational) := by
    cases hN : q.num with
    | ofNat m =>
        change ((m : Nat) : Rational) = ((Int.ofNat m : Int) : Rational)
        rw [Rat.Fraction.Cast.natCast_eq_fromInt m, Rat.Fraction.Cast.intCast_eq_fromInt (Int.ofNat m)]
        rfl
    | negSucc m => rw [hN] at hNumPos; exact False.elim (by cases hNumPos)
  have hqLeNat : q ≤ ((q.num.toNat : Nat) : Rational) := by
    rw [hCastEq, ← hMul]
    calc q = q * 1 := by ring1
    _ ≤ q * ((q.den : Nat) : Rational) := mul_le_mul_of_nonneg_left_direct hDenGe1 hqPos.le
  have hLe4 : q.num.toNat ≤ 4 ^ (k + 1) :=
    (le_pow_four_ceilLog4 q.num.toNat).trans (by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide : 0 < 4))
  have hCastPow : ((4 ^ (k + 1) : Nat) : Rational) = (4 : Rational) ^ (k + 1) := by
    clear hLe4
    induction (k + 1) with
    | zero => rfl
    | succ m ih =>
        rw [Nat.pow_succ, pow_succ, Purelib.Algebra.NatCast.mul (R := Rational), ih]
        have h4 : ((4 : Nat) : Rational) = 4 := by decide +kernel
        rw [h4]
  have hqLe : q ≤ (4 : Rational) ^ (k + 1) :=
    hqLeNat.trans (by rw [← hCastPow]; exact natCast_le_iff_direct.mpr hLe4)
  apply (div_le_iff_pos (pow_four_pos (k + 1))).mpr
  have h1 := (div_le_iff_pos hTarget).mp hqLe
  rwa [_root_.mul_comm] at h1

/-- Lower bound transfer through multiplication by a bounded factor:
`NormSqGe (mul x y) G` and `NormSqLe y M` (`0 < G`, `0 < M`) imply `NormSqGe x (G / M)`. -/
theorem normSqGe_of_mul_normSqLe {x y : BallValue} {G M : Rational} (hG : 0 < G) (hM : 0 < M)
    (hProd : NormSqGe (mul x y) G) (hY : NormSqLe y M) : NormSqGe x (G / M) := by
  intro tol hTol
  let t1 : Rational := min (G / 2) (M * tol / 6)
  have ht1 : 0 < t1 := rat_lt_min (div_pos_direct hG (by decide +kernel))
    (div_pos_direct (mul_pos_direct hM hTol) (by decide +kernel))
  let t2 : Rational := min 1 (M * tol / (6 * x.bound))
  have ht2 : 0 < t2 := rat_lt_min (by decide +kernel)
    (div_pos_direct (mul_pos_direct hM hTol) (mul_pos_direct (by decide +kernel) x.bound_pos))
  obtain ⟨δ1, hδ1, hP⟩ := hProd t1 ht1
  obtain ⟨δ2, hδ2, hY'⟩ := hY t2 ht2
  have hM1Pos : 0 < M + 1 := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 0 + 1 := by ring1
    _ ≤ M + 1 := add_le_add_direct hM.le (le_refl _)
  have hBsumPos : 0 < x.bound + y.bound := lt_of_lt_of_le x.bound_pos (by
    calc x.bound = x.bound + 0 := by ring1
    _ ≤ x.bound + y.bound := add_le_add_direct (le_refl _) y.bound_pos.le)
  have hDenWPos : 0 < 6 * M * x.bound + 6 * x.bound :=
    lt_of_lt_of_le (mul_pos_direct (by decide +kernel : (0 : Rational) < 6) x.bound_pos) (by
      calc 6 * x.bound = 0 + 6 * x.bound := by ring1
      _ ≤ 6 * M * x.bound + 6 * x.bound :=
          add_le_add_direct (mul_nonneg_direct (mul_nonneg_direct (by decide +kernel) hM.le) x.bound_pos.le)
            (le_refl _))
  let w : Rational := min 1 (M * tol / (6 * M * x.bound + 6 * x.bound))
  have hwPos : 0 < w := rat_lt_min (by decide +kernel) (div_pos_direct (mul_pos_direct hM hTol) hDenWPos)
  let Cw : Rational := 8 * (x.bound + y.bound) * (1 + w⁻¹)
  have hCwPos : 0 < Cw := mul_pos_direct (mul_pos_direct (by decide +kernel) hBsumPos)
    (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
      calc (1 : Rational) = 1 + 0 := by ring1
      _ ≤ 1 + w⁻¹ := add_le_add_direct (le_refl _) (inv_pos_direct hwPos).le))
  let δ' := min (min 1 (min δ1 δ2)) (M * tol / (6 * Cw))
  have hδ' : 0 < δ' := rat_lt_min (rat_lt_min (by decide +kernel) (rat_lt_min hδ1 hδ2))
    (div_pos_direct (mul_pos_direct hM hTol) (mul_pos_direct (by decide +kernel) hCwPos))
  refine ⟨δ', hδ', fun e he hle => ?_⟩
  have hle1 : e ≤ 1 := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_left _ _)
  have hle1' : e ≤ δ1 := ((hle.trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)).trans (rat_min_le_left _ _)
  have hle2' : e ≤ δ2 := ((hle.trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)).trans (rat_min_le_right _ _)
  have hleC : e ≤ M * tol / (6 * Cw) := hle.trans (rat_min_le_right _ _)
  have hSplit : (mul x y).approx e he = x.approx e he * y.approx e he +
      ((mul x y).approx e he - x.approx e he * y.approx e he) := by ring1
  have hW := BallValue.normSq_add_le_weighted (x.approx e he * y.approx e he)
    ((mul x y).approx e he - x.approx e he * y.approx e he) hwPos
  have hErr : (1 + w⁻¹) * normSq ((mul x y).approx e he - x.approx e he * y.approx e he) ≤ M * tol / 6 := by
    have hM1 := normSq_mul_approx_sub x y he hle1
    have hStep : (1 + w⁻¹) * (8 * (x.bound + y.bound) * e) = Cw * e := by
      change _ = (8 * (x.bound + y.bound) * (1 + w⁻¹)) * e; ring1
    have hCwE : Cw * e ≤ M * tol / 6 := by
      have h := mul_le_mul_of_nonneg_left_direct hleC hCwPos.le
      rwa [mul_div_left_cancel (by decide +kernel) hCwPos.ne'] at h
    exact (mul_le_mul_of_nonneg_left_direct hM1
      (add_nonneg (by decide +kernel) (inv_pos_direct hwPos).le)).trans (by rwa [hStep])
  have hXY : normSq (x.approx e he * y.approx e he) ≤ normSq (x.approx e he) * M + M * tol / 6 := by
    rw [normSq_mul]
    have hYt := hY' e he hle2'
    have hXt2 : normSq (x.approx e he) * t2 ≤ M * tol / 6 := by
      have ht2Le : t2 ≤ M * tol / (6 * x.bound) := rat_min_le_right _ _
      have h1 := mul_le_mul_direct (x.normSq_approx_le_bound he hle1) ht2Le ht2.le x.bound_pos.le
      rwa [mul_div_left_cancel (by decide +kernel) x.bound_pos.ne'] at h1
    calc
      normSq (x.approx e he) * normSq (y.approx e he)
          ≤ normSq (x.approx e he) * (M + t2) := mul_le_mul_of_nonneg_left_direct hYt (normSq_nonneg _)
      _ = normSq (x.approx e he) * M + normSq (x.approx e he) * t2 := by ring1
      _ ≤ normSq (x.approx e he) * M + M * tol / 6 := add_le_add_direct (le_refl _) hXt2
  have hWProd : w * normSq (x.approx e he * y.approx e he) ≤ M * tol / 6 := by
    rw [normSq_mul]
    have hYt : normSq (y.approx e he) ≤ M + 1 :=
      (hY' e he hle2').trans (add_le_add_direct (le_refl _) (rat_min_le_left _ _))
    have hP : normSq (x.approx e he) * normSq (y.approx e he) ≤ x.bound * (M + 1) :=
      mul_le_mul_direct (x.normSq_approx_le_bound he hle1) hYt (normSq_nonneg _) x.bound_pos.le
    have hwLe : w ≤ M * tol / (6 * (x.bound * (M + 1))) := by
      have hEq : 6 * M * x.bound + 6 * x.bound = 6 * (x.bound * (M + 1)) := by ring1
      rw [← hEq]; exact rat_min_le_right _ _
    have hXM1Pos : 0 < x.bound * (M + 1) := mul_pos_direct x.bound_pos hM1Pos
    have h1 := mul_le_mul_direct hwLe hP (mul_nonneg_direct (normSq_nonneg _) (normSq_nonneg _))
      (div_pos_direct (mul_pos_direct hM hTol) (mul_pos_direct (by decide +kernel) hXM1Pos)).le
    have hCancel : (M * tol / (6 * (x.bound * (M + 1)))) * (x.bound * (M + 1)) = M * tol / 6 := by
      rw [_root_.mul_comm]; exact mul_div_left_cancel (by decide +kernel) hXM1Pos.ne'
    rwa [hCancel] at h1
  have hMain : G ≤ normSq (x.approx e he) * M + M * tol := by
    have h1 := hP e he hle1'
    have ht1Le : t1 ≤ M * tol / 6 := rat_min_le_right _ _
    have h46 : M * tol / 6 + M * tol / 6 + M * tol / 6 + M * tol / 6 ≤ M * tol := by
      rw [div_eq_mul_inv_direct]
      have hC : (6 : Rational)⁻¹ + (6 : Rational)⁻¹ + (6 : Rational)⁻¹ + (6 : Rational)⁻¹ ≤ 1 := by decide +kernel
      calc
        M * tol * (6 : Rational)⁻¹ + M * tol * (6 : Rational)⁻¹ +
            M * tol * (6 : Rational)⁻¹ + M * tol * (6 : Rational)⁻¹
            = ((6 : Rational)⁻¹ + (6 : Rational)⁻¹ + (6 : Rational)⁻¹ + (6 : Rational)⁻¹) * (M * tol) := by ring1
        _ ≤ 1 * (M * tol) := mul_le_mul_of_nonneg_right_direct hC (mul_pos_direct hM hTol).le
        _ = M * tol := by ring1
    calc
      G ≤ normSq ((mul x y).approx e he) + t1 := h1
      _ = normSq (x.approx e he * y.approx e he +
            ((mul x y).approx e he - x.approx e he * y.approx e he)) + t1 := by rw [← hSplit]
      _ ≤ ((1 + w) * normSq (x.approx e he * y.approx e he) +
            (1 + w⁻¹) * normSq ((mul x y).approx e he - x.approx e he * y.approx e he)) + t1 :=
          add_le_add_direct hW (le_refl _)
      _ = normSq (x.approx e he * y.approx e he) + w * normSq (x.approx e he * y.approx e he) +
            (1 + w⁻¹) * normSq ((mul x y).approx e he - x.approx e he * y.approx e he) + t1 := by ring1
      _ ≤ (normSq (x.approx e he) * M + M * tol / 6) + M * tol / 6 + M * tol / 6 + M * tol / 6 :=
          add_le_add_direct (add_le_add_direct (add_le_add_direct hXY hWProd) hErr) ht1Le
      _ = normSq (x.approx e he) * M + (M * tol / 6 + M * tol / 6 + M * tol / 6 + M * tol / 6) := by ring1
      _ ≤ normSq (x.approx e he) * M + M * tol := add_le_add_direct (le_refl _) h46
  apply (div_le_iff_pos hM).mpr
  have hRhs : (normSq (x.approx e he) + tol) * M = normSq (x.approx e he) * M + M * tol := by ring1
  rwa [hRhs]

/-- Quantitative separation of two distinct `d`-th roots of `v` (`NormSqGe v eta`, `2 ≤ d`):
`NormSqGe (sub x y) (4 * min 1 eta / (d - 1) ^ 2)`. -/
theorem distinct_dth_roots_sep {d : Nat} (hd : 2 ≤ d) {v x y : BallValue} {eta : Rational}
    (hEta : 0 < eta) (hGe : NormSqGe v eta)
    (hx : ApproxEq (pow x d) v) (hy : ApproxEq (pow y d) v) (hNe : ¬ ApproxEq x y) :
    NormSqGe (sub x y) (4 * min 1 eta / (((d - 1 : Nat) : Rational) ^ 2)) := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hmPos : 0 < min 1 eta := rat_lt_min (by decide +kernel) hEta
  have hd1Pos : 0 < ((d - 1 : Nat) : Rational) := natCast_pos_direct (Nat.sub_pos_of_lt hd)
  have hd1SqPos : 0 < ((d - 1 : Nat) : Rational) ^ 2 := by rw [pow_two]; exact mul_pos_direct hd1Pos hd1Pos
  have hyGe : NormSqGe y (min 1 eta) :=
    BallValue.normSqGe_of_pow_ge hd1 hEta (BallValue.NormSqGe.congr (approxEq_symm hy) hGe)
  let yi := inv y hmPos hyGe
  have hyInv : ApproxEq (mul y yi) one := mul_inv_cancel_ball y hmPos hyGe
  let w := mul x yi
  have pow_mul_ball : ∀ a b : BallValue, ∀ k : Nat, ApproxEq (pow (mul a b) k) (mul (pow a k) (pow b k)) := by
    intro a b k
    induction k with
    | zero => exact approxEq_symm (BallValue.one_mul one)
    | succ m ih =>
        have h1 := BallValue.mul_congr ih (approxEq_refl (mul a b))
        have s1 := BallValue.mul_assoc (pow a m) (pow b m) (mul a b)
        have s2 : ApproxEq (mul (pow b m) (mul a b)) (mul a (mul (pow b m) b)) :=
          approxEq_trans (approxEq_symm (BallValue.mul_assoc (pow b m) a b))
            (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm (pow b m) a) (approxEq_refl b))
              (BallValue.mul_assoc a (pow b m) b))
        exact approxEq_trans h1 (approxEq_trans s1
          (approxEq_trans (BallValue.mul_congr (approxEq_refl (pow a m)) s2)
            (approxEq_symm (BallValue.mul_assoc (pow a m) a (mul (pow b m) b)))))
  have pow_one_ball : ∀ k : Nat, ApproxEq (pow one k) one := fun k => by
    induction k with
    | zero => exact approxEq_refl one
    | succ m ih => exact approxEq_trans (BallValue.mul_congr ih (approxEq_refl one)) (BallValue.one_mul one)
  have hwPow : ApproxEq (pow w d) one :=
    approxEq_trans (pow_mul_ball x yi d)
      (approxEq_trans (BallValue.mul_congr (approxEq_trans hx (approxEq_symm hy)) (approxEq_refl _))
        (approxEq_trans (approxEq_symm (pow_mul_ball y yi d))
          (approxEq_trans (ringEval.pow_congr hyInv d) (pow_one_ball d))))
  have hwNe : ¬ ApproxEq w one := fun hEq => by
    apply hNe
    have h1 := BallValue.mul_congr hEq (approxEq_refl y)
    have hWY : ApproxEq (mul w y) x :=
      approxEq_trans (BallValue.mul_assoc x yi y)
        (approxEq_trans (BallValue.mul_congr (approxEq_refl x)
          (approxEq_trans (BallValue.mul_comm yi y) hyInv)) (ringEval.mul_one x))
    exact approxEq_trans (approxEq_symm hWY) (approxEq_trans h1 (BallValue.one_mul y))
  have hwSub : ApproxEq (sub w one) (mul (sub x y) yi) :=
    approxEq_trans (BallValue.sub_congr (approxEq_refl w) (approxEq_symm hyInv))
      (approxEq_symm (sub_mul x y yi))
  have hGeProd : NormSqGe (mul (sub x y) yi) (4 / (((d - 1 : Nat) : Rational) ^ 2)) :=
    BallValue.NormSqGe.congr hwSub (BallValue.root_of_unity_sep hd hwPow hwNe)
  have hRes := normSqGe_of_mul_normSqLe (div_pos_direct (by decide +kernel) hd1SqPos)
    (div_pos_direct (by decide +kernel) hmPos) hGeProd (Newton.NormSqLe.inv y hmPos hyGe)
  have hEq : (4 / (((d - 1 : Nat) : Rational) ^ 2)) / (1 / min 1 eta) =
      4 * min 1 eta / (((d - 1 : Nat) : Rational) ^ 2) := by
    have hInvInv : (1 / min 1 eta)⁻¹ = min 1 eta := by
      have h1 : (1 / min 1 eta) * min 1 eta = 1 := div_mul_cancel_of_ne 1 (min 1 eta) hmPos.ne'
      have hL := mul_inv_cancel (1 / min 1 eta) (div_pos_direct (by decide +kernel) hmPos).ne'
      have hC := congrArg (fun u => (1 / min 1 eta)⁻¹ * u) (hL.trans h1.symm)
      have hLL : (1 / min 1 eta)⁻¹ * ((1 / min 1 eta) * (1 / min 1 eta)⁻¹) = (1 / min 1 eta)⁻¹ := by
        calc _ = ((1 / min 1 eta) * (1 / min 1 eta)⁻¹) * (1 / min 1 eta)⁻¹ := by ring1
        _ = 1 * (1 / min 1 eta)⁻¹ := by rw [hL]
        _ = (1 / min 1 eta)⁻¹ := by ring1
      have hRR : (1 / min 1 eta)⁻¹ * ((1 / min 1 eta) * min 1 eta) = min 1 eta := by
        calc _ = ((1 / min 1 eta) * (1 / min 1 eta)⁻¹) * min 1 eta := by ring1
        _ = 1 * min 1 eta := by rw [hL]
        _ = min 1 eta := by ring1
      exact hLL.symm.trans (hC.trans hRR)
    rw [div_eq_mul_inv_direct (4 / _), hInvInv, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    ring1
  rwa [hEq] at hRes

private theorem ofWindingOneTrack_close_to_state {p : CoefficientPolynomial} {ambient : Box}
    (track : WindingOneTrack p ambient) (m : Nat) :
    NormSqLe (sub (ofGaussian (trackStateAt track (m + 1)).box.anchor) (ofWindingOneTrack track))
      (1 / (4 : Rational) ^ (m + 1)) := by
  intro tol hTol
  let δ : Rational := 1 / (4 : Rational) ^ (m + 2)
  have hδ : 0 < δ := div_pos_direct (by decide +kernel) (pow_four_pos (m + 2))
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  have he4 : 0 < e / 4 := div_pos_direct he (by decide +kernel)
  have hDenGe : 4 ^ (m + 1) ≤ (e / 4).den := by
    have he4Le : e / 4 ≤ 1 / (4 : Rational) ^ (m + 2) := (div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr
      (hle.trans (by
        calc δ = δ * 1 := by ring1
        _ ≤ δ * 4 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) hδ.le))
    have hInvDen : 1 / (((e / 4).den : Nat) : Rational) ≤ e / 4 := by
      have hNumPos : (0 : Int) < (e / 4).num := (Rat.Fraction.Order.Basic.zero_lt_iff_num_pos (e / 4)).mp he4
      have hDenPos : (0 : Rational) < (((e / 4).den : Nat) : Rational) := natCast_pos_direct (e / 4).den_pos
      apply (div_le_iff_pos hDenPos).mpr
      have hMulDen : (e / 4) * (((e / 4).den : Nat) : Rational) = ((e / 4).num : Rational) :=
        Rat.Fraction.Cast.representative_mul_den (e / 4)
      have h1Le : (1 : Rational) ≤ ((e / 4).num : Rational) :=
        (Rat.Fraction.Cast.Order.intCast_le_intCast_iff_direct 1 (e / 4).num).mpr hNumPos
      rwa [← hMulDen] at h1Le
    have hCross : (4 : Rational) ^ (m + 2) ≤ (((e / 4).den : Nat) : Rational) := by
      have hTrans := hInvDen.trans he4Le
      have h1 := (div_le_iff_pos (natCast_pos_direct (e / 4).den_pos)).mp hTrans
      have h2 := mul_le_mul_of_nonneg_left_direct h1 (pow_four_pos (m + 2)).le
      have hCancel : (4 : Rational) ^ (m + 2) * (1 / (4 : Rational) ^ (m + 2) * (((e / 4).den : Nat) : Rational)) =
          (((e / 4).den : Nat) : Rational) := by
        rw [div_eq_mul_inv_direct, _root_.one_mul]
        calc
          (4 : Rational) ^ (m + 2) * (((4 : Rational) ^ (m + 2))⁻¹ * (((e / 4).den : Nat) : Rational))
              = ((4 : Rational) ^ (m + 2) * ((4 : Rational) ^ (m + 2))⁻¹) * (((e / 4).den : Nat) : Rational) := by
                ring1
          _ = 1 * (((e / 4).den : Nat) : Rational) := by rw [mul_inv_cancel _ (pow_four_pos (m + 2)).ne']
          _ = (((e / 4).den : Nat) : Rational) := by ring1
      rw [hCancel, _root_.mul_one] at h2
      exact h2
    have hCastPow : ((4 ^ (m + 2) : Nat) : Rational) = (4 : Rational) ^ (m + 2) := by
      clear hCross he4Le hInvDen
      induction (m + 2) with
      | zero => rfl
      | succ k ih =>
          rw [Nat.pow_succ, pow_succ, Purelib.Algebra.NatCast.mul (R := Rational), ih]
          have h4 : ((4 : Nat) : Rational) = 4 := by decide +kernel
          rw [h4]
    have hNat : 4 ^ (m + 2) ≤ (e / 4).den := natCast_le_iff_direct.mp (by rwa [hCastPow])
    exact (by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide : 0 < 4) : 4 ^ (m + 1) ≤ 4 ^ (m + 2)).trans
      hNat
  have hKGe : m + 1 ≤ ceilLog4 (e / 4).den + 1 := by
    by_cases hLe : m + 1 ≤ ceilLog4 (e / 4).den + 1
    · exact hLe
    · exfalso
      have hLt : ceilLog4 (e / 4).den + 1 ≤ m := by omega0
      have hPowLt : 4 ^ ceilLog4 (e / 4).den < 4 ^ (m + 1) := by
        have h1 : 4 ^ (ceilLog4 (e / 4).den) * 4 ≤ 4 ^ m * 4 := by
          have hStep : ∀ a b : Nat, a ≤ b → 4 ^ a ≤ 4 ^ b := fun a b hab => by
            induction hab with
            | refl => exact Nat.le_refl _
            | step _ ih => rw [Nat.pow_succ]; exact ih.trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 4))
          exact Nat.mul_le_mul_right 4 (hStep _ _ (Nat.le_of_succ_le hLt))
        have h2 : 4 ^ ceilLog4 (e / 4).den < 4 ^ ceilLog4 (e / 4).den * 4 := by
          have hPos : 0 < 4 ^ ceilLog4 (e / 4).den := Nat.pos_of_ne_zero (by
            have h1' := Nat.one_le_pow (ceilLog4 (e / 4).den) 4 (by decide)
            omega0)
          omega0
        rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le h2 h1
      have hBound := (hDenGe.trans (le_pow_four_ceilLog4 (e / 4).den))
      exact Nat.not_lt_of_ge hBound hPowLt
  have hRef := trackStateAt_refines track hKGe
  have hCont := hRef.contains (trackStateAt track (ceilLog4 (e / 4).den + 1)).box.contains_anchor
  have hDist := Box.normSq_sub_anchor_le hCont
  rw [normSq_sub_comm] at hDist
  change normSq ((trackStateAt track (m + 1)).box.anchor +
      -((trackStateAt track (ceilLog4 (e / 4).den + 1)).box.anchor)) ≤ 1 / (4 : Rational) ^ (m + 1) + tol
  rw [← Gaussian.Basic.sub_eq_add_neg]
  exact (hDist.trans (trackStateAt_diagonalSq_le track m)).trans (by
    calc 1 / (4 : Rational) ^ (m + 1) = 1 / (4 : Rational) ^ (m + 1) + 0 := by ring1
    _ ≤ 1 / (4 : Rational) ^ (m + 1) + tol := add_le_add_direct (le_refl _) hTol.le)

private theorem ofGaussian_approx_close_ball (v : BallValue) {e0 : Rational} (he0 : 0 < e0) :
    NormSqLe (sub (ofGaussian (v.approx e0 he0)) v) (2 * e0) := by
  intro tol hTol
  refine ⟨min e0 (tol / 2), rat_lt_min he0 (div_pos_direct hTol (by decide +kernel)), fun e he hle => ?_⟩
  have he4 : 0 < e / 4 := div_pos_direct he (by decide +kernel)
  have he4Le : e / 4 ≤ tol / 2 := (div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr
    ((hle.trans (rat_min_le_right _ _)).trans (by
      calc tol / 2 = tol / 2 * 1 := by ring1
      _ ≤ tol / 2 * 4 := mul_le_mul_of_nonneg_left_direct (by decide +kernel)
          (div_pos_direct hTol (by decide +kernel)).le))
  change normSq (v.approx e0 he0 + -(v.approx (e / 4) he4)) ≤ 2 * e0 + tol
  rw [← Gaussian.Basic.sub_eq_add_neg]
  have h2t : 2 * (tol / 2) = tol := by rw [_root_.mul_comm, div_mul_cancel_of_ne tol 2 (by decide +kernel)]
  calc
    normSq (v.approx e0 he0 - v.approx (e / 4) he4) ≤ 2 * (e0 + e / 4) := v.cauchy e0 (e / 4) he0 he4
    _ = 2 * e0 + 2 * (e / 4) := by ring1
    _ ≤ 2 * e0 + 2 * (tol / 2) :=
        add_le_add_direct (le_refl _) (mul_le_mul_of_nonneg_left_direct he4Le (by decide +kernel))
    _ = 2 * e0 + tol := by rw [h2t]

/-- Construct the complete table of all `d` distinct `d`-th roots of a nonzero `BallValue` `v`. -/
def allDthRoots (d : Nat) (hd : 1 ≤ d) (v : BallValue) {eta B : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B) (hGe : NormSqGe v eta) (hLe : NormSqLe v B) :
    DthRootTable d v :=
  if hd2 : 2 ≤ d then
    let R0 := newtonRadius d eta B
    let D := dMin d eta
    have hR0Pos : 0 < R0 := newtonRadius_pos hd2 hEta
    have hDPos : 0 < D := dMin_pos hd hEta
    have hd1Pos : 0 < ((d - 1 : Nat) : Rational) := natCast_pos_direct (Nat.sub_pos_of_lt hd2)
    have hd1SqPos : 0 < ((d - 1 : Nat) : Rational) ^ 2 := by rw [pow_two]; exact mul_pos_direct hd1Pos hd1Pos
    let sep0 : Rational := min 1 (eta / 4) / (((d - 1 : Nat) : Rational) ^ 2)
    have hSep0Pos : 0 < sep0 :=
      div_pos_direct (rat_lt_min (by decide +kernel) (div_pos_direct hEta (by decide +kernel))) hd1SqPos
    let rSmall : Rational := min R0 (D * sep0 / 64)
    have hrSmallPos : 0 < rSmall := rat_lt_min hR0Pos
      (div_pos_direct (mul_pos_direct hDPos hSep0Pos) (by decide +kernel))
    let e0 : Rational := min (eta / 32) (rSmall / 64)
    have he0 : 0 < e0 := rat_lt_min (div_pos_direct hEta (by decide +kernel))
      (div_pos_direct hrSmallPos (by decide +kernel))
    let w0 : Canonical := v.approx e0 he0
    have hw0Ge : eta / 4 ≤ normSq w0 := normSq_approx_ge_of_normSqGe hEta hGe he0 (rat_min_le_left _ _)
    have hw0Ne : w0 ≠ 0 := fun h0 => by
      rw [h0, normSq_zero] at hw0Ge; exact not_le_of_gt (div_pos_direct hEta (by decide +kernel)) hw0Ge
    let deg : Data.Nat.Positive.RootDegree := ⟨d, Nat.lt_of_lt_of_le (by decide : 0 < 1) hd⟩
    let iso := isolationResult hw0Ne deg hd2
    let p0 := rootPolynomial w0 deg
    have hDegEq : p0.natDegree = d := rootPolynomial_degree w0 deg
    let trackAt : Fin d → WindingOneTrack p0 (largeSquareBox p0) :=
      fun k => iso.trackAt ⟨k.val, hDegEq.symm ▸ k.isLt⟩
    have hTrackSep : ∀ i j : Fin d, i ≠ j → (trackAt i).initial.box.Separated (trackAt j).initial.box :=
      fun i j hNe => iso.trackAt_pairwiseSeparated ⟨i.val, hDegEq.symm ▸ i.isLt⟩ ⟨j.val, hDegEq.symm ▸ j.isLt⟩
        (fun hEq => hNe (Fin.ext (congrArg (fun x : Fin p0.natDegree => x.val) hEq)))
    let L := denseLipschitzBound p0 (largeSquareBox p0)
    have hLPos : 0 < L := denseLipschitzBound_pos p0 (largeSquareBox p0)
    let m1 : Nat := ceilLog4 (L / (rSmall / 16)).num.toNat
    let m2 : Nat := ceilLog4 (1 / (sep0 / 64)).num.toNat
    let m : Nat := if m1 ≤ m2 then m2 else m1
    have hm1Le : m1 ≤ m := by
      change m1 ≤ if m1 ≤ m2 then m2 else m1
      split
      · assumption
      · exact Nat.le_refl m1
    have hm2Le : m2 ≤ m := by
      change m2 ≤ if m1 ≤ m2 then m2 else m1
      split
      · exact Nat.le_refl m2
      · rename_i hNot; exact Nat.le_of_not_le hNot
    let z0 : Fin d → Canonical := fun k => (trackStateAt (trackAt k) (m + 1)).box.anchor
    have hPow4Mono : ∀ a b : Nat, a ≤ b → (4 : Rational) ^ a ≤ (4 : Rational) ^ b := fun a b hab => by
      induction hab with
      | refl => exact le_refl _
      | @step k _ ih =>
          rw [pow_succ]
          exact ih.trans (by
            calc (4 : Rational) ^ k = (4 : Rational) ^ k * 1 := by ring1
            _ ≤ (4 : Rational) ^ k * 4 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) (pow_four_pos k).le)
    have hDiagLe1 : ∀ k : Fin d, L * (trackStateAt (trackAt k) (m + 1)).box.diagonalSq ≤ rSmall / 16 := fun k => by
      have hStep :=
        div_pow4_ceilLog4_succ_le hLPos (div_pos_direct hrSmallPos (by decide +kernel : (0 : Rational) < 16))
      have hPowLe : (4 : Rational) ^ (m1 + 1) ≤ (4 : Rational) ^ (m + 1) :=
        hPow4Mono (m1 + 1) (m + 1) (Nat.add_le_add_right hm1Le 1)
      have hDivLe : L / (4 : Rational) ^ (m + 1) ≤ L / (4 : Rational) ^ (m1 + 1) := by
        apply (div_le_iff_pos (pow_four_pos (m + 1))).mpr
        have h1 := mul_le_mul_of_nonneg_left_direct hPowLe (div_pos_direct hLPos (pow_four_pos (m1 + 1))).le
        rwa [div_mul_cancel_of_ne L _ (pow_four_pos (m1 + 1)).ne'] at h1
      have hDiag := trackStateAt_diagonalSq_le (trackAt k) m
      have hEq : L * (1 / (4 : Rational) ^ (m + 1)) = L / (4 : Rational) ^ (m + 1) := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
      exact (mul_le_mul_of_nonneg_left_direct hDiag hLPos.le).trans (by rw [hEq]; exact hDivLe.trans hStep)
    have hDiagLe2 : 1 / (4 : Rational) ^ (m + 1) ≤ sep0 / 64 := by
      have hStep := div_pow4_ceilLog4_succ_le (by decide +kernel : (0 : Rational) < 1)
        (div_pos_direct hSep0Pos (by decide +kernel : (0 : Rational) < 64))
      have hPowLe : (4 : Rational) ^ (m2 + 1) ≤ (4 : Rational) ^ (m + 1) :=
        hPow4Mono (m2 + 1) (m + 1) (Nat.add_le_add_right hm2Le 1)
      apply (div_le_iff_pos (pow_four_pos (m + 1))).mpr
      have h1 := (div_le_iff_pos (pow_four_pos (m2 + 1))).mp hStep
      exact h1.trans (mul_le_mul_of_nonneg_left_direct hPowLe (div_pos_direct hSep0Pos (by decide +kernel)).le)
    have hInitRes : ∀ k : Fin d, NormSqLe (sub (ofGaussian ((z0 k) ^ d)) v) (rSmall / 2) := fun k => by
      let s := trackStateAt (trackAt k) (m + 1)
      have hDegPos : 0 < p0.natDegree := by rw [hDegEq]; exact Nat.lt_of_lt_of_le (by decide : 0 < 1) hd
      have hResid : normSq (p0.eval (z0 k)) ≤ rSmall / 16 :=
        (anchor_residual_le_of_quadrupledBoxWinding_ne_zero p0 hDegPos
          s.refinesAmbient s.proper s.raw.rawWinding_ne).trans (hDiagLe1 k)
      have hPowW0 : normSq ((z0 k) ^ d - w0) ≤ rSmall / 16 := by
        rwa [rootPolynomial_eval w0 (z0 k) deg] at hResid
      have h1 : NormSqLe (sub (ofGaussian ((z0 k) ^ d)) (ofGaussian w0)) (rSmall / 16) :=
        BallValue.NormSqLe.congr
          (approxEq_trans (BallValue.ofGaussian_add ((z0 k) ^ d) (-w0))
            (BallValue.add_congr (approxEq_refl _) (BallValue.ofGaussian_neg w0)))
          (BallValue.NormSqLe.mono (BallValue.NormSqLe.ofGaussian _) hPowW0)
      have h2 : NormSqLe (sub (ofGaussian w0) v) (rSmall / 32) :=
        BallValue.NormSqLe.mono (ofGaussian_approx_close_ball v he0) (by
          have he0Le : e0 ≤ rSmall / 64 := rat_min_le_right _ _
          have h264 : (2 : Rational) * (64 : Rational)⁻¹ = (32 : Rational)⁻¹ := by decide +kernel
          calc 2 * e0 ≤ 2 * (rSmall / 64) := mul_le_mul_of_nonneg_left_direct he0Le (by decide +kernel)
          _ = rSmall * (2 * (64 : Rational)⁻¹) := by rw [div_eq_mul_inv_direct]; ring1
          _ = rSmall / 32 := by rw [h264, div_eq_mul_inv_direct])
      have hSum := BallValue.NormSqLe.add h1 h2
      have hSplit : ApproxEq (add (sub (ofGaussian ((z0 k) ^ d)) (ofGaussian w0)) (sub (ofGaussian w0) v))
          (sub (ofGaussian ((z0 k) ^ d)) v) := by
        have s1 := BallValue.add_assoc (ofGaussian ((z0 k) ^ d)) (neg (ofGaussian w0)) (add (ofGaussian w0) (neg v))
        have s2 : ApproxEq (add (neg (ofGaussian w0)) (add (ofGaussian w0) (neg v))) (neg v) :=
          approxEq_trans (approxEq_symm (BallValue.add_assoc (neg (ofGaussian w0)) (ofGaussian w0) (neg v)))
            (approxEq_trans (BallValue.add_congr (ringEval.arithmetic.neg_add_cancel _) (approxEq_refl _))
              (BallValue.zero_add _))
        exact approxEq_trans s1 (BallValue.add_congr (approxEq_refl _) s2)
      have hConst : 2 * (rSmall / 16 + rSmall / 32) ≤ rSmall / 2 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hC : (2 : Rational) * ((16 : Rational)⁻¹ + (32 : Rational)⁻¹) ≤ (2 : Rational)⁻¹ := by decide +kernel
        calc
          2 * (rSmall * (16 : Rational)⁻¹ + rSmall * (32 : Rational)⁻¹)
              = (2 * ((16 : Rational)⁻¹ + (32 : Rational)⁻¹)) * rSmall := by ring1
          _ ≤ (2 : Rational)⁻¹ * rSmall := mul_le_mul_of_nonneg_right_direct hC hrSmallPos.le
          _ = rSmall * (2 : Rational)⁻¹ := by ring1
      exact BallValue.NormSqLe.mono (BallValue.NormSqLe.congr hSplit hSum) hConst
    let rLeR0 : rSmall ≤ R0 := rat_min_le_left _ _
    let roots : Fin d → BallValue := fun k =>
      newtonRoot d hd2 v hEta hB hGe hLe (z0 k)
        (BallValue.NormSqLe.mono (hInitRes k) (by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          exact mul_le_mul_of_nonneg_right_direct rLeR0 (by decide +kernel)))
    have hPowEq : ∀ k : Fin d, ApproxEq (pow (roots k) d) v := fun k =>
      newtonRoot_pow_eq d hd2 v hEta hB hGe hLe (z0 k) _
    have hDist : ∀ i j : Fin d, i ≠ j → ¬ ApproxEq (roots i) (roots j) := fun i j hNe hEq => by
      let yi := ofWindingOneTrack (trackAt i)
      let yj := ofWindingOneTrack (trackAt j)
      have hDegPos : 0 < p0.natDegree := by rw [hDegEq]; exact Nat.lt_of_lt_of_le (by decide : 0 < 1) hd
      have hyiPow : ApproxEq (pow yi d) (ofGaussian w0) :=
        ringEval.eqv_of_sub_zero (approxEq_trans (approxEq_symm (evalDensePoly_rootPolynomial w0 deg yi))
          (ofWindingOneTrack_eval_zero hDegPos (trackAt i)))
      have hyjPow : ApproxEq (pow yj d) (ofGaussian w0) :=
        ringEval.eqv_of_sub_zero (approxEq_trans (approxEq_symm (evalDensePoly_rootPolynomial w0 deg yj))
          (ofWindingOneTrack_eval_zero hDegPos (trackAt j)))
      have hMove : ∀ k : Fin d, NormSqLe (sub (roots k) (ofWindingOneTrack (trackAt k))) (sep0 / 4) := fun k => by
        have hN := newtonRoot_close_of_res d hd2 v hEta hB hGe hLe hrSmallPos rLeR0 (z0 k) (hInitRes k)
        have hNLe : 4 * (rSmall / D) ≤ sep0 / 16 := by
          have hrD : rSmall ≤ D * sep0 / 64 := rat_min_le_right _ _
          have h1 : rSmall / D ≤ sep0 / 64 := (div_le_iff_pos hDPos).mpr (by
            have hEq' : sep0 / 64 * D = D * sep0 / 64 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
            rwa [hEq'])
          have h464 : (4 : Rational) * (64 : Rational)⁻¹ = (16 : Rational)⁻¹ := by decide +kernel
          calc 4 * (rSmall / D) ≤ 4 * (sep0 / 64) := mul_le_mul_of_nonneg_left_direct h1 (by decide +kernel)
          _ = sep0 * (4 * (64 : Rational)⁻¹) := by rw [div_eq_mul_inv_direct]; ring1
          _ = sep0 / 16 := by rw [h464, div_eq_mul_inv_direct]
        have hT := BallValue.NormSqLe.mono (ofWindingOneTrack_close_to_state (trackAt k) m) hDiagLe2
        have hSum := BallValue.NormSqLe.add (BallValue.NormSqLe.mono hN hNLe) hT
        have hSplit : ApproxEq (add (sub (roots k) (ofGaussian (z0 k)))
            (sub (ofGaussian (z0 k)) (ofWindingOneTrack (trackAt k))))
            (sub (roots k) (ofWindingOneTrack (trackAt k))) := by
          have s1 := BallValue.add_assoc (roots k) (neg (ofGaussian (z0 k)))
            (add (ofGaussian (z0 k)) (neg (ofWindingOneTrack (trackAt k))))
          have s2 : ApproxEq (add (neg (ofGaussian (z0 k)))
              (add (ofGaussian (z0 k)) (neg (ofWindingOneTrack (trackAt k)))))
              (neg (ofWindingOneTrack (trackAt k))) :=
            approxEq_trans (approxEq_symm (BallValue.add_assoc _ _ _))
              (approxEq_trans (BallValue.add_congr (ringEval.arithmetic.neg_add_cancel _) (approxEq_refl _))
                (BallValue.zero_add _))
          exact approxEq_trans s1 (BallValue.add_congr (approxEq_refl _) s2)
        have hConst : 2 * (sep0 / 16 + sep0 / 64) ≤ sep0 / 4 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          have hC : (2 : Rational) * ((16 : Rational)⁻¹ + (64 : Rational)⁻¹) ≤ (4 : Rational)⁻¹ := by decide +kernel
          calc
            2 * (sep0 * (16 : Rational)⁻¹ + sep0 * (64 : Rational)⁻¹)
                = (2 * ((16 : Rational)⁻¹ + (64 : Rational)⁻¹)) * sep0 := by ring1
            _ ≤ (4 : Rational)⁻¹ * sep0 := mul_le_mul_of_nonneg_right_direct hC hSep0Pos.le
            _ = sep0 * (4 : Rational)⁻¹ := by ring1
        exact BallValue.NormSqLe.mono (BallValue.NormSqLe.congr hSplit hSum) hConst
      have hCloseY : NormSqLe (sub yi yj) sep0 := by
        have hA : NormSqLe (sub yi (roots i)) (sep0 / 4) :=
          BallValue.NormSqLe.congr (BallValue.neg_sub (roots i) yi) (BallValue.NormSqLe.neg (hMove i))
        have hB' : NormSqLe (sub (roots i) yj) (sep0 / 4) :=
          BallValue.NormSqLe.congr (BallValue.sub_congr (approxEq_symm hEq) (approxEq_refl yj)) (hMove j)
        have hSum := BallValue.NormSqLe.add hA hB'
        have hSplit : ApproxEq (add (sub yi (roots i)) (sub (roots i) yj)) (sub yi yj) := by
          have s1 := BallValue.add_assoc yi (neg (roots i)) (add (roots i) (neg yj))
          have s2 : ApproxEq (add (neg (roots i)) (add (roots i) (neg yj))) (neg yj) :=
            approxEq_trans (approxEq_symm (BallValue.add_assoc _ _ _))
              (approxEq_trans (BallValue.add_congr (ringEval.arithmetic.neg_add_cancel _) (approxEq_refl _))
                (BallValue.zero_add _))
          exact approxEq_trans s1 (BallValue.add_congr (approxEq_refl _) s2)
        have hConst : 2 * (sep0 / 4 + sep0 / 4) = sep0 := by
          rw [BallValue.quarter_add_quarter, _root_.mul_comm 2, div_mul_cancel_of_ne sep0 2 (by decide +kernel)]
        exact BallValue.NormSqLe.mono (BallValue.NormSqLe.congr hSplit hSum) hConst.le
      have hw0NormGe : NormSqGe (ofGaussian w0) (eta / 4) := fun tol hTol =>
        ⟨1, by decide +kernel, fun _ _ _ => hw0Ge.trans (by
          calc normSq w0 = normSq w0 + 0 := by ring1
          _ ≤ normSq w0 + tol := add_le_add_direct (le_refl _) hTol.le)⟩
      have hYEq := unique_dth_root_in_ball hd2 (div_pos_direct hEta (by decide +kernel)) hw0NormGe hyiPow hyjPow hCloseY
      have hSepIJ := ofWindingOneTrack_separated (hTrackSep i j hNe)
      exact not_isZero_of_normSqGe (boxSepSq_pos (hTrackSep i j hNe)) hSepIJ
        (approxEq_trans (BallValue.sub_congr hYEq (approxEq_refl yj)) (BallValue.sub_self yj))
    let sepFinal : Rational := 4 * min 1 eta / (((d - 1 : Nat) : Rational) ^ 2)
    have hSepFinalPos : 0 < sepFinal :=
      div_pos_direct (mul_pos_direct (by decide +kernel) (rat_lt_min (by decide +kernel) hEta)) hd1SqPos
    have hPairSep : ∀ i j : Fin d, i ≠ j → NormSqGe (sub (roots i) (roots j)) sepFinal := fun i j hNe =>
      distinct_dth_roots_sep hd2 hEta hGe (hPowEq i) (hPowEq j) (hDist i j hNe)
    { roots := roots
      pow_eq := hPowEq
      sep := sepFinal
      sep_pos := hSepFinalPos
      pairwise_sep := hPairSep
      findRoot := fun z hz =>
        findMatchingRoot (fun j : Fin d => if j.val = 0 then neg v else zero) roots hSepFinalPos
          (fun k => approxEq_trans (evalMonicBall_power hd v (roots k))
            (approxEq_trans (BallValue.sub_congr (hPowEq k) (approxEq_refl v)) (BallValue.sub_self v)))
          hPairSep z
          (approxEq_trans (evalMonicBall_power hd v z)
            (approxEq_trans (BallValue.sub_congr hz (approxEq_refl v)) (BallValue.sub_self v))) }
  else
    have hd1 : d = 1 := by omega0
    { roots := fun _ => v
      pow_eq := fun _ => by
        rw [hd1]; exact BallValue.one_mul v
      sep := 1
      sep_pos := by decide +kernel
      pairwise_sep := fun i j hNe =>
        False.elim (hNe (Fin.ext (by
          have hi : i.val = 0 := by omega0
          have hj : j.val = 0 := by omega0
          exact hi.trans hj.symm)))
      findRoot := fun z hz =>
        ⟨⟨0, hd⟩, by
          have hz1 : ApproxEq (pow z 1) v := by rwa [← hd1]
          exact approxEq_trans (approxEq_symm (BallValue.one_mul z)) hz1⟩ }

/-! ## Vieta coefficients in `BallValue` and complete monic root sampling -/

/-- One Vieta step in `BallValue`: multiply monic coefficients `c` by `(z - r)`. -/
@[expose] def vietaStepBall {m : Nat} (r : BallValue) (c : Fin m → BallValue) (k : Fin (m + 1)) : BallValue :=
  if h0 : k.val = 0 then
    match m with
    | 0 => neg r
    | _ + 1 => neg (mul r (c ⟨0, Nat.succ_pos _⟩))
  else if hTop : k.val = m then
    match m with
    | 0 => neg r
    | m' + 1 => sub (c ⟨m', Nat.lt_succ_self m'⟩) r
  else
    sub (c ⟨k.val - 1, by omega0⟩) (mul r (c ⟨k.val, by omega0⟩))

/-- Vieta elementary symmetric coefficients of `m` `BallValue` roots. -/
@[expose] def vietaCoeffsBall : {m : Nat} → (Fin m → BallValue) → Fin m → BallValue
  | 0, _ => Fin.elim0
  | _ + 1, r => vietaStepBall (r 0) (vietaCoeffsBall fun i => r i.succ)

private theorem evalMonicBall_vietaStepBall {m : Nat} (r : BallValue) (c : Fin m → BallValue) (z : BallValue) :
    ApproxEq (evalMonicBall (vietaStepBall r c) z) (mul (sub z r) (evalMonicBall c z)) := by
  have hDiff : ∀ u v : BallValue, ApproxEq (mul (sub z r) (add u v))
      (add (mul (sub z r) u) (mul (sub z r) v)) := fun u v => ringEval.arithmetic.left_distrib (sub z r) u v
  cases m with
  | zero =>
      have hL : ApproxEq (evalMonicBall (vietaStepBall r c) z) (sub z r) := by
        change ApproxEq (add (mul one z) (add (mul (neg r) one) zero)) (add z (neg r))
        exact BallValue.add_congr (BallValue.one_mul z)
          (approxEq_trans (ringEval.add_zero _) (ringEval.mul_one (neg r)))
      have hR : ApproxEq (mul (sub z r) (evalMonicBall c z)) (sub z r) :=
        approxEq_trans (BallValue.mul_congr (approxEq_refl _) (ringEval.add_zero one)) (ringEval.mul_one _)
      exact approxEq_trans hL (approxEq_symm hR)
  | succ m' =>
      -- Prove via direct evaluation identity:
      -- `evalMonicBall (vietaStepBall r c) z` vs `z * evalMonicBall c z - r * evalMonicBall c z`
      -- by splitting `evalPolyBall (vietaStepBall r c) z`!
      have hSumSplit : ∀ (k : Nat) (hk : k ≤ m' + 1),
          ApproxEq
            (ringEval.sumFin fun j : Fin k =>
              mul (vietaStepBall r c ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.isLt hk)⟩) (pow z j.val))
            (sub
              (ringEval.sumFin fun j : Fin k =>
                if h : j.val = 0 then zero else mul (c ⟨j.val - 1, by omega0⟩) (pow z j.val))
              (ringEval.sumFin fun j : Fin k =>
                mul r (mul (c ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) (pow z j.val)))) := by
        intro k
        induction k with
        | zero =>
            intro _
            exact approxEq_symm (BallValue.sub_self zero)
        | succ k ih =>
            intro hk
            have hSnoc : ∀ {N : Nat} (f : Fin (N + 1) → BallValue),
                ApproxEq (ringEval.sumFin f)
                  (add (ringEval.sumFin fun i : Fin N => f i.castSucc) (f ⟨N, Nat.lt_succ_self N⟩)) := by
              intro N; induction N with
              | zero =>
                  intro f; change ApproxEq (add (f 0) zero) (add zero (f 0))
                  exact approxEq_trans (ringEval.add_zero _) (approxEq_symm (BallValue.zero_add _))
              | succ N ihN =>
                  intro f
                  change ApproxEq (add (f 0) (ringEval.sumFin fun i : Fin (N + 1) => f i.succ))
                    (add (add (f 0) (ringEval.sumFin fun i : Fin N => f i.succ.castSucc))
                      (f ⟨N + 1, Nat.lt_succ_self _⟩))
                  exact approxEq_trans (BallValue.add_congr (approxEq_refl _) (ihN fun i => f i.succ))
                    (approxEq_symm (BallValue.add_assoc _ _ _))
            have hRearr : ∀ a b u v : BallValue,
                ApproxEq (add (sub a b) (sub u v)) (sub (add a u) (add b v)) := fun a b u v => by
              have s1 := BallValue.add_assoc a (neg b) (add u (neg v))
              have s2 : ApproxEq (add (neg b) (add u (neg v))) (add u (add (neg b) (neg v))) :=
                approxEq_trans (approxEq_symm (BallValue.add_assoc (neg b) u (neg v)))
                  (approxEq_trans (BallValue.add_congr (BallValue.add_comm (neg b) u) (approxEq_refl _))
                    (BallValue.add_assoc u (neg b) (neg v)))
              have s3 := approxEq_trans s1 (approxEq_trans (BallValue.add_congr (approxEq_refl a) s2)
                (approxEq_symm (BallValue.add_assoc a u (add (neg b) (neg v)))))
              exact approxEq_trans s3 (BallValue.add_congr (approxEq_refl _) (approxEq_symm (ringEval.neg_add b v)))
            have hLast : ApproxEq
                (mul (vietaStepBall r c ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)⟩) (pow z k))
                (sub (if h : k = 0 then zero else mul (c ⟨k - 1, by omega0⟩) (pow z k))
                  (mul r (mul (c ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩) (pow z k)))) := by
              unfold vietaStepBall
              by_cases hk0 : k = 0
              · subst hk0
                rw [dite_eq_left (rfl : (0 : Nat) = 0), dite_eq_left (rfl : (0 : Nat) = 0)]
                have hNeg : ApproxEq (mul (neg (mul r (c ⟨0, Nat.succ_pos _⟩))) (pow z 0))
                    (neg (mul r (mul (c ⟨0, Nat.succ_pos _⟩) (pow z 0)))) :=
                  approxEq_trans (BallValue.mul_comm _ _)
                    (approxEq_trans (ringEval.mul_neg _ _)
                      (BallValue.neg_congr (approxEq_trans (BallValue.mul_comm _ _)
                        (BallValue.mul_assoc r _ _))))
                exact approxEq_trans hNeg (approxEq_symm (BallValue.zero_add _))
              · have hkNeTop : k ≠ m' + 1 := by omega0
                rw [dite_eq_right hk0, dite_eq_right hkNeTop, dite_eq_right hk0]
                exact approxEq_trans (sub_mul _ _ _)
                  (BallValue.sub_congr (approxEq_refl _) (BallValue.mul_assoc r _ _))
            have h1 := hSnoc (fun j : Fin (k + 1) =>
              mul (vietaStepBall r c ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.isLt hk)⟩) (pow z j.val))
            have h2 := hSnoc (fun j : Fin (k + 1) =>
              if h : j.val = 0 then zero else mul (c ⟨j.val - 1, by omega0⟩) (pow z j.val))
            have h3 := hSnoc (fun j : Fin (k + 1) =>
              mul r (mul (c ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) (pow z j.val)))
            exact approxEq_trans h1
              (approxEq_trans (BallValue.add_congr (ih (Nat.le_of_succ_le hk)) hLast)
                (approxEq_trans (hRearr _ _ _ _) (BallValue.sub_congr (approxEq_symm h2) (approxEq_symm h3))))
      -- Now assemble full sum up to `m' + 2`:
      have hTopTerm : ApproxEq (mul (vietaStepBall r c ⟨m' + 1, Nat.lt_succ_self _⟩) (pow z (m' + 1)))
          (sub (mul (c ⟨m', Nat.lt_succ_self m'⟩) (pow z (m' + 1))) (mul r (pow z (m' + 1)))) := by
        unfold vietaStepBall
        have hNe0 : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
        rw [dite_eq_right hNe0, dite_eq_left rfl]
        exact sub_mul (c ⟨m', Nat.lt_succ_self m'⟩) r (pow z (m' + 1))
      have hSnocFull : ∀ {N : Nat} (f : Fin (N + 1) → BallValue),
          ApproxEq (ringEval.sumFin f)
            (add (ringEval.sumFin fun i : Fin N => f i.castSucc) (f ⟨N, Nat.lt_succ_self N⟩)) := by
        intro N; induction N with
        | zero =>
            intro f; change ApproxEq (add (f 0) zero) (add zero (f 0))
            exact approxEq_trans (ringEval.add_zero _) (approxEq_symm (BallValue.zero_add _))
        | succ N ihN =>
            intro f
            change ApproxEq (add (f 0) (ringEval.sumFin fun i : Fin (N + 1) => f i.succ))
              (add (add (f 0) (ringEval.sumFin fun i : Fin N => f i.succ.castSucc)) (f ⟨N + 1, Nat.lt_succ_self _⟩))
            exact approxEq_trans (BallValue.add_congr (approxEq_refl _) (ihN fun i => f i.succ))
              (approxEq_symm (BallValue.add_assoc _ _ _))
      have hShiftSum : ApproxEq
          (add (ringEval.sumFin fun j : Fin (m' + 1) =>
              if h : j.val = 0 then zero else mul (c ⟨j.val - 1, by omega0⟩) (pow z j.val))
            (mul (c ⟨m', Nat.lt_succ_self m'⟩) (pow z (m' + 1))))
          (mul z (evalPolyBall c z)) := by
        have hHeadZero : ApproxEq
            (ringEval.sumFin fun j : Fin (m' + 1) =>
              if h : j.val = 0 then zero else mul (c ⟨j.val - 1, by omega0⟩) (pow z j.val))
            (ringEval.sumFin fun j : Fin m' => mul (c j.castSucc) (pow z (j.val + 1))) := by
          change ApproxEq (add zero (ringEval.sumFin fun j : Fin m' =>
              mul (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (pow z (j.val + 1)))) _
          exact BallValue.zero_add _
        have hCombine := approxEq_symm (hSnocFull fun j : Fin (m' + 1) => mul (c j) (pow z (j.val + 1)))
        have hFactor : ApproxEq (ringEval.sumFin fun j : Fin (m' + 1) => mul (c j) (pow z (j.val + 1)))
            (mul z (evalPolyBall c z)) := by
          have h1 : ApproxEq (ringEval.sumFin fun j : Fin (m' + 1) => mul (c j) (pow z (j.val + 1)))
              (ringEval.sumFin fun j : Fin (m' + 1) => mul z (mul (c j) (pow z j.val))) :=
            ringEval.sumFin_congr fun j =>
              approxEq_trans (approxEq_symm (BallValue.mul_assoc (c j) (pow z j.val) z))
                (BallValue.mul_comm (mul (c j) (pow z j.val)) z)
          exact approxEq_trans h1 (ringEval.sumFin_mul_left z _)
        exact approxEq_trans (BallValue.add_congr hHeadZero (approxEq_refl _)) (approxEq_trans hCombine hFactor)
      have hRSum : ApproxEq
          (add (ringEval.sumFin fun j : Fin (m' + 1) => mul r (mul (c j) (pow z j.val))) (mul r (pow z (m' + 1))))
          (mul r (evalMonicBall c z)) :=
        approxEq_trans
          (BallValue.add_congr (ringEval.sumFin_mul_left r _) (approxEq_refl _))
          (approxEq_trans (BallValue.add_comm _ _) (approxEq_symm (ringEval.arithmetic.left_distrib r _ _)))
      have hRearr : ∀ a b u v : BallValue,
          ApproxEq (add (sub a b) (sub u v)) (sub (add a u) (add b v)) := fun a b u v => by
        have s1 := BallValue.add_assoc a (neg b) (add u (neg v))
        have s2 : ApproxEq (add (neg b) (add u (neg v))) (add u (add (neg b) (neg v))) :=
          approxEq_trans (approxEq_symm (BallValue.add_assoc (neg b) u (neg v)))
            (approxEq_trans (BallValue.add_congr (BallValue.add_comm (neg b) u) (approxEq_refl _))
              (BallValue.add_assoc u (neg b) (neg v)))
        have s3 := approxEq_trans s1 (approxEq_trans (BallValue.add_congr (approxEq_refl a) s2)
          (approxEq_symm (BallValue.add_assoc a u (add (neg b) (neg v)))))
        exact approxEq_trans s3 (BallValue.add_congr (approxEq_refl _) (approxEq_symm (ringEval.neg_add b v)))
      have hPoly : ApproxEq (evalPolyBall (vietaStepBall r c) z)
          (sub (mul z (evalPolyBall c z)) (mul r (evalMonicBall c z))) :=
        approxEq_trans (hSnocFull _)
          (approxEq_trans (BallValue.add_congr (hSumSplit (m' + 1) (Nat.le_refl _)) hTopTerm)
            (approxEq_trans (hRearr _ _ _ _) (BallValue.sub_congr hShiftSum hRSum)))
      have hFull : ApproxEq (evalMonicBall (vietaStepBall r c) z)
          (sub (mul z (evalMonicBall c z)) (mul r (evalMonicBall c z))) := by
        have hTopZ : ApproxEq (pow z (m' + 2)) (mul z (pow z (m' + 1))) := BallValue.mul_comm _ z
        have h1 := BallValue.add_congr hTopZ hPoly
        have hAssoc : ApproxEq
            (add (mul z (pow z (m' + 1))) (sub (mul z (evalPolyBall c z)) (mul r (evalMonicBall c z))))
            (sub (add (mul z (pow z (m' + 1))) (mul z (evalPolyBall c z))) (mul r (evalMonicBall c z))) :=
          approxEq_symm (BallValue.add_assoc _ _ _)
        exact approxEq_trans h1
          (approxEq_trans hAssoc
            (BallValue.sub_congr (approxEq_symm (ringEval.arithmetic.left_distrib z _ _)) (approxEq_refl _)))
      exact approxEq_trans hFull (approxEq_symm (sub_mul z r (evalMonicBall c z)))

/-- Evaluating the monic polynomial with Vieta coefficients `vietaCoeffsBall r` equals `∏ (z - r k)`. -/
theorem evalMonicBall_vietaCoeffsBall : {m : Nat} → (r : Fin m → BallValue) → (z : BallValue) →
    ApproxEq (evalMonicBall (vietaCoeffsBall r) z) (prodFin fun k : Fin m => sub z (r k))
  | 0, _, _ => ringEval.add_zero one
  | _ + 1, r, z =>
      approxEq_trans (evalMonicBall_vietaStepBall (r 0) (vietaCoeffsBall fun i => r i.succ) z)
        (BallValue.mul_congr (approxEq_refl _) (evalMonicBall_vietaCoeffsBall (fun i => r i.succ) z))

private def powerSumOpt (f : Nat → Canonical) (u : Canonical) : Nat → Canonical
  | 0 => 0
  | k + 1 => powerSum f u k

/-- `evalDensePoly (monicPoly a) z ≈ evalMonicBall (fun j => ofGaussian (a j)) z`. -/
private theorem evalDensePoly_monicPoly {n : Nat} (a : Fin n → Canonical) (z : BallValue) :
    ApproxEq (evalDensePoly (monicPoly a) z) (evalMonicBall (fun j => ofGaussian (a j)) z) := by
  have hPowSum : ∀ (m : Nat) (hm : m ≤ n),
      ∀ (tol : Rational), 0 < tol →
        ∃ δ : Rational, 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
          normSq ((ringEval.sumFin fun j : Fin m =>
            mul (ofGaussian (a ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)) (pow z j.val)).approx e he -
            powerSumOpt (monicCoeff a) (z.approx e he) m) ≤ tol := by
    intro m
    induction m with
    | zero =>
        intro _ tol hTol
        refine ⟨1, by decide +kernel, fun _ _ _ => ?_⟩
        change normSq ((0 : Canonical) - 0) ≤ tol
        rw [Gaussian.Basic.sub_self, normSq_zero]; exact hTol.le
    | succ m ih =>
        intro hm tol hTol
        have hSnoc : ∀ {N : Nat} (f : Fin (N + 1) → BallValue),
            ApproxEq (ringEval.sumFin f)
              (add (ringEval.sumFin fun i : Fin N => f i.castSucc) (f ⟨N, Nat.lt_succ_self N⟩)) := by
          intro N; induction N with
          | zero =>
              intro f; change ApproxEq (add (f 0) zero) (add zero (f 0))
              exact approxEq_trans (ringEval.add_zero _) (approxEq_symm (BallValue.zero_add _))
          | succ N ihN =>
              intro f
              change ApproxEq (add (f 0) (ringEval.sumFin fun i : Fin (N + 1) => f i.succ))
                (add (add (f 0) (ringEval.sumFin fun i : Fin N => f i.succ.castSucc)) (f ⟨N + 1, Nat.lt_succ_self _⟩))
              exact approxEq_trans (BallValue.add_congr (approxEq_refl _) (ihN fun i => f i.succ))
                (approxEq_symm (BallValue.add_assoc _ _ _))
        let S := ringEval.sumFin fun j : Fin (m + 1) =>
          mul (ofGaussian (a ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)) (pow z j.val)
        let Sp := ringEval.sumFin fun j : Fin m =>
          mul (ofGaussian (a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩)) (pow z j.val)
        let am := a ⟨m, hm⟩
        let Tm := mul (ofGaussian am) (pow z m)
        have hEqS : ApproxEq S (add Sp Tm) := hSnoc _
        have hTol24 : 0 < tol / 24 := div_pos_direct hTol (by decide +kernel)
        obtain ⟨δ1, hδ1, hPrev⟩ := ih (Nat.le_of_succ_le hm) (tol / 24) hTol24
        have hAmBoundPos : 0 < normSq am + 1 := by
          calc (0 : Rational) < 1 := by decide +kernel
          _ = 0 + 1 := by ring1
          _ ≤ normSq am + 1 := add_le_add_direct (normSq_nonneg _) (le_refl _)
        obtain ⟨δ2, hδ2, hPow⟩ := pow_approx_close z m (tol / (24 * (normSq am + 1)))
          (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hAmBoundPos))
        let K : Rational := 32 + 16 + 8 * ((ofGaussian am).bound + (pow z m).bound)
        have hKPos : 0 < K := by
          have hB : 0 ≤ 8 * ((ofGaussian am).bound + (pow z m).bound) :=
            mul_nonneg_direct (by decide +kernel) (add_nonneg (ofGaussian am).bound_pos.le (pow z m).bound_pos.le)
          calc (0 : Rational) < 32 + 16 := by decide +kernel
          _ = (32 + 16) + 0 := by ring1
          _ ≤ (32 + 16) + 8 * ((ofGaussian am).bound + (pow z m).bound) := add_le_add_direct (le_refl _) hB
        let δ := min (min 1 (min δ1 δ2)) (tol / (24 * K))
        have hδ : 0 < δ := rat_lt_min (rat_lt_min (by decide +kernel) (rat_lt_min hδ1 hδ2))
          (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hKPos))
        refine ⟨δ, hδ, fun e he hle => ?_⟩
        have hle1 : e ≤ 1 := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_left _ _)
        have hleD1 : e ≤ δ1 :=
          ((hle.trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)).trans (rat_min_le_left _ _)
        have hleD2 : e ≤ δ2 :=
          ((hle.trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)).trans (rat_min_le_right _ _)
        have hleK : e ≤ tol / (24 * K) := hle.trans (rat_min_le_right _ _)
        have hCoeffM : monicCoeff a m = am := by
          unfold monicCoeff; rw [dite_eq_left (Nat.lt_of_succ_le hm)]
        have hPS : powerSumOpt (monicCoeff a) (z.approx e he) (m + 1) =
            am * (z.approx e he) ^ m + powerSumOpt (monicCoeff a) (z.approx e he) m := by
          cases m with
          | zero => change monicCoeff a 0 = am * 1 + 0; rw [hCoeffM]; ring1
          | succ m' => change monicCoeff a (m' + 1) * (z.approx e he) ^ (m' + 1) + _ = _; rw [hCoeffM]; rfl
        have hSplit : S.approx e he - powerSumOpt (monicCoeff a) (z.approx e he) (m + 1) =
            ((S.approx e he - (add Sp Tm).approx e he) +
              ((add Sp Tm).approx e he - (Sp.approx e he + Tm.approx e he))) +
            ((Tm.approx e he - am * (pow z m).approx e he) + am * ((pow z m).approx e he - (z.approx e he) ^ m)) +
            (Sp.approx e he - powerSumOpt (monicCoeff a) (z.approx e he) m) := by
          rw [hPS]; ring1
        have hKe : K * e ≤ tol / 24 := by
          have h := mul_le_mul_of_nonneg_left_direct hleK hKPos.le
          rwa [mul_div_left_cancel (by decide +kernel) hKPos.ne'] at h
        have t1 : normSq ((S.approx e he - (add Sp Tm).approx e he) +
            ((add Sp Tm).approx e he - (Sp.approx e he + Tm.approx e he))) ≤ 2 * (tol / 24) := by
          have hA := hEqS e he
          have hB := normSq_add_approx_sub Sp Tm he
          have hSum : 32 * e + 16 * e ≤ K * e := by
            have h0 : 0 ≤ 8 * ((ofGaussian am).bound + (pow z m).bound) * e :=
              mul_nonneg_direct (mul_nonneg_direct (by decide +kernel)
                (add_nonneg (ofGaussian am).bound_pos.le (pow z m).bound_pos.le)) he.le
            calc 32 * e + 16 * e = (32 + 16) * e + 0 := by ring1
            _ ≤ (32 + 16) * e + 8 * ((ofGaussian am).bound + (pow z m).bound) * e := add_le_add_direct (le_refl _) h0
            _ = K * e := by change _ = (32 + 16 + 8 * ((ofGaussian am).bound + (pow z m).bound)) * e; ring1
          exact (normSq_add_le_two _ _).trans
            (mul_le_mul_of_nonneg_left_direct ((add_le_add_direct hA hB).trans (hSum.trans hKe)) (by decide +kernel))
        have t2 : normSq ((Tm.approx e he - am * (pow z m).approx e he) +
            am * ((pow z m).approx e he - (z.approx e he) ^ m)) ≤ 2 * (tol / 24 + tol / 24) := by
          have hA : normSq (Tm.approx e he - am * (pow z m).approx e he) ≤ tol / 24 := by
            have hM := normSq_mul_approx_sub (ofGaussian am) (pow z m) he hle1
            have hLeK : 8 * ((ofGaussian am).bound + (pow z m).bound) * e ≤ K * e := by
              have h0 : 0 ≤ (32 + 16 : Rational) * e := mul_nonneg_direct (by decide +kernel) he.le
              calc 8 * ((ofGaussian am).bound + (pow z m).bound) * e
                  = 0 + 8 * ((ofGaussian am).bound + (pow z m).bound) * e := by ring1
              _ ≤ (32 + 16) * e + 8 * ((ofGaussian am).bound + (pow z m).bound) * e := add_le_add_direct h0 (le_refl _)
              _ = K * e := by change _ = (32 + 16 + 8 * ((ofGaussian am).bound + (pow z m).bound)) * e; ring1
            exact hM.trans (hLeK.trans hKe)
          have hB : normSq (am * ((pow z m).approx e he - (z.approx e he) ^ m)) ≤ tol / 24 := by
            rw [normSq_mul]
            have hAmLe : normSq am ≤ normSq am + 1 := by
              calc normSq am = normSq am + 0 := by ring1
              _ ≤ normSq am + 1 := add_le_add_direct (le_refl _) (by decide +kernel)
            have hP := mul_le_mul_direct hAmLe (hPow e he hleD2) (normSq_nonneg _) hAmBoundPos.le
            rwa [mul_div_left_cancel (by decide +kernel) hAmBoundPos.ne'] at hP
          exact (normSq_add_le_two _ _).trans
            (mul_le_mul_of_nonneg_left_direct (add_le_add_direct hA hB) (by decide +kernel))
        have t3 : normSq (Sp.approx e he - powerSumOpt (monicCoeff a) (z.approx e he) m) ≤ tol / 24 :=
          hPrev e he hleD1
        have hTot : 3 * (2 * (tol / 24) + 2 * (tol / 24 + tol / 24) + tol / 24) ≤ tol := by
          rw [div_eq_mul_inv_direct]
          have hC : (3 : Rational) * (2 * (24 : Rational)⁻¹ + 2 * ((24 : Rational)⁻¹ + (24 : Rational)⁻¹) +
              (24 : Rational)⁻¹) ≤ 1 := by decide +kernel
          calc
            3 * (2 * (tol * (24 : Rational)⁻¹) + 2 * (tol * (24 : Rational)⁻¹ + tol * (24 : Rational)⁻¹) +
                tol * (24 : Rational)⁻¹)
                = (3 * (2 * (24 : Rational)⁻¹ + 2 * ((24 : Rational)⁻¹ + (24 : Rational)⁻¹) + (24 : Rational)⁻¹)) *
                  tol := by ring1
            _ ≤ 1 * tol := mul_le_mul_of_nonneg_right_direct hC hTol.le
            _ = tol := by ring1
        change normSq (S.approx e he - powerSumOpt (monicCoeff a) (z.approx e he) (m + 1)) ≤ tol
        rw [hSplit]
        exact (normSq_add3_le _ _ _).trans
          ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct t1 t2) t3)
            (by decide +kernel)).trans hTot)
  apply approxEq_of_limit
  intro tol hTol
  have hTol18 : 0 < tol / 18 := div_pos_direct hTol (by decide +kernel)
  obtain ⟨δ1, hδ1, hDense⟩ := evalDensePoly_approx_close (monicPoly a) z (tol / 18) hTol18
  obtain ⟨δ2, hδ2, hPow⟩ := pow_approx_close z n (tol / 18) hTol18
  obtain ⟨δ3, hδ3, hLow⟩ := hPowSum n (Nat.le_refl n) (tol / 18) hTol18
  let d := min (min δ1 (min δ2 δ3)) (min tol (tol / 288))
  have hd : 0 < d := rat_lt_min (rat_lt_min hδ1 (rat_lt_min hδ2 hδ3))
    (rat_lt_min hTol (div_pos_direct hTol (by decide +kernel)))
  refine ⟨d, hd, (rat_min_le_right _ _).trans (rat_min_le_left _ _), ?_⟩
  have hEvalM : (monicPoly a).eval (z.approx d hd) =
      (z.approx d hd) ^ n + powerSumOpt (monicCoeff a) (z.approx d hd) n := by
    rw [eval_monicPoly]
    cases n with
    | zero =>
        change monicCoeff a 0 = 1 + 0
        unfold monicCoeff; rw [dite_eq_right (Nat.not_lt_zero 0), ite_eq_left rfl]; ring1
    | succ n' =>
        change monicCoeff a (n' + 1) * (z.approx d hd) ^ (n' + 1) + _ = _
        have hTop : monicCoeff a (n' + 1) = 1 := by
          unfold monicCoeff; rw [dite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        rw [hTop, _root_.one_mul]; rfl
  let P := evalPolyBall (fun j : Fin n => ofGaussian (a j)) z
  have hSplit : (evalDensePoly (monicPoly a) z).approx d hd - (add (pow z n) P).approx d hd =
      ((evalDensePoly (monicPoly a) z).approx d hd - (monicPoly a).eval (z.approx d hd)) +
      (((z.approx d hd) ^ n - (pow z n).approx d hd) +
        (powerSumOpt (monicCoeff a) (z.approx d hd) n - P.approx d hd)) +
      (((pow z n).approx d hd + P.approx d hd) - (add (pow z n) P).approx d hd) := by
    rw [hEvalM]; ring1
  have t1 := hDense d hd ((rat_min_le_left _ _).trans (rat_min_le_left _ _))
  have t2a : normSq ((z.approx d hd) ^ n - (pow z n).approx d hd) ≤ tol / 18 := by
    rw [normSq_sub_comm]
    exact hPow d hd (((rat_min_le_left _ _).trans (rat_min_le_right _ _)).trans (rat_min_le_left _ _))
  have t2b : normSq (powerSumOpt (monicCoeff a) (z.approx d hd) n - P.approx d hd) ≤ tol / 18 := by
    rw [normSq_sub_comm]
    exact hLow d hd (((rat_min_le_left _ _).trans (rat_min_le_right _ _)).trans (rat_min_le_right _ _))
  have t2 := (normSq_add_le_two _ _).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct t2a t2b) (by decide +kernel))
  have t3 : normSq (((pow z n).approx d hd + P.approx d hd) - (add (pow z n) P).approx d hd) ≤ tol / 18 := by
    rw [normSq_sub_comm]
    have hD : d ≤ tol / 288 := (rat_min_le_right _ _).trans (rat_min_le_right _ _)
    have h16 : (16 : Rational) * (288 : Rational)⁻¹ = (18 : Rational)⁻¹ := by decide +kernel
    exact (normSq_add_approx_sub (pow z n) P hd).trans (by
      calc 16 * d ≤ 16 * (tol / 288) := mul_le_mul_of_nonneg_left_direct hD (by decide +kernel)
      _ = tol * (16 * (288 : Rational)⁻¹) := by rw [div_eq_mul_inv_direct]; ring1
      _ = tol / 18 := by rw [h16, div_eq_mul_inv_direct])
  have hBound : 3 * (tol / 18 + 2 * (tol / 18 + tol / 18) + tol / 18) ≤ tol := by
    rw [div_eq_mul_inv_direct]
    have hC : (3 : Rational) * ((18 : Rational)⁻¹ + 2 * ((18 : Rational)⁻¹ + (18 : Rational)⁻¹) +
        (18 : Rational)⁻¹) ≤ 1 := by decide +kernel
    calc
      3 * (tol * (18 : Rational)⁻¹ + 2 * (tol * (18 : Rational)⁻¹ + tol * (18 : Rational)⁻¹) +
          tol * (18 : Rational)⁻¹)
          = (3 * ((18 : Rational)⁻¹ + 2 * ((18 : Rational)⁻¹ + (18 : Rational)⁻¹) + (18 : Rational)⁻¹)) * tol := by
            ring1
      _ ≤ 1 * tol := mul_le_mul_of_nonneg_right_direct hC hTol.le
      _ = tol := by ring1
  change normSq ((evalDensePoly (monicPoly a) z).approx d hd - (add (pow z n) P).approx d hd) ≤ tol
  rw [hSplit]
  exact (normSq_add3_le _ _ _).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct t1 t2) t3)
      (by decide +kernel)).trans hBound)

/-- Maximum `BallValue.bound` across a finite family `f : Fin m → BallValue` (at least `1`). -/
@[expose] def maxBound : {m : Nat} → (Fin m → BallValue) → Rational
  | 0, _ => 1
  | _ + 1, f => max (f 0).bound (maxBound fun i => f i.succ)

private theorem one_le_maxBound : {m : Nat} → (f : Fin m → BallValue) → 1 ≤ maxBound f
  | 0, _ => le_refl 1
  | _ + 1, f => (one_le_maxBound fun i => f i.succ).trans (rat_le_max_right _ _)

private theorem bound_le_maxBound : {m : Nat} → (f : Fin m → BallValue) → (k : Fin m) → (f k).bound ≤ maxBound f
  | 0, _, k => Fin.elim0 k
  | _ + 1, f, k =>
      Fin.cases (rat_le_max_left _ _)
        (fun i => (bound_le_maxBound (fun j => f j.succ) i).trans (rat_le_max_right _ _)) k

/-- Executable approximation constant `vietaApproxConst r` bounding
`normSq ((vietaCoeffsBall r j).approx e he - vietaCoeffs (fun k => (r k).approx e he) j) ≤ vietaApproxConst r * e`
for all `0 < e ≤ 1`. -/
@[expose] def vietaApproxConst : {m : Nat} → (Fin m → BallValue) → Rational
  | 0, _ => 1
  | _ + 1, r =>
      let prev := vietaCoeffsBall (fun i => r i.succ)
      let Cprev := vietaApproxConst (fun i => r i.succ)
      let B0 := (r 0).bound
      let Bp := maxBound prev
      3 * (16 + 2 * (8 * (B0 + Bp) + B0 * Cprev) + Cprev)

/-- `0 < vietaApproxConst r` for every finite family of `BallValue`s. -/
theorem vietaApproxConst_pos : {m : Nat} → (r : Fin m → BallValue) → 0 < vietaApproxConst r
  | 0, _ => by change (0 : Rational) < 1; decide +kernel
  | _ + 1, r => by
      let prev := vietaCoeffsBall (fun i => r i.succ)
      let Cprev := vietaApproxConst (fun i => r i.succ)
      have hC : 0 < Cprev := vietaApproxConst_pos (fun i => r i.succ)
      have hB0 : 0 ≤ (r 0).bound := (r 0).bound_pos.le
      have hBp : 0 ≤ maxBound prev := ((by decide +kernel : (0 : Rational) ≤ 1).trans (one_le_maxBound prev))
      have hMid : 0 ≤ 2 * (8 * ((r 0).bound + maxBound prev) + (r 0).bound * Cprev) :=
        mul_nonneg_direct (by decide +kernel)
          (add_nonneg (mul_nonneg_direct (by decide +kernel) (add_nonneg hB0 hBp)) (mul_nonneg_direct hB0 hC.le))
      exact mul_pos_direct (by decide +kernel) (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 16) (by
        calc (16 : Rational) = 16 + 0 + 0 := by ring1
        _ ≤ 16 + 2 * (8 * ((r 0).bound + maxBound prev) + (r 0).bound * Cprev) + Cprev :=
            add_le_add_direct (add_le_add_direct (le_refl _) hMid) hC.le))

/-- Pointwise approximation error between `vietaCoeffsBall r` and scalar `vietaCoeffs` at precision `0 < e ≤ 1`. -/
theorem vietaCoeffsBall_approx_bound :
    {m : Nat} → (r : Fin m → BallValue) → {e : Rational} → (he : 0 < e) → e ≤ 1 →
    ∀ j : Fin m,
      normSq ((vietaCoeffsBall r j).approx e he - vietaCoeffs (fun k => (r k).approx e he) j) ≤
        vietaApproxConst r * e
  | 0, _, _, _, _, j => Fin.elim0 j
  | m + 1, r, e, he, hle1, j => by
      let prev := vietaCoeffsBall (fun i : Fin m => r i.succ)
      let prevC := vietaCoeffs (fun i : Fin m => (r i.succ).approx e he)
      let r0 := r 0
      let r0C := r0.approx e he
      let Cprev := vietaApproxConst (fun i : Fin m => r i.succ)
      have hCprevPos : 0 < Cprev := vietaApproxConst_pos (fun i => r i.succ)
      have ih : ∀ i : Fin m, normSq ((prev i).approx e he - prevC i) ≤ Cprev * e :=
        vietaCoeffsBall_approx_bound (fun i => r i.succ) he hle1
      have hMulTerm : ∀ i : Fin m,
          normSq ((mul r0 (prev i)).approx e he - r0C * prevC i) ≤
            2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) * e := fun i => by
        have hSplit : (mul r0 (prev i)).approx e he - r0C * prevC i =
            ((mul r0 (prev i)).approx e he - r0C * (prev i).approx e he) +
            r0C * ((prev i).approx e he - prevC i) := by ring1
        have h1 : normSq ((mul r0 (prev i)).approx e he - r0C * (prev i).approx e he) ≤
            8 * (r0.bound + maxBound prev) * e :=
          (normSq_mul_approx_sub r0 (prev i) he hle1).trans
            (mul_le_mul_of_nonneg_right_direct
              (mul_le_mul_of_nonneg_left_direct (add_le_add_direct (le_refl _) (bound_le_maxBound prev i))
                (by decide +kernel)) he.le)
        have h2 : normSq (r0C * ((prev i).approx e he - prevC i)) ≤ r0.bound * Cprev * e := by
          rw [normSq_mul]
          have hP := mul_le_mul_direct (r0.normSq_approx_le_bound he hle1) (ih i) (normSq_nonneg _) r0.bound_pos.le
          have hAssoc : r0.bound * (Cprev * e) = r0.bound * Cprev * e := by ring1
          exact hP.trans hAssoc.le
        rw [hSplit]
        calc
          normSq (((mul r0 (prev i)).approx e he - r0C * (prev i).approx e he) +
              r0C * ((prev i).approx e he - prevC i))
              ≤ 2 * (normSq ((mul r0 (prev i)).approx e he - r0C * (prev i).approx e he) +
                normSq (r0C * ((prev i).approx e he - prevC i))) := normSq_add_le_two _ _
          _ ≤ 2 * (8 * (r0.bound + maxBound prev) * e + r0.bound * Cprev * e) :=
              mul_le_mul_of_nonneg_left_direct (add_le_add_direct h1 h2) (by decide +kernel)
          _ = 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) * e := by ring1
      have hSubStep : ∀ (a b : BallValue) (aC bC : Canonical) (Ca Cb : Rational),
          normSq (a.approx e he - aC) ≤ Ca * e → normSq (b.approx e he - bC) ≤ Cb * e →
          normSq ((sub a b).approx e he - (aC - bC)) ≤ 3 * (16 + Ca + Cb) * e := fun a b aC bC Ca Cb ha hb => by
        have hSplit : (sub a b).approx e he - (aC - bC) =
            ((add a (neg b)).approx e he - (a.approx e he + -(b.approx e he))) +
            (a.approx e he - aC) + (-(b.approx e he - bC)) := by
          change (add a (neg b)).approx e he - (aC - bC) = _; ring1
        have hA := normSq_add_approx_sub a (neg b) he
        rw [hSplit]
        calc
          normSq (((add a (neg b)).approx e he - (a.approx e he + -(b.approx e he))) +
              (a.approx e he - aC) + (-(b.approx e he - bC)))
              ≤ 3 * (normSq ((add a (neg b)).approx e he - (a.approx e he + -(b.approx e he))) +
                normSq (a.approx e he - aC) + normSq (-(b.approx e he - bC))) := normSq_add3_le _ _ _
          _ = 3 * (normSq ((add a (neg b)).approx e he - (a.approx e he + -(b.approx e he))) +
                normSq (a.approx e he - aC) + normSq (b.approx e he - bC)) := by rw [normSq_neg]
          _ ≤ 3 * (16 * e + Ca * e + Cb * e) :=
              mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct hA ha) hb) (by decide +kernel)
          _ = 3 * (16 + Ca + Cb) * e := by ring1
      let Cfull := vietaApproxConst r
      have hBpNN : 0 ≤ maxBound prev := (by decide +kernel : (0 : Rational) ≤ 1).trans (one_le_maxBound prev)
      have hMNN : 0 ≤ 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) :=
        mul_nonneg_direct (by decide +kernel)
          (add_nonneg (mul_nonneg_direct (by decide +kernel) (add_nonneg r0.bound_pos.le hBpNN))
            (mul_nonneg_direct r0.bound_pos.le hCprevPos.le))
      change normSq ((vietaStepBall r0 prev j).approx e he - vietaStep r0C prevC j) ≤ Cfull * e
      unfold vietaStepBall vietaStep
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0, ite_eq_left hj0]
        cases m with
        | zero =>
            have hMC : monicCoeff prevC 0 = 1 := by
              unfold monicCoeff; rw [dite_eq_right (Nat.not_lt_zero 0), ite_eq_left rfl]
            rw [hj0, hMC]
            have hEq : (neg r0).approx e he - (0 - r0C * 1) = 0 := by
              change -r0C - (0 - r0C * 1) = 0; ring1
            rw [hEq, normSq_zero]
            exact mul_nonneg_direct (vietaApproxConst_pos r).le he.le
        | succ m' =>
            have hMC : monicCoeff prevC 0 = prevC ⟨0, Nat.succ_pos m'⟩ := by
              unfold monicCoeff; rw [dite_eq_left (Nat.succ_pos m')]
            rw [hj0, hMC]
            have hEq : (neg (mul r0 (prev ⟨0, Nat.succ_pos m'⟩))).approx e he -
                (0 - r0C * prevC ⟨0, Nat.succ_pos m'⟩) =
                -((mul r0 (prev ⟨0, Nat.succ_pos m'⟩)).approx e he - r0C * prevC ⟨0, Nat.succ_pos m'⟩) := by
              change -((mul r0 (prev ⟨0, Nat.succ_pos m'⟩)).approx e he) - _ = _; ring1
            rw [hEq, normSq_neg]
            refine (hMulTerm ⟨0, Nat.succ_pos m'⟩).trans (mul_le_mul_of_nonneg_right_direct ?_ he.le)
            change 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) ≤
              3 * (16 + 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) + Cprev)
            calc
              2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev)
                  = 1 * (2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev)) := by ring1
              _ ≤ 3 * (2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev)) :=
                  mul_le_mul_of_nonneg_right_direct (by decide +kernel) hMNN
              _ ≤ 3 * (16 + 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) + Cprev) :=
                  mul_le_mul_of_nonneg_left_direct (by
                    calc 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev)
                          = 0 + 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) + 0 := by ring1
                    _ ≤ 16 + 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) + Cprev :=
                        add_le_add_direct (add_le_add_direct (by decide +kernel) (le_refl _)) hCprevPos.le)
                    (by decide +kernel)
      · rw [dite_eq_right hj0, ite_eq_right hj0]
        by_cases hjTop : j.val = m
        · rw [dite_eq_left hjTop]
          cases m with
          | zero => exact False.elim (hj0 hjTop)
          | succ m' =>
              have hMC1 : monicCoeff prevC (j.val - 1) = prevC ⟨m', Nat.lt_succ_self m'⟩ := by
                have hSub : j.val - 1 = m' := by omega0
                rw [hSub]; unfold monicCoeff; rw [dite_eq_left (Nat.lt_succ_self m')]
              have hMC2 : monicCoeff prevC j.val = 1 := by
                rw [hjTop]; unfold monicCoeff; rw [dite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
              rw [hMC1, hMC2, _root_.mul_one]
              have hZeroR : normSq (r0.approx e he - r0C) ≤ 0 * e := by
                rw [Gaussian.Basic.sub_self, normSq_zero]; exact le_of_eq (by ring1)
              have hS := hSubStep (prev ⟨m', Nat.lt_succ_self m'⟩) r0 (prevC ⟨m', Nat.lt_succ_self m'⟩) r0C Cprev 0
                (ih ⟨m', Nat.lt_succ_self m'⟩) hZeroR
              refine hS.trans (mul_le_mul_of_nonneg_right_direct ?_ he.le)
              change 3 * (16 + Cprev + 0) ≤
                3 * (16 + 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) + Cprev)
              exact mul_le_mul_of_nonneg_left_direct (by
                calc 16 + Cprev + 0 = 16 + 0 + Cprev := by ring1
                _ ≤ 16 + 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) + Cprev :=
                    add_le_add_direct (add_le_add_direct (le_refl _) hMNN) (le_refl _)) (by decide +kernel)
        · rw [dite_eq_right hjTop]
          have hJLt : j.val < m := by omega0
          have hJ1Lt : j.val - 1 < m := by omega0
          have hMC1 : monicCoeff prevC (j.val - 1) = prevC ⟨j.val - 1, hJ1Lt⟩ := by
            unfold monicCoeff; rw [dite_eq_left hJ1Lt]
          have hMC2 : monicCoeff prevC j.val = prevC ⟨j.val, hJLt⟩ := by
            unfold monicCoeff; rw [dite_eq_left hJLt]
          rw [hMC1, hMC2]
          have hS := hSubStep (prev ⟨j.val - 1, by omega0⟩) (mul r0 (prev ⟨j.val, by omega0⟩))
            (prevC ⟨j.val - 1, by omega0⟩) (r0C * prevC ⟨j.val, by omega0⟩)
            Cprev (2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev))
            (ih ⟨j.val - 1, by omega0⟩) (hMulTerm ⟨j.val, by omega0⟩)
          have hEqC : 3 * (16 + Cprev + 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev)) = Cfull := by
            change _ = 3 * (16 + 2 * (8 * (r0.bound + maxBound prev) + r0.bound * Cprev) + Cprev); ring1
          rwa [hEqC] at hS

private theorem monicPoly_normalized_props {n : Nat} (hn : 1 ≤ n) (a : Fin n → Canonical) :
    (monicPoly a).normalize = monicPoly a ∧ (monicPoly a).isZero = false ∧ (monicPoly a).natDegree = n := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m =>
      have hHead : monicCoeff a (m + 1) = 1 := by
        unfold monicCoeff; rw [dite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
      have hCoeffs : (monicPoly a).coeffs = 1 :: descendingCoeffs (monicCoeff a) m := by
        change monicCoeff a (m + 1) :: descendingCoeffs (monicCoeff a) m = _; rw [hHead]
      have h1Ne : (1 : Canonical) ≠ 0 := by decide
      have hNormC : (monicPoly a).normalize.coeffs = (monicPoly a).coeffs := by
        rw [DensePolynomial.normalize_coeffs, hCoeffs,
          Purelib.Data.List.DropWhile.cons_of_false (fun v : Canonical => decide (v = 0))
            1 (descendingCoeffs (monicCoeff a) m) (decide_eq_false h1Ne)]
      have hNorm : (monicPoly a).normalize = monicPoly a := by
        have hExt : ∀ {p q : CoefficientPolynomial}, p.coeffs = q.coeffs → p = q := by
          intro p q hpq; cases p; cases q; exact congrArg DensePolynomial.mk hpq
        exact hExt hNormC
      have hNz : (monicPoly a).isZero = false := by
        change (monicPoly a).normalize.coeffs.isEmpty = false
        rw [hNormC, hCoeffs]; rfl
      have hLen : ∀ k : Nat, (descendingCoeffs (monicCoeff a) k).length = k + 1 := fun k => by
        induction k with
        | zero => rfl
        | succ k' ih => change (descendingCoeffs (monicCoeff a) k').length + 1 = k' + 2; rw [ih]
      have hDeg : (monicPoly a).natDegree = m + 1 := by
        change (monicPoly a).normalize.coeffs.length - 1 = m + 1
        rw [hNormC, hCoeffs, List.length_cons, hLen m]; omega0
      exact ⟨hNorm, hNz, hDeg⟩

private theorem evalDensePoly_eq_of_eval_eq (p q : CoefficientPolynomial)
    (hEq : ∀ u : Canonical, p.eval u = q.eval u) (z : BallValue) :
    ApproxEq (evalDensePoly p z) (evalDensePoly q z) := by
  apply approxEq_of_limit
  intro tol hTol
  have hTol4 : 0 < tol / 4 := div_pos_direct hTol (by decide +kernel)
  obtain ⟨δ1, hδ1, h1⟩ := evalDensePoly_approx_close p z (tol / 4) hTol4
  obtain ⟨δ2, hδ2, h2⟩ := evalDensePoly_approx_close q z (tol / 4) hTol4
  let d := min (min δ1 δ2) tol
  have hd : 0 < d := rat_lt_min (rat_lt_min hδ1 hδ2) hTol
  refine ⟨d, hd, rat_min_le_right _ _, ?_⟩
  have hSplit : (evalDensePoly p z).approx d hd - (evalDensePoly q z).approx d hd =
      ((evalDensePoly p z).approx d hd - p.eval (z.approx d hd)) +
      (q.eval (z.approx d hd) - (evalDensePoly q z).approx d hd) := by
    rw [hEq (z.approx d hd)]; ring1
  have hA := h1 d hd ((rat_min_le_left _ _).trans (rat_min_le_left _ _))
  have hB : normSq (q.eval (z.approx d hd) - (evalDensePoly q z).approx d hd) ≤ tol / 4 := by
    rw [normSq_sub_comm]; exact h2 d hd ((rat_min_le_left _ _).trans (rat_min_le_right _ _))
  have h24 : 2 * (tol / 4 + tol / 4) = tol := by
    rw [BallValue.quarter_add_quarter, _root_.mul_comm 2, div_mul_cancel_of_ne tol 2 (by decide +kernel)]
  rw [hSplit]
  exact (normSq_add_le_two _ _).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct hA hB) (by decide +kernel)).trans h24.le)

private theorem evalDensePoly_mul (p q : CoefficientPolynomial) (z : BallValue) :
    ApproxEq (evalDensePoly (p * q) z) (mul (evalDensePoly p z) (evalDensePoly q z)) := by
  apply approxEq_of_limit
  intro tol hTol
  let P := evalDensePoly p z
  let Q := evalDensePoly q z
  have hTol12 : 0 < tol / 12 := div_pos_direct hTol (by decide +kernel)
  have hTpPos : 0 < min 1 (tol / (108 * Q.bound)) :=
    rat_lt_min (by decide +kernel) (div_pos_direct hTol (mul_pos_direct (by decide +kernel) Q.bound_pos))
  have hTqPos : 0 < min (tol / 108) (tol / (108 * P.bound)) :=
    rat_lt_min (div_pos_direct hTol (by decide +kernel))
      (div_pos_direct hTol (mul_pos_direct (by decide +kernel) P.bound_pos))
  obtain ⟨δ0, hδ0, hPQ⟩ := evalDensePoly_approx_close (p * q) z (tol / 12) hTol12
  obtain ⟨δ1, hδ1, hP⟩ := evalDensePoly_approx_close p z (min 1 (tol / (108 * Q.bound))) hTpPos
  obtain ⟨δ2, hδ2, hQ⟩ := evalDensePoly_approx_close q z (min (tol / 108) (tol / (108 * P.bound))) hTqPos
  have hBsum : 0 < P.bound + Q.bound := lt_of_lt_of_le P.bound_pos (by
    calc P.bound = P.bound + 0 := by ring1
    _ ≤ P.bound + Q.bound := add_le_add_direct (le_refl _) Q.bound_pos.le)
  let d := min (min 1 tol) (min (min δ0 (min δ1 δ2)) (tol / (96 * (P.bound + Q.bound))))
  have hd : 0 < d := rat_lt_min (rat_lt_min (by decide +kernel) hTol)
    (rat_lt_min (rat_lt_min hδ0 (rat_lt_min hδ1 hδ2))
      (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hBsum)))
  refine ⟨d, hd, (rat_min_le_left _ _).trans (rat_min_le_right _ _), ?_⟩
  have hd1 : d ≤ 1 := (rat_min_le_left _ _).trans (rat_min_le_left _ _)
  have hd0 : d ≤ δ0 := ((rat_min_le_right _ _).trans (rat_min_le_left _ _)).trans (rat_min_le_left _ _)
  have hd1' : d ≤ δ1 := (((rat_min_le_right _ _).trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)).trans
    (rat_min_le_left _ _)
  have hd2' : d ≤ δ2 := (((rat_min_le_right _ _).trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)).trans
    (rat_min_le_right _ _)
  have hdM : d ≤ tol / (96 * (P.bound + Q.bound)) := (rat_min_le_right _ _).trans (rat_min_le_right _ _)
  have hEvalMul : (p * q).eval (z.approx d hd) = p.eval (z.approx d hd) * q.eval (z.approx d hd) :=
    DensePolynomial.eval_mul p q (z.approx d hd)
  let ep := p.eval (z.approx d hd) - P.approx d hd
  let eq_ := q.eval (z.approx d hd) - Q.approx d hd
  have hSplit : (evalDensePoly (p * q) z).approx d hd - (mul P Q).approx d hd =
      ((evalDensePoly (p * q) z).approx d hd - (p * q).eval (z.approx d hd)) +
      (ep * Q.approx d hd + P.approx d hd * eq_ + ep * eq_) +
      (P.approx d hd * Q.approx d hd - (mul P Q).approx d hd) := by
    rw [hEvalMul]; change _ = _ + ((p.eval (z.approx d hd) - P.approx d hd) * Q.approx d hd +
      P.approx d hd * (q.eval (z.approx d hd) - Q.approx d hd) +
      (p.eval (z.approx d hd) - P.approx d hd) * (q.eval (z.approx d hd) - Q.approx d hd)) + _; ring1
  have hEpLe : normSq ep ≤ min 1 (tol / (108 * Q.bound)) := by
    change normSq (p.eval (z.approx d hd) - P.approx d hd) ≤ _
    rw [normSq_sub_comm]; exact hP d hd hd1'
  have hEqLe : normSq eq_ ≤ min (tol / 108) (tol / (108 * P.bound)) := by
    change normSq (q.eval (z.approx d hd) - Q.approx d hd) ≤ _
    rw [normSq_sub_comm]; exact hQ d hd hd2'
  have t1 := hPQ d hd hd0
  have t2a : normSq (ep * Q.approx d hd) ≤ tol / 108 := by
    rw [normSq_mul]
    have h1 := mul_le_mul_direct (hEpLe.trans (rat_min_le_right _ _)) (Q.normSq_approx_le_bound hd hd1)
      (normSq_nonneg _) (div_pos_direct hTol (mul_pos_direct (by decide +kernel) Q.bound_pos)).le
    have hCancel : (tol / (108 * Q.bound)) * Q.bound = tol / 108 := by
      rw [_root_.mul_comm]; exact mul_div_left_cancel (by decide +kernel) Q.bound_pos.ne'
    rwa [hCancel] at h1
  have t2b : normSq (P.approx d hd * eq_) ≤ tol / 108 := by
    rw [normSq_mul]
    have h1 := mul_le_mul_direct (P.normSq_approx_le_bound hd hd1) (hEqLe.trans (rat_min_le_right _ _))
      (normSq_nonneg _) P.bound_pos.le
    rwa [mul_div_left_cancel (by decide +kernel) P.bound_pos.ne'] at h1
  have t2c : normSq (ep * eq_) ≤ tol / 108 := by
    rw [normSq_mul]
    have h1 := mul_le_mul_direct (hEpLe.trans (rat_min_le_left _ _)) (hEqLe.trans (rat_min_le_left _ _))
      (normSq_nonneg _) (by decide +kernel)
    rwa [_root_.one_mul] at h1
  have t2 : normSq (ep * Q.approx d hd + P.approx d hd * eq_ + ep * eq_) ≤ tol / 12 := by
    have h3108 : 3 * (tol / 108 + tol / 108 + tol / 108) ≤ tol / 12 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hC : (3 : Rational) * ((108 : Rational)⁻¹ + (108 : Rational)⁻¹ + (108 : Rational)⁻¹) ≤
          (12 : Rational)⁻¹ := by decide +kernel
      calc
        3 * (tol * (108 : Rational)⁻¹ + tol * (108 : Rational)⁻¹ + tol * (108 : Rational)⁻¹)
            = (3 * ((108 : Rational)⁻¹ + (108 : Rational)⁻¹ + (108 : Rational)⁻¹)) * tol := by ring1
        _ ≤ (12 : Rational)⁻¹ * tol := mul_le_mul_of_nonneg_right_direct hC hTol.le
        _ = tol * (12 : Rational)⁻¹ := by ring1
    exact (normSq_add3_le _ _ _).trans
      ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct t2a t2b) t2c)
        (by decide +kernel)).trans h3108)
  have t3 : normSq (P.approx d hd * Q.approx d hd - (mul P Q).approx d hd) ≤ tol / 12 := by
    rw [normSq_sub_comm]
    have hM := normSq_mul_approx_sub P Q hd hd1
    have h896 : (8 : Rational) * (96 : Rational)⁻¹ = (12 : Rational)⁻¹ := by decide +kernel
    have h8BPos : 0 < 8 * (P.bound + Q.bound) := mul_pos_direct (by decide +kernel) hBsum
    have h1 : 8 * (P.bound + Q.bound) * d ≤ tol / 12 := by
      have h := mul_le_mul_of_nonneg_left_direct hdM h8BPos.le
      have hEq : 8 * (P.bound + Q.bound) * (tol / (96 * (P.bound + Q.bound))) = tol / 12 := by
        calc
          8 * (P.bound + Q.bound) * (tol / (96 * (P.bound + Q.bound)))
              = 8 * ((P.bound + Q.bound) * (tol / (96 * (P.bound + Q.bound)))) := by ring1
          _ = 8 * (tol / 96) := by rw [mul_div_left_cancel (by decide +kernel) hBsum.ne']
          _ = tol * (8 * (96 : Rational)⁻¹) := by rw [div_eq_mul_inv_direct]; ring1
          _ = tol / 12 := by rw [h896, div_eq_mul_inv_direct]
      rwa [hEq] at h
    exact hM.trans h1
  have hTot : 3 * (tol / 12 + tol / 12 + tol / 12) ≤ tol := by
    rw [div_eq_mul_inv_direct]
    have hC : (3 : Rational) * ((12 : Rational)⁻¹ + (12 : Rational)⁻¹ + (12 : Rational)⁻¹) ≤ 1 := by decide +kernel
    calc
      3 * (tol * (12 : Rational)⁻¹ + tol * (12 : Rational)⁻¹ + tol * (12 : Rational)⁻¹)
          = (3 * ((12 : Rational)⁻¹ + (12 : Rational)⁻¹ + (12 : Rational)⁻¹)) * tol := by ring1
      _ ≤ 1 * tol := mul_le_mul_of_nonneg_right_direct hC hTol.le
      _ = tol := by ring1
  rw [hSplit]
  exact (normSq_add3_le _ _ _).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct t1 t2) t3)
      (by decide +kernel)).trans hTot)

private def prodList : List BallValue → BallValue
  | [] => one
  | x :: xs => mul x (prodList xs)

private theorem prodList_append (l1 l2 : List BallValue) :
    ApproxEq (prodList (l1 ++ l2)) (mul (prodList l1) (prodList l2)) := by
  induction l1 with
  | nil => exact approxEq_symm (BallValue.one_mul (prodList l2))
  | cons x xs ih =>
      exact approxEq_trans (BallValue.mul_congr (approxEq_refl x) ih)
        (approxEq_symm (BallValue.mul_assoc x (prodList xs) (prodList l2)))

private def ofFnList {α : Type} : {m : Nat} → (Fin m → α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 :: ofFnList fun i => f i.succ

private theorem ofFnList_length {α : Type} : {m : Nat} → (f : Fin m → α) → (ofFnList f).length = m
  | 0, _ => rfl
  | _ + 1, f => congrArg Nat.succ (ofFnList_length fun i => f i.succ)

private theorem ofFnList_map {α β : Type} (g : α → β) : {m : Nat} → (f : Fin m → α) →
    (ofFnList f).map g = ofFnList (fun i => g (f i))
  | 0, _ => rfl
  | _ + 1, f => congrArg (g (f 0) :: ·) (ofFnList_map g fun i => f i.succ)

private theorem prodList_ofFnList : {m : Nat} → (f : Fin m → BallValue) →
    ApproxEq (prodList (ofFnList f)) (prodFin f)
  | 0, _ => approxEq_refl one
  | _ + 1, f => BallValue.mul_congr (approxEq_refl (f 0)) (prodList_ofFnList fun i => f i.succ)

private theorem dropWhile_length_le {α : Type} (p : α → Bool) : (l : List α) → (List.dropWhile p l).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      cases hp : p x with
      | true =>
          rw [Purelib.Data.List.DropWhile.cons_of_true p x xs hp]
          exact (dropWhile_length_le p xs).trans (Nat.le_succ xs.length)
      | false =>
          rw [Purelib.Data.List.DropWhile.cons_of_false p x xs hp]

private theorem drop_eq_get_cons {α : Type} : (k : Nat) → (l : List α) → (hk : k < l.length) →
    l.drop k = l.get ⟨k, hk⟩ :: l.drop (k + 1)
  | 0, [], hk => False.elim (Nat.not_lt_zero 0 hk)
  | 0, _ :: _, _ => rfl
  | _ + 1, [], hk => False.elim (Nat.not_lt_zero _ hk)
  | k + 1, _ :: xs, hk => drop_eq_get_cons k xs (Nat.lt_of_succ_lt_succ hk)

private theorem drop_eq_nil_direct {α : Type} : (k : Nat) → (l : List α) → l.length ≤ k → l.drop k = []
  | 0, [], _ => rfl
  | 0, _ :: _, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, [], _ => rfl
  | k + 1, _ :: xs, h => drop_eq_nil_direct k xs (Nat.le_of_succ_le_succ h)

private theorem prodList_map_sub_get : (rs : List BallValue) → (z : BallValue) →
    ApproxEq (prodList (rs.map fun r => sub z r))
      (prodFin fun k : Fin rs.length => sub z (rs.get k))
  | [], _ => approxEq_refl one
  | r :: rs, z => BallValue.mul_congr (approxEq_refl (sub z r)) (prodList_map_sub_get rs z)

private theorem evalCoeffs_map_mul (c u : Canonical) (cs : List Canonical) :
    DensePolynomial.evalCoeffs u (cs.map (c * ·)) = c * DensePolynomial.evalCoeffs u cs := by
  have hFold : ∀ (l : List Canonical) (acc : Canonical),
      (l.map (c * ·)).foldl (fun a b => a * u + b) (c * acc) = c * l.foldl (fun a b => a * u + b) acc := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro acc
        change (xs.map (c * ·)).foldl (fun a b => a * u + b) ((c * acc) * u + c * x) =
          c * xs.foldl (fun a b => a * u + b) (acc * u + x)
        have hEq : (c * acc) * u + c * x = c * (acc * u + x) := by ring1
        rw [hEq]; exact ih (acc * u + x)
  change (cs.map (c * ·)).foldl (fun a b => a * u + b) 0 = c * cs.foldl (fun a b => a * u + b) 0
  have hFold0 := hFold cs 0
  rwa [Gaussian.Basic.mul_zero] at hFold0

private theorem length_append_direct {α : Type} : (l1 l2 : List α) → (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add l2.length).symm
  | _ :: xs, l2 => by
      change (xs ++ l2).length + 1 = (xs.length + 1) + l2.length
      rw [length_append_direct xs l2]; omega0

private theorem map_append_direct {α β : Type} (g : α → β) : (l1 l2 : List α) →
    (l1 ++ l2).map g = l1.map g ++ l2.map g
  | [], _ => rfl
  | x :: xs, l2 => congrArg (g x :: ·) (map_append_direct g xs l2)

private def factor_roots_spec (f : Factor) :
    { rs : List BallValue //
      rs.length = f.polynomial.natDegree ∧
      ∃ cTop : Canonical, cTop ≠ 0 ∧
        ∀ z : BallValue, ApproxEq (evalDensePoly f.polynomial z)
          (mul (ofGaussian cTop) (prodList (rs.map fun r => sub z r))) } :=
  match hC : f.polynomial.coeffs with
  | [] =>
      False.elim (by
        have hNz := f.nonzero
        have hNorm := f.normalized
        change f.polynomial.normalize.coeffs.isEmpty = false at hNz
        rw [hNorm, hC] at hNz; exact Bool.noConfusion hNz)
  | cTop :: rest =>
      have hcNe : cTop ≠ 0 := by
        intro h0
        subst h0
        have hNormC := congrArg DensePolynomial.coeffs f.normalized
        rw [DensePolynomial.normalize_coeffs, hC] at hNormC
        have hDrop : List.dropWhile (fun v : Canonical => decide (v = 0)) ((0 : Canonical) :: rest) =
            List.dropWhile (fun v : Canonical => decide (v = 0)) rest :=
          Purelib.Data.List.DropWhile.cons_of_true (fun v : Canonical => decide (v = 0)) 0 rest rfl
        rw [hDrop] at hNormC
        have hLen := congrArg List.length hNormC
        have hDropLe : (List.dropWhile (fun v : Canonical => decide (v = 0)) rest).length ≤ rest.length :=
          dropWhile_length_le _ rest
        rw [List.length_cons] at hLen
        omega0
      have hRestLen : rest.length = f.polynomial.natDegree := by
        change rest.length = f.polynomial.normalize.coeffs.length - 1
        rw [f.normalized, hC, List.length_cons]; omega0
      let d := f.polynomial.natDegree
      let scaled : Fin d → Canonical := fun j => rest.get ⟨d - 1 - j.val, by omega0⟩ * cTop⁻¹
      have hEvalScaled : ∀ u : Canonical, f.polynomial.eval u = cTop * (monicPoly scaled).eval u := fun u => by
        have hMapEq : (monicPoly scaled).coeffs.map (cTop * ·) = f.polynomial.coeffs := by
          have hDesc : ∀ (k : Nat) (hk : k ≤ d),
              (descendingCoeffs (monicCoeff scaled) k).map (cTop * ·) =
                (if k = d then cTop :: rest else rest.drop (d - 1 - k)) := by
            intro k
            induction k with
            | zero =>
                intro hk
                have h0NeD : (0 : Nat) ≠ d := Nat.ne_of_lt f.degreePositive
                have h0LtD : 0 < d := f.degreePositive
                have hDrop : rest.drop (d - 1) = [rest.get ⟨d - 1, by omega0⟩] := by
                  have hIdx : d - 1 < rest.length := by omega0
                  have h1 := drop_eq_get_cons (d - 1) rest hIdx
                  have h2 : rest.drop (d - 1 + 1) = [] := drop_eq_nil_direct (d - 1 + 1) rest (by omega0)
                  rw [h1, h2]
                change [cTop * monicCoeff scaled 0] = _
                unfold monicCoeff
                rw [dite_eq_left h0LtD, ite_eq_right h0NeD, Nat.sub_zero, hDrop]
                change [cTop * (rest.get ⟨d - 1 - 0, _⟩ * cTop⁻¹)] = [rest.get ⟨d - 1, _⟩]
                have hGet0 : rest.get ⟨d - 1 - 0, by omega0⟩ = rest.get ⟨d - 1, by omega0⟩ :=
                  congrArg rest.get (Fin.ext (Nat.sub_zero _))
                have hCancel : cTop * (rest.get ⟨d - 1 - 0, by omega0⟩ * cTop⁻¹) = rest.get ⟨d - 1, by omega0⟩ := by
                  rw [hGet0]
                  calc
                    cTop * (rest.get ⟨d - 1, by omega0⟩ * cTop⁻¹)
                        = (cTop * cTop⁻¹) * rest.get ⟨d - 1, by omega0⟩ := by ring1
                    _ = 1 * rest.get ⟨d - 1, by omega0⟩ := by rw [Canonical.mul_inv_cancel cTop hcNe]
                    _ = rest.get ⟨d - 1, by omega0⟩ := by ring1
                rw [hCancel]
            | succ k ih =>
                intro hk
                by_cases hkEq : k + 1 = d
                · have hPrev := ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))
                  have hNe : k ≠ d := by omega0
                  have hSub0 : d - 1 - k = 0 := by omega0
                  rw [ite_eq_right hNe, hSub0, List.drop_zero] at hPrev
                  change cTop * monicCoeff scaled (k + 1) ::
                      (descendingCoeffs (monicCoeff scaled) k).map (cTop * ·) = _
                  rw [ite_eq_left hkEq, hPrev]
                  have hTop : monicCoeff scaled (k + 1) = 1 := by
                    unfold monicCoeff; rw [dite_eq_right (by omega0 : ¬ k + 1 < d), ite_eq_left hkEq]
                  rw [hTop, _root_.mul_one]
                · have hkLt : k + 1 < d := Nat.lt_of_le_of_ne hk hkEq
                  have hPrev := ih (Nat.le_of_succ_le (Nat.le_of_lt hkLt))
                  have hNe : k ≠ d := by omega0
                  rw [ite_eq_right hNe] at hPrev
                  change cTop * monicCoeff scaled (k + 1) ::
                      (descendingCoeffs (monicCoeff scaled) k).map (cTop * ·) = _
                  rw [ite_eq_right hkEq, hPrev]
                  unfold monicCoeff
                  rw [dite_eq_left hkLt]
                  have hIdx : d - 1 - (k + 1) < rest.length := by omega0
                  have hStep := drop_eq_get_cons (d - 1 - (k + 1)) rest hIdx
                  have hNext : d - 1 - (k + 1) + 1 = d - 1 - k := by omega0
                  rw [hNext] at hStep
                  rw [hStep]
                  have hCancel : cTop * scaled ⟨k + 1, hkLt⟩ = rest.get ⟨d - 1 - (k + 1), hIdx⟩ := by
                    change cTop * (rest.get ⟨d - 1 - (k + 1), by omega0⟩ * cTop⁻¹) = _
                    calc
                      cTop * (rest.get ⟨d - 1 - (k + 1), by omega0⟩ * cTop⁻¹)
                          = (cTop * cTop⁻¹) * rest.get ⟨d - 1 - (k + 1), by omega0⟩ := by ring1
                      _ = 1 * rest.get ⟨d - 1 - (k + 1), by omega0⟩ := by rw [Canonical.mul_inv_cancel cTop hcNe]
                      _ = rest.get ⟨d - 1 - (k + 1), hIdx⟩ := by rw [_root_.one_mul]
                  rw [hCancel]
          have hAll := hDesc d (Nat.le_refl d)
          rw [ite_eq_left rfl] at hAll
          exact hAll.trans hC.symm
        change DensePolynomial.evalCoeffs u f.polynomial.coeffs =
          cTop * DensePolynomial.evalCoeffs u (monicPoly scaled).coeffs
        rw [← hMapEq, evalCoeffs_map_mul]
      have hDenseEq : ∀ z : BallValue,
          ApproxEq (evalDensePoly f.polynomial z)
            (mul (ofGaussian cTop) (evalMonicBall (fun j => ofGaussian (scaled j)) z)) := fun z => by
        have hPConst : ∀ u : Canonical,
            f.polynomial.eval u = (DensePolynomial.constant cTop * monicPoly scaled).eval u :=
          fun u => by
            rw [DensePolynomial.eval_mul, DensePolynomial.eval_constant]
            exact hEvalScaled u
        have h1 := evalDensePoly_eq_of_eval_eq f.polynomial (DensePolynomial.constant cTop * monicPoly scaled) hPConst z
        have h2 := evalDensePoly_mul (DensePolynomial.constant cTop) (monicPoly scaled) z
        have hConst : ApproxEq (evalDensePoly (DensePolynomial.constant cTop) z) (ofGaussian cTop) := by
          apply approxEq_of_limit
          intro tol hTol
          obtain ⟨δ, hδ, hClose⟩ := evalDensePoly_approx_close (DensePolynomial.constant cTop) z tol hTol
          refine ⟨min δ tol, rat_lt_min hδ hTol, rat_min_le_right _ _, ?_⟩
          have hEv := DensePolynomial.eval_constant cTop (z.approx (min δ tol) (rat_lt_min hδ hTol))
          have hC' := hClose (min δ tol) (rat_lt_min hδ hTol) (rat_min_le_left _ _)
          rwa [hEv] at hC'
        exact approxEq_trans h1 (approxEq_trans h2 (BallValue.mul_congr hConst (evalDensePoly_monicPoly scaled z)))
      if hd2 : 2 ≤ d then
        let iso := prove ⟨f.squarefree, hd2⟩
        let rootsFn : Fin d → BallValue := fun k => ofWindingOneTrack (iso.trackAt k)
        let rs : List BallValue := ofFnList rootsFn
        have hLen : rs.length = d := ofFnList_length rootsFn
        have hRoots : ∀ k : Fin d, IsZero (evalMonicBall (fun j => ofGaussian (scaled j)) (rootsFn k)) := fun k => by
          have hFZ : IsZero (evalDensePoly f.polynomial (rootsFn k)) :=
            ofWindingOneTrack_eval_zero f.degreePositive (iso.trackAt k)
          have hMulZ : IsZero (mul (ofGaussian cTop) (evalMonicBall (fun j => ofGaussian (scaled j)) (rootsFn k))) :=
            approxEq_trans (approxEq_symm (hDenseEq (rootsFn k))) hFZ
          exact zero_of_mul_zero_of_ne_zero (BallValue.ofGaussian_ne_zero hcNe) hMulZ
        have hDist : ∀ i j : Fin d, i ≠ j → ¬ ApproxEq (rootsFn i) (rootsFn j) := fun i j hNe hEq => by
          have hSep := iso.trackAt_pairwiseSeparated i j hNe
          exact not_isZero_of_normSqGe (boxSepSq_pos hSep) (ofWindingOneTrack_separated hSep)
            (approxEq_trans (BallValue.sub_congr hEq (approxEq_refl _)) (BallValue.sub_self _))
        ⟨rs, hLen, cTop, hcNe, fun z => by
          have hMapOfFn : rs.map (fun r => sub z r) = ofFnList (fun k : Fin d => sub z (rootsFn k)) :=
            ofFnList_map (fun r => sub z r) rootsFn
          have hProd : ApproxEq (evalMonicBall (fun j => ofGaussian (scaled j)) z)
              (prodList (rs.map fun r => sub z r)) :=
            approxEq_trans (evalMonicBall_eq_prod_of_distinct_roots _ rootsFn hRoots hDist z)
              (by rw [hMapOfFn]; exact approxEq_symm (prodList_ofFnList _))
          exact approxEq_trans (hDenseEq z) (BallValue.mul_congr (approxEq_refl _) hProd)⟩
      else
        have hd1 : d = 1 := by have := f.degreePositive; omega0
        let r0 : BallValue := ofGaussian (-(scaled ⟨0, f.degreePositive⟩))
        ⟨[r0], by change 1 = d; exact hd1.symm, cTop, hcNe, fun z => by
          have hMonic1 : ApproxEq (evalMonicBall (fun j => ofGaussian (scaled j)) z) (sub z r0) := by
            have hSub : ApproxEq (sub z r0) (add z (ofGaussian (scaled ⟨0, f.degreePositive⟩))) := by
              have hNegNeg : ApproxEq (neg (ofGaussian (-(scaled ⟨0, f.degreePositive⟩))))
                  (ofGaussian (scaled ⟨0, f.degreePositive⟩)) := by
                have h := BallValue.ofGaussian_neg (-(scaled ⟨0, f.degreePositive⟩))
                have hNN : -(-(scaled ⟨0, f.degreePositive⟩)) = scaled ⟨0, f.degreePositive⟩ := by ring1
                rw [hNN] at h; exact approxEq_symm h
              exact BallValue.add_congr (approxEq_refl z) hNegNeg
            have hEval1 : ApproxEq (evalMonicBall (fun j => ofGaussian (scaled j)) z)
                (add z (ofGaussian (scaled ⟨0, f.degreePositive⟩))) := by
              have hCast : ∀ {m : Nat} (hm : m = 1) (c : Fin m → BallValue),
                  ApproxEq (evalMonicBall c z) (add z (c ⟨0, by omega0⟩)) := by
                intro m hm; subst hm; intro c
                change ApproxEq (add (mul one z) (add (mul (c 0) one) zero)) (add z (c 0))
                exact BallValue.add_congr (BallValue.one_mul z)
                  (approxEq_trans (ringEval.add_zero _) (ringEval.mul_one (c 0)))
              exact hCast hd1 (fun j => ofGaussian (scaled j))
            exact approxEq_trans hEval1 (approxEq_symm hSub)
          have hProd1 : ApproxEq (prodList ([r0].map fun r => sub z r)) (sub z r0) :=
            ringEval.mul_one (sub z r0)
          exact approxEq_trans (hDenseEq z)
            (BallValue.mul_congr (approxEq_refl _) (approxEq_trans hMonic1 (approxEq_symm hProd1)))⟩

private def factorListRoots : (fs : List Factor) →
    { rs : List BallValue //
      rs.length = (fs.map fun f => f.polynomial.natDegree).sum ∧
      ∃ L : Canonical, ∀ z : BallValue,
        ApproxEq (evalDensePoly (factorProduct fs) z)
          (mul (ofGaussian L) (prodList (rs.map fun r => sub z r))) }
  | [] =>
      ⟨[], rfl, 1, fun z => by
        have hConst1 : ApproxEq (evalDensePoly (DensePolynomial.constant 1) z) one := by
          apply approxEq_of_limit
          intro tol hTol
          obtain ⟨δ, hδ, hClose⟩ := evalDensePoly_approx_close (DensePolynomial.constant 1) z tol hTol
          refine ⟨min δ tol, rat_lt_min hδ hTol, rat_min_le_right _ _, ?_⟩
          have hEv := DensePolynomial.eval_constant (1 : Canonical) (z.approx (min δ tol) (rat_lt_min hδ hTol))
          have hC := hClose (min δ tol) (rat_lt_min hδ hTol) (rat_min_le_left _ _)
          rwa [hEv] at hC
        exact approxEq_trans hConst1 (approxEq_symm (BallValue.one_mul one))⟩
  | f :: fs =>
      let ⟨rf, hLenF, hSpecF⟩ := factor_roots_spec f
      let ⟨rfs, hLenFS, hSpecFS⟩ := factorListRoots fs
      ⟨rf ++ rfs, by rw [length_append_direct, hLenF, hLenFS]; rfl, by
        obtain ⟨cTop, _, hF⟩ := hSpecF
        obtain ⟨L, hFS⟩ := hSpecFS
        refine ⟨cTop * L, fun z => ?_⟩
        have hMul := evalDensePoly_mul f.polynomial (factorProduct fs) z
        have hProd := BallValue.mul_congr (hF z) (hFS z)
        have hRearr : ApproxEq
            (mul (mul (ofGaussian cTop) (prodList (rf.map fun r => sub z r)))
              (mul (ofGaussian L) (prodList (rfs.map fun r => sub z r))))
            (mul (mul (ofGaussian cTop) (ofGaussian L))
              (mul (prodList (rf.map fun r => sub z r)) (prodList (rfs.map fun r => sub z r)))) := by
          have s1 := BallValue.mul_assoc (ofGaussian cTop) (prodList (rf.map fun r => sub z r))
            (mul (ofGaussian L) (prodList (rfs.map fun r => sub z r)))
          have s2 : ApproxEq
              (mul (prodList (rf.map fun r => sub z r))
                (mul (ofGaussian L) (prodList (rfs.map fun r => sub z r))))
              (mul (ofGaussian L)
                (mul (prodList (rf.map fun r => sub z r)) (prodList (rfs.map fun r => sub z r)))) :=
            approxEq_trans (approxEq_symm (BallValue.mul_assoc _ _ _))
              (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm _ _) (approxEq_refl _))
                (BallValue.mul_assoc _ _ _))
          exact approxEq_trans s1
            (approxEq_trans (BallValue.mul_congr (approxEq_refl _) s2)
              (approxEq_symm (BallValue.mul_assoc _ _ _)))
        have hApp : ApproxEq (prodList ((rf ++ rfs).map fun r => sub z r))
            (mul (prodList (rf.map fun r => sub z r)) (prodList (rfs.map fun r => sub z r))) := by
          rw [map_append_direct]; exact prodList_append _ _
        exact approxEq_trans hMul
          (approxEq_trans hProd
            (approxEq_trans hRearr
              (BallValue.mul_congr (approxEq_symm (BallValue.ofGaussian_mul cTop L)) (approxEq_symm hApp))))⟩

/-- Construct `n` `BallValue` roots (counting multiplicity) of any monic polynomial `monicPoly a` (`1 ≤ n`)
whose Vieta coefficients match `a` exactly. -/
def allMonicRoots {n : Nat} (hn : 1 ≤ n) (a : Fin n → Canonical) :
    { r : Fin n → BallValue // ∀ j : Fin n, ApproxEq (ofGaussian (a j)) (vietaCoeffsBall r j) } :=
  have hProps := monicPoly_normalized_props hn a
  let decomp := decomposeNormalized (monicPoly a) hProps.1 hProps.2.1 (by rw [hProps.2.2]; exact hn)
  let ⟨rs, hLenRs, hSpecRs⟩ := factorListRoots decomp.factors
  have hLenN : rs.length = n := hLenRs.trans (decomp.degreeSum.trans hProps.2.2)
  let r : Fin n → BallValue := fun k => rs.get ⟨k.val, hLenN.symm ▸ k.isLt⟩
  ⟨r, by
    obtain ⟨L, hL⟩ := hSpecRs
    have hProdEq : ∀ z : BallValue,
        ApproxEq (prodList (rs.map fun u => sub z u)) (prodFin fun k : Fin n => sub z (r k)) := fun z => by
      have h1 := prodList_map_sub_get rs z
      have hCast : ∀ {m1 m2 : Nat} (hm : m1 = m2) (f : Fin m1 → BallValue),
          ApproxEq (prodFin f) (prodFin fun k : Fin m2 => f ⟨k.val, hm ▸ k.isLt⟩) := by
        intro m1 m2 hm; subst hm; intro f; exact approxEq_refl _
      exact approxEq_trans h1 (hCast hLenN _)
    have hEvalAll : ∀ z : BallValue,
        ApproxEq (evalMonicBall (fun j => ofGaussian (a j)) z)
          (mul (ofGaussian L) (evalMonicBall (vietaCoeffsBall r) z)) := fun z =>
      approxEq_trans (approxEq_symm (evalDensePoly_monicPoly a z))
        (approxEq_trans (evalDensePoly_eq_of_eval_eq (monicPoly a) (factorProduct decomp.factors) decomp.evalIdentity z)
          (approxEq_trans (hL z)
            (BallValue.mul_congr (approxEq_refl _)
              (approxEq_trans (hProdEq z) (approxEq_symm (evalMonicBall_vietaCoeffsBall r z))))))
    let diffCoeffs : Fin (n + 1) → BallValue := fun j =>
      if h : j.val < n then
        sub (ofGaussian (a ⟨j.val, h⟩)) (mul (ofGaussian L) (vietaCoeffsBall r ⟨j.val, h⟩))
      else sub one (ofGaussian L)
    have hDiffZero : ∀ z : BallValue, IsZero (evalPolyBall diffCoeffs z) := fun z => by
      have hSnoc : ∀ {N : Nat} (f : Fin (N + 1) → BallValue),
          ApproxEq (ringEval.sumFin f)
            (add (ringEval.sumFin fun i : Fin N => f i.castSucc) (f ⟨N, Nat.lt_succ_self N⟩)) := by
        intro N; induction N with
        | zero =>
            intro f; change ApproxEq (add (f 0) zero) (add zero (f 0))
            exact approxEq_trans (ringEval.add_zero _) (approxEq_symm (BallValue.zero_add _))
        | succ N ihN =>
            intro f
            change ApproxEq (add (f 0) (ringEval.sumFin fun i : Fin (N + 1) => f i.succ))
              (add (add (f 0) (ringEval.sumFin fun i : Fin N => f i.succ.castSucc)) (f ⟨N + 1, Nat.lt_succ_self _⟩))
            exact approxEq_trans (BallValue.add_congr (approxEq_refl _) (ihN fun i => f i.succ))
              (approxEq_symm (BallValue.add_assoc _ _ _))
      have hSumSub : ∀ {N : Nat} (f g : Fin N → BallValue),
          ApproxEq (ringEval.sumFin fun i : Fin N => sub (f i) (g i))
            (sub (ringEval.sumFin f) (ringEval.sumFin g)) := by
        intro N; induction N with
        | zero => intro _ _; exact approxEq_symm (BallValue.sub_self zero)
        | succ N ihN =>
            intro f g
            have hRearr : ∀ u1 u2 v1 v2 : BallValue,
                ApproxEq (add (sub u1 u2) (sub v1 v2)) (sub (add u1 v1) (add u2 v2)) := fun u1 u2 v1 v2 => by
              have s1 := BallValue.add_assoc u1 (neg u2) (add v1 (neg v2))
              have s2 : ApproxEq (add (neg u2) (add v1 (neg v2))) (add v1 (add (neg u2) (neg v2))) :=
                approxEq_trans (approxEq_symm (BallValue.add_assoc (neg u2) v1 (neg v2)))
                  (approxEq_trans (BallValue.add_congr (BallValue.add_comm (neg u2) v1) (approxEq_refl _))
                    (BallValue.add_assoc v1 (neg u2) (neg v2)))
              have s3 := approxEq_trans s1 (approxEq_trans (BallValue.add_congr (approxEq_refl u1) s2)
                (approxEq_symm (BallValue.add_assoc u1 v1 (add (neg u2) (neg v2)))))
              exact approxEq_trans s3 (BallValue.add_congr (approxEq_refl _) (approxEq_symm (ringEval.neg_add u2 v2)))
            exact approxEq_trans (BallValue.add_congr (approxEq_refl _) (ihN (fun i => f i.succ) (fun i => g i.succ)))
              (hRearr _ _ _ _)
      have hLow : ApproxEq
          (ringEval.sumFin fun i : Fin n => mul (diffCoeffs i.castSucc) (pow z i.val))
          (sub (evalPolyBall (fun j => ofGaussian (a j)) z)
            (mul (ofGaussian L) (evalPolyBall (vietaCoeffsBall r) z))) := by
        have h1 : ApproxEq (ringEval.sumFin fun i : Fin n => mul (diffCoeffs i.castSucc) (pow z i.val))
            (ringEval.sumFin fun i : Fin n =>
              sub (mul (ofGaussian (a i)) (pow z i.val))
                (mul (ofGaussian L) (mul (vietaCoeffsBall r i) (pow z i.val)))) :=
          ringEval.sumFin_congr fun i => by
            change ApproxEq (mul (if h : i.val < n then _ else _) (pow z i.val)) _
            rw [dite_eq_left i.isLt]
            exact approxEq_trans (sub_mul _ _ _)
              (BallValue.sub_congr (approxEq_refl _) (BallValue.mul_assoc _ _ _))
        exact approxEq_trans h1
          (approxEq_trans (hSumSub _ _) (BallValue.sub_congr (approxEq_refl _) (ringEval.sumFin_mul_left _ _)))
      have hTop : ApproxEq (mul (diffCoeffs ⟨n, Nat.lt_succ_self n⟩) (pow z n))
          (sub (pow z n) (mul (ofGaussian L) (pow z n))) := by
        change ApproxEq (mul (if h : n < n then _ else sub one (ofGaussian L)) (pow z n)) _
        rw [dite_eq_right (Nat.lt_irrefl n)]
        exact approxEq_trans (sub_mul one (ofGaussian L) (pow z n))
          (BallValue.sub_congr (BallValue.one_mul _) (approxEq_refl _))
      have hRearr : ∀ u1 u2 v1 v2 : BallValue,
          ApproxEq (add (sub u1 u2) (sub v1 v2)) (sub (add v1 u1) (add v2 u2)) := fun u1 u2 v1 v2 => by
        have s1 := BallValue.add_assoc u1 (neg u2) (add v1 (neg v2))
        have s2 : ApproxEq (add (neg u2) (add v1 (neg v2))) (add v1 (add (neg u2) (neg v2))) :=
          approxEq_trans (approxEq_symm (BallValue.add_assoc (neg u2) v1 (neg v2)))
            (approxEq_trans (BallValue.add_congr (BallValue.add_comm (neg u2) v1) (approxEq_refl _))
              (BallValue.add_assoc v1 (neg u2) (neg v2)))
        have s3 := approxEq_trans s1 (approxEq_trans (BallValue.add_congr (approxEq_refl u1) s2)
          (approxEq_symm (BallValue.add_assoc u1 v1 (add (neg u2) (neg v2)))))
        exact approxEq_trans s3
          (BallValue.add_congr (BallValue.add_comm u1 v1)
            (approxEq_trans (BallValue.add_comm (neg u2) (neg v2)) (approxEq_symm (ringEval.neg_add v2 u2))))
      have hEvalDiff : ApproxEq (evalPolyBall diffCoeffs z)
          (sub (evalMonicBall (fun j => ofGaussian (a j)) z)
            (mul (ofGaussian L) (evalMonicBall (vietaCoeffsBall r) z))) :=
        approxEq_trans (hSnoc _)
          (approxEq_trans (BallValue.add_congr hLow hTop)
            (approxEq_trans (hRearr _ _ _ _)
              (BallValue.sub_congr (approxEq_refl _) (approxEq_symm (ringEval.arithmetic.left_distrib _ _ _)))))
      exact approxEq_trans hEvalDiff
        (approxEq_trans (BallValue.sub_congr (hEvalAll z) (approxEq_refl _)) (BallValue.sub_self _))
    have hCoeffsZ := evalPolyBall_coeffs_zero diffCoeffs 0 (fun k _ => hDiffZero (ofGaussian ((k : Nat) : Canonical)))
    have hLOne : ApproxEq (ofGaussian L) one := by
      have hTopZ := hCoeffsZ ⟨n, Nat.lt_succ_self n⟩
      change IsZero (if h : n < n then _ else sub one (ofGaussian L)) at hTopZ
      rw [dite_eq_right (Nat.lt_irrefl n)] at hTopZ
      exact approxEq_symm (ringEval.eqv_of_sub_zero hTopZ)
    intro j
    have hJZ := hCoeffsZ j.castSucc
    change IsZero (if h : j.val < n then _ else _) at hJZ
    rw [dite_eq_left j.isLt] at hJZ
    exact approxEq_trans (ringEval.eqv_of_sub_zero hJZ)
      (approxEq_trans (BallValue.mul_congr hLOne (approxEq_refl _)) (BallValue.one_mul _))⟩

/-- Given any monic coefficient vector `a : Fin n → Canonical` (`1 ≤ n`) and any `eps > 0`,
constructively sample Gaussian-rational roots `c : Fin n → Canonical` whose Vieta coefficients lie
within squared distance `< eps` of `a`. -/
def sampleNearVieta {n : Nat} (hn : 1 ≤ n) (a : Fin n → Canonical) {eps : Rational} (hEps : 0 < eps) :
    { c : Fin n → Canonical // ∀ j : Fin n, normSq (vietaCoeffs c j - a j) < eps } :=
  let ⟨r, hr⟩ := allMonicRoots hn a
  let C : Rational := vietaApproxConst r + 32
  have hCPos : 0 < C := lt_of_lt_of_le (vietaApproxConst_pos r) (by
    calc vietaApproxConst r = vietaApproxConst r + 0 := by ring1
    _ ≤ vietaApproxConst r + 32 := add_le_add_direct (le_refl _) (by decide +kernel))
  let e : Rational := min 1 (eps / (4 * C))
  have he : 0 < e := rat_lt_min (by decide +kernel) (div_pos_direct hEps (mul_pos_direct (by decide +kernel) hCPos))
  let c : Fin n → Canonical := fun k => (r k).approx e he
  ⟨c, fun j => by
    have h1 := vietaCoeffsBall_approx_bound r he (rat_min_le_left _ _) j
    have h2 : normSq (a j - (vietaCoeffsBall r j).approx e he) ≤ 32 * e := hr j e he
    have hSplit : vietaCoeffs c j - a j =
        (vietaCoeffs c j - (vietaCoeffsBall r j).approx e he) +
        ((vietaCoeffsBall r j).approx e he - a j) := by ring1
    have hA : normSq (vietaCoeffs c j - (vietaCoeffsBall r j).approx e he) ≤ vietaApproxConst r * e := by
      rw [normSq_sub_comm]; exact h1
    have hB : normSq ((vietaCoeffsBall r j).approx e he - a j) ≤ 32 * e := by
      rw [normSq_sub_comm]; exact h2
    have hSum : 2 * (vietaApproxConst r * e + 32 * e) ≤ eps / 2 := by
      have heLe : e ≤ eps / (4 * C) := rat_min_le_right _ _
      have hCe : C * e ≤ eps / 4 := by
        have h := mul_le_mul_of_nonneg_left_direct heLe hCPos.le
        rwa [mul_div_left_cancel (by decide +kernel) hCPos.ne'] at h
      have h24 : 2 * (eps / 4) = eps / 2 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hC' : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
        calc 2 * (eps * (4 : Rational)⁻¹) = eps * (2 * (4 : Rational)⁻¹) := by ring1
        _ = eps * (2 : Rational)⁻¹ := by rw [hC']
      calc
        2 * (vietaApproxConst r * e + 32 * e) = 2 * (C * e) := by
          change _ = 2 * ((vietaApproxConst r + 32) * e); ring1
        _ ≤ 2 * (eps / 4) := mul_le_mul_of_nonneg_left_direct hCe (by decide +kernel)
        _ = eps / 2 := h24
    have hHalfLt : eps / 2 < eps := by
      rw [div_eq_mul_inv_direct]
      have hC' : (2 : Rational)⁻¹ < 1 := by decide +kernel
      calc eps * (2 : Rational)⁻¹ = (2 : Rational)⁻¹ * eps := by ring1
      _ < 1 * eps := mul_lt_mul_of_pos_right_direct hC' hEps
      _ = eps := by ring1
    rw [hSplit]
    exact lt_of_le_of_lt
      ((normSq_add_le_two _ _).trans
        ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct hA hB) (by decide +kernel)).trans hSum))
      hHalfLt⟩

end Purelib.Algebra.Radical.RootTable
