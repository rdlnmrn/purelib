module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
public import Purelib.Polynomial.Approximation.Gaussian.Residual
public import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Approximation.Gaussian.Equivalence.Sampling
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Geometry.Rational.Box.Square.Centered.Norm
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealSamples
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition.Leading
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive intermediate value theorem for rational polynomials and algebraic targets

Given a rational polynomial `P`, an algebraic real target `t`, and real channels `u < v`
with strict opposite signs of `P - t` at `u` and `v`, constructs an operationally real
channel `r` strictly between `u` and `v` with `P(r) ≃ t` and a quantitative polynomial
residual (`Residual (gaussianPolynomial P) r` when `t = 0`, or
`Residual (Composition.compose tOwner.polynomial (gaussianPolynomial P)) r` in general).
-/

public section

namespace Purelib.Dynamics.Interval.PolyIVT

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Substitution
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow
  quarterRadius_pos quarterRadius_antitone quarterRadius_nonneg)

set_option genInjectivity false in
/-- Constructive interior preimage / root witness returned by `PolyIVT`. -/
structure Result (annihilator : CoefficientPolynomial) (P : CoordinatePolynomial)
    (u v target : CoherentNamed) : Type 2 where
  /-- Constructed operationally real coherent channel strictly inside `(u, v)`. -/
  root : CoherentNamed
  /-- Operational realness `root ≃ conj root`. -/
  rootReal : NamedEquivalent root.name root.conj.name
  /-- Strict lower separation `u < root`. -/
  lowerStrict : RealOrder.Strict u root
  /-- Strict upper separation `root < v`. -/
  upperStrict : RealOrder.Strict root v
  /-- Operational evaluation identity `P(root) ≃ target`. -/
  imageEq : NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) root).name target.name
  /-- Quantitative polynomial residual for `annihilator` at `root`. -/
  residual : Residual annihilator root

constructive_injectivity Result

/-- Weak left rational translation helper. -/
private theorem add_le_add_left_rat {a b : Rational} (h : a ≤ b) (c : Rational) :
    c + a ≤ c + b := by
  have h1 := add_le_add_right_direct h c
  have e1 : a + c = c + a := by ring1
  have e2 : b + c = c + b := by ring1
  rwa [e1, e2] at h1

/-- Nonnegativity of a sum of two nonnegative rationals. -/
private theorem add_nonneg_rat {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_direct ha hb
  have e : (0 : Rational) + 0 = 0 := by decide
  rwa [e] at h

/-- Operational realness of an exact rational point on the real axis. -/
private def exactReal (q : Rational) :
    NamedEquivalent (Coherence.exact (realPoint q)).name
      (Coherence.exact (realPoint q)).conj.name := by
  have hConj : Canonical.conj (realPoint q) = realPoint q := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (hConj ▸ (CoherentNamed.conj_exact (realPoint q))).symm

/-- Every `k ≥ state` is possible for `CoherentNamed.ofApproximation src.toApproximation`. -/
private theorem approx_possible (src : GeometricApproximation)
    (state : (CoherentNamed.ofApproximation src.toApproximation).name.process.State)
    (k : Nat) (hk : (show Nat from state) ≤ k) :
    (CoherentNamed.ofApproximation src.toApproximation).name.process.Possible state (src.sample k) :=
  ⟨k, hk, rfl⟩

/-- Every rational number satisfies `|x| ≤ x^2 + 1`. -/
private theorem abs_le_sq_add_one (x : Rational) : -(x ^ 2 + 1) ≤ x ∧ x ≤ x ^ 2 + 1 := by
  have half4 : (0 : Rational) ≤ (4 : Rational)⁻¹ := by decide
  constructor
  · have hPos : (0 : Rational) ≤ (2 * x + 1) ^ 2 + 3 :=
      add_nonneg_rat (sq_nonneg_direct (2 * x + 1)) (by decide)
    have hMul := mul_le_mul_of_nonneg_left_direct hPos half4
    have eL : (4 : Rational)⁻¹ * 0 = 0 := by decide
    have eR : (4 : Rational)⁻¹ * ((2 * x + 1) ^ 2 + 3) = x ^ 2 + 1 + x := by
      have h4 : (4 : Rational)⁻¹ * 4 = 1 := by decide
      calc (4 : Rational)⁻¹ * ((2 * x + 1) ^ 2 + 3)
          = ((4 : Rational)⁻¹ * 4) * (x ^ 2 + 1 + x) := by ring1
        _ = 1 * (x ^ 2 + 1 + x) := by rw [h4]
        _ = x ^ 2 + 1 + x := by ring1
    rw [eL, eR] at hMul
    have hSub := sub_le_sub_right_direct hMul (x ^ 2 + 1)
    have e1 : 0 - (x ^ 2 + 1) = -(x ^ 2 + 1) := by ring1
    have e2 : x ^ 2 + 1 + x - (x ^ 2 + 1) = x := by ring1
    rwa [e1, e2] at hSub
  · have hPos : (0 : Rational) ≤ (2 * x - 1) ^ 2 + 3 :=
      add_nonneg_rat (sq_nonneg_direct (2 * x - 1)) (by decide)
    have hMul := mul_le_mul_of_nonneg_left_direct hPos half4
    have eL : (4 : Rational)⁻¹ * 0 = 0 := by decide
    have eR : (4 : Rational)⁻¹ * ((2 * x - 1) ^ 2 + 3) = x ^ 2 + 1 - x := by
      have h4 : (4 : Rational)⁻¹ * 4 = 1 := by decide
      calc (4 : Rational)⁻¹ * ((2 * x - 1) ^ 2 + 3)
          = ((4 : Rational)⁻¹ * 4) * (x ^ 2 + 1 - x) := by ring1
        _ = 1 * (x ^ 2 + 1 - x) := by rw [h4]
        _ = x ^ 2 + 1 - x := by ring1
    rw [eL, eR] at hMul
    exact le_of_sub_nonneg_direct hMul

/-- Norm square of a difference of real points equals the squared coordinate difference. -/
private theorem normSq_realPoint_sub (x y : Rational) :
    normSq (realPoint x - realPoint y) = (x - y) ^ 2 := by
  have hEq : realPoint x - realPoint y = realPoint (x - y) := by
    apply Gaussian.Basic.ext
    · rfl
    · change (0 : Rational) - 0 = 0; decide
  rw [hEq]
  exact Gaussian.RationalEmbedding.normSq_realPoint (x - y)

/-- For `L ≥ 0` and `eps`, `L * (eps / (L + 1)) ^ 2 ≤ eps ^ 2`. -/
private theorem lipschitz_step_sq {L eps : Rational} (LNonneg : 0 ≤ L) :
    L * (eps / (L + 1)) ^ 2 ≤ eps ^ 2 := by
  have L1Pos : 0 < L + 1 := add_pos_of_nonneg_of_pos_direct LNonneg (by decide)
  have LLe : L ≤ (L + 1) ^ 2 := by
    have h1 : 0 ≤ L ^ 2 + L + 1 := add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct L) LNonneg) (by decide)
    have h2 := add_le_add_left_rat h1 L
    have eL : L + 0 = L := by ring1
    have eR : L + (L ^ 2 + L + 1) = (L + 1) ^ 2 := by ring1
    rwa [eL, eR] at h2
  have hMul := mul_le_mul_of_nonneg_right_direct LLe (sq_nonneg_direct (eps / (L + 1)))
  have hCancel : (L + 1) ^ 2 * (eps / (L + 1)) ^ 2 = eps ^ 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hInv : (L + 1) * (L + 1)⁻¹ = 1 := Fraction.Field.mul_inv_cancel (L + 1) (ne_of_gt L1Pos)
    calc (L + 1) ^ 2 * (eps * (L + 1)⁻¹) ^ 2
        = ((L + 1) * (L + 1)⁻¹) * ((L + 1) * (L + 1)⁻¹) * eps ^ 2 := by ring1
      _ = 1 * 1 * eps ^ 2 := by rw [hInv]
      _ = eps ^ 2 := by ring1
  rwa [hCancel] at hMul

/-- Nonnegativity of `b - a` from `a ≤ b`. -/
private theorem sub_nonneg_rat {a b : Rational} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := sub_le_sub_right_direct h a
  have e : a - a = 0 := by ring1
  rwa [e] at h1

/-- If `lo ≤ x ≤ hi`, then `(x - lo)^2 ≤ (hi - lo)^2`. -/
private theorem sq_sub_le_width_sq {lo hi x : Rational} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    (x - lo) ^ 2 ≤ (hi - lo) ^ 2 :=
  pow_le_pow_direct (sub_nonneg_rat h1) (sub_le_sub_right_direct h2 lo) 2

/-- If `hi ≤ x ≤ lo`, then `(x - lo)^2 ≤ (hi - lo)^2`. -/
private theorem sq_sub_le_width_sq_rev {lo hi x : Rational} (h1 : hi ≤ x) (h2 : x ≤ lo) :
    (x - lo) ^ 2 ≤ (hi - lo) ^ 2 := by
  have h := pow_le_pow_direct (sub_nonneg_rat h2) (sub_le_sub_left_direct h1 lo) 2
  have e1 : (lo - x) ^ 2 = (x - lo) ^ 2 := by ring1
  have e2 : (lo - hi) ^ 2 = (hi - lo) ^ 2 := by ring1
  rwa [e1, e2] at h

/-- If `a` and `b` lie in `sub`, then `(a - b)^2 ≤ (sub.upper - sub.lower)^2`. -/
private theorem sq_diff_le_width_sq {sub : Bounds} {a b : Rational}
    (ha : sub.Contains a) (hb : sub.Contains b) :
    (a - b) ^ 2 ≤ (sub.upper - sub.lower) ^ 2 := by
  if h : b ≤ a then
    exact pow_le_pow_direct (sub_nonneg_rat h) (sub_le_sub_direct ha.2 hb.1) 2
  else
    have hp := pow_le_pow_direct (sub_nonneg_rat (lt_of_not_ge_direct h).le) (sub_le_sub_direct hb.2 ha.1) 2
    have e : (b - a) ^ 2 = (a - b) ^ 2 := by ring1
    rwa [e] at hp

/-- `((2 : Rational) ^ k * 2)⁻¹ = ((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹`. -/
private theorem inv_two_pow_succ (k : Nat) :
    ((2 : Rational) ^ k * 2)⁻¹ = ((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹ := by
  have h2kNe : (2 : Rational) ^ k ≠ 0 := ne_of_gt (pow_pos_direct (by decide : (0 : Rational) < 2) k)
  have h2Ne : (2 : Rational) ≠ 0 := by decide
  have hProdNe : (2 : Rational) ^ k * 2 ≠ 0 :=
    ne_of_gt (mul_pos_direct (pow_pos_direct (by decide : (0 : Rational) < 2) k) (by decide))
  have hMul : ((2 : Rational) ^ k * 2) * (((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹) = 1 := by
    calc ((2 : Rational) ^ k * 2) * (((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹)
        = ((2 : Rational) ^ k * ((2 : Rational) ^ k)⁻¹) * (2 * (2 : Rational)⁻¹) := by ring1
      _ = 1 * 1 := by rw [Fraction.Field.mul_inv_cancel _ h2kNe, Fraction.Field.mul_inv_cancel _ h2Ne]
      _ = 1 := by decide
  have hLeft := congrArg (fun z => ((2 : Rational) ^ k * 2)⁻¹ * z) hMul
  calc ((2 : Rational) ^ k * 2)⁻¹
      = ((2 : Rational) ^ k * 2)⁻¹ * 1 := by ring1
    _ = ((2 : Rational) ^ k * 2)⁻¹ * (((2 : Rational) ^ k * 2) * (((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹)) :=
        hLeft.symm
    _ = (((2 : Rational) ^ k * 2)⁻¹ * ((2 : Rational) ^ k * 2)) * (((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹) := by
        ring1
    _ = 1 * (((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹) := by
        rw [Fraction.Field.inv_mul_cancel _ hProdNe]
    _ = ((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹ := by ring1

/-- `quarterRadius (w^2) k = (w / 2^k)^2`. -/
private theorem quarterRadius_sq_eq (w : Rational) :
    ∀ k : Nat, quarterRadius (w ^ 2) k = (w / (2 : Rational) ^ k) ^ 2
  | 0 => by
    rw [quarterRadius_eq_mul_pow]
    have h1 : (1 / 4 : Rational) ^ 0 = 1 := by decide
    rw [h1, Fraction.Field.div_eq_mul_inv_direct]
    have h2 : ((2 : Rational) ^ 0)⁻¹ = 1 := by decide
    rw [h2]; ring1
  | k + 1 => by
    have ih := quarterRadius_sq_eq w k
    rw [quarterRadius_eq_mul_pow] at ih ⊢
    have hPow4 : (1 / 4 : Rational) ^ (k + 1) = (1 / 4 : Rational) ^ k * (1 / 4 : Rational) := pow_succ _ k
    have hPow2 : (2 : Rational) ^ (k + 1) = (2 : Rational) ^ k * 2 := pow_succ _ k
    have hStep : w ^ 2 * ((1 / 4 : Rational) ^ k * (1 / 4 : Rational)) =
        (w ^ 2 * (1 / 4 : Rational) ^ k) * (1 / 4 : Rational) := by ring1
    have h4 : (1 / 4 : Rational) = (2 : Rational)⁻¹ ^ 2 := by decide
    rw [hPow4, hPow2, hStep, ih, h4, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, inv_two_pow_succ]
    ring1

/-- Norm square of a negated Gaussian rational equals its norm square. -/
private theorem normSq_neg_direct (z : Canonical) : normSq (-z) = normSq z := by
  change (-z.re) ^ 2 + (-z.im) ^ 2 = z.re ^ 2 + z.im ^ 2
  ring1

/-- The squared real coordinate of a Gaussian rational is at most its norm square. -/
private theorem re_sq_le_normSq (z : Canonical) : z.re ^ 2 ≤ normSq z := by
  change z.re ^ 2 ≤ z.re ^ 2 + z.im ^ 2
  have h := add_le_add_left_rat (sq_nonneg_direct z.im) (z.re ^ 2)
  have e : z.re ^ 2 + 0 = z.re ^ 2 := by ring1
  rwa [e] at h

/-- Symmetric norm-square triangle helper `normSq (a - b) ≤ 2 * (normSq (a - c) + normSq (b - c))`. -/
private theorem normSq_sub_via_right (a b c : Canonical) :
    normSq (a - b) ≤ 2 * (normSq (a - c) + normSq (b - c)) := by
  have h := normSq_sub_le_via a c b
  have hSym : normSq (c - b) = normSq (b - c) := by
    have e : c - b = -(b - c) := by
      apply Gaussian.Basic.ext <;>
        (simp only [Canonical.sub_re, Canonical.sub_im, Canonical.neg_re, Canonical.neg_im]; ring1)
    rw [e, normSq_neg_direct]
  rwa [hSym] at h

/-- Combine two `< eps / 8` squared distances from a shared base into `(a - b)^2 < eps`. -/
private theorem sq_sub_lt_of_two_eighths {a b base eps : Rational} (epsPos : 0 < eps)
    (hA : (a - base) ^ 2 < eps / 8) (hB : (b - base) ^ 2 < eps / 8) :
    (a - b) ^ 2 < eps := by
  have hTri : (a - b) ^ 2 ≤ 2 * ((a - base) ^ 2 + (b - base) ^ 2) := by
    have hSq := sq_nonneg_direct ((a - base) + (b - base))
    have hAdd := add_le_add_left_rat hSq ((a - b) ^ 2)
    have eL : (a - b) ^ 2 + 0 = (a - b) ^ 2 := by ring1
    have eR : (a - b) ^ 2 + ((a - base) + (b - base)) ^ 2 = 2 * ((a - base) ^ 2 + (b - base) ^ 2) := by ring1
    rwa [eL, eR] at hAdd
  have hBound : 2 * ((a - base) ^ 2 + (b - base) ^ 2) < 2 * (eps / 8 + eps / 8) :=
    mul_lt_mul_of_pos_left_direct (by decide) (add_lt_add_direct hA hB)
  have hQuarterLt : 2 * (eps / 8 + eps / 8) < eps := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hHalfPos : 0 < eps * (2 : Rational)⁻¹ := mul_pos_direct epsPos (by decide)
    have hAdd := add_lt_add_right_direct hHalfPos (2 * (eps * (8 : Rational)⁻¹ + eps * (8 : Rational)⁻¹))
    have eL : 0 + 2 * (eps * (8 : Rational)⁻¹ + eps * (8 : Rational)⁻¹) =
        2 * (eps * (8 : Rational)⁻¹ + eps * (8 : Rational)⁻¹) := by ring1
    have eR : eps * (2 : Rational)⁻¹ + 2 * (eps * (8 : Rational)⁻¹ + eps * (8 : Rational)⁻¹) = eps := by
      have hC : (2 : Rational)⁻¹ + 2 * ((8 : Rational)⁻¹ + (8 : Rational)⁻¹) = 1 := by decide
      calc eps * (2 : Rational)⁻¹ + 2 * (eps * (8 : Rational)⁻¹ + eps * (8 : Rational)⁻¹)
          = eps * ((2 : Rational)⁻¹ + 2 * ((8 : Rational)⁻¹ + (8 : Rational)⁻¹)) := by ring1
        _ = eps * 1 := by rw [hC]
        _ = eps := by ring1
    rwa [eL, eR] at hAdd
  exact (hTri.trans_lt hBound).trans hQuarterLt

/-- Subtracting half a rational leaves half. -/
private theorem sub_half_eq_half (g : Rational) : g - g / 2 = g / 2 := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  have h2 : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
  calc g - g * (2 : Rational)⁻¹ = g * (1 - (2 : Rational)⁻¹) := by ring1
    _ = g * (2 : Rational)⁻¹ := by rw [h2]

/-- Build a quantitative composed residual for `outer ∘ inner` at `r` from a geometric source for `r`,
`targetResidual : Residual outer target`, and `Horner.polynomialEval inner r ≃ target`. -/
def composedResidual {outer inner : CoefficientPolynomial} {r target : CoherentNamed}
    (src : GeometricApproximation) (srcEq : NamedEquivalent r.name src.toApproximation.toNamed)
    (targetResidual : Residual outer target)
    (identity : NamedEquivalent (Horner.polynomialEval inner r).name target.name)
    (degPos : 0 < (Composition.compose outer inner).natDegree) :
    Residual (Composition.compose outer inner) r := by
  let evaluated := Evaluation.evaluate inner src
  let evalAgrees : NamedEquivalent (Horner.polynomialEval inner r).name evaluated.toApproximation.toNamed :=
    CoherentEvaluation.evaluate_agrees inner r src srcEq
  let eqTarget : Equivalent evaluated.toApproximation targetResidual.source.toApproximation :=
    Equivalent.trans (Equivalent.toNamed_sampling evaluated.toApproximation).symm
      (Equivalent.trans (evalAgrees.symm.trans (identity.trans targetResidual.equivalent))
        (Equivalent.toNamed_sampling targetResidual.source.toApproximation))
  let radiusSq := max evaluated.centerBound targetResidual.source.centerBound
  have radiusNonneg : 0 ≤ radiusSq :=
    evaluated.centerBound_nonneg.trans (Basic.le_max_left _ _)
  let box := Centered.normBox radiusSq radiusNonneg
  let L := Dense.Gaussian.Bounds.Box.denseLipschitzBound outer box
  have LPos := Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos outer box
  let scale := 2 * (L + targetResidual.scale)
  have scaleNonneg : 0 ≤ scale :=
    mul_nonneg_direct (by decide) (add_nonneg_rat LPos.le targetResidual.scale_nonnegative)
  let stageCmp (idx : Nat) := eqTarget.compare idx idx (quarterRadius 1 idx)
    (quarterRadius_pos (by decide) idx)
  have errNonneg : 0 ≤ 4 * src.errorScale := mul_nonneg_direct (by decide) src.errorScale_nonneg
  let picked : GeometricApproximation :=
    { sample := fun idx => src.sample (stageCmp idx).leftIndex
      errorScale := 4 * src.errorScale
      errorScale_nonneg := errNonneg
      later_close := fun {i j} hij => by
        have h1 := src.later_close (stageCmp i).left_ge
        have h2 := src.later_close (hij.trans (stageCmp j).left_ge)
        have hTri := normSq_sub_via_right (src.sample (stageCmp j).leftIndex)
          (src.sample (stageCmp i).leftIndex) (src.sample i)
        have hSum := mul_le_mul_of_nonneg_left_direct (add_le_add_direct h2 h1)
          (by decide : (0 : Rational) ≤ 2)
        have hEq : 2 * (quarterRadius src.errorScale i + quarterRadius src.errorScale i) =
            quarterRadius (4 * src.errorScale) i := by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
          ring1
        exact hTri.trans (hEq ▸ hSum)
      centerBound := src.centerBound
      centerBound_nonneg := src.centerBound_nonneg
      sample_bounded := fun idx => src.sample_bounded (stageCmp idx).leftIndex }
  let pickedEqSrc : Equivalent src.toApproximation picked.toApproximation := by
    refine ⟨fun i0 j0 eps epsPos => ?_⟩
    let k := (i0 + j0) + (Nat.log2 (Rounding.Floor.ceilNat ((4 * src.errorScale) / eps)) + 1)
    refine ⟨k, k, (Nat.le_add_right i0 j0).trans (Nat.le_add_right _ _),
      (Nat.le_add_left j0 i0).trans (Nat.le_add_right _ _), fun {i j} hi hj => ?_⟩
    have hSmall : quarterRadius (4 * src.errorScale) k < eps :=
      Search.terminal_quarterRadius_lt errNonneg epsPos (i0 + j0)
    have h1 := src.later_close hi
    have h2 := src.later_close (hj.trans (stageCmp j).left_ge)
    have hTri := normSq_sub_via_right (src.sample i) (src.sample (stageCmp j).leftIndex) (src.sample k)
    have hSum := mul_le_mul_of_nonneg_left_direct (add_le_add_direct h1 h2)
      (by decide : (0 : Rational) ≤ 2)
    have hEq : 2 * (quarterRadius src.errorScale k + quarterRadius src.errorScale k) =
        quarterRadius (4 * src.errorScale) k := by
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1
    exact (hTri.trans (hEq ▸ hSum)).trans_lt hSmall
  let pickedAgrees : NamedEquivalent r.name picked.toApproximation.toNamed :=
    srcEq.trans pickedEqSrc.toNamed
  refine Residual.ofGeometric degPos picked pickedAgrees scale scaleNonneg (fun idx => ?_)
  let cmp := stageCmp idx
  let left := evaluated.sample cmp.leftIndex
  let right := targetResidual.source.sample cmp.rightIndex
  have leftInside : box.Contains left :=
    Centered.normBox_contains radiusNonneg
      ((evaluated.sample_bounded cmp.leftIndex).trans (Basic.le_max_left _ _))
  have rightInside : box.Contains right :=
    Centered.normBox_contains radiusNonneg
      ((targetResidual.source.sample_bounded cmp.rightIndex).trans (Basic.le_max_right _ _))
  have close := (cmp.close (Nat.le_refl cmp.leftIndex) (Nat.le_refl cmp.rightIndex)).le
  have lip := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound outer leftInside rightInside
  have scaled := mul_le_mul_of_nonneg_left_direct close LPos.le
  have tBound := targetResidual.bound cmp.rightIndex
  have tailBound : quarterRadius targetResidual.scale cmp.rightIndex ≤ quarterRadius targetResidual.scale idx :=
    quarterRadius_antitone targetResidual.scale_nonnegative cmp.right_ge
  have tri := normSq_sub_le_via (outer.eval left) (outer.eval right) 0
  rw [Data.Gaussian.Basic.sub_zero, Data.Gaussian.Basic.sub_zero] at tri
  have comb := mul_le_mul_of_nonneg_left_direct
    (add_le_add_direct (lip.trans scaled) (tBound.trans tailBound)) (by decide : (0 : Rational) ≤ 2)
  change normSq ((Composition.compose outer inner).eval (src.sample cmp.leftIndex)) ≤ quarterRadius scale idx
  have evalSample : inner.eval (src.sample cmp.leftIndex) = left :=
    (Evaluation.evaluate_sample inner src cmp.leftIndex).symm
  rw [Composition.eval_compose, evalSample]
  calc normSq (outer.eval left)
      ≤ 2 * (normSq (outer.eval left - outer.eval right) + normSq (outer.eval right)) := tri
    _ ≤ 2 * (L * quarterRadius 1 idx + quarterRadius targetResidual.scale idx) := comb
    _ = quarterRadius scale idx := by
        dsimp only [scale]
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        ring1

/-- Certify `u < exact (realPoint (xk + δ))` once `srcU` is within `δ / 2` at stage `k`. -/
private def strict_nudge_right {u : CoherentNamed} (uReal : NamedEquivalent u.name u.conj.name)
    (k : Nat) (δ : Rational) (δPos : 0 < δ)
    (hClose : quarterRadius (RealProjection.source u).errorScale k < (δ / 2) ^ 2) :
    RealOrder.Strict u (Coherence.exact (realPoint (((RealProjection.source u).sample k).re + δ))) := by
  let srcU := RealProjection.source u
  let uProj := CoherentNamed.ofApproximation srcU.toApproximation
  let uEq : NamedEquivalent u.name uProj.name := RealProjection.equivalent u uReal
  let halfD := δ / 2
  have halfDPos : 0 < halfD := div_pos_direct δPos (by decide)
  let xk := (srcU.sample k).re
  let uProjLtA : RealOrder.Strict uProj (Coherence.exact (realPoint (xk + δ))) :=
    { firstState := k
      firstPersists := fun {v} hv =>
        let ⟨j, hj, hEq⟩ := hv
        ⟨j, Nat.zero_le j, hEq⟩
      secondState := ()
      secondPersists := fun hv => hv
      gap := halfD
      positive := halfDPos
      lower := fun {x y} hx hy => by
        obtain ⟨j, hj, hxEq⟩ := hx
        have hyEq : y = realPoint (xk + δ) := hy
        have hDist : (x.re - xk) ^ 2 ≤ halfD ^ 2 := by
          have h1 := Coordinates.re_sub_sq_le_basic_normSq x (srcU.sample k)
          have h2 : normSq (srcU.sample j - srcU.sample k) ≤ quarterRadius srcU.errorScale k :=
            srcU.later_close hj
          rw [hxEq]
          exact (Coordinates.re_sub_sq_le_basic_normSq (srcU.sample j) (srcU.sample k)).trans (h2.trans hClose.le)
        have hUp := (Bounds.Square.signed_bounds_of_sq_le_sq halfDPos.le hDist).2
        rw [hyEq]
        change halfD ≤ (xk + δ) - x.re
        have hSub := sub_le_sub_left_direct hUp δ
        have eL : δ - halfD = halfD := sub_half_eq_half δ
        have eR : δ - (x.re - xk) = (xk + δ) - x.re := by ring1
        rwa [eL, eR] at hSub }
  exact (uProjLtA.replaceFirst uEq.symm).2.val

/-- Certify `exact (realPoint (ym - δ)) < v` once `srcV` is within `δ / 2` at stage `m`. -/
private def strict_nudge_left {v : CoherentNamed} (vReal : NamedEquivalent v.name v.conj.name)
    (m : Nat) (δ : Rational) (δPos : 0 < δ)
    (hClose : quarterRadius (RealProjection.source v).errorScale m < (δ / 2) ^ 2) :
    RealOrder.Strict (Coherence.exact (realPoint (((RealProjection.source v).sample m).re - δ))) v := by
  let srcV := RealProjection.source v
  let vProj := CoherentNamed.ofApproximation srcV.toApproximation
  let vEq : NamedEquivalent v.name vProj.name := RealProjection.equivalent v vReal
  let halfD := δ / 2
  have halfDPos : 0 < halfD := div_pos_direct δPos (by decide)
  let ym := (srcV.sample m).re
  let bLtVProj : RealOrder.Strict (Coherence.exact (realPoint (ym - δ))) vProj :=
    { firstState := ()
      firstPersists := fun hv => hv
      secondState := m
      secondPersists := fun {w} hw =>
        let ⟨j, hj, hEq⟩ := hw
        ⟨j, Nat.zero_le j, hEq⟩
      gap := halfD
      positive := halfDPos
      lower := fun {x y} hx hy => by
        have hxEq : x = realPoint (ym - δ) := hx
        obtain ⟨j, hj, hyEq⟩ := hy
        have hDist : (ym - y.re) ^ 2 ≤ halfD ^ 2 := by
          have h2 : normSq (srcV.sample j - srcV.sample m) ≤ quarterRadius srcV.errorScale m :=
            srcV.later_close hj
          have hSym : normSq (srcV.sample m - srcV.sample j) = normSq (srcV.sample j - srcV.sample m) := by
            have e : srcV.sample m - srcV.sample j = -(srcV.sample j - srcV.sample m) := by
              apply Gaussian.Basic.ext <;>
                (simp only [Canonical.sub_re, Canonical.sub_im, Canonical.neg_re, Canonical.neg_im]; ring1)
            rw [e, normSq_neg_direct]
          rw [hyEq]
          exact (Coordinates.re_sub_sq_le_basic_normSq (srcV.sample m) (srcV.sample j)).trans
            ((hSym ▸ h2).trans hClose.le)
        have hUp := (Bounds.Square.signed_bounds_of_sq_le_sq halfDPos.le hDist).2
        rw [hxEq]
        change halfD ≤ y.re - (ym - δ)
        have hSub := sub_le_sub_left_direct hUp δ
        have eL : δ - halfD = halfD := sub_half_eq_half δ
        have eR : δ - (ym - y.re) = y.re - (ym - δ) := by ring1
        rwa [eL, eR] at hSub }
  exact (bLtVProj.replaceSecond vEq.symm).2.val

/-- Strictly nudge `u` right by `a > u`, preserving `P(u) < t`. -/
private def nudge_right_lt
    (P : CoordinatePolynomial) {u t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (boxSpan : Bounds) (L : Rational) (LNonneg : 0 ≤ L)
    (hLip : ∀ x y : Rational, boxSpan.Contains x → boxSpan.Contains y →
      (P.eval x - P.eval y) ^ 2 ≤ L * (x - y) ^ 2)
    (δMax : Rational) (δMaxPos : 0 < δMax)
    (hSamplesIn : ∀ k : Nat, ∀ d : Rational, 0 < d → d ≤ δMax →
      boxSpan.Contains ((RealProjection.source u).sample k).re ∧
      boxSpan.Contains (((RealProjection.source u).sample k).re + d))
    (minIndex : Nat)
    (ltU : RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) t) :
    Σ (k : Nat) (a : Rational),
      PLift (minIndex ≤ k ∧ a - ((RealProjection.source u).sample k).re ≤ δMax) ×
      RealOrder.Strict u (Coherence.exact (realPoint a)) ×
      RealOrder.Strict (Coherence.exact (realPoint (P.eval a))) t := by
  let srcU := RealProjection.source u
  let ltUP := (ltU.replaceFirst (RealSamples.output_equivalent P u uReal)).2.val
  let halfG := ltUP.gap / 2
  have halfGPos : 0 < halfG := div_pos_direct ltUP.positive (by decide)
  have L1Pos : 0 < L + 1 := add_pos_of_nonneg_of_pos_direct LNonneg (by decide)
  let δ := min δMax (halfG / (L + 1))
  have δPos : 0 < δ := Basic.lt_min δMaxPos (div_pos_direct halfGPos L1Pos)
  have δLeMax : δ ≤ δMax := Basic.min_le_left _ _
  have δLeStep : δ ≤ halfG / (L + 1) := Basic.min_le_right _ _
  have halfDSqPos : 0 < (δ / 2) ^ 2 := pow_pos_direct (div_pos_direct δPos (by decide)) 2
  let startIdx := minIndex + (show Nat from ltUP.firstState)
  let k := startIdx + (Nat.log2 (Rounding.Floor.ceilNat (srcU.errorScale / ((δ / 2) ^ 2))) + 1)
  have hkMin : minIndex ≤ k := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hkSign : (show Nat from ltUP.firstState) ≤ k := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hCloseK : quarterRadius srcU.errorScale k < (δ / 2) ^ 2 :=
    Search.terminal_quarterRadius_lt srcU.errorScale_nonneg halfDSqPos startIdx
  let xk := (srcU.sample k).re
  let a := xk + δ
  have hDiffEq : a - xk = δ := by ring1
  let uLtA := strict_nudge_right uReal k δ δPos hCloseK
  let paLtT : RealOrder.Strict (Coherence.exact (realPoint (P.eval a))) t :=
    { firstState := ()
      firstPersists := fun hv => hv
      secondState := ltUP.secondState
      secondPersists := ltUP.secondPersists
      gap := halfG
      positive := halfGPos
      lower := fun {x y} hx hy => by
        have hxEq : x = realPoint (P.eval a) := hx
        have hIn := hSamplesIn k δ δPos δLeMax
        have hLipA : (P.eval a - P.eval xk) ^ 2 ≤ halfG ^ 2 := by
          have h1 := hLip a xk hIn.2 hIn.1
          rw [hDiffEq] at h1
          have h2 := mul_le_mul_of_nonneg_left_direct (pow_le_pow_direct δPos.le δLeStep 2) LNonneg
          exact h1.trans (h2.trans (lipschitz_step_sq LNonneg))
        have hDiffUp := (Bounds.Square.signed_bounds_of_sq_le_sq halfGPos.le hLipA).2
        have hOutPoss : (RealSamples.output P u).name.process.Possible ltUP.firstState
            (CoordinateTaylor.ofCoordinate (P.eval xk)) :=
          ⟨k, hkSign, (RealSamples.output_sample P u k).symm⟩
        have hGap := ltUP.lower hOutPoss hy
        have hRe : (CoordinateTaylor.ofCoordinate (P.eval xk)).re = P.eval xk := rfl
        rw [hRe] at hGap
        rw [hxEq]
        change halfG ≤ y.re - P.eval a
        have hSub := sub_le_sub_direct hGap hDiffUp
        have eL : ltUP.gap - halfG = halfG := sub_half_eq_half ltUP.gap
        have eR : (y.re - P.eval xk) - (P.eval a - P.eval xk) = y.re - P.eval a := by ring1
        rwa [eL, eR] at hSub }
  exact ⟨k, a, ⟨hkMin, hDiffEq.le.trans δLeMax⟩, uLtA, paLtT⟩

/-- Strictly nudge `u` right by `a > u`, preserving `t < P(u)`. -/
private def nudge_right_gt
    (P : CoordinatePolynomial) {u t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (boxSpan : Bounds) (L : Rational) (LNonneg : 0 ≤ L)
    (hLip : ∀ x y : Rational, boxSpan.Contains x → boxSpan.Contains y →
      (P.eval x - P.eval y) ^ 2 ≤ L * (x - y) ^ 2)
    (δMax : Rational) (δMaxPos : 0 < δMax)
    (hSamplesIn : ∀ k : Nat, ∀ d : Rational, 0 < d → d ≤ δMax →
      boxSpan.Contains ((RealProjection.source u).sample k).re ∧
      boxSpan.Contains (((RealProjection.source u).sample k).re + d))
    (minIndex : Nat)
    (gtU : RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) u)) :
    Σ (k : Nat) (a : Rational),
      PLift (minIndex ≤ k ∧ a - ((RealProjection.source u).sample k).re ≤ δMax) ×
      RealOrder.Strict u (Coherence.exact (realPoint a)) ×
      RealOrder.Strict t (Coherence.exact (realPoint (P.eval a))) := by
  let srcU := RealProjection.source u
  let gtUP := (gtU.replaceSecond (RealSamples.output_equivalent P u uReal)).2.val
  let halfG := gtUP.gap / 2
  have halfGPos : 0 < halfG := div_pos_direct gtUP.positive (by decide)
  have L1Pos : 0 < L + 1 := add_pos_of_nonneg_of_pos_direct LNonneg (by decide)
  let δ := min δMax (halfG / (L + 1))
  have δPos : 0 < δ := Basic.lt_min δMaxPos (div_pos_direct halfGPos L1Pos)
  have δLeMax : δ ≤ δMax := Basic.min_le_left _ _
  have δLeStep : δ ≤ halfG / (L + 1) := Basic.min_le_right _ _
  have halfDSqPos : 0 < (δ / 2) ^ 2 := pow_pos_direct (div_pos_direct δPos (by decide)) 2
  let startIdx := minIndex + (show Nat from gtUP.secondState)
  let k := startIdx + (Nat.log2 (Rounding.Floor.ceilNat (srcU.errorScale / ((δ / 2) ^ 2))) + 1)
  have hkMin : minIndex ≤ k := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hkSign : (show Nat from gtUP.secondState) ≤ k := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hCloseK : quarterRadius srcU.errorScale k < (δ / 2) ^ 2 :=
    Search.terminal_quarterRadius_lt srcU.errorScale_nonneg halfDSqPos startIdx
  let xk := (srcU.sample k).re
  let a := xk + δ
  have hDiffEq : a - xk = δ := by ring1
  let uLtA := strict_nudge_right uReal k δ δPos hCloseK
  let tLtPA : RealOrder.Strict t (Coherence.exact (realPoint (P.eval a))) :=
    { firstState := gtUP.firstState
      firstPersists := gtUP.firstPersists
      secondState := ()
      secondPersists := fun hv => hv
      gap := halfG
      positive := halfGPos
      lower := fun {x y} hx hy => by
        have hyEq : y = realPoint (P.eval a) := hy
        have hIn := hSamplesIn k δ δPos δLeMax
        have hLipA : (P.eval xk - P.eval a) ^ 2 ≤ halfG ^ 2 := by
          have h1 := hLip xk a hIn.1 hIn.2
          have eDiff : (xk - a) ^ 2 = δ ^ 2 := by dsimp only [a]; ring1
          rw [eDiff] at h1
          have h2 := mul_le_mul_of_nonneg_left_direct (pow_le_pow_direct δPos.le δLeStep 2) LNonneg
          exact h1.trans (h2.trans (lipschitz_step_sq LNonneg))
        have hDiffUp := (Bounds.Square.signed_bounds_of_sq_le_sq halfGPos.le hLipA).2
        have hOutPoss : (RealSamples.output P u).name.process.Possible gtUP.secondState
            (CoordinateTaylor.ofCoordinate (P.eval xk)) :=
          ⟨k, hkSign, (RealSamples.output_sample P u k).symm⟩
        have hGap := gtUP.lower hx hOutPoss
        have hRe : (CoordinateTaylor.ofCoordinate (P.eval xk)).re = P.eval xk := rfl
        rw [hRe] at hGap
        rw [hyEq]
        change halfG ≤ P.eval a - x.re
        have hSub := sub_le_sub_direct hGap hDiffUp
        have eL : gtUP.gap - halfG = halfG := sub_half_eq_half gtUP.gap
        have eR : (P.eval xk - x.re) - (P.eval xk - P.eval a) = P.eval a - x.re := by ring1
        rwa [eL, eR] at hSub }
  exact ⟨k, a, ⟨hkMin, hDiffEq.le.trans δLeMax⟩, uLtA, tLtPA⟩

/-- Strictly nudge `v` left by `b < v`, preserving `t < P(v)`. -/
private def nudge_left_gt
    (P : CoordinatePolynomial) {v t : CoherentNamed}
    (vReal : NamedEquivalent v.name v.conj.name)
    (boxSpan : Bounds) (L : Rational) (LNonneg : 0 ≤ L)
    (hLip : ∀ x y : Rational, boxSpan.Contains x → boxSpan.Contains y →
      (P.eval x - P.eval y) ^ 2 ≤ L * (x - y) ^ 2)
    (δMax : Rational) (δMaxPos : 0 < δMax)
    (hSamplesIn : ∀ m : Nat, ∀ d : Rational, 0 < d → d ≤ δMax →
      boxSpan.Contains ((RealProjection.source v).sample m).re ∧
      boxSpan.Contains (((RealProjection.source v).sample m).re - d))
    (minIndex : Nat)
    (gtV : RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) v)) :
    Σ (m : Nat) (b : Rational),
      PLift (minIndex ≤ m ∧ ((RealProjection.source v).sample m).re - b ≤ δMax) ×
      RealOrder.Strict (Coherence.exact (realPoint b)) v ×
      RealOrder.Strict t (Coherence.exact (realPoint (P.eval b))) := by
  let srcV := RealProjection.source v
  let gtVP := (gtV.replaceSecond (RealSamples.output_equivalent P v vReal)).2.val
  let halfG := gtVP.gap / 2
  have halfGPos : 0 < halfG := div_pos_direct gtVP.positive (by decide)
  have L1Pos : 0 < L + 1 := add_pos_of_nonneg_of_pos_direct LNonneg (by decide)
  let δ := min δMax (halfG / (L + 1))
  have δPos : 0 < δ := Basic.lt_min δMaxPos (div_pos_direct halfGPos L1Pos)
  have δLeMax : δ ≤ δMax := Basic.min_le_left _ _
  have δLeStep : δ ≤ halfG / (L + 1) := Basic.min_le_right _ _
  have halfDSqPos : 0 < (δ / 2) ^ 2 := pow_pos_direct (div_pos_direct δPos (by decide)) 2
  let startIdx := minIndex + (show Nat from gtVP.secondState)
  let m := startIdx + (Nat.log2 (Rounding.Floor.ceilNat (srcV.errorScale / ((δ / 2) ^ 2))) + 1)
  have hmMin : minIndex ≤ m := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hmSign : (show Nat from gtVP.secondState) ≤ m := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hCloseM : quarterRadius srcV.errorScale m < (δ / 2) ^ 2 :=
    Search.terminal_quarterRadius_lt srcV.errorScale_nonneg halfDSqPos startIdx
  let ym := (srcV.sample m).re
  let b := ym - δ
  have hDiffEq : ym - b = δ := by ring1
  let bLtV := strict_nudge_left vReal m δ δPos hCloseM
  let tLtPB : RealOrder.Strict t (Coherence.exact (realPoint (P.eval b))) :=
    { firstState := gtVP.firstState
      firstPersists := gtVP.firstPersists
      secondState := ()
      secondPersists := fun hv => hv
      gap := halfG
      positive := halfGPos
      lower := fun {x y} hx hy => by
        have hyEq : y = realPoint (P.eval b) := hy
        have hIn := hSamplesIn m δ δPos δLeMax
        have hLipB : (P.eval ym - P.eval b) ^ 2 ≤ halfG ^ 2 := by
          have h1 := hLip ym b hIn.1 hIn.2
          rw [hDiffEq] at h1
          have h2 := mul_le_mul_of_nonneg_left_direct (pow_le_pow_direct δPos.le δLeStep 2) LNonneg
          exact h1.trans (h2.trans (lipschitz_step_sq LNonneg))
        have hDiffUp := (Bounds.Square.signed_bounds_of_sq_le_sq halfGPos.le hLipB).2
        have hOutPoss : (RealSamples.output P v).name.process.Possible gtVP.secondState
            (CoordinateTaylor.ofCoordinate (P.eval ym)) :=
          ⟨m, hmSign, (RealSamples.output_sample P v m).symm⟩
        have hGap := gtVP.lower hx hOutPoss
        have hRe : (CoordinateTaylor.ofCoordinate (P.eval ym)).re = P.eval ym := rfl
        rw [hRe] at hGap
        rw [hyEq]
        change halfG ≤ P.eval b - x.re
        have hSub := sub_le_sub_direct hGap hDiffUp
        have eL : gtVP.gap - halfG = halfG := sub_half_eq_half gtVP.gap
        have eR : (P.eval ym - x.re) - (P.eval ym - P.eval b) = P.eval b - x.re := by ring1
        rwa [eL, eR] at hSub }
  exact ⟨m, b, ⟨hmMin, hDiffEq.le.trans δLeMax⟩, bLtV, tLtPB⟩

/-- Strictly nudge `v` left by `b < v`, preserving `P(v) < t`. -/
private def nudge_left_lt
    (P : CoordinatePolynomial) {v t : CoherentNamed}
    (vReal : NamedEquivalent v.name v.conj.name)
    (boxSpan : Bounds) (L : Rational) (LNonneg : 0 ≤ L)
    (hLip : ∀ x y : Rational, boxSpan.Contains x → boxSpan.Contains y →
      (P.eval x - P.eval y) ^ 2 ≤ L * (x - y) ^ 2)
    (δMax : Rational) (δMaxPos : 0 < δMax)
    (hSamplesIn : ∀ m : Nat, ∀ d : Rational, 0 < d → d ≤ δMax →
      boxSpan.Contains ((RealProjection.source v).sample m).re ∧
      boxSpan.Contains (((RealProjection.source v).sample m).re - d))
    (minIndex : Nat)
    (ltV : RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) t) :
    Σ (m : Nat) (b : Rational),
      PLift (minIndex ≤ m ∧ ((RealProjection.source v).sample m).re - b ≤ δMax) ×
      RealOrder.Strict (Coherence.exact (realPoint b)) v ×
      RealOrder.Strict (Coherence.exact (realPoint (P.eval b))) t := by
  let srcV := RealProjection.source v
  let ltVP := (ltV.replaceFirst (RealSamples.output_equivalent P v vReal)).2.val
  let halfG := ltVP.gap / 2
  have halfGPos : 0 < halfG := div_pos_direct ltVP.positive (by decide)
  have L1Pos : 0 < L + 1 := add_pos_of_nonneg_of_pos_direct LNonneg (by decide)
  let δ := min δMax (halfG / (L + 1))
  have δPos : 0 < δ := Basic.lt_min δMaxPos (div_pos_direct halfGPos L1Pos)
  have δLeMax : δ ≤ δMax := Basic.min_le_left _ _
  have δLeStep : δ ≤ halfG / (L + 1) := Basic.min_le_right _ _
  have halfDSqPos : 0 < (δ / 2) ^ 2 := pow_pos_direct (div_pos_direct δPos (by decide)) 2
  let startIdx := minIndex + (show Nat from ltVP.firstState)
  let m := startIdx + (Nat.log2 (Rounding.Floor.ceilNat (srcV.errorScale / ((δ / 2) ^ 2))) + 1)
  have hmMin : minIndex ≤ m := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hmSign : (show Nat from ltVP.firstState) ≤ m := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hCloseM : quarterRadius srcV.errorScale m < (δ / 2) ^ 2 :=
    Search.terminal_quarterRadius_lt srcV.errorScale_nonneg halfDSqPos startIdx
  let ym := (srcV.sample m).re
  let b := ym - δ
  have hDiffEq : ym - b = δ := by ring1
  let bLtV := strict_nudge_left vReal m δ δPos hCloseM
  let pbLtT : RealOrder.Strict (Coherence.exact (realPoint (P.eval b))) t :=
    { firstState := ()
      firstPersists := fun hv => hv
      secondState := ltVP.secondState
      secondPersists := ltVP.secondPersists
      gap := halfG
      positive := halfGPos
      lower := fun {x y} hx hy => by
        have hxEq : x = realPoint (P.eval b) := hx
        have hIn := hSamplesIn m δ δPos δLeMax
        have hLipB : (P.eval b - P.eval ym) ^ 2 ≤ halfG ^ 2 := by
          have h1 := hLip b ym hIn.2 hIn.1
          have eDiff : (b - ym) ^ 2 = δ ^ 2 := by dsimp only [b]; ring1
          rw [eDiff] at h1
          have h2 := mul_le_mul_of_nonneg_left_direct (pow_le_pow_direct δPos.le δLeStep 2) LNonneg
          exact h1.trans (h2.trans (lipschitz_step_sq LNonneg))
        have hDiffUp := (Bounds.Square.signed_bounds_of_sq_le_sq halfGPos.le hLipB).2
        have hOutPoss : (RealSamples.output P v).name.process.Possible ltVP.firstState
            (CoordinateTaylor.ofCoordinate (P.eval ym)) :=
          ⟨m, hmSign, (RealSamples.output_sample P v m).symm⟩
        have hGap := ltVP.lower hOutPoss hy
        have hRe : (CoordinateTaylor.ofCoordinate (P.eval ym)).re = P.eval ym := rfl
        rw [hRe] at hGap
        rw [hxEq]
        change halfG ≤ y.re - P.eval b
        have hSub := sub_le_sub_direct hGap hDiffUp
        have eL : ltVP.gap - halfG = halfG := sub_half_eq_half ltVP.gap
        have eR : (y.re - P.eval ym) - (P.eval b - P.eval ym) = y.re - P.eval b := by ring1
        rwa [eL, eR] at hSub }
  exact ⟨m, b, ⟨hmMin, hDiffEq.le.trans δLeMax⟩, bLtV, pbLtT⟩

/-- Opposite strict endpoint signs of `P - t` across a rational interval `span`. -/
private abbrev SignPair (P : CoordinatePolynomial) (t : CoherentNamed) (span : Bounds) : Type :=
  (RealOrder.Strict (Coherence.exact (realPoint (P.eval span.lower))) t ×
   RealOrder.Strict t (Coherence.exact (realPoint (P.eval span.upper)))) ⊕
  (RealOrder.Strict t (Coherence.exact (realPoint (P.eval span.lower))) ×
   RealOrder.Strict (Coherence.exact (realPoint (P.eval span.upper))) t)

/-- Construct a strict interior rational bracket `[a, b] ⊂ (u, v)` preserving opposite signs of `P - t`. -/
private def findInnerBracket
    (P : CoordinatePolynomial) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (uv : RealOrder.Strict u v)
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) t ×
              RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) t)) :
    Σ (span : Bounds),
      RealOrder.Strict u (Coherence.exact (realPoint span.lower)) ×
      RealOrder.Strict (Coherence.exact (realPoint span.upper)) v ×
      SignPair P t span := by
  let srcU := RealProjection.source u
  let srcV := RealProjection.source v
  let uProj := CoherentNamed.ofApproximation srcU.toApproximation
  let vProj := CoherentNamed.ofApproximation srcV.toApproximation
  let uEq : NamedEquivalent u.name uProj.name := RealProjection.equivalent u uReal
  let vEq : NamedEquivalent v.name vProj.name := RealProjection.equivalent v vReal
  let uv1 : RealOrder.Strict uProj v := (uv.replaceFirst uEq).2.val
  let uvP : RealOrder.Strict uProj vProj := (uv1.replaceSecond vEq).2.val
  let δMax := uvP.gap / 4
  have δMaxPos : 0 < δMax := div_pos_direct uvP.positive (by decide)
  let R := srcU.centerBound + srcV.centerBound + δMax + 2
  have RPos : 0 < R :=
    add_pos_of_nonneg_of_pos_direct
      (add_nonneg_rat (add_nonneg_rat srcU.centerBound_nonneg srcV.centerBound_nonneg) δMaxPos.le)
      (by decide)
  have hNegRLeR : -R ≤ R := by
    have h := neg_lt_neg_direct RPos
    have e0 : -(0 : Rational) = 0 := by decide
    rw [e0] at h
    exact h.le.trans RPos.le
  let boxSpan : Bounds := ⟨-R, R, hNegRLeR⟩
  let L := denseEvalSqLipschitzBound P boxSpan
  have LNonneg : 0 ≤ L := (denseHornerSqBounds_nonneg P boxSpan).2
  have hLip : ∀ x y : Rational, boxSpan.Contains x → boxSpan.Contains y →
      (P.eval x - P.eval y) ^ 2 ≤ L * (x - y) ^ 2 :=
    fun x y hx hy => eval_sub_sq_le P boxSpan hx hy
  have hUSamples : ∀ k : Nat, ∀ d : Rational, 0 < d → d ≤ δMax →
      boxSpan.Contains (srcU.sample k).re ∧ boxSpan.Contains ((srcU.sample k).re + d) := by
    intro k d dPos hd
    have hB : ((srcU.sample k).re) ^ 2 ≤ srcU.centerBound :=
      (re_sq_le_normSq (srcU.sample k)).trans (srcU.sample_bounded k)
    have hAbs := abs_le_sq_add_one (srcU.sample k).re
    have hHi0 : (srcU.sample k).re ≤ srcU.centerBound + 1 := hAbs.2.trans (add_le_add_right_direct hB 1)
    have hLo0 : -(srcU.centerBound + 1) ≤ (srcU.sample k).re :=
      (neg_le_neg_direct (add_le_add_right_direct hB 1)).trans hAbs.1
    have hMargin : 0 ≤ srcV.centerBound + δMax + 1 :=
      add_nonneg_rat (add_nonneg_rat srcV.centerBound_nonneg δMaxPos.le) (by decide)
    have hMargin2 : 0 ≤ srcV.centerBound + 1 := add_nonneg_rat srcV.centerBound_nonneg (by decide)
    have hLo : -R ≤ (srcU.sample k).re := by
      have h1 : srcU.centerBound + 1 ≤ R := by
        have h := add_le_add_left_rat hMargin (srcU.centerBound + 1)
        have eL : srcU.centerBound + 1 + 0 = srcU.centerBound + 1 := by ring1
        have eR : srcU.centerBound + 1 + (srcV.centerBound + δMax + 1) = R := by dsimp only [R]; ring1
        rwa [eL, eR] at h
      exact (neg_le_neg_direct h1).trans hLo0
    have hHi : (srcU.sample k).re + d ≤ R := by
      have h1 := add_le_add_direct hHi0 hd
      have h2 := add_le_add_left_rat hMargin2 (srcU.centerBound + 1 + δMax)
      have eL : srcU.centerBound + 1 + δMax + 0 = srcU.centerBound + 1 + δMax := by ring1
      have eR : srcU.centerBound + 1 + δMax + (srcV.centerBound + 1) = R := by dsimp only [R]; ring1
      exact h1.trans (eL ▸ eR ▸ h2)
    have hXKleD : (srcU.sample k).re ≤ (srcU.sample k).re + d := by
      have h := add_le_add_left_rat dPos.le (srcU.sample k).re
      have e : (srcU.sample k).re + 0 = (srcU.sample k).re := by ring1
      rwa [e] at h
    exact ⟨⟨hLo, hXKleD.trans hHi⟩, ⟨hLo.trans hXKleD, hHi⟩⟩
  have hVSamples : ∀ m : Nat, ∀ d : Rational, 0 < d → d ≤ δMax →
      boxSpan.Contains (srcV.sample m).re ∧ boxSpan.Contains ((srcV.sample m).re - d) := by
    intro m d dPos hd
    have hB : ((srcV.sample m).re) ^ 2 ≤ srcV.centerBound :=
      (re_sq_le_normSq (srcV.sample m)).trans (srcV.sample_bounded m)
    have hAbs := abs_le_sq_add_one (srcV.sample m).re
    have hHi0 : (srcV.sample m).re ≤ srcV.centerBound + 1 := hAbs.2.trans (add_le_add_right_direct hB 1)
    have hLo0 : -(srcV.centerBound + 1) ≤ (srcV.sample m).re :=
      (neg_le_neg_direct (add_le_add_right_direct hB 1)).trans hAbs.1
    have hMargin : 0 ≤ srcU.centerBound + δMax + 1 :=
      add_nonneg_rat (add_nonneg_rat srcU.centerBound_nonneg δMaxPos.le) (by decide)
    have hMargin2 : 0 ≤ srcU.centerBound + 1 := add_nonneg_rat srcU.centerBound_nonneg (by decide)
    have hHi : (srcV.sample m).re ≤ R := by
      have h1 : srcV.centerBound + 1 ≤ R := by
        have h := add_le_add_left_rat hMargin (srcV.centerBound + 1)
        have eL : srcV.centerBound + 1 + 0 = srcV.centerBound + 1 := by ring1
        have eR : srcV.centerBound + 1 + (srcU.centerBound + δMax + 1) = R := by dsimp only [R]; ring1
        rwa [eL, eR] at h
      exact hHi0.trans h1
    have hLo : -R ≤ (srcV.sample m).re - d := by
      have h1 := sub_le_sub_direct hLo0 hd
      have h2 := add_le_add_left_rat hMargin2 (srcV.centerBound + 1 + δMax)
      have eL : srcV.centerBound + 1 + δMax + 0 = srcV.centerBound + 1 + δMax := by ring1
      have eR : srcV.centerBound + 1 + δMax + (srcU.centerBound + 1) = R := by dsimp only [R]; ring1
      have hR : srcV.centerBound + 1 + δMax ≤ R := eL ▸ eR ▸ h2
      have hNeg := neg_le_neg_direct hR
      have eN : -(srcV.centerBound + 1 + δMax) = -(srcV.centerBound + 1) - δMax := by ring1
      exact (eN ▸ hNeg).trans h1
    have hSubLe : (srcV.sample m).re - d ≤ (srcV.sample m).re := by
      have h := sub_le_sub_left_direct dPos.le (srcV.sample m).re
      have e : (srcV.sample m).re - 0 = (srcV.sample m).re := by ring1
      rwa [e] at h
    exact ⟨⟨hLo.trans hSubLe, hHi⟩, ⟨hLo, hSubLe.trans hHi⟩⟩
  have orderAB : ∀ (k m : Nat) (a b : Rational),
      (show Nat from uvP.firstState) ≤ k → (show Nat from uvP.secondState) ≤ m →
      a - (srcU.sample k).re ≤ δMax → (srcV.sample m).re - b ≤ δMax → a ≤ b := by
    intro k m a b hk hm ha hb
    have hGap := uvP.lower (approx_possible srcU uvP.firstState k hk) (approx_possible srcV uvP.secondState m hm)
    have hSum := add_le_add_direct ha hb
    have hTwo : δMax + δMax ≤ uvP.gap := by
      dsimp only [δMax]
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hHalf : (0 : Rational) ≤ uvP.gap * (2 : Rational)⁻¹ :=
        mul_nonneg_direct uvP.positive.le (by decide)
      have hAdd := add_le_add_left_rat hHalf (uvP.gap * (4 : Rational)⁻¹ + uvP.gap * (4 : Rational)⁻¹)
      have eL : uvP.gap * (4 : Rational)⁻¹ + uvP.gap * (4 : Rational)⁻¹ + 0 =
          uvP.gap * (4 : Rational)⁻¹ + uvP.gap * (4 : Rational)⁻¹ := by ring1
      have eR : uvP.gap * (4 : Rational)⁻¹ + uvP.gap * (4 : Rational)⁻¹ + uvP.gap * (2 : Rational)⁻¹ =
          uvP.gap := by
        have hC : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
        calc uvP.gap * (4 : Rational)⁻¹ + uvP.gap * (4 : Rational)⁻¹ + uvP.gap * (2 : Rational)⁻¹
            = uvP.gap * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
          _ = uvP.gap * 1 := by rw [hC]
          _ = uvP.gap := by ring1
      rwa [eL, eR] at hAdd
    have hLe : (a - (srcU.sample k).re) + ((srcV.sample m).re - b) ≤
        (srcV.sample m).re - (srcU.sample k).re := hSum.trans (hTwo.trans hGap)
    have hSub := sub_nonneg_rat hLe
    have e : ((srcV.sample m).re - (srcU.sample k).re) -
        ((a - (srcU.sample k).re) + ((srcV.sample m).re - b)) = b - a := by ring1
    exact le_of_sub_nonneg_direct (e ▸ hSub)
  match signs with
  | .inl ⟨ltU, gtV⟩ =>
    let ⟨k, a, ⟨hk, ha⟩, uLtA, paLtT⟩ :=
      nudge_right_lt P uReal boxSpan L LNonneg hLip δMax δMaxPos hUSamples uvP.firstState ltU
    let ⟨m, b, ⟨hm, hb⟩, bLtV, tLtPB⟩ :=
      nudge_left_gt P vReal boxSpan L LNonneg hLip δMax δMaxPos hVSamples uvP.secondState gtV
    exact ⟨⟨a, b, orderAB k m a b hk hm ha hb⟩, uLtA, bLtV, .inl ⟨paLtT, tLtPB⟩⟩
  | .inr ⟨gtU, ltV⟩ =>
    let ⟨k, a, ⟨hk, ha⟩, uLtA, tLtPA⟩ :=
      nudge_right_gt P uReal boxSpan L LNonneg hLip δMax δMaxPos hUSamples uvP.firstState gtU
    let ⟨m, b, ⟨hm, hb⟩, bLtV, pbLtT⟩ :=
      nudge_left_lt P vReal boxSpan L LNonneg hLip δMax δMaxPos hVSamples uvP.secondState ltV
    exact ⟨⟨a, b, orderAB k m a b hk hm ha hb⟩, uLtA, bLtV, .inr ⟨tLtPA, pbLtT⟩⟩

set_option genInjectivity false in
/-- State of pure-rational bisection for `P(x) = t` on a closed rational interval `span`. -/
private inductive BisectState (P : CoordinatePolynomial) (t : CoherentNamed) (span : Bounds) : Type 2 where
  | hit (q : Rational) (inSpan : span.Contains q)
      (eqT : NamedEquivalent (Coherence.exact (realPoint (P.eval q))).name t.name) :
      BisectState P t span
  | bracket (sub : Bounds) (refines : sub.Refines span) (signs : SignPair P t sub) :
      BisectState P t span

/-- Read the current rational approximation point from a `BisectState`. -/
private def BisectState.point {P : CoordinatePolynomial} {t : CoherentNamed} {span : Bounds} :
    BisectState P t span → Rational
  | .hit q _ _ => q
  | .bracket sub _ _ => sub.lower

/-- Every `BisectState` point lies in `span`. -/
private theorem BisectState.point_in {P : CoordinatePolynomial} {t : CoherentNamed} {span : Bounds} :
    (st : BisectState P t span) → span.Contains st.point
  | .hit _ inSpan _ => inSpan
  | .bracket sub refines _ => ⟨refines.1, sub.valid.trans refines.2⟩

/-- Perform one pure-rational bisection step using exact algebraic order comparison `Sidecar.compareOrder`. -/
private def bisectStep (P : CoordinatePolynomial) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {span : Bounds} :
    BisectState P t span → BisectState P t span
  | .hit q inSpan eqT => .hit q inSpan eqT
  | .bracket sub refines signs =>
    let mid := midpoint sub
    have midLo : sub.lower ≤ mid := lower_le_midpoint sub
    have midHi : mid ≤ sub.upper := midpoint_le_upper sub
    have midIn : span.Contains mid := ⟨refines.1.trans midLo, midHi.trans refines.2⟩
    let leftSub : Bounds := leftHalf sub
    let rightSub : Bounds := rightHalf sub
    have leftRef : leftSub.Refines span := ⟨refines.1, midHi.trans refines.2⟩
    have rightRef : rightSub.Refines span := ⟨refines.1.trans midLo, refines.2⟩
    let midVal := P.eval mid
    let midOwner := Sidecar.ofRational (RationalSidecar.exact (realPoint midVal))
    match (Sidecar.compareOrder midOwner tOwner (exactReal midVal) tReal).order with
    | .inl eqT => .hit mid midIn eqT
    | .inr (.inl ltMid) =>
      match signs with
      | .inl ⟨_, gtHi⟩ => .bracket rightSub rightRef (.inl ⟨ltMid, gtHi⟩)
      | .inr ⟨gtLo, _⟩ => .bracket leftSub leftRef (.inr ⟨gtLo, ltMid⟩)
    | .inr (.inr gtMid) =>
      match signs with
      | .inl ⟨ltLo, _⟩ => .bracket leftSub leftRef (.inl ⟨ltLo, gtMid⟩)
      | .inr ⟨_, ltHi⟩ => .bracket rightSub rightRef (.inr ⟨gtMid, ltHi⟩)

/-- Iterate `bisectStep` `k` times from an initial `BisectState`. -/
private def bisectIter (P : CoordinatePolynomial) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {span : Bounds}
    (init : BisectState P t span) : Nat → BisectState P t span
  | 0 => init
  | k + 1 => bisectStep P tOwner tReal (bisectIter P tOwner tReal init k)

/-- One `bisectStep` refines any active `.bracket` interval and halves its width. -/
private theorem bisectStep_contains_next (P : CoordinatePolynomial) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {span : Bounds}
    (sub : Bounds) (refines : sub.Refines span) (signs : SignPair P t sub) :
    match bisectStep P tOwner tReal (.bracket sub refines signs) with
    | .hit q _ _ => sub.Contains q
    | .bracket sub' _ _ => sub'.Refines sub ∧ sub'.upper - sub'.lower = (sub.upper - sub.lower) / 2 := by
  dsimp only [bisectStep]
  cases hCmp : (Sidecar.compareOrder
      (Sidecar.ofRational (RationalSidecar.exact (realPoint (P.eval (midpoint sub)))))
      tOwner (exactReal (P.eval (midpoint sub))) tReal).order with
  | inl eqT =>
    exact ⟨lower_le_midpoint sub, midpoint_le_upper sub⟩
  | inr ord =>
    cases ord with
    | inl ltMid =>
      cases signs with
      | inl s =>
        exact ⟨⟨lower_le_midpoint sub, le_rfl⟩, rightHalf_width sub⟩
      | inr s =>
        exact ⟨⟨le_rfl, midpoint_le_upper sub⟩, leftHalf_width sub⟩
    | inr gtMid =>
      cases signs with
      | inl s =>
        exact ⟨⟨le_rfl, midpoint_le_upper sub⟩, leftHalf_width sub⟩
      | inr s =>
        exact ⟨⟨lower_le_midpoint sub, le_rfl⟩, rightHalf_width sub⟩

/-- Width of any active `.bracket` at stage `k` equals `(span.upper - span.lower) / 2 ^ k`. -/
private theorem bisectIter_width (P : CoordinatePolynomial) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {span : Bounds}
    (initSigns : SignPair P t span) :
    ∀ k : Nat, match bisectIter P tOwner tReal (.bracket span ⟨le_rfl, le_rfl⟩ initSigns) k with
    | .hit _ _ _ => True
    | .bracket sub _ _ => sub.upper - sub.lower = (span.upper - span.lower) / (2 : Rational) ^ k
  | 0 => by
    dsimp only [bisectIter]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h1 : ((2 : Rational) ^ 0)⁻¹ = 1 := by decide
    rw [h1]; ring1
  | k + 1 => by
    have ih := bisectIter_width P tOwner tReal initSigns k
    dsimp only [bisectIter]
    cases hSt : bisectIter P tOwner tReal (.bracket span ⟨le_rfl, le_rfl⟩ initSigns) k with
    | hit _ _ _ => trivial
    | bracket sub refines signs =>
      rw [hSt] at ih
      have hStep := bisectStep_contains_next P tOwner tReal sub refines signs
      cases hNext : bisectStep P tOwner tReal (.bracket sub refines signs) with
      | hit _ _ _ => trivial
      | bracket sub' _ _ =>
        rw [hNext] at hStep
        dsimp only
        rw [hStep.2, ih, pow_succ, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, inv_two_pow_succ]
        ring1

/-- Every later iterate `k + d` stays frozen at a `.hit` or stays inside the stage-`k` `.bracket` interval. -/
private theorem bisectIter_later_contained (P : CoordinatePolynomial) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {span : Bounds}
    (init : BisectState P t span) (k : Nat) :
    ∀ (d : Nat), match bisectIter P tOwner tReal init k with
    | .hit q inSpan eqT => bisectIter P tOwner tReal init (k + d) = .hit q inSpan eqT
    | .bracket sub _ _ =>
      match bisectIter P tOwner tReal init (k + d) with
      | .hit q _ _ => sub.Contains q
      | .bracket sub' _ _ => sub'.Refines sub
  | 0 => by
    cases hSt : bisectIter P tOwner tReal init k with
    | hit q inSpan eqT => exact rfl
    | bracket sub refines signs => exact ⟨le_rfl, le_rfl⟩
  | d + 1 => by
    have ih := bisectIter_later_contained P tOwner tReal init k d
    have hNextEq : bisectIter P tOwner tReal init (k + (d + 1)) =
        bisectStep P tOwner tReal (bisectIter P tOwner tReal init (k + d)) := rfl
    cases hK : bisectIter P tOwner tReal init k with
    | hit q inSpan eqT =>
      rw [hK] at ih
      rw [hNextEq, ih]
      rfl
    | bracket sub refines signs =>
      rw [hK] at ih
      rw [hNextEq]
      cases hD : bisectIter P tOwner tReal init (k + d) with
      | hit q' inSpan' eqT' =>
        rw [hD] at ih
        exact ih
      | bracket sub' refines' signs' =>
        rw [hD] at ih
        have hStep := bisectStep_contains_next P tOwner tReal sub' refines' signs'
        cases hN : bisectStep P tOwner tReal (.bracket sub' refines' signs') with
        | hit q'' _ _ =>
          rw [hN] at hStep
          exact ⟨ih.1.trans hStep.1, hStep.2.trans ih.2⟩
        | bracket sub'' _ _ =>
          rw [hN] at hStep
          exact ⟨ih.1.trans hStep.1.1, hStep.1.2.trans ih.2⟩

/-- Point-level containment of any `j ≥ k` inside the stage-`k` state. -/
private theorem bisectIter_point_later (P : CoordinatePolynomial) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {span : Bounds}
    (init : BisectState P t span) {k j : Nat} (hKJ : k ≤ j) :
    match bisectIter P tOwner tReal init k with
    | .hit q _ _ => (bisectIter P tOwner tReal init j).point = q
    | .bracket sub _ _ => sub.Contains (bisectIter P tOwner tReal init j).point := by
  have hD : k + (j - k) = j := Nat.add_sub_of_le hKJ
  have hCont := bisectIter_later_contained P tOwner tReal init k (j - k)
  rw [hD] at hCont
  cases hK : bisectIter P tOwner tReal init k with
  | hit q inSpan eqT =>
    rw [hK] at hCont
    rw [hCont]
    rfl
  | bracket sub refines signs =>
    rw [hK] at hCont
    cases hJ : bisectIter P tOwner tReal init j with
    | hit q' _ _ =>
      rw [hJ] at hCont
      exact hCont
    | bracket sub' _ _ =>
      rw [hJ] at hCont
      exact ⟨hCont.1, sub'.valid.trans hCont.2⟩

/-- Geometric approximation sequence of the rational bisection iterates on `span`. -/
private def bisectSource (P : CoordinatePolynomial) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {span : Bounds}
    (initSigns : SignPair P t span) : GeometricApproximation :=
  let init := BisectState.bracket span ⟨le_rfl, le_rfl⟩ initSigns
  { sample := fun k => realPoint (bisectIter P tOwner tReal init k).point
    errorScale := (span.upper - span.lower) ^ 2
    errorScale_nonneg := sq_nonneg_direct _
    later_close := fun {i j} hij => by
      rw [normSq_realPoint_sub, quarterRadius_sq_eq]
      have hLat := bisectIter_point_later P tOwner tReal init hij
      have hW := bisectIter_width P tOwner tReal initSigns i
      cases hI : bisectIter P tOwner tReal init i with
      | hit q inSpan eqT =>
        rw [hI] at hLat
        change ((bisectIter P tOwner tReal init j).point - q) ^ 2 ≤ _
        rw [hLat]
        have e0 : (q - q) ^ 2 = 0 := by ring1
        rw [e0]
        exact sq_nonneg_direct _
      | bracket sub refines signs =>
        rw [hI] at hLat hW
        have hSelf : sub.Contains (BisectState.bracket sub refines signs).point := ⟨le_rfl, sub.valid⟩
        exact (sq_diff_le_width_sq hLat hSelf).trans (le_of_eq (congrArg (fun z => z ^ 2) hW))
    centerBound := span.squareBound
    centerBound_nonneg := span.squareBound_nonneg
    sample_bounded := fun k => by
      rw [Gaussian.RationalEmbedding.normSq_realPoint]
      exact span.sq_le_squareBound (bisectIter P tOwner tReal init k).point_in }

/-- The bisection channel satisfies `Horner.polynomialEval (gaussianPolynomial P) r ≃ t`. -/
private def bisectImageEq (P : CoordinatePolynomial) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {span : Bounds}
    (initSigns : SignPair P t span) :
    let src := bisectSource P tOwner tReal initSigns
    let r := CoherentNamed.ofApproximation src.toApproximation
    NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) r).name t.name := by
  let src := bisectSource P tOwner tReal initSigns
  let r := CoherentNamed.ofApproximation src.toApproximation
  let evalSrc := Evaluation.evaluate (gaussianPolynomial P) src
  let evalAgrees : NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) r).name
      evalSrc.toApproximation.toNamed :=
    CoherentEvaluation.evaluate_agrees (gaussianPolynomial P) r src (NamedEquivalent.refl _)
  let tSrc := RealProjection.source t
  let tProj := CoherentNamed.ofApproximation tSrc.toApproximation
  let tEq : NamedEquivalent t.name tProj.name := RealProjection.equivalent t tReal
  have direct : Equivalent evalSrc.toApproximation tSrc.toApproximation := by
    refine ⟨fun i0 j0 eps epsPos => ?_⟩
    let L := denseEvalSqLipschitzBound P span
    have LNonneg : 0 ≤ L := (denseHornerSqBounds_nonneg P span).2
    let errW := L * (span.upper - span.lower) ^ 2
    have errWNonneg : 0 ≤ errW := mul_nonneg_direct LNonneg (sq_nonneg_direct _)
    let eighth := eps / 8
    have eighthPos : 0 < eighth := div_pos_direct epsPos (by decide)
    let k := i0 + (Nat.log2 (Rounding.Floor.ceilNat (errW / eighth)) + 1)
    have hkGe : i0 ≤ k := Nat.le_add_right _ _
    have hSmall : quarterRadius errW k < eighth :=
      Search.terminal_quarterRadius_lt errWNonneg eighthPos i0
    let init := BisectState.bracket span ⟨le_rfl, le_rfl⟩ initSigns
    cases hK : bisectIter P tOwner tReal init k with
    | hit q inSpan eqT =>
      let eqTSrc : Equivalent (Name.Sampling.approximation (Coherence.exact (realPoint (P.eval q))).name)
          tSrc.toApproximation :=
        Equivalent.trans (eqT.trans tEq) (Equivalent.toNamed_sampling tSrc.toApproximation)
      let cmp := eqTSrc.compare 0 j0 eps epsPos
      refine ⟨k, cmp.rightIndex, hkGe, cmp.right_ge, fun {i j} hi hj => ?_⟩
      have hLat := bisectIter_point_later P tOwner tReal init hi
      rw [hK] at hLat
      have hSampleI : evalSrc.sample i = realPoint (P.eval q) := by
        change (Evaluation.evaluate (gaussianPolynomial P) src).sample i = _
        rw [Evaluation.evaluate_sample]
        change (gaussianPolynomial P).eval (CoordinateTaylor.ofCoordinate
          (bisectIter P tOwner tReal init i).point) = _
        rw [hLat, eval_gaussianPolynomial]
        rfl
      have hClose := cmp.close (Nat.le_refl cmp.leftIndex) hj
      change normSq ((Name.Sampling.approximation (Name.Basic.Named.exact (realPoint (P.eval q)))).sample
        cmp.leftIndex - tSrc.sample j) < eps at hClose
      rw [Sequence.Name.Exact.exactNamedSample (realPoint (P.eval q)) cmp.leftIndex] at hClose
      change normSq (evalSrc.sample i - tSrc.sample j) < eps
      rwa [hSampleI]
    | bracket sub refines signs =>
      have hW := bisectIter_width P tOwner tReal initSigns k
      rw [hK] at hW
      have hWidthLip : L * (sub.upper - sub.lower) ^ 2 < eighth := by
        rw [hW, ← quarterRadius_sq_eq]
        have hEqQ : L * quarterRadius ((span.upper - span.lower) ^ 2) k = quarterRadius errW k := by
          dsimp only [errW]
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
          ring1
        rwa [hEqQ]
      have hEndLip : (P.eval sub.upper - P.eval sub.lower) ^ 2 < eighth :=
        (eval_sub_sq_le P span ⟨refines.1.trans sub.valid, refines.2⟩ ⟨refines.1, sub.valid.trans refines.2⟩).trans_lt
          hWidthLip
      have hSampleIEq : ∀ i, evalSrc.sample i = realPoint (P.eval (bisectIter P tOwner tReal init i).point) := by
        intro i
        change (Evaluation.evaluate (gaussianPolynomial P) src).sample i = _
        rw [Evaluation.evaluate_sample]
        change (gaussianPolynomial P).eval (CoordinateTaylor.ofCoordinate
          (bisectIter P tOwner tReal init i).point) = _
        rw [eval_gaussianPolynomial]; rfl
      have hSampleJEq : ∀ j, tSrc.sample j = realPoint (tSrc.sample j).re := by
        intro j
        apply Gaussian.Basic.ext
        · rfl
        · exact RealProjection.source_sample_im t j
      cases signs with
      | inl s =>
        let loP := (s.1.replaceSecond tEq).2.val
        let hiP := (s.2.replaceFirst tEq).2.val
        let m := j0 + ((show Nat from loP.secondState) + (show Nat from hiP.firstState))
        refine ⟨k, m, hkGe, Nat.le_add_right _ _, fun {i j} hi hj => ?_⟩
        have hjLo : (show Nat from loP.secondState) ≤ j :=
          ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)).trans hj
        have hjHi : (show Nat from hiP.firstState) ≤ j :=
          ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)).trans hj
        have hLoT : P.eval sub.lower ≤ (tSrc.sample j).re := by
          have h := loP.lower (by change _ = _; rfl) (approx_possible tSrc loP.secondState j hjLo)
          change loP.gap ≤ (tSrc.sample j).re - P.eval sub.lower at h
          exact le_of_sub_nonneg_direct (loP.positive.le.trans h)
        have hHiT : (tSrc.sample j).re ≤ P.eval sub.upper := by
          have h := hiP.lower (approx_possible tSrc hiP.firstState j hjHi) (by change _ = _; rfl)
          change hiP.gap ≤ P.eval sub.upper - (tSrc.sample j).re at h
          exact le_of_sub_nonneg_direct (hiP.positive.le.trans h)
        have hLat := bisectIter_point_later P tOwner tReal init hi
        rw [hK] at hLat
        have hXiLip : (P.eval (bisectIter P tOwner tReal init i).point - P.eval sub.lower) ^ 2 < eighth := by
          have h1 := eval_sub_sq_le P span
            ⟨refines.1.trans hLat.1, hLat.2.trans refines.2⟩ ⟨refines.1, sub.valid.trans refines.2⟩
          have h2 := mul_le_mul_of_nonneg_left_direct (sq_diff_le_width_sq hLat ⟨le_rfl, sub.valid⟩) LNonneg
          exact (h1.trans h2).trans_lt hWidthLip
        have hTLip : ((tSrc.sample j).re - P.eval sub.lower) ^ 2 < eighth :=
          (sq_sub_le_width_sq hLoT hHiT).trans_lt hEndLip
        change normSq (evalSrc.sample i - tSrc.sample j) < eps
        rw [hSampleIEq i, hSampleJEq j, normSq_realPoint_sub]
        exact sq_sub_lt_of_two_eighths epsPos hXiLip hTLip
      | inr s =>
        let hiP := (s.1.replaceFirst tEq).2.val
        let loP := (s.2.replaceSecond tEq).2.val
        let m := j0 + ((show Nat from hiP.firstState) + (show Nat from loP.secondState))
        refine ⟨k, m, hkGe, Nat.le_add_right _ _, fun {i j} hi hj => ?_⟩
        have hjHi : (show Nat from hiP.firstState) ≤ j :=
          ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)).trans hj
        have hjLo : (show Nat from loP.secondState) ≤ j :=
          ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)).trans hj
        have hHiT : (tSrc.sample j).re ≤ P.eval sub.lower := by
          have h := hiP.lower (approx_possible tSrc hiP.firstState j hjHi) (by change _ = _; rfl)
          change hiP.gap ≤ P.eval sub.lower - (tSrc.sample j).re at h
          exact le_of_sub_nonneg_direct (hiP.positive.le.trans h)
        have hLoT : P.eval sub.upper ≤ (tSrc.sample j).re := by
          have h := loP.lower (by change _ = _; rfl) (approx_possible tSrc loP.secondState j hjLo)
          change loP.gap ≤ (tSrc.sample j).re - P.eval sub.upper at h
          exact le_of_sub_nonneg_direct (loP.positive.le.trans h)
        have hLat := bisectIter_point_later P tOwner tReal init hi
        rw [hK] at hLat
        have hXiLip : (P.eval (bisectIter P tOwner tReal init i).point - P.eval sub.lower) ^ 2 < eighth := by
          have h1 := eval_sub_sq_le P span
            ⟨refines.1.trans hLat.1, hLat.2.trans refines.2⟩ ⟨refines.1, sub.valid.trans refines.2⟩
          have h2 := mul_le_mul_of_nonneg_left_direct (sq_diff_le_width_sq hLat ⟨le_rfl, sub.valid⟩) LNonneg
          exact (h1.trans h2).trans_lt hWidthLip
        have hTLip : ((tSrc.sample j).re - P.eval sub.lower) ^ 2 < eighth :=
          (sq_sub_le_width_sq_rev hLoT hHiT).trans_lt hEndLip
        change normSq (evalSrc.sample i - tSrc.sample j) < eps
        rw [hSampleIEq i, hSampleJEq j, normSq_realPoint_sub]
        exact sq_sub_lt_of_two_eighths epsPos hXiLip hTLip
  exact evalAgrees.trans (direct.toNamed.trans tEq.symm)

/-- Strict lower separation `u < r` when `u < a` and every sample of `src` has real part `≥ a`. -/
private def strict_left_of_samples {u : CoherentNamed} {a : Rational}
    (uLtA : RealOrder.Strict u (Coherence.exact (realPoint a)))
    (src : GeometricApproximation) (hGe : ∀ k, a ≤ (src.sample k).re) :
    RealOrder.Strict u (CoherentNamed.ofApproximation src.toApproximation) :=
  { firstState := uLtA.firstState
    firstPersists := uLtA.firstPersists
    secondState := (CoherentNamed.ofApproximation src.toApproximation).name.state
    secondPersists := fun hv => hv
    gap := uLtA.gap
    positive := uLtA.positive
    lower := fun {x y} hx hy => by
      obtain ⟨k, _, hyEq⟩ := hy
      have h1 := uLtA.lower hx (by change _ = _; rfl)
      change uLtA.gap ≤ a - x.re at h1
      have h2 : a - x.re ≤ y.re - x.re := sub_le_sub_right_direct (hyEq ▸ hGe k) x.re
      exact h1.trans h2 }

/-- Strict upper separation `r < v` when `b < v` and every sample of `src` has real part `≤ b`. -/
private def strict_right_of_samples {v : CoherentNamed} {b : Rational}
    (bLtV : RealOrder.Strict (Coherence.exact (realPoint b)) v)
    (src : GeometricApproximation) (hLe : ∀ k, (src.sample k).re ≤ b) :
    RealOrder.Strict (CoherentNamed.ofApproximation src.toApproximation) v :=
  { firstState := (CoherentNamed.ofApproximation src.toApproximation).name.state
    firstPersists := fun hv => hv
    secondState := bLtV.secondState
    secondPersists := bLtV.secondPersists
    gap := bLtV.gap
    positive := bLtV.positive
    lower := fun {x y} hx hy => by
      obtain ⟨k, _, hxEq⟩ := hx
      have h1 := bLtV.lower (by change _ = _; rfl) hy
      change bLtV.gap ≤ y.re - b at h1
      have h2 : y.re - b ≤ y.re - x.re := sub_le_sub_left_direct (hxEq ▸ hLe k) y.re
      exact h1.trans h2 }

/-- Equal constant scalar evaluations make coherent Horner outputs equivalent. -/
private def constantHornerEquiv (poly : CoefficientPolynomial) (c : Canonical)
    (same : ∀ z, poly.eval z = (DensePolynomial.constant c).eval z) (u v : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval poly u).name (Horner.polynomialEval poly v).name := by
  let srcU := GeometricApproximation.ofNamed u.name
  let srcV := GeometricApproximation.ofNamed v.name
  let cmpU := CoherentEvaluation.evaluate_of_eval_eq poly (DensePolynomial.constant c) u srcU
    (CoherentEvaluation.named_agrees u) same
  let cmpV := CoherentEvaluation.evaluate_of_eval_eq poly (DensePolynomial.constant c) v srcV
    (CoherentEvaluation.named_agrees v) same
  let constU := CoherentEvaluation.evaluate_constant_agrees c u srcU (CoherentEvaluation.named_agrees u)
  let constV := CoherentEvaluation.evaluate_constant_agrees c v srcV (CoherentEvaluation.named_agrees v)
  exact (cmpU.trans constU).trans (cmpV.trans constV).symm

/-- A strict sign change across `t` separates `P(u)` from `P(v)` and certifies
`0 < (gaussianPolynomial P).natDegree`. -/
private theorem degPos_of_signChange (P : CoordinatePolynomial) {u v t : CoherentNamed}
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) t ×
              RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) t)) :
    0 < (gaussianPolynomial P).natDegree := by
  apply Nat.pos_of_ne_zero
  intro hDegZero
  let poly := gaussianPolynomial P
  have sameOut : NamedEquivalent (Horner.polynomialEval poly u).name (Horner.polynomialEval poly v).name := by
    cases hZ : poly.isZero with
    | true =>
      have hNorm := DensePolynomial.normalize_eq_zero_of_isZero hZ
      exact constantHornerEquiv poly 0 (fun z => by
        calc poly.eval z = poly.normalize.eval z := (DensePolynomial.eval_normalize poly z).symm
          _ = (0 : CoefficientPolynomial).eval z := congrArg (fun q : CoefficientPolynomial => q.eval z) hNorm
          _ = 0 := DensePolynomial.eval_zero z
          _ = (DensePolynomial.constant 0).eval z := (DensePolynomial.eval_constant 0 z).symm) u v
    | false =>
      have hNorm := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hZ hDegZero
      exact constantHornerEquiv poly poly.leadingCoeff (fun z => by
        calc poly.eval z = poly.normalize.eval z := (DensePolynomial.eval_normalize poly z).symm
          _ = (DensePolynomial.constant poly.leadingCoeff).eval z :=
            congrArg (fun q : CoefficientPolynomial => q.eval z) hNorm) u v
  cases signs with
  | inl fwd =>
    exact ((fwd.1.trans fwd.2).replaceSecond sameOut.symm).2.val.false_of_self
  | inr rev =>
    exact ((rev.2.trans rev.1).replaceSecond sameOut).2.val.false_of_self

/-- Normalizing the inner polynomial preserves the degree of `Composition.compose`. -/
private theorem natDegree_compose_normalize_right (outer inner : CoefficientPolynomial) :
    (Composition.compose outer inner).natDegree =
      (Composition.compose outer inner.normalize).natDegree := by
  have hNorm : (Composition.compose outer inner).normalize =
      (Composition.compose outer inner.normalize).normalize :=
    Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _) (fun z => by
        rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
          Composition.eval_compose, Composition.eval_compose, DensePolynomial.eval_normalize])
  calc (Composition.compose outer inner).natDegree
      = (Composition.compose outer inner).normalize.natDegree :=
        (DensePolynomial.natDegree_normalize _).symm
    _ = (Composition.compose outer inner.normalize).normalize.natDegree :=
        congrArg DensePolynomial.natDegree hNorm
    _ = (Composition.compose outer inner.normalize).natDegree :=
        DensePolynomial.natDegree_normalize _

/-- Constructive real polynomial IVT for an algebraic target `t` (`tOwner : Sidecar t`).

Given a rational polynomial `P`, algebraic real target `t`, and real channels `u < v`
with strict opposite signs of `P - t` at `u` and `v`, constructs an operationally real
channel `r` strictly inside `(u, v)` satisfying `P(r) ≃ t` and
`Residual (Composition.compose tOwner.polynomial (gaussianPolynomial P)) r`. -/
def preimageOfTargetSignChange
    (P : CoordinatePolynomial) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name)
    (uv : RealOrder.Strict u v)
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) t ×
              RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) t)) :
    Result (Composition.compose tOwner.polynomial (gaussianPolynomial P)) P u v t := by
  have degP : 0 < (gaussianPolynomial P).natDegree := degPos_of_signChange P signs
  have compDegPos : 0 < (Composition.compose tOwner.polynomial (gaussianPolynomial P)).natDegree := by
    rw [natDegree_compose_normalize_right]
    exact Composition.degree_positive_of_positive tOwner.polynomial (gaussianPolynomial P).normalize
      tOwner.residual.degreePositive
      (by rw [DensePolynomial.natDegree_normalize]; exact degP)
      (DensePolynomial.normalize_normalize _)
  let ⟨span, uLtLo, hiLtV, innerSigns⟩ := findInnerBracket P uReal vReal uv signs
  let src := bisectSource P tOwner tReal innerSigns
  let r := CoherentNamed.ofApproximation src.toApproximation
  let rReal : NamedEquivalent r.name r.conj.name :=
    (CoherentNamed.conj_geometricWith src src (NamedEquivalent.refl _) (fun k => by
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) = -0; decide)).symm
  let uLtR : RealOrder.Strict u r :=
    strict_left_of_samples uLtLo src (fun k =>
      ((bisectIter P tOwner tReal (.bracket span ⟨le_rfl, le_rfl⟩ innerSigns) k).point_in).1)
  let rLtV : RealOrder.Strict r v :=
    strict_right_of_samples hiLtV src (fun k =>
      ((bisectIter P tOwner tReal (.bracket span ⟨le_rfl, le_rfl⟩ innerSigns) k).point_in).2)
  let imageEq : NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) r).name t.name :=
    bisectImageEq P tOwner tReal innerSigns
  let res := composedResidual src (NamedEquivalent.refl _) tOwner.residual imageEq compDegPos
  exact ⟨r, rReal, uLtR, rLtV, imageEq, res⟩

/-- Constructive real polynomial IVT for the zero target `t = 0`, producing a direct
`Residual (gaussianPolynomial P) r` without composing with an outer annihilator. -/
def rootOfSignChange
    (P : CoordinatePolynomial) {u v : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (uv : RealOrder.Strict u v)
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) (Coherence.exact 0) ×
              RealOrder.Strict (Coherence.exact 0) (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict (Coherence.exact 0) (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) (Coherence.exact 0))) :
    Result (gaussianPolynomial P) P u v (Coherence.exact 0) := by
  have degPos : 0 < (gaussianPolynomial P).natDegree := degPos_of_signChange P signs
  let zeroOwner : Sidecar (Coherence.exact 0) := Sidecar.ofRational (RationalSidecar.exact 0)
  let zeroReal : NamedEquivalent (Coherence.exact 0).name (Coherence.exact 0).conj.name := exactReal 0
  let ⟨span, uLtLo, hiLtV, innerSigns⟩ := findInnerBracket P uReal vReal uv signs
  let src := bisectSource P zeroOwner zeroReal innerSigns
  let r := CoherentNamed.ofApproximation src.toApproximation
  let rReal : NamedEquivalent r.name r.conj.name :=
    (CoherentNamed.conj_geometricWith src src (NamedEquivalent.refl _) (fun k => by
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) = -0; decide)).symm
  let uLtR : RealOrder.Strict u r :=
    strict_left_of_samples uLtLo src (fun k =>
      ((bisectIter P zeroOwner zeroReal (.bracket span ⟨le_rfl, le_rfl⟩ innerSigns) k).point_in).1)
  let rLtV : RealOrder.Strict r v :=
    strict_right_of_samples hiLtV src (fun k =>
      ((bisectIter P zeroOwner zeroReal (.bracket span ⟨le_rfl, le_rfl⟩ innerSigns) k).point_in).2)
  let imageEq : NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) r).name (Coherence.exact 0).name :=
    bisectImageEq P zeroOwner zeroReal innerSigns
  let L := denseEvalSqLipschitzBound P span
  have LNonneg : 0 ≤ L := (denseHornerSqBounds_nonneg P span).2
  let scale := L * (span.upper - span.lower) ^ 2
  have scaleNonneg : 0 ≤ scale := mul_nonneg_direct LNonneg (sq_nonneg_direct _)
  let res : Residual (gaussianPolynomial P) r :=
    Residual.ofGeometric degPos src (NamedEquivalent.refl _) scale scaleNonneg (fun k => by
      change normSq ((gaussianPolynomial P).eval (CoordinateTaylor.ofCoordinate
        (bisectIter P zeroOwner zeroReal (.bracket span ⟨le_rfl, le_rfl⟩ innerSigns) k).point)) ≤
        quarterRadius scale k
      rw [eval_gaussianPolynomial]
      change normSq (realPoint (P.eval (bisectIter P zeroOwner zeroReal
        (.bracket span ⟨le_rfl, le_rfl⟩ innerSigns) k).point)) ≤ quarterRadius scale k
      rw [Gaussian.RationalEmbedding.normSq_realPoint]
      let init := BisectState.bracket span ⟨le_rfl, le_rfl⟩ innerSigns
      have hW := bisectIter_width P zeroOwner zeroReal innerSigns k
      cases hK : bisectIter P zeroOwner zeroReal init k with
      | hit q inSpan eqZero =>
        dsimp only [BisectState.point]
        have hZero : P.eval q = 0 := by
          by_contra hNe
          have hPos : 0 < (P.eval q) ^ 2 := by
            if hP : 0 < P.eval q then exact pow_pos_direct hP 2
            else
              have hN : P.eval q < 0 := lt_of_le_of_ne (le_of_not_gt_direct hP) hNe
              have hNP : 0 < -(P.eval q) := by
                have h := neg_lt_neg_direct hN
                have e0 : -(0 : Rational) = 0 := by decide
                rwa [e0] at h
              have hs := pow_pos_direct hNP 2
              have e : (-(P.eval q)) ^ 2 = (P.eval q) ^ 2 := by ring1
              rwa [e] at hs
          let cmp := eqZero.compare 0 0 ((P.eval q) ^ 2) hPos
          have hClose := cmp.close (Nat.le_refl cmp.leftIndex) (Nat.le_refl cmp.rightIndex)
          change normSq ((Name.Sampling.approximation (Name.Basic.Named.exact (realPoint (P.eval q)))).sample
            cmp.leftIndex - (Name.Sampling.approximation (Name.Basic.Named.exact 0)).sample cmp.rightIndex) <
            (P.eval q) ^ 2 at hClose
          rw [Sequence.Name.Exact.exactNamedSample, Sequence.Name.Exact.exactNamedSample] at hClose
          have hSub : realPoint (P.eval q) - 0 = realPoint (P.eval q) := by
            apply Gaussian.Basic.ext <;>
              (simp only [Canonical.sub_re, Canonical.sub_im, Canonical.zero_re, Canonical.zero_im]; ring1)
          rw [hSub, Gaussian.RationalEmbedding.normSq_realPoint] at hClose
          exact lt_irrefl _ hClose
        rw [hZero]
        have e0 : (0 : Rational) ^ 2 = 0 := by decide
        rw [e0]
        exact quarterRadius_nonneg scaleNonneg k
      | bracket sub refines s =>
        rw [hK] at hW
        dsimp only [BisectState.point]
        have hValBound : (P.eval sub.lower) ^ 2 ≤ (P.eval sub.upper - P.eval sub.lower) ^ 2 := by
          cases s with
          | inl fwd =>
            have hLo : P.eval sub.lower ≤ 0 := by
              have h := fwd.1.lower (by change _ = _; rfl) (by change _ = _; rfl)
              change fwd.1.gap ≤ 0 - P.eval sub.lower at h
              exact le_of_sub_nonneg_direct (fwd.1.positive.le.trans h)
            have hHi : 0 ≤ P.eval sub.upper := by
              have h := fwd.2.lower (by change _ = _; rfl) (by change _ = _; rfl)
              change fwd.2.gap ≤ P.eval sub.upper - 0 at h
              exact le_of_sub_nonneg_direct (fwd.2.positive.le.trans h)
            have hSq := sq_sub_le_width_sq hLo hHi
            have e : (0 - P.eval sub.lower) ^ 2 = (P.eval sub.lower) ^ 2 := by ring1
            rwa [e] at hSq
          | inr rev =>
            have hLo : 0 ≤ P.eval sub.lower := by
              have h := rev.1.lower (by change _ = _; rfl) (by change _ = _; rfl)
              change rev.1.gap ≤ P.eval sub.lower - 0 at h
              exact le_of_sub_nonneg_direct (rev.1.positive.le.trans h)
            have hHi : P.eval sub.upper ≤ 0 := by
              have h := rev.2.lower (by change _ = _; rfl) (by change _ = _; rfl)
              change rev.2.gap ≤ 0 - P.eval sub.upper at h
              exact le_of_sub_nonneg_direct (rev.2.positive.le.trans h)
            have hSq := sq_sub_le_width_sq_rev hHi hLo
            have e : (0 - P.eval sub.lower) ^ 2 = (P.eval sub.lower) ^ 2 := by ring1
            rwa [e] at hSq
        have hLip := eval_sub_sq_le P span ⟨refines.1.trans sub.valid, refines.2⟩ ⟨refines.1, sub.valid.trans refines.2⟩
        rw [hW, ← quarterRadius_sq_eq] at hLip
        have hEqQ : L * quarterRadius ((span.upper - span.lower) ^ 2) k = quarterRadius scale k := by
          dsimp only [scale]
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
          ring1
        exact hValBound.trans (hEqQ ▸ hLip))
  exact ⟨r, rReal, uLtR, rLtV, imageEq, res⟩

end Purelib.Dynamics.Interval.PolyIVT
end
