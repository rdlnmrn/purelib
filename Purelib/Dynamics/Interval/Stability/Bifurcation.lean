module

public import Purelib.Dynamics.Interval.Stability.Multiplier
import Purelib.Dynamics.Interval.PolyIVT
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Rational.Ascending.Gaussian
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Certified period-doubling bifurcation in the logistic family

For the rational logistic family `P_r(x) = r * x * (1 - x)`:
1. For every rational `r > 1`, the nontrivial fixed point `x*(r) = (r - 1) / r`
   has exact multiplier `λ_1(r) = 2 - r`, transitioning from strictly
   attracting (`1 < r < 3`) through exact period-doubling (`r = 3`, `λ_1 = -1`)
   to orientation-reversing repelling (`r > 3`).
2. For every rational `r > 3`, constructs an exact period-2 channel
   `x_1 ∈ (0, (r - 1) / r)` via `PolyIVT.rootOfSignChange` on the exact
   period-2 cofactor `r^2 * x^2 - r * (r + 1) * x + (r + 1)`, proves exact
   period 2 (`P_r(x_1) ≠ x_1`, `P_r^[2](x_1) ≃ x_1`), and proves its exact
   multiplier satisfies `λ_2(r) ≃ 4 + 2*r - r^2` (strictly attracting for all
   rational `r` with `3 < r` and `r^2 - 2*r < 5`, e.g. `r = 13/4`).
-/

public section
namespace Purelib.Dynamics.Interval.Stability.LogisticBifurcation

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Cast.CoordinateTaylor (ofCoordinate)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Dynamics.Interval.EndpointCover

/-- The logistic family `P_r(x) = r * x * (1 - x) = 0 + r * x - r * x^2`. -/
@[expose] def logisticFamily (r : Rational) : CoefficientPolynomial := ⟨[0, r, -r]⟩

/-- The nontrivial fixed point `x*(r) = (r - 1) / r`. -/
@[expose] def nontrivialFixed (r : Rational) : Rational := (r - 1) / r

/-- The exact period-2 cofactor `r^2 * x^2 - r * (r + 1) * x + (r + 1)`. -/
@[expose] def periodTwoFactor (r : Rational) : Basic.CoordinatePolynomial :=
  ⟨[r ^ 2, -(r * (r + 1)), r + 1]⟩

/-- Exact real channel at a rational coordinate. -/
@[expose] def ratChan (q : Rational) : CoherentNamed := Coherence.exact (realPoint q)

/-- Operational realness of a rational channel. -/
private def ratReal (q : Rational) : NamedEquivalent (ratChan q).name (ratChan q).conj.name := by
  have same : Canonical.conj (realPoint q) = realPoint q := by
    apply ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (same ▸ CoherentNamed.conj_exact (realPoint q)).symm

/-- Strict real-coordinate order between two rational channels. -/
private def ratStrict {a b : Rational} (hLt : a < b) : Strict (ratChan a) (ratChan b) :=
  { firstState := ()
    firstPersists := fun h => h
    secondState := ()
    secondPersists := fun h => h
    gap := b - a
    positive := sub_pos_direct hLt
    lower := fun hx hy => by
      have hx' : _ = realPoint a := hx
      have hy' : _ = realPoint b := hy
      rw [hx', hy']
      exact le_refl (b - a) }

/-- Positivity of a sum of two positive rationals. -/
private theorem add_pos_rat {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add_direct ha hb
  have e : (0 : Rational) + 0 = 0 := by decide
  rwa [e] at h

/-- Explicit evaluation of `logisticFamily r`. -/
theorem scalarEval_logisticFamily (r x : Rational) :
    scalarEval x (logisticFamily r) = r * x * (1 - x) := by
  change 0 + x * (r + x * (-r + x * 0)) = r * x * (1 - x)
  ring1

/-- `nontrivialFixed r = (r - 1) / r` is an exact fixed point of `P_r` for every `r ≠ 0`. -/
theorem nontrivialFixed_isFixed (r : Rational) (rNe : r ≠ 0) :
    scalarEval (nontrivialFixed r) (logisticFamily r) = nontrivialFixed r := by
  rw [scalarEval_logisticFamily, nontrivialFixed, Fraction.Field.div_eq_mul_inv_direct]
  have hInv := Fraction.Field.mul_inv_cancel r rNe
  calc r * ((r - 1) * r⁻¹) * (1 - (r - 1) * r⁻¹)
      = (r * r⁻¹) * (r - 1) * (1 - (r - 1) * r⁻¹) := by ring1
    _ = 1 * (r - 1) * (1 - (r - 1) * r⁻¹) := by rw [hInv]
    _ = (r - 1) * (1 - (r - 1) * r⁻¹) := by ring1
    _ = (r - 1) * (r * r⁻¹ - (r - 1) * r⁻¹) := by rw [hInv]
    _ = (r - 1) * r⁻¹ := by ring1

/-- Exact step derivative of the logistic family at any Gaussian point:
`P_r'(w) = r * (1 - 2 * w)`. -/
theorem eval_stepDerivative_logistic (r : Rational) (w : Canonical) :
    (stepDerivativePoly (logisticFamily r)).eval w = realPoint r * (1 - realPoint 2 * w) := by
  rw [eval_stepDerivativePoly]
  let q : GaussianPoly := ⟨[realPoint (-r), realPoint r, realPoint 0]⟩
  have hEq : ∀ u : Canonical,
      (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending (logisticFamily r))).eval u =
      q.eval u := fun u => by
    rw [Ascending.eval_gaussian_ofAscending]
    change Gaussian.Scale.scale 0 1 + u * (Gaussian.Scale.scale r 1 + u * (Gaussian.Scale.scale (-r) 1 + u * 0)) =
      (((0 * u + realPoint (-r)) * u + realPoint r) * u + realPoint 0)
    apply ext <;> simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, realPoint,
      Canonical.add_re, Canonical.add_im, Canonical.mul_re, Canonical.mul_im,
      Canonical.zero_re, Canonical.zero_im, Canonical.one_re, Canonical.one_im] <;> ring1
  rw [eval_derivative_eq_of_eval_eq hEq w, Dense.Derivative.eval_derivative]
  change ((((0 * w + realPoint (-r)) * w + realPoint r) * w + realPoint 0),
    (((0 * w + 0) * w + (0 * w + realPoint (-r))) * w + ((0 * w + realPoint (-r)) * w + realPoint r))).2 =
    realPoint r * (1 - realPoint 2 * w)
  apply ext <;> simp only [realPoint, Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
    Canonical.mul_re, Canonical.mul_im, Canonical.zero_re, Canonical.zero_im,
    Canonical.one_re, Canonical.one_im] <;> ring1

/-- Exact fixed-point multiplier `P_r'(x*(r)) = 2 - r` for every `r ≠ 0`. -/
theorem nontrivialFixed_multiplier_scalar (r : Rational) (rNe : r ≠ 0) :
    (iterateDerivativeDense (logisticFamily r) 1).eval (nontrivialFixed r) = 2 - r := by
  have hInv := Fraction.Field.mul_inv_cancel r rNe
  have hG : (multiplierPoly (logisticFamily r) 1).eval (realPoint (nontrivialFixed r)) =
      realPoint (2 - r) := by
    rw [eval_multiplierPoly_eq_chain]
    change (stepDerivativePoly (logisticFamily r)).eval ((gaussianTable (iterate (logisticFamily r) 0)).eval
        (realPoint (nontrivialFixed r))) * 1 = _
    have hIter0 : (gaussianTable (iterate (logisticFamily r) 0)).eval (realPoint (nontrivialFixed r)) =
        realPoint (nontrivialFixed r) := by
      rw [Ascending.eval_gaussian_ofAscending, gaussianEval_iterate]; rfl
    rw [hIter0, eval_stepDerivative_logistic, nontrivialFixed, Fraction.Field.div_eq_mul_inv_direct]
    apply ext
    · simp only [realPoint, Canonical.mul_re, Canonical.sub_re, Canonical.one_re,
        Canonical.mul_im, Canonical.sub_im, Canonical.one_im]
      calc (r * (1 - (2 * ((r - 1) * r⁻¹) - 0 * 0)) - 0 * (0 - (2 * 0 + 0 * ((r - 1) * r⁻¹)))) * 1 -
            (r * (0 - (2 * 0 + 0 * ((r - 1) * r⁻¹))) + 0 * (1 - (2 * ((r - 1) * r⁻¹) - 0 * 0))) * 0
          = r - 2 * (r * r⁻¹) * (r - 1) := by ring1
        _ = r - 2 * 1 * (r - 1) := by rw [hInv]
        _ = 2 - r := by ring1
    · simp only [realPoint, Canonical.mul_re, Canonical.sub_re, Canonical.one_re,
        Canonical.mul_im, Canonical.sub_im, Canonical.one_im]
      ring1
  have hMap : (multiplierPoly (logisticFamily r) 1).eval (realPoint (nontrivialFixed r)) =
      realPoint ((iterateDerivativeDense (logisticFamily r) 1).eval (nontrivialFixed r)) :=
    eval_multiplierPoly_real (logisticFamily r) 1 (nontrivialFixed r)
  rw [hMap] at hG
  exact congrArg Canonical.re hG

/-- Operational equivalence `multiplier(x*(r)) ≃ exact (2 - r)` for every `r ≠ 0`. -/
def nontrivialFixed_multiplier_eq (r : Rational) (rNe : r ≠ 0) :
    NamedEquivalent (Horner.polynomialEval (multiplierPoly (logisticFamily r) 1)
        (ratChan (nontrivialFixed r))).name
      (ratChan (2 - r)).name := by
  have hEv : (multiplierPoly (logisticFamily r) 1).eval (realPoint (nontrivialFixed r)) =
      realPoint (2 - r) := by
    change (multiplierPoly (logisticFamily r) 1).eval (ofCoordinate (nontrivialFixed r)) =
      ofCoordinate (2 - r)
    rw [eval_multiplierPoly_real, nontrivialFixed_multiplier_scalar r rNe]
  have actual := Horner.polynomialEval_exact (multiplierPoly (logisticFamily r) 1)
    (realPoint (nontrivialFixed r))
  rw [hEv] at actual
  exact actual

/-- **Bifurcation theorem (Part 1 — Fixed point across `r = 3`):**
The fixed point `x*(r) = (r - 1) / r` is strictly attracting for `1 < r < 3`,
exact period-doubling (`λ = -1`) at `r = 3`, and flip-repelling (`λ < -1`) for `3 < r`. -/
def fixedPointHyperbolicity_attracting {r : Rational} (gt1 : 1 < r) (lt3 : r < 3) :
    Hyperbolicity (Horner.polynomialEval (multiplierPoly (logisticFamily r) 1)
      (ratChan (nontrivialFixed r))) := by
  have rNe : r ≠ 0 := ne_of_gt ((by decide : (0 : Rational) < 1).trans gt1)
  have eqLam := nontrivialFixed_multiplier_eq r rNe
  have hGtNeg1 : (-1 : Rational) < 2 - r := by
    have h := sub_lt_sub_left_direct lt3 2
    have e : (2 : Rational) - 3 = -1 := by decide
    rwa [e] at h
  have hLt1 : 2 - r < 1 := by
    have h := sub_lt_sub_left_direct gt1 2
    have e : (2 : Rational) - 1 = 1 := by decide
    rwa [e] at h
  exact .attracting
    ((ratStrict hGtNeg1).replaceSecond eqLam.symm).2.val
    ((ratStrict hLt1).replaceFirst eqLam.symm).2.val

/-- Exact period-doubling (`λ = -1`) at `r = 3`. -/
def fixedPointHyperbolicity_at_three :
    Hyperbolicity (Horner.polynomialEval (multiplierPoly (logisticFamily 3) 1)
      (ratChan (nontrivialFixed 3))) := by
  have eqLam := nontrivialFixed_multiplier_eq 3 (by decide)
  have hVal : (2 : Rational) - 3 = -1 := by decide
  rw [hVal] at eqLam
  exact .periodDoubling eqLam

/-- Flip-repelling (`λ < -1`) for every rational `r > 3`. -/
def fixedPointHyperbolicity_repelling {r : Rational} (gt3 : 3 < r) :
    Hyperbolicity (Horner.polynomialEval (multiplierPoly (logisticFamily r) 1)
      (ratChan (nontrivialFixed r))) := by
  have rNe : r ≠ 0 := ne_of_gt ((by decide : (0 : Rational) < 3).trans gt3)
  have eqLam := nontrivialFixed_multiplier_eq r rNe
  have hLtNeg1 : 2 - r < (-1 : Rational) := by
    have h := sub_lt_sub_left_direct gt3 2
    have e : (2 : Rational) - 3 = -1 := by decide
    rwa [e] at h
  exact .repellingNeg ((ratStrict hLtNeg1).replaceFirst eqLam.symm).2.val

/-- Exact polynomial factorization `P_r(P_r(x)) - x = -x * (r*x - (r - 1)) * periodTwoFactor(r)(x)`. -/
theorem returnTwo_factorization (r x : Rational) :
    scalarEval x (returnAscending (logisticFamily r) 2) =
      -x * (r * x - (r - 1)) * (periodTwoFactor r).eval x := by
  have hRet : scalarEval x (returnAscending (logisticFamily r) 2) =
      scalarEval (scalarEval x (logisticFamily r)) (logisticFamily r) - x := by
    rw [← Ascending.eval_ofAscending, ofAscending_returnAscending,
      Degree.eval_returnPolynomial]
    rfl
  rw [hRet, scalarEval_logisticFamily, scalarEval_logisticFamily]
  change r * (r * x * (1 - x)) * (1 - r * x * (1 - x)) - x =
    -x * (r * x - (r - 1)) * (((0 * x + r ^ 2) * x + -(r * (r + 1))) * x + (r + 1))
  ring1

/-- Exact polynomial identity linking the period-2 multiplier to `4 + 2*r - r^2` modulo `periodTwoFactor r`:
`(P_r^[2])'(z) - (4 + 2*r - r^2) = (-4*r*z + (2*r - 4)) * periodTwoFactor(r)(z)`. -/
theorem periodTwo_multiplier_identity (r : Rational) (z : Canonical) :
    (multiplierPoly (logisticFamily r) 2).eval z - realPoint (4 + 2 * r - r ^ 2) =
      (realPoint (-4 * r) * z + realPoint (2 * r - 4)) *
        (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)).eval z := by
  rw [eval_multiplierPoly_eq_chain]
  have hIter0 : (gaussianTable (iterate (logisticFamily r) 0)).eval z = z := by
    rw [Ascending.eval_gaussian_ofAscending, gaussianEval_iterate]; rfl
  have hIter1 : (gaussianTable (iterate (logisticFamily r) 1)).eval z =
      realPoint r * z * (1 - z) := by
    rw [Ascending.eval_gaussian_ofAscending, gaussianEval_iterate]
    change Gaussian.Scale.scale 0 1 + z * (Gaussian.Scale.scale r 1 + z * (Gaussian.Scale.scale (-r) 1 + z * 0)) = _
    apply ext <;> simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, realPoint,
      Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
      Canonical.mul_re, Canonical.mul_im, Canonical.zero_re, Canonical.zero_im,
      Canonical.one_re, Canonical.one_im] <;> ring1
  change (stepDerivativePoly (logisticFamily r)).eval ((gaussianTable (iterate (logisticFamily r) 1)).eval z) *
      ((stepDerivativePoly (logisticFamily r)).eval ((gaussianTable (iterate (logisticFamily r) 0)).eval z) * 1) -
      realPoint (4 + 2 * r - r ^ 2) =
    (realPoint (-4 * r) * z + realPoint (2 * r - 4)) *
      (((0 * z + realPoint (r ^ 2)) * z + realPoint (-(r * (r + 1)))) * z + realPoint (r + 1))
  rw [hIter1, hIter0, eval_stepDerivative_logistic, eval_stepDerivative_logistic]
  apply ext <;> simp only [realPoint, Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
    Canonical.mul_re, Canonical.mul_im, Canonical.zero_re, Canonical.zero_im,
    Canonical.one_re, Canonical.one_im] <;> ring1

/-- Exact Gaussian factorization of the period-2 return polynomial for `logisticFamily r`. -/
private theorem returnTwo_gaussian_factorization (r : Rational) (w : Canonical) :
    (returnTable (logisticFamily r) 2).gaussian.eval w =
      (Map.Gaussian.gaussianPolynomial (⟨[-r, r - 1, 0]⟩ : Basic.CoordinatePolynomial)).eval w *
        (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)).eval w := by
  let table := returnTable (logisticFamily r) 2
  let pFac := Map.Gaussian.gaussianPolynomial (periodTwoFactor r)
  let pCof := Map.Gaussian.gaussianPolynomial (⟨[-r, r - 1, 0]⟩ : Basic.CoordinatePolynomial)
  have hRat : ∀ q : Rational, (table.gaussian - pCof * pFac).eval (realPoint q) = 0 := fun q => by
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul]
    have hT : table.gaussian.eval (realPoint q) =
        realPoint (scalarEval q (returnAscending (logisticFamily r) 2)) := by
      rw [table.gaussian_eq, table.dense_eq, table.ascending_eq]
      change (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending
        (returnAscending (logisticFamily r) 2))).eval (ofCoordinate q) = ofCoordinate _
      rw [Map.Gaussian.eval_gaussianPolynomial, Ascending.eval_ofAscending]
    have hC : pCof.eval (realPoint q) = realPoint (-q * (r * q - (r - 1))) := by
      change (((0 * realPoint q + realPoint (-r)) * realPoint q + realPoint (r - 1)) * realPoint q +
        realPoint 0) = _
      apply ext <;> simp only [realPoint, Canonical.add_re, Canonical.add_im, Canonical.mul_re,
        Canonical.mul_im, Canonical.zero_re, Canonical.zero_im] <;> ring1
    have hF : pFac.eval (realPoint q) = realPoint ((periodTwoFactor r).eval q) := by
      change (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)).eval (ofCoordinate q) = ofCoordinate _
      exact Map.Gaussian.eval_gaussianPolynomial (periodTwoFactor r) q
    rw [hT, hC, hF, returnTwo_factorization]
    apply ext <;> simp only [realPoint, Canonical.sub_re, Canonical.sub_im, Canonical.mul_re,
      Canonical.mul_im, Canonical.zero_re, Canonical.zero_im] <;> ring1
  have subZ : (table.gaussian - pCof * pFac).isZero = true :=
    isZero_of_real_eval_zero (table.gaussian - pCof * pFac) hRat
  have hZ := DensePolynomial.eval_eq_zero_of_isZero subZ w
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul] at hZ
  calc table.gaussian.eval w = (table.gaussian.eval w - pCof.eval w * pFac.eval w) + pCof.eval w * pFac.eval w := by
        apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im] <;> ring1
    _ = 0 + pCof.eval w * pFac.eval w := by rw [hZ]
    _ = pCof.eval w * pFac.eval w := by
        apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.zero_re, Canonical.zero_im] <;> ring1

/-- Any root of `periodTwoFactor r` satisfies `P_r^[2](x) ≃ x`. -/
private def returnTwo_of_factor_zero (r : Rational) (x : CoherentNamed)
    (hZero : NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)) x).name
      (Coherence.exact 0).name) :
    NamedEquivalent (iterateChannel (logisticFamily r) 2 x).name x.name := by
  let table := returnTable (logisticFamily r) 2
  let pFac := Map.Gaussian.gaussianPolynomial (periodTwoFactor r)
  let pCof := Map.Gaussian.gaussianPolynomial (⟨[-r, r - 1, 0]⟩ : Basic.CoordinatePolynomial)
  let src := GeometricApproximation.ofNamed x.name
  let eqSrc := CoherentEvaluation.named_agrees x
  let evT := Evaluation.evaluate table.gaussian src
  let evC := Evaluation.evaluate pCof src
  let evF := Evaluation.evaluate pFac src
  let aT := CoherentEvaluation.evaluate_agrees table.gaussian x src eqSrc
  let aC := CoherentEvaluation.evaluate_agrees pCof x src eqSrc
  let aF := CoherentEvaluation.evaluate_agrees pFac x src eqSrc
  let aProd := CoherentEvaluation.mul_agrees (Horner.polynomialEval pCof x) (Horner.polynomialEval pFac x)
    evC evF aC aF
  have hSamples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    evT.toApproximation (evC.mul evF).toApproximation (fun k => by
      change evT.sample k = (evC.mul evF).sample k
      rw [Evaluation.evaluate_sample, GeometricApproximation.mul_sample,
        Evaluation.evaluate_sample, Evaluation.evaluate_sample]
      exact returnTwo_gaussian_factorization r (src.sample k))
  let hMulZero := (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    (Horner.polynomialEval pCof x) (Horner.polynomialEval pCof x)
    (Horner.polynomialEval pFac x) (Coherence.exact 0)
    (NamedEquivalent.refl _) hZero).trans
      (Arithmetic.Mul.coherentMul_zero_right (Horner.polynomialEval pCof x))
  exact table.iterateEquivalentOfZero x (aT.trans (hSamples.toNamed.trans (aProd.symm.trans hMulZero)))

/-- Any root of `periodTwoFactor r` has exact multiplier `(P_r^[2])'(x) ≃ 4 + 2*r - r^2`. -/
private def multiplierTwo_of_factor_zero (r : Rational) (x : CoherentNamed)
    (hZero : NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)) x).name
      (Coherence.exact 0).name) :
    NamedEquivalent (Horner.polynomialEval (multiplierPoly (logisticFamily r) 2) x).name
      (ratChan (4 + 2 * r - r ^ 2)).name := by
  let pFac := Map.Gaussian.gaussianPolynomial (periodTwoFactor r)
  let pLin := Map.Gaussian.gaussianPolynomial (⟨[-4 * r, 2 * r - 4]⟩ : Basic.CoordinatePolynomial)
  let src := GeometricApproximation.ofNamed x.name
  let eqSrc := CoherentEvaluation.named_agrees x
  let evM := Evaluation.evaluate (multiplierPoly (logisticFamily r) 2) src
  let evL := Evaluation.evaluate pLin src
  let evF := Evaluation.evaluate pFac src
  let cSrc := GeometricApproximation.exact (realPoint (4 + 2 * r - r ^ 2))
  let aM := CoherentEvaluation.evaluate_agrees (multiplierPoly (logisticFamily r) 2) x src eqSrc
  let aL := CoherentEvaluation.evaluate_agrees pLin x src eqSrc
  let aF := CoherentEvaluation.evaluate_agrees pFac x src eqSrc
  let aNeg := CoherentEvaluation.neg_agrees (ratChan (4 + 2 * r - r ^ 2)) cSrc (NamedEquivalent.refl _)
  let aSub := CoherentEvaluation.add_agrees (Horner.polynomialEval (multiplierPoly (logisticFamily r) 2) x)
    (ratChan (4 + 2 * r - r ^ 2)).neg evM cSrc.neg aM aNeg
  let aProd := CoherentEvaluation.mul_agrees (Horner.polynomialEval pLin x) (Horner.polynomialEval pFac x)
    evL evF aL aF
  have hSamples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (evM.add cSrc.neg).toApproximation (evL.mul evF).toApproximation (fun k => by
      change (evM.add cSrc.neg).sample k = (evL.mul evF).sample k
      rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
        GeometricApproximation.mul_sample, Evaluation.evaluate_sample, Evaluation.evaluate_sample,
        Evaluation.evaluate_sample]
      have hId := periodTwo_multiplier_identity r (src.sample k)
      change (multiplierPoly (logisticFamily r) 2).eval (src.sample k) + -(realPoint (4 + 2 * r - r ^ 2)) =
        ((0 * src.sample k + realPoint (-4 * r)) * src.sample k + realPoint (2 * r - 4)) *
          pFac.eval (src.sample k)
      have hL : (multiplierPoly (logisticFamily r) 2).eval (src.sample k) + -(realPoint (4 + 2 * r - r ^ 2)) =
          (multiplierPoly (logisticFamily r) 2).eval (src.sample k) - realPoint (4 + 2 * r - r ^ 2) := by
        apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
          Canonical.neg_re, Canonical.neg_im] <;> ring1
      have hR : (0 * src.sample k + realPoint (-4 * r)) * src.sample k + realPoint (2 * r - 4) =
          realPoint (-4 * r) * src.sample k + realPoint (2 * r - 4) := by
        apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.mul_re, Canonical.mul_im,
          Canonical.zero_re, Canonical.zero_im] <;> ring1
      rw [hL, hR]
      exact hId)
  let hMulZero := (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    (Horner.polynomialEval pLin x) (Horner.polynomialEval pLin x)
    (Horner.polynomialEval pFac x) (Coherence.exact 0)
    (NamedEquivalent.refl _) hZero).trans
      (Arithmetic.Mul.coherentMul_zero_right (Horner.polynomialEval pLin x))
  exact Coherent.Additive.equivalent_of_sub_zero
    (Horner.polynomialEval (multiplierPoly (logisticFamily r) 2) x) (ratChan (4 + 2 * r - r ^ 2))
    (aSub.trans (hSamples.toNamed.trans (aProd.symm.trans hMulZero)))

/-- No operationally real point strictly inside `(0, (r - 1) / r)` can be a fixed point of `P_r` for `r > 0`. -/
private theorem not_fixed_in_open_interval {r : Rational} (rPos : 0 < r) (x : CoherentNamed)
    (xReal : NamedEquivalent x.name x.conj.name)
    (hPos1 : Strict (ratChan 0) x) (hPos2 : Strict x (ratChan (nontrivialFixed r))) :
    ¬ Nonempty (NamedEquivalent (output (logisticFamily r) x).name x.name) := by
  intro ⟨hFix⟩
  have rNe : r ≠ 0 := ne_of_gt rPos
  have hInv := Fraction.Field.mul_inv_cancel r rNe
  let d1 := Strict.paidReadings hPos1
  let d2 := Strict.paidReadings hPos2
  let k0 := d1.secondSide.floor + d2.firstSide.floor
  have hGapX : ∀ k, k0 ≤ k → hPos1.gap / 2 ≤ ((Name.Sampling.approximation x.name).sample k).re := fun k hk => by
    have h := d1.separated d1.firstSide.floor k (le_refl _) ((Nat.le_add_right _ _).trans hk)
    have h0 : ((Name.Sampling.approximation (ratChan 0).name).sample d1.firstSide.floor).re = 0 := rfl
    rw [h0] at h
    have e : ((Name.Sampling.approximation x.name).sample k).re - 0 =
        ((Name.Sampling.approximation x.name).sample k).re := by ring1
    rwa [e] at h
  have hGapF : ∀ k, k0 ≤ k → hPos2.gap / 2 ≤
      nontrivialFixed r - ((Name.Sampling.approximation x.name).sample k).re := fun k hk => by
    have h := d2.separated k d2.secondSide.floor ((Nat.le_add_left _ _).trans hk) (le_refl _)
    have hF : ((Name.Sampling.approximation (ratChan (nontrivialFixed r)).name).sample d2.secondSide.floor).re =
        nontrivialFixed r := rfl
    rwa [hF] at h
  let eps := (hPos1.gap / 2) * (r * (hPos2.gap / 2))
  have epsPos : 0 < eps := mul_pos_direct (div_pos_direct hPos1.positive (by decide))
    (mul_pos_direct rPos (div_pos_direct hPos2.positive (by decide)))
  let srcR := RealProjection.source x
  let xEq := RealProjection.equivalent x xReal
  let table1 := returnTable (logisticFamily r) 1
  let evRet1 := Evaluation.evaluate table1.gaussian srcR
  let evRet1Eq := CoherentEvaluation.evaluate_agrees table1.gaussian x srcR xEq
  have hRet1Zero : NamedEquivalent (Horner.polynomialEval table1.gaussian x).name (Coherence.exact 0).name :=
    table1.zeroOfIterateEquivalent x hFix
  have hStrictZero : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation evRet1.toApproximation) :=
    { firstState := ()
      firstPersists := fun h => h
      secondState := k0
      secondPersists := fun ⟨k, _, heq⟩ => ⟨k, Nat.zero_le k, heq⟩
      gap := eps
      positive := epsPos
      lower := fun {a b} ha hb => by
        have ha0 : a = (0 : Canonical) := ha
        obtain ⟨i, hi, rfl⟩ := hb
        rw [ha0]
        change eps ≤ (evRet1.sample i).re - 0
        have eSub0 : (evRet1.sample i).re - 0 = (evRet1.sample i).re := by ring1
        rw [eSub0]
        let u := ((Name.Sampling.approximation x.name).sample i).re
        have hEvU : (evRet1.sample i).re = u * (r * (nontrivialFixed r - u)) := by
          dsimp only [evRet1]
          rw [Evaluation.evaluate_sample]
          have hSrc : srcR.sample i = realPoint u := by
            rw [RealProjection.source_sample]
            apply ext <;> rfl
          rw [hSrc, table1.gaussian_eq, table1.dense_eq, table1.ascending_eq]
          change ((Map.Gaussian.gaussianPolynomial (Ascending.ofAscending
            (returnAscending (logisticFamily r) 1))).eval (ofCoordinate u)).re = _
          rw [Map.Gaussian.eval_gaussianPolynomial, Ascending.eval_ofAscending]
          have hR1 : scalarEval u (returnAscending (logisticFamily r) 1) =
              scalarEval u (logisticFamily r) - u := by
            rw [← Ascending.eval_ofAscending, ofAscending_returnAscending,
              Degree.eval_returnPolynomial]
            rfl
          change scalarEval u (returnAscending (logisticFamily r) 1) = _
          rw [hR1, scalarEval_logisticFamily, nontrivialFixed, Fraction.Field.div_eq_mul_inv_direct]
          calc r * u * (1 - u) - u
              = u * ((r * r⁻¹) * (r - 1) - r * u) := by rw [hInv]; ring1
            _ = u * (r * ((r - 1) * r⁻¹ - u)) := by ring1
        rw [hEvU]
        have hU : hPos1.gap / 2 ≤ u := hGapX i hi
        have hF : hPos2.gap / 2 ≤ nontrivialFixed r - u := hGapF i hi
        have h2 : r * (hPos2.gap / 2) ≤ r * (nontrivialFixed r - u) :=
          mul_le_mul_of_nonneg_left_direct hF rPos.le
        have hNonneg1 : 0 ≤ hPos1.gap / 2 := (div_pos_direct hPos1.positive (by decide)).le
        have hNonneg2 : 0 ≤ r * (hPos2.gap / 2) :=
          (mul_pos_direct rPos (div_pos_direct hPos2.positive (by decide))).le
        exact mul_le_mul_direct hU h2 hNonneg2 (hNonneg1.trans hU) }
  exact (Strict.not_self (Coherence.exact 0)) ⟨(hStrictZero.replaceSecond (evRet1Eq.symm.trans hRet1Zero)).2.val⟩

set_option genInjectivity false in
/-- Certified supercritical period-2 orbit born from `P_r(x) = r * x * (1 - x)` for any `r > 3`. -/
structure BornPeriodTwo (r : Rational) : Type 2 where
  /-- The period-2 base channel `x_1 ∈ (0, (r - 1) / r)`. -/
  base : CoherentNamed
  /-- Operational realness of `x_1`. -/
  real : NamedEquivalent base.name base.conj.name
  /-- Strict separation `0 < x_1`. -/
  gtZero : Strict (ratChan 0) base
  /-- Strict separation `x_1 < (r - 1) / r` (ruling out both fixed points `0` and `x*(r)`). -/
  ltFixed : Strict base (ratChan (nontrivialFixed r))
  /-- Exact period-2 return identity `P_r^[2](x_1) ≃ x_1`. -/
  returns : NamedEquivalent (iterateChannel (logisticFamily r) 2 base).name base.name
  /-- Exact period 2: `P_r(x_1) ≠ x_1`. -/
  exactPeriod : ¬ Nonempty (NamedEquivalent (output (logisticFamily r) base).name base.name)
  /-- Exact multiplier identity `(P_r^[2])'(x_1) ≃ 4 + 2*r - r^2`. -/
  multiplierEq :
    NamedEquivalent (Horner.polynomialEval (multiplierPoly (logisticFamily r) 2) base).name
      (ratChan (4 + 2 * r - r ^ 2)).name

constructive_injectivity BornPeriodTwo

/-- **Bifurcation theorem (Part 2 — Period-2 birth for all `r > 3`):**
For every rational `r > 3`, constructs an exact period-2 orbit `x_1 ∈ (0, (r - 1)/r)` of
`P_r(x) = r * x * (1 - x)` with exact multiplier `λ_2(r) ≃ 4 + 2*r - r^2`. -/
def constructBornPeriodTwo {r : Rational} (gt3 : 3 < r) : BornPeriodTwo r := by
  have rPos : (0 : Rational) < r := (by decide : (0 : Rational) < 3).trans gt3
  have rNe : r ≠ 0 := ne_of_gt rPos
  have hInv := Fraction.Field.mul_inv_cancel r rNe
  have fixedPos : (0 : Rational) < nontrivialFixed r := by
    rw [nontrivialFixed]
    exact div_pos_direct (sub_pos_direct ((by decide : (1 : Rational) < 3).trans gt3)) rPos
  have eval0 : (periodTwoFactor r).eval 0 = r + 1 := by
    change (((0 * 0 + r ^ 2) * 0 + -(r * (r + 1))) * 0 + (r + 1)) = r + 1; ring1
  have evalFixed : (periodTwoFactor r).eval (nontrivialFixed r) = 3 - r := by
    change (((0 * ((r - 1) / r) + r ^ 2) * ((r - 1) / r) + -(r * (r + 1))) * ((r - 1) / r) + (r + 1)) = 3 - r
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc (((0 * ((r - 1) * r⁻¹) + r ^ 2) * ((r - 1) * r⁻¹) + -(r * (r + 1))) * ((r - 1) * r⁻¹) + (r + 1))
        = (r * r⁻¹) * (r * r⁻¹) * (r - 1) ^ 2 - (r * r⁻¹) * (r + 1) * (r - 1) + (r + 1) := by ring1
      _ = 1 * 1 * (r - 1) ^ 2 - 1 * (r + 1) * (r - 1) + (r + 1) := by rw [hInv]
      _ = 3 - r := by ring1
  have hPos0 : (0 : Rational) < (periodTwoFactor r).eval 0 := by
    rw [eval0]
    exact add_pos_rat rPos (by decide)
  have hNegF : (periodTwoFactor r).eval (nontrivialFixed r) < 0 := by
    rw [evalFixed]
    have h := sub_lt_sub_left_direct gt3 3
    have e : (3 : Rational) - 3 = 0 := by decide
    rwa [e] at h
  have ratEval : ∀ q : Rational,
      NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)) (ratChan q)).name
        (ratChan ((periodTwoFactor r).eval q)).name := fun q => by
    have hEv : (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)).eval (realPoint q) =
        realPoint ((periodTwoFactor r).eval q) := by
      change (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)).eval (ofCoordinate q) =
        ofCoordinate ((periodTwoFactor r).eval q)
      exact Map.Gaussian.eval_gaussianPolynomial (periodTwoFactor r) q
    have actual := Horner.polynomialEval_exact (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)) (realPoint q)
    rw [hEv] at actual
    exact actual
  have s0 : Strict (Coherence.exact 0)
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial (periodTwoFactor r)) (ratChan 0)) :=
    ((ratStrict hPos0).replaceSecond (ratEval 0).symm).2.val
  have sF : Strict (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial (periodTwoFactor r))
      (ratChan (nontrivialFixed r))) (Coherence.exact 0) :=
    ((ratStrict hNegF).replaceFirst (ratEval (nontrivialFixed r)).symm).2.val
  let ivt := PolyIVT.rootOfSignChange (periodTwoFactor r) (ratReal 0) (ratReal (nontrivialFixed r))
    (ratStrict fixedPos) (.inr ⟨s0, sF⟩)
  exact ⟨ivt.root, ivt.rootReal, ivt.lowerStrict, ivt.upperStrict,
    returnTwo_of_factor_zero r ivt.root ivt.imageEq,
    not_fixed_in_open_interval rPos ivt.root ivt.rootReal ivt.lowerStrict ivt.upperStrict,
    multiplierTwo_of_factor_zero r ivt.root ivt.imageEq⟩

/-- **Bifurcation theorem (Part 3 — Attracting period-2 window `3 < r < 1 + √6`):**
For every rational `r > 3` with `r^2 - 2*r < 5`, the born period-2 orbit is strictly attracting. -/
def bornPeriodTwo_attracting {r : Rational} (gt3 : 3 < r) (inWindow : r ^ 2 - 2 * r < 5) :
    let born := constructBornPeriodTwo gt3
    Hyperbolicity (Horner.polynomialEval (multiplierPoly (logisticFamily r) 2) born.base) := by
  intro born
  have hGtNeg1 : (-1 : Rational) < 4 + 2 * r - r ^ 2 := by
    have h := sub_lt_sub_left_direct inWindow 4
    have eL : (4 : Rational) - 5 = -1 := by decide
    have eR : 4 - (r ^ 2 - 2 * r) = 4 + 2 * r - r ^ 2 := by ring1
    rwa [eL, eR] at h
  have hLt1 : 4 + 2 * r - r ^ 2 < 1 := by
    have hGt0 : (0 : Rational) < (r - 3) * (r + 1) :=
      mul_pos_direct (sub_pos_direct gt3) (add_pos_rat ((by decide : (0 : Rational) < 3).trans gt3) (by decide))
    have hSub := sub_lt_sub_left_direct hGt0 1
    have eL : (1 : Rational) - (r - 3) * (r + 1) = 4 + 2 * r - r ^ 2 := by ring1
    have eR : (1 : Rational) - 0 = 1 := by decide
    rwa [eL, eR] at hSub
  exact .attracting
    ((ratStrict hGtNeg1).replaceSecond born.multiplierEq.symm).2.val
    ((ratStrict hLt1).replaceFirst born.multiplierEq.symm).2.val

end Purelib.Dynamics.Interval.Stability.LogisticBifurcation
end
