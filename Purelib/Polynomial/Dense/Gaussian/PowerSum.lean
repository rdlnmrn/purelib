module

public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
public import Purelib.Polynomial.Dense.Gaussian.GCD
public import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Data.Vector.Basic
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Refinement
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Power
public import Purelib.Polynomial.Dense.Power
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.List.OfFn.Basic
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Positive polynomial-power sums over retained Gaussian row values

Each original row contributes its own positive reciprocal power in the
supplied vector order. The actual Model source is independent of the
row values, so the same operation accepts affine and weighted infinity
rows without changing their original certificates or nominal Models.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.PowerSum

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Power (normSq_pow)
open Purelib.Polynomial.Dense.Gaussian.GCD (derivative)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Riemann.Normalization

variable {count : Nat}

/-- Form the ordered dense sum of the same saved rows times a supplied reciprocal polynomial's positive powers. -/
@[expose] def polynomial (rows : Data.Vector CoefficientPolynomial count) (inverse : CoefficientPolynomial) :
    CoefficientPolynomial :=
  (List.ofFn fun index : Fin count =>
    rows index * Dense.Power.power inverse (index.val + 1)).foldl (fun first last => first + last) 0

/-- The retained dense mixed sum evaluates as every same original row and reciprocal-power occurrence. -/
theorem eval (rows : Data.Vector CoefficientPolynomial count) (inverse : CoefficientPolynomial)
    (point : Canonical) :
    (polynomial rows inverse).eval point =
      sumFin (fun index => (rows index).eval point * inverse.eval point ^ (index.val + 1)) := by
  have entries :
      (List.ofFn fun index : Fin count =>
        rows index * Dense.Power.power inverse (index.val + 1)).map
          (fun polynomial => polynomial.eval point) =
      List.ofFn (fun index : Fin count =>
        (rows index).eval point * inverse.eval point ^ (index.val + 1)) := by
    exact Data.List.OfFn.Basic.map_ofFn.trans (Data.List.OfFn.Basic.ofFn_congr fun index => by
      change (rows index * Dense.Power.power inverse (index.val + 1)).eval point = _
      rw [Dense.Basic.DensePolynomial.eval_mul, Dense.Power.eval_power])
  exact (Dense.Basic.DensePolynomial.eval_foldl_add _ 0 point).trans (by
    rw [Dense.Basic.DensePolynomial.eval_zero, entries]
    rfl)

/-- Each row contributes the two terms of the derivative product rule. -/
private def rowDerivative (row inverse : CoefficientPolynomial) (exponent : Nat) (point : Canonical) : Canonical :=
  (derivative row).eval point * inverse.eval point ^ (exponent + 1) +
    row.eval point * (((exponent : Canonical) + 1) * inverse.eval point ^ exponent * (derivative inverse).eval point)

/-- Differentiation and evaluation preserve the original finite additive fold. -/
private theorem derivative_fold (terms : List CoefficientPolynomial) (initial : CoefficientPolynomial)
    (point : Canonical) :
    (derivative (terms.foldl (· + ·) initial)).eval point =
      (terms.map fun term => (derivative term).eval point).foldl (· + ·) ((derivative initial).eval point) := by
  induction terms generalizing initial with
  | nil => rfl
  | cons value rest previous =>
    change (derivative (rest.foldl (· + ·) (initial + value))).eval point =
      (rest.map fun term => (derivative term).eval point).foldl (· + ·)
        ((derivative initial).eval point + (derivative value).eval point)
    exact (previous (initial + value)).trans
      (congrArg ((rest.map fun term => (derivative term).eval point).foldl (· + ·))
        (Dense.Derivative.eval_derivative_add initial value point))

/-- The original mixed derivative evaluates as the ordered product-rule terms of all retained rows. -/
private theorem derivative_eval (rows : Data.Vector CoefficientPolynomial count) (inverse : CoefficientPolynomial)
    (point : Canonical) :
    (derivative (polynomial rows inverse)).eval point =
      sumFin (fun index => rowDerivative (rows index) inverse index.val point) := by
  let terms (index : Fin count) := rows index * Dense.Power.power inverse (index.val + 1)
  have entries : (List.ofFn terms).map (fun term => (derivative term).eval point) =
      List.ofFn (fun index => rowDerivative (rows index) inverse index.val point) :=
    List.OfFn.Basic.map_ofFn.trans (List.OfFn.Basic.ofFn_congr fun index => by
      change (Dense.Derivative.derivative (terms index)).eval point = _
      rw [Dense.Derivative.eval_derivative_mul, Dense.Power.eval_power, Dense.Power.eval_derivative_power_succ]
      rfl)
  have folded := derivative_fold (List.ofFn terms) 0 point
  rw [entries] at folded
  exact folded

/-- One row's squared derivative bound pays both original product-rule terms. -/
@[expose] def rowDerivativeBound (row : CoefficientPolynomial) (box : Box)
    (radius inverseDerivative : Fraction.Rational) (exponent : Nat) : Fraction.Rational :=
  2 * (Bounds.Box.denseEvalNormMajorant (derivative row) box * radius ^ (exponent + 1) +
    Bounds.Box.denseEvalNormMajorant row box *
      ((normSq ((exponent : Canonical) + 1) * radius ^ exponent) * inverseDerivative))

/-- The complete derivative ceiling from the original rows and uniform inverse value and derivative bounds.

The bound uses the same finite row count, coefficient polynomials and
positive exponents. It can be computed before the inverse refinement.
-/
@[expose] def derivativeBound (rows : Data.Vector CoefficientPolynomial count) (box : Box)
    (radius inverseDerivative : Fraction.Rational) : Fraction.Rational :=
  (count : Fraction.Rational) * sumFin (fun index =>
    rowDerivativeBound (rows index) box radius inverseDerivative index.val)

/-- An enclosing box and larger inverse derivative ceiling bound the same complete row sum.

Both folds use the same original coefficients and inverse value bound.
Only the box majorants and inverse derivative allowance increase.
-/
theorem derivativeBound_le_of_refines (rows : Data.Vector CoefficientPolynomial count)
    {box ambient : Box} (refines : box.Refines ambient)
    {radius inverseDerivative ambientDerivative : Fraction.Rational}
    (radiusNonnegative : 0 ≤ radius) (derivativeNonnegative : 0 ≤ inverseDerivative)
    (derivativeLe : inverseDerivative ≤ ambientDerivative) :
    derivativeBound rows box radius inverseDerivative ≤ derivativeBound rows ambient radius ambientDerivative := by
  have majorantLe (row : CoefficientPolynomial) :
      Bounds.Box.denseEvalNormMajorant row box ≤ Bounds.Box.denseEvalNormMajorant row ambient :=
    Fraction.Order.Basic.max_le (Fraction.Order.Basic.le_max_left _ _)
      ((Bounds.Box.denseHornerNormBounds_mono row refines).1.trans (Fraction.Order.Basic.le_max_right _ _))
  have pointwise (index : Fin count) :
      rowDerivativeBound (rows index) box radius inverseDerivative index.val ≤
        rowDerivativeBound (rows index) ambient radius ambientDerivative index.val := by
    let row := rows index
    let factor := normSq ((index.val : Canonical) + 1) * radius ^ index.val
    have factorNonnegative : 0 ≤ factor := Arithmetic.mul_nonneg_direct (normSq_nonneg _)
      (Arithmetic.pow_nonneg_direct radiusNonnegative index.val)
    have first := Arithmetic.mul_le_mul_of_nonneg_right_direct (majorantLe (derivative row))
      (Arithmetic.pow_nonneg_direct radiusNonnegative (index.val + 1))
    have second := Arithmetic.mul_le_mul_direct (majorantLe row)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct derivativeLe factorNonnegative)
      (Arithmetic.mul_nonneg_direct factorNonnegative derivativeNonnegative)
      (Bounds.Box.denseEvalNormMajorant_pos row ambient).le
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first second) (by decide)
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Algebra.FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ pointwise)
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count))

/-- Bound the original complete mixed derivative under pointwise bounds on its same inverse polynomial.

The two finite product-rule terms of every row are paid at their original
exponents. The mixed polynomial and its derivative remain the actual
full row sums, with no change to any saved coefficient or value.
-/
theorem derivative_le (rows : Data.Vector CoefficientPolynomial count) (inverse : CoefficientPolynomial)
    (box : Box) (radius inverseDerivative : Fraction.Rational) (point : Canonical) (inside : box.Contains point)
    (valueBound : normSq (inverse.eval point) ≤ radius)
    (derivativeBounded : normSq ((derivative inverse).eval point) ≤ inverseDerivative) :
    normSq ((derivative (polynomial rows inverse)).eval point) ≤ derivativeBound rows box radius inverseDerivative := by
  let value := inverse.eval point
  let slope := (derivative inverse).eval point
  have radiusNonnegative := (normSq_nonneg value).trans valueBound
  have powered (exponent : Nat) : normSq (value ^ exponent) ≤ radius ^ exponent :=
    (normSq_pow value exponent).trans_le (Arithmetic.pow_le_pow_direct (normSq_nonneg value) valueBound exponent)
  have bounded (index : Fin count) : normSq (rowDerivative (rows index) inverse index.val point) ≤
      rowDerivativeBound (rows index) box radius inverseDerivative index.val := by
    let row := rows index
    let factor : Canonical := (index.val : Canonical) + 1
    let first := (derivative row).eval point * value ^ (index.val + 1)
    let second := row.eval point * (factor * value ^ index.val * slope)
    have firstBound : normSq first ≤
        Bounds.Box.denseEvalNormMajorant (derivative row) box * radius ^ (index.val + 1) :=
      (normSq_mul _ _).trans_le (Arithmetic.mul_le_mul_direct
        (Bounds.Box.normSq_eval_le_denseEvalNormMajorant (derivative row) inside)
        (powered (index.val + 1)) (normSq_nonneg _)
        (Bounds.Box.denseEvalNormMajorant_pos (derivative row) box).le)
    have factorBound : normSq (factor * value ^ index.val) ≤ normSq factor * radius ^ index.val :=
      (normSq_mul _ _).trans_le (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (powered index.val) (normSq_nonneg factor))
    have slopeBound : normSq (factor * value ^ index.val * slope) ≤
        (normSq factor * radius ^ index.val) * inverseDerivative :=
      (normSq_mul _ _).trans_le (Arithmetic.mul_le_mul_direct factorBound derivativeBounded
        (normSq_nonneg slope) (Arithmetic.mul_nonneg_direct (normSq_nonneg factor)
          (Arithmetic.pow_nonneg_direct radiusNonnegative index.val)))
    have secondBound : normSq second ≤ Bounds.Box.denseEvalNormMajorant row box *
        ((normSq factor * radius ^ index.val) * inverseDerivative) :=
      (normSq_mul _ _).trans_le (Arithmetic.mul_le_mul_direct
        (Bounds.Box.normSq_eval_le_denseEvalNormMajorant row inside) slopeBound (normSq_nonneg _)
        (Bounds.Box.denseEvalNormMajorant_pos row box).le)
    exact (Gaussian.Norm.Bounds.normSq_add_le_two first second).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstBound secondBound) (by decide))
  exact (congrArg normSq (derivative_eval rows inverse point)).trans_le
    (Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin _ _ bounded)

/-- The original saved row box bounds and finite power slopes compute a uniform mixed reciprocal-error multiplier. -/
@[expose] def variationBound (rows : Data.Vector CoefficientPolynomial count) (box : Box)
    (radius : Fraction.Rational) : Fraction.Rational :=
  ((count : Nat) : Fraction.Rational) * sumFin (fun index : Fin count =>
    Bounds.Box.denseEvalNormMajorant (rows index) box *
      ApproximationQuotientVariation.powerSlope radius (index.val + 1))

/-- The same finite mixed reciprocal-error multiplier is nonnegative, including an empty row family. -/
theorem variationBound_nonnegative (rows : Data.Vector CoefficientPolynomial count) (box : Box)
    (radius : Fraction.Rational) (radiusNonnegative : 0 ≤ radius) :
    0 ≤ variationBound rows box radius := by
  apply Arithmetic.mul_nonneg_direct
  · exact Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)
  · have zero : sumFin (fun _ : Fin count => (0 : Fraction.Rational)) = 0 := sumFin_zero
    exact zero.symm.trans_le (Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le fun index =>
      Arithmetic.mul_nonneg_direct (Bounds.Box.denseEvalNormMajorant_pos (rows index) box).le
        (ApproximationQuotientVariation.powerSlope_nonnegative radiusNonnegative (index.val + 1)))

/-- The complete mixed sum retains a quantitative error bound against one supplied reciprocal reading.

Both reciprocal values have the same supplied disk bound. Every saved
row occurrence is multiplied by its original positive-power slope, and
the finite sum bound controls only the error; the actual coefficient
sum is unchanged and retains all mixed cross terms.
-/
theorem error (rows : Data.Vector CoefficientPolynomial count)
    (inverse : CoefficientPolynomial) (box : Box) (radius : Fraction.Rational)
    (radiusNonnegative : 0 ≤ radius) (bound : Fraction.Rational)
    (bound_eq : bound = variationBound rows box radius)
    (point reading : Canonical) (inside : box.Contains point)
    (inverseBound : normSq (inverse.eval point) ≤ radius) (readingBound : normSq reading ≤ radius) :
    normSq ((polynomial rows inverse).eval point -
      sumFin (fun index => (rows index).eval point * reading ^ (index.val + 1))) ≤
        bound * normSq (inverse.eval point - reading) := by
  rw [eval rows]
  let bounds := fun index : Fin count =>
    (Bounds.Box.denseEvalNormMajorant (rows index) box *
      ApproximationQuotientVariation.powerSlope radius (index.val + 1)) *
        normSq (inverse.eval point - reading)
  have terms : ∀ index : Fin count,
      normSq ((rows index).eval point * inverse.eval point ^ (index.val + 1) -
        (rows index).eval point * reading ^ (index.val + 1)) ≤ bounds index := by
    intro index
    have difference : (rows index).eval point * inverse.eval point ^ (index.val + 1) -
        (rows index).eval point * reading ^ (index.val + 1) =
      (rows index).eval point * (inverse.eval point ^ (index.val + 1) - reading ^ (index.val + 1)) := by ring1
    rw [difference, Gaussian.Norm.Basic.normSq_mul]
    have powerBound := ApproximationQuotientVariation.normSq_pow_sub_pow_le
      radiusNonnegative (index.val + 1) inverseBound readingBound
    have product := Arithmetic.mul_le_mul_direct
      (Bounds.Box.normSq_eval_le_denseEvalNormMajorant (rows index) inside) powerBound
      (Gaussian.Norm.Basic.normSq_nonneg _) (Bounds.Box.denseEvalNormMajorant_pos _ _).le
    exact product.trans_eq (by ring1)
  have upper := Gaussian.Norm.Sum.Indexed.normSq_sumFin_sub_le_count_mul_sumFin
    (fun index : Fin count => (rows index).eval point * inverse.eval point ^ (index.val + 1))
    (fun index : Fin count => (rows index).eval point * reading ^ (index.val + 1)) bounds terms
  have sum := sumFin_mul_right (fun index : Fin count =>
    Bounds.Box.denseEvalNormMajorant (rows index) box *
      ApproximationQuotientVariation.powerSlope radius (index.val + 1))
    (normSq (inverse.eval point - reading))
  exact upper.trans_eq (by
    rw [sum]
    change ((count : Nat) : Fraction.Rational) * (_ * _) = _
    rw [bound_eq]
    change ((count : Nat) : Fraction.Rational) * (_ * _) =
      (((count : Nat) : Fraction.Rational) * _) * _
    ring1)

/-- Two independently retained reciprocal polynomials have the original complete saved-row gap.

The two coefficient values retain their own exact polynomial readbacks.
Only the actual common point, saved rows and displayed reciprocal disk
bound are shared; no face, leaf, model or sheet parent is identified.
-/
theorem gap_le (rows : Data.Vector CoefficientPolynomial count)
    (leftInverse rightInverse leftPolynomial rightPolynomial : CoefficientPolynomial)
    (left_eq : leftPolynomial = polynomial rows leftInverse)
    (right_eq : rightPolynomial = polynomial rows rightInverse)
    (box : Box) (radius : Fraction.Rational) (radiusNonnegative : 0 ≤ radius)
    (bound : Fraction.Rational) (bound_eq : bound = variationBound rows box radius)
    (point : Canonical) (inside : box.Contains point)
    (leftBound : normSq (leftInverse.eval point) ≤ radius)
    (rightBound : normSq (rightInverse.eval point) ≤ radius) :
    normSq (leftPolynomial.eval point - rightPolynomial.eval point) ≤
      bound * normSq (leftInverse.eval point - rightInverse.eval point) := by
  have original := error rows leftInverse box radius radiusNonnegative bound bound_eq
    point (rightInverse.eval point) inside leftBound rightBound
  have firstRead := congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point) left_eq
  have lastRead := (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point) right_eq).trans
    (eval rows rightInverse point)
  exact (congrArg₂ (fun first last : Canonical => normSq (first - last)) firstRead lastRead).trans_le original

/-- Retain the actual mixed reciprocal polynomial and its original dense primitive at the same derivative owner. -/
@[expose] def preparePrimitive (rows : Data.Vector CoefficientPolynomial count) (inverse : CoefficientPolynomial)
    (box : Box) :
    (polynomial : {p : CoefficientPolynomial // p = polynomial rows inverse}) ×
      Primitive.Certificate.DensePrimitive polynomial.val box :=
  let polynomial := PowerSum.polynomial rows inverse
  let primitive := Primitive.Certificate.DensePrimitive.ofPolynomial polynomial box
  ⟨⟨polynomial, rfl⟩, primitive⟩

variable {degree : Nat.Positive.RootDegree} {source : CoefficientPolynomial}

/-- The original positive root floor, reciprocal radius and full saved-row error multiplier at an actual box. -/
@[expose] def PrimitivePayment (rows : Data.Vector CoefficientPolynomial count) (box : Box)
    (floor : Fraction.Rational) : Type :=
  (lower : {b : Fraction.Rational // b = min 1 (floor / 4) ∧ 0 < b}) ×
  (radius : {r : Fraction.Rational // r = max (1 + 4 / floor) (1 / lower.val) ∧ 0 ≤ r}) ×
    {bound : Fraction.Rational // bound = variationBound rows box radius.val ∧ 0 ≤ bound}

/-- Cache the unchanged common reciprocal radius and complete-row multiplier from an actual positive floor. -/
def preparePrimitivePayment (rows : Data.Vector CoefficientPolynomial count) (box : Box)
    (floor : Fraction.Rational) (positive : 0 < floor) : PrimitivePayment rows box floor := by
  let lower := min 1 (floor / 4)
  have lowerPositive : 0 < lower := Basic.lt_min (by decide) (Field.div_pos_direct positive (by decide))
  let radius := max (1 + 4 / floor) (1 / lower)
  have firstPositive : 0 < 1 + 4 / floor :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Field.div_nonneg_direct (by decide) positive.le)
  have radiusNonnegative : 0 ≤ radius := firstPositive.le.trans (Basic.le_max_left _ _)
  let bound := variationBound rows box radius
  exact ⟨⟨lower, rfl, lowerPositive⟩, ⟨radius, rfl, radiusNonnegative⟩,
    ⟨bound, rfl, variationBound_nonnegative rows _ _ radiusNonnegative⟩⟩

/-- The original three-field mixed primitive at one actual Model refinement.

The retained refinement, full saved-row polynomial and original
DensePrimitive have their same original identities and dependent parents.
This is an exact product view, with no new nominal model or primitive.
-/
@[expose] def MixedPrimitive (rows : Data.Vector CoefficientPolynomial count) {box : Box}
    (model : InverseRootPolynomial.Model source box degree) (inverse : Canonical)
    (inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree) (index : Nat) : Type :=
  (refined : {m : InverseRootPolynomial.Model source box degree //
    m = model.refinePower inverse inverse_eq index}) ×
  (polynomial : {p : CoefficientPolynomial // p = polynomial rows refined.val.value}) ×
    Primitive.Certificate.DensePrimitive polynomial.val box

/-- Refine the actual supplied Model once and retain its one full-row polynomial and original dense primitive. -/
@[expose] def prepareMixedPrimitive (polynomial : CoefficientPolynomial) (source_eq : polynomial = source)
    (rows : Data.Vector CoefficientPolynomial count) {box : Box}
    (model : InverseRootPolynomial.Model source box degree) (inverse : Canonical)
    (inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree) (index : Nat) :
    MixedPrimitive rows model inverse inverse_eq index := by
  cases source_eq
  let refined := model.refinePower inverse inverse_eq index
  let mixed := preparePrimitive rows refined.value box
  exact ⟨⟨refined, rfl⟩, mixed⟩

namespace MixedPrimitive

variable {rows : Data.Vector CoefficientPolynomial count} {box : Box}
  {original : InverseRootPolynomial.Model source box degree} {inverse : Canonical}
  {inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree} {index : Nat}

/-- Read the actual same retained finite Model refinement. -/
@[expose] def model (mixed : MixedPrimitive rows original inverse inverse_eq index) :
    InverseRootPolynomial.Model source box degree := mixed.1.val

/-- Read the retained complete saved-row reciprocal polynomial. -/
@[expose] def polynomial (mixed : MixedPrimitive rows original inverse inverse_eq index) : CoefficientPolynomial :=
  mixed.2.1.val

/-- Read the original DensePrimitive of that same retained full polynomial. -/
@[expose] def primitive (mixed : MixedPrimitive rows original inverse inverse_eq index) :
    Primitive.Certificate.DensePrimitive mixed.polynomial box := mixed.2.2

/-- The saved polynomial retains every original row at its same finite Model value. -/
theorem polynomial_eq (mixed : MixedPrimitive rows original inverse inverse_eq index) :
    mixed.polynomial = PowerSum.polynomial rows mixed.model.value := mixed.2.1.property

end MixedPrimitive

end Purelib.Polynomial.Dense.Gaussian.PowerSum
