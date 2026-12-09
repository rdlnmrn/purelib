module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope
public import Purelib.Integration.CertifiedProgram
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-! # Productive centered primitives on the fixed branch cap -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_le_scale quarterRadius_nonneg)
open Purelib.Geometry.Rational
open Purelib.Integration
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {original : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {source : Cap original index} {higher : 1 < curve.polynomial.natDegree}
  {coefficients : GaussianVector curve.differentialDimension}

/-- The finite primitive and both of its saved readings at zero and at the displayed branch point.

The original fixed support owns the density polynomial and parameter box.
The requested depth determines the same inverse and reciprocal model
depths throughout the primitive and both endpoint readings.
-/
@[expose] public def PointPrimitive (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) (depth : Nat) : Type :=
  (primitive : DensePrimitive
    (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth) support.cap.box) ×
  {readings : Canonical × Canonical // readings.1 = primitive.value.eval 0 ∧
      readings.2 = primitive.value.eval point}

/-- Compute the finite primitive once and retain its actual endpoint evaluations. -/
public def preparePointPrimitive (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) (depth : Nat) :
    support.PointPrimitive rows point depth :=
  let density := rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth
  let primitive := DensePrimitive.ofPolynomial density support.cap.box
  ⟨primitive, ⟨(primitive.value.eval 0, primitive.value.eval point), rfl, rfl⟩⟩

/-- The prepared point retains the finite antiderivative of the shared density at its depth. -/
public theorem preparePointPrimitive_primitive (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) (depth : Nat) :
    (support.preparePointPrimitive rows point depth).1 =
      DensePrimitive.ofPolynomial
        (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth)
        support.cap.box := by
  rfl

namespace PointPrimitive

variable {support : FixedSlopeSupport source higher} {rows : curve.RowPolynomials coefficients}
  {point : Canonical} {depth : Nat}

/-- Subtract the two retained endpoint readings of this same primitive. -/
@[expose] public def increment (model : support.PointPrimitive rows point depth) : Canonical :=
  model.2.val.2 - model.2.val.1

/-- The cached increment is the same finite primitive's centered value. -/
public theorem increment_eq (model : support.PointPrimitive rows point depth) :
    model.increment = model.1.value.eval point - model.1.value.eval 0 :=
  congrArg₂ (· - ·) model.2.property.2 model.2.property.1

end PointPrimitive

/-- A nonnegative uniform scale for comparing all density depths on this same cap. -/
private def densityScale (support : FixedSlopeSupport source higher) (rows : curve.RowPolynomials coefficients) :
    Fraction.Rational := max 1 (rows.polynomialDensityError support.anchor support.cap.box 0 0 0)

/-- The displayed positive floor makes the same density scale nonnegative. -/
private theorem densityScale_nonneg (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) : 0 ≤ support.densityScale rows :=
  (show (0 : Fraction.Rational) ≤ 1 by decide).trans (Basic.le_max_left _ _)

/-- Compare both finite densities at one original paid sample at the same branch parameter. -/
private theorem density_gap (support : FixedSlopeSupport source higher) (rows : curve.RowPolynomials coefficients)
    (point : Canonical) (inside : support.cap.box.Contains point) (first last : Nat) :
    normSq ((rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * first) first).eval point -
      (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * last) last).eval point) ≤
      2 * (quarterRadius (support.densityScale rows) first + quarterRadius (support.densityScale rows) last) := by
  let coordinate := (support.cap.point point inside).coordinate
  let stage := max (max first last) support.anchor.stage
  let actual := (sheets : Canonical) *
    ((curve.clearedPolynomial coefficients rows (coordinate.paidReading stage)).eval point /
      (GCD.derivative curve.polynomial).eval (coordinate.paidReading stage))
  have stages : max first last ≤ stage := Nat.Order.le_max_left _ _
  have paid : quarterRadius 1 stage ≤ support.anchor.targetBudget :=
    (quarterRadius_antitone (by decide) (Nat.Order.le_max_right (max first last) support.anchor.stage)).trans
      support.anchor.paid
  have compare (depth : Nat) (later : depth ≤ stage) :
      normSq ((rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth).eval point -
        actual) ≤ quarterRadius (support.densityScale rows) depth := by
    have bound := (support.density_error_le rows inside coordinate (2 * depth) depth stage paid).trans
      (rows.polynomialDensityError_le_quarter support.anchor support.cap.box later)
    exact bound.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right (1 : Fraction.Rational) _)
      (quarterRadius_nonneg (by decide) depth)).trans_eq (by
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, Fraction.Field.one_mul]
        rfl))
  have left := compare first ((Nat.Order.le_max_left first last).trans stages)
  have right := compare last ((Nat.Order.le_max_right first last).trans stages)
  exact (normSq_sub_le_via _ actual _).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct left ((normSq_sub_symm _ _).trans_le right)) (by decide))

/-- The refined cap contains the zero parameter of its same retained branch center. -/
private theorem zero_in_cap (support : FixedSlopeSupport source higher) : support.cap.box.Contains 0 := by
  have upper := support.cap.radius_positive.le
  have lower := Arithmetic.neg_le_neg_direct upper
  change -support.cap.radius ≤ (0 : Fraction.Rational) at lower
  exact ⟨lower, upper, lower, upper⟩

/-- Bound every density depth using the fixed support and its original depth-zero polynomial.

The comparison scale pays the difference from depth zero. The exact
coefficient bound of the original depth-zero polynomial pays its value
on the same parameter box.
-/
public def densityValueCeiling (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) : Fraction.Rational :=
  8 * support.densityScale rows + 2 * Bounds.Box.denseEvalNormBound
    (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive 0 0) support.cap.box

/-- The retained density evaluation is below the same bound at every finite depth. -/
public theorem density_value_le (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) {point : Canonical} (inside : support.cap.box.Contains point)
    (depth : Nat) :
    normSq ((rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth).eval point) ≤
      support.densityValueCeiling rows := by
  let ground := rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive 0 0
  let first := (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth).eval point
  let last := ground.eval point
  let scale := support.densityScale rows
  let ceiling := Bounds.Box.denseEvalNormBound ground support.cap.box
  have nonnegative := support.densityScale_nonneg rows
  have gap : normSq (first - last) ≤ 2 * (scale + scale) :=
    (support.density_gap rows point inside depth 0).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (quarterRadius_le_scale nonnegative depth)
          (quarterRadius_le_scale nonnegative 0)) (by decide))
  have anchor : normSq (last - 0) ≤ ceiling :=
    (congrArg normSq (Gaussian.Basic.sub_zero last)).trans_le
      (Bounds.Box.normSq_eval_le_denseEvalNormBound ground inside)
  calc
    normSq first = normSq (first - 0) := (congrArg normSq (Gaussian.Basic.sub_zero first)).symm
    _ ≤ 2 * (normSq (first - last) + normSq (last - 0)) := normSq_sub_le_via first last 0
    _ ≤ 2 * (2 * (scale + scale) + ceiling) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct gap anchor) (by decide)
    _ = support.densityValueCeiling rows := by
      change 2 * (2 * (scale + scale) + ceiling) = 8 * scale + 2 * ceiling
      ring1

/-- The fixed span calculation uses a nonnegative density ceiling. -/
public theorem densityValueCeiling_nonnegative (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) : 0 ≤ support.densityValueCeiling rows :=
  (normSq_nonneg _).trans (support.density_value_le rows support.zero_in_cap 0)

/-- Compare two actual finite primitive states along the same ordered segment from zero to the branch point. -/
private theorem primitive_gap (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) (inside : support.cap.box.Contains point)
    (first last : Nat) (left : support.PointPrimitive rows point first)
    (right : support.PointPrimitive rows point last) :
    normSq (left.increment - right.increment) ≤
      4 * (quarterRadius (support.densityScale rows) first + quarterRadius (support.densityScale rows) last) *
        normSq point := by
  let interval : Interval.Bounds := ⟨0, 1, by decide⟩
  let direction := point - 0
  have lineInside (t : Fraction.Rational) (unit : interval.Contains t) :
      support.cap.box.Contains (Affine.line 0 direction t) :=
    Box.contains_line (support.zero_in_cap) inside unit
  let bound := 2 * (quarterRadius (support.densityScale rows) first + quarterRadius (support.densityScale rows) last)
  have uniform (t : Fraction.Rational) (unit : interval.Contains t) :=
    support.density_gap rows (Affine.line 0 direction t) (lineInside t unit) first last
  have compared := Primitive.Segment.Comparison.DensePrimitive.difference_increment_le
    left.1 right.1 (1 : Canonical) 0 direction Gaussian.Norm.Basic.normSq_one interval lineInside lineInside
    bound (fun t unit => by simpa only [_root_.one_mul] using uniform t unit)
    (first := 1) (last := 0) (by decide) (by decide)
  have normalized : normSq ((left.1.value.eval point - left.1.value.eval 0) -
        (right.1.value.eval point - right.1.value.eval 0)) ≤
      2 * bound * normSq point * (1 - 0) ^ 2 := by
    have finishRead : Affine.line 0 direction 1 = point := Affine.line_one 0 point
    have startRead : Affine.line 0 direction 0 = 0 := Affine.line_zero 0 direction
    rw [finishRead, startRead, Gaussian.Basic.one_mul] at compared
    have directionRead : direction = point := Gaussian.Basic.sub_zero point
    rw [directionRead] at compared
    exact compared
  exact (congrArg₂ (fun a b => normSq (a - b)) left.increment_eq right.increment_eq).trans_le
    (normalized.trans_eq (by unfold bound; ring1))

/-- The whole-segment primitive comparison pays this geometric scale at the displayed branch point. -/
public def primitiveScale (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) : Fraction.Rational :=
  8 * support.densityScale rows * normSq point

/-- The original comparison and point quadrance make the primitive scale nonnegative. -/
private theorem primitiveScale_nonneg (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) : 0 ≤ support.primitiveScale rows point :=
  Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) (support.densityScale_nonneg rows))
    (normSq_nonneg _)

/-- The cache operations use the retained endpoint difference and the actual quarter-power depth. -/
@[expose] public def primitiveOperations (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) :
    CertifiedProgram.ModelOperations ((depth : Nat) × support.PointPrimitive rows point depth) :=
  ⟨fun stage => stage.2.increment, fun stage => quarterRadius (support.primitiveScale rows point) stage.1⟩

/-- Prepare the productive centered primitive on the same fixed support at this original branch point.

Each cache retains one finite primitive and both evaluated endpoints.
The original paid density comparison gives the geometric rate on the
entire center-to-point segment, so a finite request can use that same
fixed support at any requested positive accuracy.
-/
public def preparePrimitiveProgram (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) (inside : support.cap.box.Contains point) :
    CertifiedProgram.Program (support.primitiveOperations rows point) := by
  let scale := support.primitiveScale rows point
  have scaleNonnegative := support.primitiveScale_nonneg rows point
  let prepare (depth : Nat) : CertifiedProgram.CachedModel (support.primitiveOperations rows point) :=
    let model := support.preparePointPrimitive rows point depth
    ⟨⟨depth, model⟩, model.increment, rfl, quarterRadius scale depth, rfl⟩
  let initial := prepare 0
  let stage : Nat → CertifiedProgram.CachedModel (support.primitiveOperations rows point)
    | 0 => initial
    | depth + 1 => prepare (depth + 1)
  have read (depth : Nat) : stage depth = prepare depth := by
    cases depth <;> rfl
  have close {earlier later : Nat} (order : earlier ≤ later) :
      normSq ((stage later).sample - (stage earlier).sample) ≤ quarterRadius scale earlier := by
    rw [read later, read earlier]
    have compared := support.primitive_gap rows point inside later earlier
      (support.preparePointPrimitive rows point later) (support.preparePointPrimitive rows point earlier)
    have smaller := quarterRadius_antitone (support.densityScale_nonneg rows) order
    have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct smaller (Basic.le_refl (quarterRadius (support.densityScale rows) earlier)))
        (show (0 : Fraction.Rational) ≤ 4 by decide)) (normSq_nonneg point)
    exact compared.trans (paid.trans_eq (by
      simp only [quarterRadius_eq_mul_pow]
      dsimp only [scale, primitiveScale]
      ring1))
  let centerBound := 2 * (scale + normSq initial.sample)
  have centerNonnegative : 0 ≤ centerBound :=
    Arithmetic.mul_nonneg_direct (by decide) (add_nonnegative scaleNonnegative (normSq_nonneg _))
  have bounded (depth : Nat) : normSq (stage depth).sample ≤ centerBound := by
    have movement := close (earlier := 0) (later := depth) (Nat.zero_le depth)
    have zeroRadius : quarterRadius scale 0 = scale := by
      rw [quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct]
    have moved : normSq ((stage depth).sample - initial.sample) ≤ scale := movement.trans_eq zeroRadius
    have via := normSq_sub_le_via (stage depth).sample initial.sample (0 : Canonical)
    have normalized : normSq (stage depth).sample ≤
        2 * (normSq ((stage depth).sample - initial.sample) + normSq initial.sample) :=
      ((congrArg normSq (Gaussian.Basic.sub_zero (stage depth).sample)).symm.trans_le via).trans_eq
        (congrArg (fun sample : Canonical => 2 * (normSq ((stage depth).sample - initial.sample) + normSq sample))
          (Gaussian.Basic.sub_zero initial.sample))
    exact normalized.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct moved (Basic.le_refl _)) (by decide))
  exact ⟨stage, scale, scaleNonnegative, (fun depth => by rw [read depth]),
    close, centerBound, centerNonnegative, bounded⟩

/-- Every program stage retains the finite primitive prepared at that same displayed depth. -/
public theorem primitiveProgram_model (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) (inside : support.cap.box.Contains point)
    (depth : Nat) :
    ((support.preparePrimitiveProgram rows point inside).stage depth).model =
      ⟨depth, support.preparePointPrimitive rows point depth⟩ := by
  cases depth <;> rfl

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
