module
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Source.Based
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Source.Frames
import Purelib.Integration.Program.Gaussian.Admission

import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.RationalFunctions.Curve.Turning.HalfPlane
import Purelib.Algebra.Quadratic.Pair.Scale

/-!
# Transport chord observations

Derive the original chord comparison from the retained traversal and coordinate caches.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry.AngularSource.Traversal.Chord

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry (AngularSource)
open Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry.AngularSource
open Purelib.RationalFunctions.Curve.Canonical

/-- The actual Cayley endpoint has midpoint real coordinate one after its retained constant action. -/
private theorem cayley_midpoint {parameter : Rational} (positive : 0 < parameter) (half : Rational) :
    ((Circle.quadratic parameter).point half).re +
      parameter * half * ((Circle.quadratic parameter).point half).im = 1 := by
  let denominator := 1 + parameter * half ^ 2
  have coordinates := Circle.quadratic_point_coordinates positive half
  apply Fraction.Field.mul_right_cancel_of_ne (Circle.quadratic_denominator_pos positive half).ne'
  exact (show (((Circle.quadratic parameter).point half).re +
    parameter * half * ((Circle.quadratic parameter).point half).im) * denominator =
      ((Circle.quadratic parameter).point half).re * denominator +
        parameter * half * (((Circle.quadratic parameter).point half).im * denominator) by ring1).trans
    ((congrArg₂ (fun real imaginary : Rational => real + parameter * half * imaginary)
      coordinates.1 coordinates.2).trans (by ring1))

/-- The supplied original segment preparation retains its true cleared affine coordinate tables. -/
private theorem chord_coordinates {curve : RationalCurve} (endpoint : Canonical)
    (original : curve = Line.segment 1 endpoint) (prepared : Prepared curve 0 1) (time : Rational) :
    prepared.edge.realPart.eval time = 1 + time * (endpoint.re - 1) ∧
      prepared.edge.imagPart.eval time = time * endpoint.im := by
  cases original
  exact ⟨Line.segment_edge_real 1 endpoint prepared time,
    (Line.segment_edge_imaginary 1 endpoint prepared time).trans (by change 0 + time * (_ - 0) = _; ring1)⟩

/-- A genuine midpoint endpoint identity makes the affine pivot constant throughout the whole parameter line. -/
private theorem affine_pivot (parameter half real imaginary time : Rational)
    (endpoint : real + parameter * half * imaginary = 1) :
    1 + time * (real - 1) + parameter * half * (time * imaginary) = 1 :=
  (show 1 + time * (real - 1) + parameter * half * (time * imaginary) =
    1 + time * (real + parameter * half * imaginary - 1) by ring1).trans
      ((congrArg (fun value : Rational => 1 + time * (value - 1)) endpoint).trans (by ring1))

/-- The two genuine signed half-width expressions agree before any dependent cache indices are introduced. -/
private theorem half_sign (frozen width : Rational) : -(frozen * width / 2) = (-frozen * width / 2) * 1 := by
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

set_option genInjectivity false in
/-- Retained midpoint coordinate polynomials, their derivatives and quotient bounds. -/
structure CoordinatesData where
  /-- The retained midpoint pivot polynomial. -/
  pivot : DensePolynomial Rational
  /-- The retained midpoint transverse polynomial. -/
  transverse : DensePolynomial Rational
  /-- Formal derivative of the retained pivot polynomial. -/
  pivotDerivative : DensePolynomial Rational
  /-- Formal derivative of the retained transverse polynomial. -/
  transverseDerivative : DensePolynomial Rational
  /-- Completed original quotient bounds on the four retained polynomial arrays. -/
  values : Quotient.Values transverse pivot transverseDerivative pivotDerivative
    (⟨0, 1, by decide⟩ : Interval.Bounds)

set_option genInjectivity false in
/-- Exact factory equations certifying retained chord midpoint coordinate caches. -/
structure CoordinatesLaws {curve : RationalCurve} {parameter : Rational}
    (prepared : Prepared curve 0 1) (action : Pair Rational parameter)
    (data : CoordinatesData) : Prop where
  /-- The pivot polynomial retains its exact original linear combination. -/
  pivot_eq : data.pivot =
    DensePolynomial.scale action.re prepared.edge.realPart +
      DensePolynomial.scale (-parameter * action.im) prepared.edge.imagPart
  /-- The transverse polynomial retains its exact original linear combination. -/
  transverse_eq : data.transverse =
    DensePolynomial.scale action.re prepared.edge.imagPart +
      DensePolynomial.scale action.im prepared.edge.realPart
  /-- The pivot derivative retains its exact polynomial derivative equation. -/
  pivotDerivative_eq : data.pivotDerivative = Derivative.derivative data.pivot
  /-- The transverse derivative retains its exact polynomial derivative equation. -/
  transverseDerivative_eq : data.transverseDerivative = Derivative.derivative data.transverse
  /-- The quotient bounds retain their exact original constructor equation. -/
  values_eq : data.values = Quotient.Values.ofPolynomials
    data.transverse data.pivot data.transverseDerivative data.pivotDerivative ⟨0, 1, by decide⟩

set_option genInjectivity false in
/-- A retained chord preparation and constant action determine their actual midpoint coordinate caches.

The original preparation and multiplier index all four polynomial arrays
and the six quotient bounds, each with its exact constructor equation.
-/
structure Coordinates {curve : RationalCurve} {parameter : Rational}
    (prepared : Prepared curve 0 1) (action : Pair Rational parameter) where
  /-- The five retained midpoint coordinate polynomials and quotient bounds. -/
  data : CoordinatesData
  /-- The exact constructor equations for the retained coordinate caches. -/
  laws : CoordinatesLaws prepared action data

namespace Coordinates

/-- The retained midpoint pivot polynomial. -/
abbrev pivot {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) : DensePolynomial Rational :=
  coordinates.data.pivot

/-- The retained midpoint transverse polynomial. -/
abbrev transverse {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) : DensePolynomial Rational :=
  coordinates.data.transverse

/-- Formal derivative of the retained pivot polynomial. -/
abbrev pivotDerivative {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) : DensePolynomial Rational :=
  coordinates.data.pivotDerivative

/-- Formal derivative of the retained transverse polynomial. -/
abbrev transverseDerivative {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) : DensePolynomial Rational :=
  coordinates.data.transverseDerivative

/-- Completed original quotient bounds on the four retained polynomial arrays. -/
abbrev values {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) :
    Quotient.Values coordinates.transverse coordinates.pivot coordinates.transverseDerivative
      coordinates.pivotDerivative (⟨0, 1, by decide⟩ : Interval.Bounds) :=
  coordinates.data.values

/-- The pivot polynomial retains its exact original linear combination. -/
theorem pivot_original {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) :
    coordinates.pivot =
      DensePolynomial.scale action.re prepared.edge.realPart +
        DensePolynomial.scale (-parameter * action.im) prepared.edge.imagPart :=
  coordinates.laws.pivot_eq

/-- The transverse polynomial retains its exact original linear combination. -/
theorem transverse_original {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) :
    coordinates.transverse =
      DensePolynomial.scale action.re prepared.edge.imagPart +
        DensePolynomial.scale action.im prepared.edge.realPart :=
  coordinates.laws.transverse_eq

/-- The pivot derivative retains its exact polynomial derivative equation. -/
theorem pivotDerivative_original {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) :
    coordinates.pivotDerivative = Derivative.derivative coordinates.pivot :=
  coordinates.laws.pivotDerivative_eq

/-- The transverse derivative retains its exact polynomial derivative equation. -/
theorem transverseDerivative_original {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) :
    coordinates.transverseDerivative = Derivative.derivative coordinates.transverse :=
  coordinates.laws.transverseDerivative_eq

/-- The quotient bounds retain their exact original constructor equation. -/
theorem values_original {curve : RationalCurve} {parameter : Rational}
    {prepared : Prepared curve 0 1} {action : Pair Rational parameter}
    (coordinates : Coordinates prepared action) :
    coordinates.values = Quotient.Values.ofPolynomials coordinates.transverse coordinates.pivot
      coordinates.transverseDerivative coordinates.pivotDerivative ⟨0, 1, by decide⟩ :=
  coordinates.laws.values_eq

end Coordinates

/-- Compute each genuinely missing action table, its formal derivative and quotient bounds once.

The supplied preparation is adopted directly. No curve, source programme,
head or winding scan is constructed by this coordinate operation.
-/
def prepareCoordinates {curve : RationalCurve} {parameter : Rational}
    (prepared : Prepared curve 0 1) (action : Pair Rational parameter) : Coordinates prepared action :=
  let pivot := DensePolynomial.scale action.re prepared.edge.realPart +
    DensePolynomial.scale (-parameter * action.im) prepared.edge.imagPart
  let transverse := DensePolynomial.scale action.re prepared.edge.imagPart +
    DensePolynomial.scale action.im prepared.edge.realPart
  let pivotDerivative := Derivative.derivative pivot
  let transverseDerivative := Derivative.derivative transverse
  let values := Quotient.Values.ofPolynomials transverse pivot transverseDerivative pivotDerivative ⟨0, 1, by decide⟩
  ⟨⟨pivot, transverse, pivotDerivative, transverseDerivative, values⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The complete coordinate factory retains its exact supplied preparation, action and all six constructed caches. -/
theorem prepareCoordinates_original {curve : RationalCurve} {parameter : Rational}
    (prepared : Prepared curve 0 1) (action : Pair Rational parameter) :
    prepareCoordinates prepared action =
      let pivot := DensePolynomial.scale action.re prepared.edge.realPart +
        DensePolynomial.scale (-parameter * action.im) prepared.edge.imagPart
      let transverse := DensePolynomial.scale action.re prepared.edge.imagPart +
        DensePolynomial.scale action.im prepared.edge.realPart
      let pivotDerivative := Derivative.derivative pivot
      let transverseDerivative := Derivative.derivative transverse
      let values := Quotient.Values.ofPolynomials transverse pivot transverseDerivative pivotDerivative
        ⟨0, 1, by decide⟩
      (⟨⟨pivot, transverse, pivotDerivative, transverseDerivative, values⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩ :
        Coordinates prepared action) := by
  rfl

/-- Genuine affine tables and midpoint incidence give the whole retained pivot polynomial its constant value one. -/
private theorem chord_pivot_of_coordinates {curve : RationalCurve} {parameter : Rational}
    (endpoint : Canonical) (original : curve = Line.segment 1 endpoint) (prepared : Prepared curve 0 1)
    (action : Pair Rational parameter) (first : action.re = 1) (coordinates : Coordinates prepared action)
    (incidence : endpoint.re - parameter * action.im * endpoint.im = 1) (time : Rational) :
    coordinates.pivot.eval time = 1 := by
  have old := chord_coordinates endpoint original prepared time
  rewrite [coordinates.pivot_original, DensePolynomial.eval_add, DensePolynomial.eval_scale,
    DensePolynomial.eval_scale, old.1, old.2, first]
  have endpointAction : endpoint.re + parameter * (-action.im) * endpoint.im = 1 :=
    (show endpoint.re + parameter * (-action.im) * endpoint.im =
      endpoint.re - parameter * action.im * endpoint.im by ring1).trans incidence
  exact (show _ = 1 + time * (endpoint.re - 1) +
    parameter * (-action.im) * (time * endpoint.im) by ring1).trans
    (affine_pivot parameter (-action.im) endpoint.re endpoint.im time endpointAction)

/-- Constant-action tables read their physical quotient with the genuine clearing removed. -/
private theorem quotient_position {curve : RationalCurve} {parameter : Rational}
    (prepared : Prepared curve 0 1) (action : Pair Rational parameter)
    (pivot transverse : DensePolynomial Rational)
    (pivotOriginal : pivot = DensePolynomial.scale action.re prepared.edge.realPart +
      DensePolynomial.scale (-parameter * action.im) prepared.edge.imagPart)
    (transverseOriginal : transverse = DensePolynomial.scale action.re prepared.edge.imagPart +
      DensePolynomial.scale action.im prepared.edge.realPart)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    transverse.eval time / pivot.eval time =
      (action * prepared.position parameter time).im / (action * prepared.position parameter time).re := by
  have coordinates := prepared.quadratic_similarity_coordinates action pivot transverse
    pivotOriginal transverseOriginal time
  have value := prepared.value_eq parameter time defined
  have actual := coordinates.trans ((congrArg (action * ·) value).trans
    (Pair.mul_scale (curve.denominatorAt time).normSq action (prepared.position parameter time)))
  have real : pivot.eval time =
      (curve.denominatorAt time).normSq * (action * prepared.position parameter time).re :=
    congrArg Pair.re actual
  have imaginary : transverse.eval time =
      (curve.denominatorAt time).normSq * (action * prepared.position parameter time).im :=
    congrArg Pair.im actual
  rewrite [imaginary, real]
  have factorNonzero : (curve.denominatorAt time).normSq ≠ 0 := fun zero =>
    (Purelib.Data.Gaussian.Norm.Basic.normSq_pos defined).ne'
      ((Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical _).trans zero)
  exact Fraction.Field.mul_div_mul_left_direct _ _ _ factorNonzero

/-- The SAME physical endpoint gives equal constant-action quotients despite independent original clearing tables. -/
private theorem quotient_same_point {first second : RationalCurve} {parameter : Rational}
    (left : Prepared first 0 1) (right : Prepared second 0 1) (action : Pair Rational parameter)
    (leftPivot leftTransverse rightPivot rightTransverse : DensePolynomial Rational)
    (leftPivotOriginal : leftPivot = DensePolynomial.scale action.re left.edge.realPart +
      DensePolynomial.scale (-parameter * action.im) left.edge.imagPart)
    (leftTransverseOriginal : leftTransverse = DensePolynomial.scale action.re left.edge.imagPart +
      DensePolynomial.scale action.im left.edge.realPart)
    (rightPivotOriginal : rightPivot = DensePolynomial.scale action.re right.edge.realPart +
      DensePolynomial.scale (-parameter * action.im) right.edge.imagPart)
    (rightTransverseOriginal : rightTransverse = DensePolynomial.scale action.re right.edge.imagPart +
      DensePolynomial.scale action.im right.edge.realPart)
    (time : Rational) (leftDefined : first.denominatorAt time ≠ 0)
    (rightDefined : second.denominatorAt time ≠ 0) (samePoint : first.point time = second.point time) :
    leftTransverse.eval time / leftPivot.eval time = rightTransverse.eval time / rightPivot.eval time :=
  (quotient_position left action leftPivot leftTransverse
    leftPivotOriginal leftTransverseOriginal time leftDefined).trans
    ((congrArg (fun point : Canonical =>
      (action * (⟨point.re, point.im⟩ : Pair Rational parameter)).im /
        (action * (⟨point.re, point.im⟩ : Pair Rational parameter)).re) samePoint).trans
      (quotient_position right action rightPivot rightTransverse
        rightPivotOriginal rightTransverseOriginal time rightDefined).symm)

/-- A genuine retained numerator square bound yields its positive executable quotient window. -/
private theorem scalar_radius (numerator denominator bound : Rational) (bounded : numerator ^ 2 ≤ bound)
    (floor : 1 ≤ denominator) :
    0 < 1 + bound ∧ -(1 + bound) ≤ numerator / denominator ∧ numerator / denominator ≤ 1 + bound := by
  have nonnegative : 0 ≤ bound := (Arithmetic.sq_nonneg_direct numerator).trans bounded
  have positive : 0 < 1 + bound :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) nonnegative
  have remainder : 0 ≤ 1 + bound + bound ^ 2 :=
    Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) nonnegative)
      (Arithmetic.sq_nonneg_direct bound)
  have increase : bound ≤ (1 + bound) ^ 2 :=
    (show bound = bound + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl _) remainder).trans_eq (by ring1))
  have square : numerator ^ 2 ≤ (1 + bound) ^ 2 := bounded.trans increase
  have upper := Arithmetic.nonnegative_le_of_sq_le_sq positive.le square
  have lower : -(1 + bound) ≤ numerator :=
    (Arithmetic.neg_le_neg_direct
      (Arithmetic.nonnegative_le_of_sq_le_sq positive.le
        ((show (-numerator) ^ 2 = numerator ^ 2 by ring1).trans_le square))).trans_eq (by ring1)
  have denominatorPositive : 0 < denominator := (by decide : (0 : Rational) < 1).trans_le floor
  refine ⟨positive, ?_, ?_⟩
  · apply Field.le_div_iff_pos denominatorPositive |>.mpr
    have negative : -(1 + bound) ≤ 0 :=
      (Arithmetic.neg_le_neg_direct positive.le).trans_eq (by ring1)
    exact ((Arithmetic.mul_le_mul_of_nonpositive_left floor negative).trans_eq
      (Fraction.Field.mul_one_direct _)).trans lower
  · apply Field.div_le_iff_pos denominatorPositive |>.mpr
    exact upper.trans
      ((show 1 + bound = (1 + bound) * 1 by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct floor positive.le))

/-- A retained numerator Horner budget is nonnegative from its genuine square estimate at zero. -/
private theorem numerator_nonnegative (numerator : DensePolynomial Rational) (bounds : Horner)
    (original : bounds = Lipschitz.denseHornerSqBounds numerator (⟨0, 1, by decide⟩ : Interval.Bounds)) :
    0 ≤ bounds.value := by
  have sampled := Lipschitz.eval_sq_le numerator (⟨0, 1, by decide⟩ : Interval.Bounds)
    (show (⟨0, 1, by decide⟩ : Interval.Bounds).Contains 0 from ⟨by decide, by decide⟩)
  exact (Arithmetic.sq_nonneg_direct (numerator.eval 0)).trans
    (sampled.trans_eq (congrArg (fun bounds => bounds.value) original.symm))

/-- One actual positive pivot and retained numerator budget give its full normalized quotient window. -/
private theorem quotient_range (numerator : DensePolynomial Rational) (bounds : Horner)
    (original : bounds = Lipschitz.denseHornerSqBounds numerator (⟨0, 1, by decide⟩ : Interval.Bounds))
    (denominator radius time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (floor : 1 ≤ denominator) (radiusLower : 1 + bounds.value ≤ radius) :
    -radius ≤ numerator.eval time / denominator ∧ numerator.eval time / denominator ≤ radius := by
  have sampled := Lipschitz.eval_sq_le numerator (⟨0, 1, by decide⟩ : Interval.Bounds)
    (show (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time from ⟨lower, upper⟩)
  have bounded : numerator.eval time ^ 2 ≤ bounds.value :=
    sampled.trans_eq (congrArg (fun bounds => bounds.value) original.symm)
  have actual := scalar_radius (numerator.eval time) denominator bounds.value bounded floor
  exact ⟨(Arithmetic.neg_le_neg_direct radiusLower).trans actual.2.1, actual.2.2.trans radiusLower⟩

/-- A supplied genuine segment retains its unit denominator at every original parameter. -/
private theorem chord_defined {curve : RationalCurve} (endpoint : Canonical)
    (original : curve = Line.segment 1 endpoint) (time : Rational) : curve.denominatorAt time ≠ 0 := by
  cases original
  exact Line.segment_defined 1 endpoint time

/-- True segment point laws retain both endpoints of the SAME supplied chord. -/
private theorem chord_endpoints {curve : RationalCurve} (endpoint : Canonical)
    (original : curve = Line.segment 1 endpoint) : curve.point 0 = 1 ∧ curve.point 1 = endpoint := by
  cases original
  constructor
  · exact (Line.segment_point 1 endpoint 0).trans (by
      apply Purelib.Data.Gaussian.Basic.ext
      · change (1 : Canonical).re + 0 * _ = (1 : Canonical).re
        ring1
      · change (1 : Canonical).im + 0 * _ = (1 : Canonical).im
        ring1)
  · exact (Line.segment_point 1 endpoint 1).trans (by
      apply Purelib.Data.Gaussian.Basic.ext
      · change (1 : Canonical).re + 1 * (endpoint.re - (1 : Canonical).re) = endpoint.re
        ring1
      · change (1 : Canonical).im + 1 * (endpoint.im - (1 : Canonical).im) = endpoint.im
        ring1)

/-- The original normalization reads its exact supplied unit-interval parameter. -/
private theorem normalize_unit (numerator denominator : DensePolynomial Rational) (radius factor time : Rational) :
    Quotient.normalize numerator denominator (⟨0, 1, by decide⟩ : Interval.Bounds) radius factor time =
      factor * (numerator.eval time / denominator.eval time + radius) := by
  rewrite [Quotient.normalize_eq, show (0 : Rational) + (1 - 0) * time = time by ring1]
  rfl

/-- The retained scalar minus one has its genuine negative action on every original Gaussian value. -/
private theorem minus_one (value : Canonical) : -value = (-1 : Canonical) * value := by ring1

/-- Construct the genuinely missing common primitive programme from its actual finite quadratic interval source. -/
private def kernelProgram (parameter : Rational) (positive : 0 < parameter) (radius : Rational) :=
  let source := Circle.Source.quadraticInterval parameter positive (-radius) radius
  source.program.scale (⟨-1 / 2, 0⟩ : Canonical)

/-- The common primitive retains the complete original interval factory and its single signed scale view. -/
private theorem kernelProgram_original (parameter : Rational) (positive : 0 < parameter) (radius : Rational) :
    kernelProgram parameter positive radius =
      let source := Circle.Source.quadraticInterval parameter positive (-radius) radius
      source.program.scale (⟨-1 / 2, 0⟩ : Canonical) := rfl

/-- The actual finite signed quadratic kernel programme is admitted by its original coefficient tables. -/
private theorem kernelProgram_admitted (parameter : Rational) (positive : 0 < parameter) (radius : Rational) :
    (kernelProgram parameter positive radius).Admits (fun time => (-1 : Canonical) *
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)) := by
  let commonSource := Circle.Source.quadraticInterval parameter positive (-radius) radius
  have actual := (commonSource.admits (fun _ _ _ => Circle.quadraticKernel_defined positive _)).scale
    (⟨-1 / 2, 0⟩ : Canonical)
  apply actual.congr
  intro time _ _
  change (⟨-1 / 2, 0⟩ : Canonical) * ((⟨radius - -radius, 0⟩ : Canonical) *
    (Circle.quadraticKernel parameter).eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate
      (-radius + (radius - -radius) * time))) = _
  rewrite [Circle.quadraticKernel_eval positive]
  apply Purelib.Data.Gaussian.Basic.ext
  · change (-1 / 2 : Rational) * ((radius - -radius) * (2 / _) - 0 * 0) - 0 * _ =
      (-1 : Rational) * (2 * radius / _) - 0 * 0
    rewrite [show radius - -radius = 2 * radius by ring1]
    calc
      _ = ((-1 / 2 : Rational) * 2) * (2 * radius /
          (1 + parameter * (-radius + 2 * radius * time) ^ 2)) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by rewrite [show (-1 / 2 : Rational) * 2 = -1 by decide]; ring1
  · change (-1 / 2 : Rational) * ((radius - -radius) * 0 + 0 * _) + 0 * _ = (-1 : Rational) * 0 + 0 * _
    ring1

section EntryGeometry

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {differential : path.curve.Differential} {coefficient : Rational → Rational}
  {parameter : Rational} {normalizerFamily : Rational → RationalMap}
  {entry : Word.Entry scale path differential coefficient (Step.Gram.rotation parameter) normalizerFamily}
  {factory : Word.Entry.AngularSource.Factory} (source : AngularSource entry factory)
  (traversal : Traversal.Preparation source) (positive : 0 < parameter)
  {chord : RationalCurve} (endpoint : Canonical) (chordOriginal : chord = Line.segment 1 endpoint)
  (chordPrepared : Prepared chord 0 1)
  (endpointOriginal : endpoint = (Traversal.curve source traversal).point 1)
  (sourceCoordinates : Traversal.MidpointCache source traversal)
  (chordCoordinates : Coordinates chordPrepared (Traversal.midpointMultiplier source))

include positive endpointOriginal in
/-- Original source and endpoint caches derive their genuine constant midpoint incidence. -/
private theorem entry_endpoint_pivot : endpoint.re - parameter * (Traversal.midpointMultiplier source).im *
    endpoint.im = 1 := by
  let half := -source.frozen * source.width / 2
  have actual := cayley_midpoint positive (half * 1)
  have endpointValue := endpointOriginal.trans (Traversal.point_circle source traversal 1 positive)
  have scalar : -(Traversal.midpointMultiplier source).im = half * 1 := half_sign source.frozen source.width
  exact (show endpoint.re - parameter * (Traversal.midpointMultiplier source).im * endpoint.im =
    endpoint.re + parameter * (-(Traversal.midpointMultiplier source).im) * endpoint.im by ring1).trans
    ((congrArg₂ (fun point : Canonical => fun scalar : Rational =>
      point.re + parameter * scalar * point.im) endpointValue scalar).trans actual)

include positive endpointOriginal chordOriginal in
/-- The actual low-owner chord cache has pivot one, derived from true source endpoint incidence. -/
private theorem entry_chord_pivot (time : Rational) : chordCoordinates.pivot.eval time = 1 :=
  chord_pivot_of_coordinates (curve := chord) (parameter := parameter)
    endpoint chordOriginal chordPrepared (Traversal.midpointMultiplier source) rfl chordCoordinates
    (entry_endpoint_pivot source traversal positive endpoint endpointOriginal) time

/-- The two original curves remain distinct supplied owners in the finite primitive comparison. -/
private def entryCurves : Fin 2 → RationalCurve :=
  Fin.cases (Traversal.curve source traversal) (fun _ => chord)

/-- Both supplied preparations retain their true normalized unit interval. -/
private def entryPreparations : ∀ slot : Fin 2, Prepared (entryCurves source traversal (chord := chord) slot) 0 1 :=
  Fin.cases (Traversal.prepared source traversal) (fun _ => chordPrepared)

/-- Read only the SAME retained source and chord midpoint pivots. -/
private def entryPivots : Fin 2 → DensePolynomial Rational :=
  Fin.cases sourceCoordinates.pivot (fun _ => chordCoordinates.pivot)

/-- Read only the SAME two retained transverse coordinate tables. -/
private def entryTransverses : Fin 2 → DensePolynomial Rational :=
  Fin.cases sourceCoordinates.transverse (fun _ => chordCoordinates.transverse)

/-- The actual two pivot combinations retain their original preparation and constant action. -/
private theorem entryPivots_original (slot : Fin 2) :
    entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates slot =
      DensePolynomial.scale (Traversal.midpointMultiplier source).re
        (entryPreparations source traversal chordPrepared slot).edge.realPart +
      DensePolynomial.scale (-parameter * (Traversal.midpointMultiplier source).im)
        (entryPreparations source traversal chordPrepared slot).edge.imagPart :=
  Fin.cases sourceCoordinates.pivot_original (fun _ => chordCoordinates.pivot_original) slot

/-- The transverse combinations retain the same actual prepared coordinates and source action. -/
private theorem entryTransverses_original (slot : Fin 2) :
    entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates slot =
      DensePolynomial.scale (Traversal.midpointMultiplier source).re
        (entryPreparations source traversal chordPrepared slot).edge.imagPart +
      DensePolynomial.scale (Traversal.midpointMultiplier source).im
        (entryPreparations source traversal chordPrepared slot).edge.realPart :=
  Fin.cases sourceCoordinates.transverse_original (fun _ => chordCoordinates.transverse_original) slot

/-- The two actual pivot derivatives read only their SAME original formal caches. -/
private def entryPivotDerivatives : Fin 2 → DensePolynomial Rational :=
  Fin.cases sourceCoordinates.pivotDerivative (fun _ => chordCoordinates.pivotDerivative)

/-- The transverse derivatives likewise retain both independent original polynomial owners. -/
private def entryTransverseDerivatives : Fin 2 → DensePolynomial Rational :=
  Fin.cases sourceCoordinates.transverseDerivative (fun _ => chordCoordinates.transverseDerivative)

/-- Read the two retained Horner/Taylor tuples without folding any polynomial again. -/
private def entryValues : ∀ slot : Fin 2, Quotient.Values
    (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates slot)
    (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates slot)
    (entryTransverseDerivatives source traversal chordPrepared sourceCoordinates chordCoordinates slot)
    (entryPivotDerivatives source traversal chordPrepared sourceCoordinates chordCoordinates slot)
    (⟨0, 1, by decide⟩ : Interval.Bounds) :=
  Fin.cases sourceCoordinates.values (fun _ => chordCoordinates.values)

/-- Both retained pivot jets have their exact formal differentiation equation. -/
private theorem entryPivotDerivatives_original (slot : Fin 2) :
    entryPivotDerivatives source traversal chordPrepared sourceCoordinates chordCoordinates slot =
      Derivative.derivative (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates slot) :=
  Fin.cases sourceCoordinates.pivotDerivative_original (fun _ => chordCoordinates.pivotDerivative_original) slot

/-- Both retained transverse jets have their exact same-table differentiation equation. -/
private theorem entryTransverseDerivatives_original (slot : Fin 2) :
    entryTransverseDerivatives source traversal chordPrepared sourceCoordinates chordCoordinates slot =
      Derivative.derivative
        (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates slot) :=
  Fin.cases sourceCoordinates.transverseDerivative_original
    (fun _ => chordCoordinates.transverseDerivative_original) slot

include positive chordOriginal endpointOriginal in
/-- True original Cayley and affine endpoint geometry give both actual pivot floors. -/
private theorem entryPivotLower (slot : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates slot).eval time :=
  Fin.cases (sourceCoordinates.pivot_lower positive time lower upper)
    (fun _ => (Fraction.Order.Basic.le_refl (1 : Rational)).trans_eq
      (entry_chord_pivot source traversal positive endpoint chordOriginal chordPrepared endpointOriginal
        chordCoordinates time).symm) slot

/-- A common finite primitive window reads the SAME two retained Horner numerator budgets. -/
private def entryRadius : Rational :=
  1 + sourceCoordinates.values.numeratorBounds.value + chordCoordinates.values.numeratorBounds.value

/-- The actual first numerator budget is nonnegative by its original Horner readback. -/
private theorem entryFirstNonnegative : 0 ≤ sourceCoordinates.values.numeratorBounds.value :=
  numerator_nonnegative sourceCoordinates.transverse sourceCoordinates.values.numeratorBounds
    sourceCoordinates.values.numeratorBounds_original

/-- The actual second numerator budget is nonnegative without evaluating another bound factory. -/
private theorem entryLastNonnegative : 0 ≤ chordCoordinates.values.numeratorBounds.value :=
  numerator_nonnegative chordCoordinates.transverse chordCoordinates.values.numeratorBounds
    chordCoordinates.values.numeratorBounds_original

/-- The genuine common window has positive radius independently of signed or zero source width. -/
private theorem entryRadius_positive :
    0 < entryRadius source traversal chordPrepared sourceCoordinates chordCoordinates :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      (entryFirstNonnegative source traversal sourceCoordinates))
    (entryLastNonnegative source chordPrepared chordCoordinates)

include positive chordOriginal endpointOriginal in
/-- Both SAME retained quotients lie throughout the genuine common primitive window. -/
private theorem entryRanges (slot : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    -(entryRadius source traversal chordPrepared sourceCoordinates chordCoordinates) ≤
        (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates slot).eval time /
          (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates slot).eval time ∧
    (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates slot).eval time /
        (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates slot).eval time ≤
      entryRadius source traversal chordPrepared sourceCoordinates chordCoordinates := by
  have firstRadius : 1 + sourceCoordinates.values.numeratorBounds.value ≤
      entryRadius source traversal chordPrepared sourceCoordinates chordCoordinates :=
    (show _ = (1 + sourceCoordinates.values.numeratorBounds.value) + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (entryLastNonnegative source chordPrepared chordCoordinates))
  have lastRadius : 1 + chordCoordinates.values.numeratorBounds.value ≤
      entryRadius source traversal chordPrepared sourceCoordinates chordCoordinates :=
    (show _ = (1 + chordCoordinates.values.numeratorBounds.value) + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl _)
        (entryFirstNonnegative source traversal sourceCoordinates)).trans_eq (by
          dsimp only [entryRadius]
          ring1))
  exact Fin.cases
    (quotient_range sourceCoordinates.transverse sourceCoordinates.values.numeratorBounds
      sourceCoordinates.values.numeratorBounds_original (sourceCoordinates.pivot.eval time)
      (entryRadius source traversal chordPrepared sourceCoordinates chordCoordinates) time lower upper
      (sourceCoordinates.pivot_lower positive time lower upper) firstRadius)
    (fun _ => quotient_range chordCoordinates.transverse chordCoordinates.values.numeratorBounds
      chordCoordinates.values.numeratorBounds_original (chordCoordinates.pivot.eval time)
      (entryRadius source traversal chordPrepared sourceCoordinates chordCoordinates) time lower upper
      ((Basic.le_refl (1 : Rational)).trans_eq
        (entry_chord_pivot source traversal positive endpoint chordOriginal chordPrepared endpointOriginal
          chordCoordinates time).symm) lastRadius) slot

include positive endpoint chordOriginal in
/-- Both original curve denominators are genuinely nonzero, with no physical-time coordinate inversion. -/
private theorem entryDefined (slot : Fin 2) (time : Rational) :
    (entryCurves source traversal (chord := chord) slot).denominatorAt time ≠ 0 :=
  Fin.cases (Traversal.defined source traversal positive time)
    (fun _ => chord_defined endpoint chordOriginal time) slot

include positive endpoint chordOriginal in
/-- The two retained preparations have the SAME actual initial physical point. -/
private theorem entryInitial : (Traversal.curve source traversal).point 0 = chord.point 0 :=
  (Traversal.initial source traversal positive).trans (chord_endpoints endpoint chordOriginal).1.symm

include endpointOriginal chordOriginal in
/-- Actual endpoint provenance identifies their common terminal physical point, independently of source readings. -/
private theorem entryTerminal : (Traversal.curve source traversal).point 1 = chord.point 1 :=
  endpointOriginal.symm.trans (chord_endpoints endpoint chordOriginal).2.symm

include positive endpoint chordOriginal in
/-- True original initial points identify both normalized midpoint quotients. -/
private theorem entryInitialNormalized (radius factor : Rational) :
    Quotient.normalize
      (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates 0)
      (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates 0)
      (⟨0, 1, by decide⟩ : Interval.Bounds) radius factor 0 =
    Quotient.normalize
      (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates 1)
      (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates 1)
      (⟨0, 1, by decide⟩ : Interval.Bounds) radius factor 0 := by
  have actual := quotient_same_point (Traversal.prepared source traversal) chordPrepared
    (Traversal.midpointMultiplier source)
    (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates 0)
    (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates 0)
    (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates 1)
    (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates 1)
    (entryPivots_original source traversal chordPrepared sourceCoordinates chordCoordinates 0)
    (entryTransverses_original source traversal chordPrepared sourceCoordinates chordCoordinates 0)
    (entryPivots_original source traversal chordPrepared sourceCoordinates chordCoordinates 1)
    (entryTransverses_original source traversal chordPrepared sourceCoordinates chordCoordinates 1)
    0 (Traversal.defined source traversal positive 0) (chord_defined endpoint chordOriginal 0)
    (entryInitial source traversal positive endpoint chordOriginal)
  exact (normalize_unit _ _ radius factor 0).trans
    ((congrArg (fun value : Rational => factor * (value + radius)) actual).trans
      (normalize_unit _ _ radius factor 0).symm)

include positive endpointOriginal chordOriginal in
/-- The original unequal endpoint clearings give the SAME true terminal normalized quotient. -/
private theorem entryTerminalNormalized (radius factor : Rational) :
    Quotient.normalize
      (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates 0)
      (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates 0)
      (⟨0, 1, by decide⟩ : Interval.Bounds) radius factor 1 =
    Quotient.normalize
      (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates 1)
      (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates 1)
      (⟨0, 1, by decide⟩ : Interval.Bounds) radius factor 1 := by
  have actual := quotient_same_point (Traversal.prepared source traversal) chordPrepared
    (Traversal.midpointMultiplier source)
    (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates 0)
    (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates 0)
    (entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates 1)
    (entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates 1)
    (entryPivots_original source traversal chordPrepared sourceCoordinates chordCoordinates 0)
    (entryTransverses_original source traversal chordPrepared sourceCoordinates chordCoordinates 0)
    (entryPivots_original source traversal chordPrepared sourceCoordinates chordCoordinates 1)
    (entryTransverses_original source traversal chordPrepared sourceCoordinates chordCoordinates 1)
    1 (Traversal.defined source traversal positive 1) (chord_defined endpoint chordOriginal 1)
    (entryTerminal source traversal endpoint chordOriginal endpointOriginal)
  exact (normalize_unit _ _ radius factor 1).trans
    ((congrArg (fun value : Rational => factor * (value + radius)) actual).trans
      (normalize_unit _ _ radius factor 1).symm)

variable (angularProgram : RefinementProgram)
  (angularAdmission : angularProgram.Admits
    (fun time => -(Traversal.prepared source traversal).turningCoefficient parameter time))
  (chordProgram : RefinementProgram)
  (chordAdmission : chordProgram.Admits (fun time => -chordPrepared.turningCoefficient parameter time))
  (angularObservation : angularProgram.Observation) (chordObservation : chordProgram.Observation)

/-- The finite coefficient payment compares both SAME supplied observations through their true midpoint primitive.

The two original programme values, heads, geometric streams and completed
controllers remain operands. Only the common finite kernel programme and
between-geometric comparison are constructed; the actual endpoint incidence,
formal polynomial jets and Horner bounds derive the discrepancy payment.
-/
def compared (angularOriginal : angularProgram = source.program) :
    NamedEquivalent angularObservation.output.name chordObservation.output.name := by
  have _sourceOwner : angularProgram = source.program := angularOriginal
  let curves := entryCurves source traversal (chord := chord)
  let spans := fun _ : Fin 2 => (⟨0, 1, by decide⟩ : Interval.Bounds)
  let preparations := entryPreparations source traversal chordPrepared
  let action := Traversal.midpointMultiplier source
  let pivots := entryPivots source traversal chordPrepared sourceCoordinates chordCoordinates
  let transverses := entryTransverses source traversal chordPrepared sourceCoordinates chordCoordinates
  let pivotDerivatives := entryPivotDerivatives source traversal chordPrepared sourceCoordinates chordCoordinates
  let transverseDerivatives :=
    entryTransverseDerivatives source traversal chordPrepared sourceCoordinates chordCoordinates
  let values := entryValues source traversal chordPrepared sourceCoordinates chordCoordinates
  let radius := entryRadius source traversal chordPrepared sourceCoordinates chordCoordinates
  let factor := 1 / (2 * radius)
  let programs : VectorData RefinementProgram 2 := .cons angularProgram (.cons chordProgram .nil)
  let observations : DependentVector (fun slot : Fin 2 => (programs slot).Observation) :=
    .cons angularObservation (.cons chordObservation .nil)
  let commonProgram := kernelProgram parameter positive radius
  have commonAdmission := kernelProgram_admitted parameter positive radius
  have admitted : ∀ slot : Fin 2, (programs slot).Admits
      (fun time => (-1 : Canonical) * (preparations slot).turningCoefficient parameter time) := by
    intro slot
    exact Fin.cases (angularAdmission.congr fun time _ _ => minus_one _)
      (fun index => Fin.cases (chordAdmission.congr fun time _ _ => minus_one _)
        (fun impossible => Fin.elim0 impossible) index) slot
  exact Prepared.quadratic_similarity_output_equivalent_ofObservations positive curves spans preparations action
    (Traversal.midpointMultiplier_nonzero source) (fun slot => (preparations slot).edge.derivatives) (fun _ => rfl)
    pivots transverses pivotDerivatives transverseDerivatives
    (entryPivots_original source traversal chordPrepared sourceCoordinates chordCoordinates)
    (entryTransverses_original source traversal chordPrepared sourceCoordinates chordCoordinates)
    (entryPivotDerivatives_original source traversal chordPrepared sourceCoordinates chordCoordinates)
    (entryTransverseDerivatives_original source traversal chordPrepared sourceCoordinates chordCoordinates)
    radius factor (entryRadius_positive source traversal chordPrepared sourceCoordinates chordCoordinates) rfl
    (fun slot time _ => entryDefined source traversal positive endpoint chordOriginal slot time)
    (fun slot time inside => entryRanges source traversal positive endpoint chordOriginal chordPrepared endpointOriginal
      sourceCoordinates chordCoordinates slot time inside.1 inside.2)
    (entryInitialNormalized source traversal positive endpoint chordOriginal chordPrepared
      sourceCoordinates chordCoordinates radius factor)
    (entryTerminalNormalized source traversal positive endpoint chordOriginal chordPrepared endpointOriginal
      sourceCoordinates chordCoordinates radius factor) values (fun _ => 1) (fun _ => by decide)
    (fun slot time inside => Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1)
      (entryPivotLower source traversal positive endpoint chordOriginal chordPrepared endpointOriginal
        sourceCoordinates chordCoordinates slot time inside.1 inside.2) 2)
    (-1) programs admitted commonProgram commonAdmission observations

end EntryGeometry

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry.AngularSource.Traversal.Chord

end
