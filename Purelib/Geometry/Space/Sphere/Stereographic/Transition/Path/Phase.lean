module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Winding
public import Purelib.RationalFunctions.Curve.Conjugate
public import Purelib.RationalFunctions.Curve.Scale
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Differential
import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-!
# Compact equatorial frame curves

The original quarter-circle curve determines a rational phase curve by
conjugation, multiplication and constant scaling. Its coefficient tables and
formal differential are computed from that original curve, and its actual
point, tangent and domain remain tied to the original parameter.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath.Phase

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Geometry.Rational.Plane
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

/-- Construct the negative conjugate-square curve from the same original quarter occurrence.

Conjugation is computed once and both product factors use that retained
curve. The scalar changes its numerator and leaves its product denominator.
-/
@[expose] def curve (boundaries : Sector.Boundaries) (index : Quadrant) : RationalCurve :=
  let conjugated := (boundaries.curve index 1).conjugate
  (conjugated.mul conjugated).scale (-1)

/-- Construct the actual formal differential of the compact phase curve. -/
@[expose] def differential (boundaries : Sector.Boundaries) (index : Quadrant) :
    Differential (curve boundaries index) := Differential.ofCurve (curve boundaries index)

/-- The original quarter's nonzero denominator certifies the compact phase domain at every rational parameter. -/
theorem defined (boundaries : Sector.Boundaries) (index : Quadrant) (time : Rational) :
    (curve boundaries index).denominatorAt time ≠ 0 := by
  let original := boundaries.curve index 1
  let conjugated := original.conjugate
  have source : conjugated.denominatorAt time ≠ 0 :=
    denominatorAt_conjugate_ne original time (boundaries.defined index 1 time)
  exact scale_defined (conjugated.mul conjugated) (-1) time
    (denominatorAt_mul_ne conjugated conjugated time source source)

/-- The original compact phase has a strictly positive denominator quadrance at every rational parameter. -/
theorem denominator_positive (boundaries : Sector.Boundaries) (index : Quadrant) (time : Rational) :
    0 < ((curve boundaries index).denominatorAt time).normSq :=
  (Turning.Prepared.ofDifferential (differential boundaries index) 0 1).scale_positive time
    (defined boundaries index time)

/-- The compact phase point is the actual negative square of the original conjugated quarter point. -/
theorem point (boundaries : Sector.Boundaries) (index : Quadrant) (time : Rational) :
    (curve boundaries index).point time =
      (-1 : Canonical) * (Canonical.conj ((boundaries.curve index 1).point time) *
        Canonical.conj ((boundaries.curve index 1).point time)) := by
  let original := boundaries.curve index 1
  let conjugated := original.conjugate
  have source : conjugated.denominatorAt time ≠ 0 :=
    denominatorAt_conjugate_ne original time (boundaries.defined index 1 time)
  change ((conjugated.mul conjugated).scale (-1)).point time = _
  rewrite [scale_point, point_mul conjugated conjugated time source source]
  dsimp only [conjugated]
  simp only [point_conjugate]
  rfl

/-- The compact phase tangent is derived from the original quarter differential by the product rule.

The original quarter, conjugate and product derivative caches all concern the
same parameter and actual nonzero denominator. No tangent identity is an input.
-/
theorem tangent (boundaries : Sector.Boundaries) (index : Quadrant)
    (source : Differential (boundaries.curve index 1)) (time : Rational) :
    (differential boundaries index).tangent time =
      (-1 : Canonical) *
        (Canonical.conj (source.tangent time) * Canonical.conj ((boundaries.curve index 1).point time) +
          Canonical.conj ((boundaries.curve index 1).point time) * Canonical.conj (source.tangent time)) := by
  let original := boundaries.curve index 1
  let conjugated := original.conjugate
  let product := conjugated.mul conjugated
  let conjugateDifferential := Differential.ofCurve conjugated
  let productDifferential := Differential.ofCurve product
  have sourceDomain : conjugated.denominatorAt time ≠ 0 :=
    denominatorAt_conjugate_ne original time (boundaries.defined index 1 time)
  change (Differential.ofCurve (product.scale (-1))).tangent time = _
  rewrite [productDifferential.tangent_scale (-1) (Differential.ofCurve (product.scale (-1))) time,
    conjugateDifferential.tangent_mul conjugateDifferential productDifferential time sourceDomain sourceDomain]
  simp only [source.tangent_conjugate conjugateDifferential time]
  dsimp only [conjugated]
  simp only [point_conjugate]
  rfl

/-- The compact phase denominator quadrance is the square of the original quarter denominator quadrance.

The product uses the same conjugated original denominator in both factors;
Gaussian norm multiplicativity and conjugation give this exact readback.
-/
theorem denominator_norm (boundaries : Sector.Boundaries) (index : Quadrant) (time : Rational) :
    ((curve boundaries index).denominatorAt time).normSq =
      ((boundaries.curve index 1).denominatorAt time).normSq *
        ((boundaries.curve index 1).denominatorAt time).normSq := by
  let original := boundaries.curve index 1
  change ((original.conjugate.mul original.conjugate).denominatorAt time).normSq = _
  have conjugateNorm := Purelib.Data.Gaussian.Norm.Basic.normSq_conj (original.denominatorAt time)
  rewrite [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical,
    Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical,
    Purelib.Data.Gaussian.Basic.conj_eq_canonical] at conjugateNorm
  simp only [denominatorAt_mul, denominatorAt_conjugate, Canonical.normSq_mul, conjugateNorm]
  rfl

/-- The compact phase denominator has quadrance at least one for every rational parameter.

The original quarter is its retained rational circle. Its denominator is
`time ^ 2 + 1`; the compact conjugate-square denominator keeps the fourth
power of that same positive clearing.
-/
theorem denominator_one_le (boundaries : Sector.Boundaries) (index : Quadrant) (time : Rational) :
    1 ≤ ((curve boundaries index).denominatorAt time).normSq := by
  have lower : (1 : Rational) ≤ time ^ 2 + 1 := by
    have translated := Purelib.Data.Rat.Fraction.Order.Arithmetic.add_le_add_right_direct
      (Purelib.Data.Rat.Fraction.Order.Arithmetic.sq_nonneg_direct time) 1
    rewrite [Purelib.Data.Rat.Fraction.Field.zero_add] at translated
    exact translated
  have sourcePower := Purelib.Data.Rat.Fraction.Order.Arithmetic.pow_le_pow_direct
    (by decide : (0 : Rational) ≤ 1) lower 2
  rewrite [one_pow] at sourcePower
  have sourceLower : 1 ≤ ((boundaries.curve index 1).denominatorAt time).normSq := by
    rewrite [boundaries.arc_curve, Circle.circle_denominatorAt]
    change 1 ≤ (time ^ 2 + 1) * (time ^ 2 + 1) + 0 * 0
    exact sourcePower.trans_eq (by ring1)
  have phasePower := Purelib.Data.Rat.Fraction.Order.Arithmetic.pow_le_pow_direct
    (by decide : (0 : Rational) ≤ 1) sourceLower 2
  rewrite [one_pow] at phasePower
  rewrite [denominator_norm boundaries index time]
  exact phasePower.trans_eq (by ring1)

/-- The compact point reads the actual quadratic phase of the same original quarter preparation. -/
theorem position (boundaries : Sector.Boundaries) (index : Quadrant)
    (source : Turning.Prepared (boundaries.curve index 1) 0 1)
    (target : Turning.Prepared (curve boundaries index) 0 1) (time : Rational) :
    target.position 1 time =
      -(Pair.multiply (source.position 1 time).conjugate (source.position 1 time).conjugate) := by
  have reading := point boundaries index time
  apply Pair.ext
  · change ((curve boundaries index).point time).re = _
    rewrite [reading]
    dsimp only [Turning.Prepared.position]
    simp only [Canonical.mul_re, Canonical.mul_im, Canonical.neg_re, Canonical.neg_im,
      Canonical.one_re, Canonical.one_im, Canonical.conj, Pair.neg_re, Pair.multiply, Pair.conjugate]
    ring1
  · change ((curve boundaries index).point time).im = _
    rewrite [reading]
    dsimp only [Turning.Prepared.position]
    simp only [Canonical.mul_re, Canonical.mul_im, Canonical.neg_re, Canonical.neg_im,
      Canonical.one_re, Canonical.one_im, Canonical.conj, Pair.neg_im, Pair.multiply, Pair.conjugate]
    ring1

/-- The two independently retained edges have the same actual value at every original parameter.

The phase curve and the original quadratic edge retain their separate
polynomial owners and scans. Their actual quotient readings and their own
positive denominator clearings prove equality of their pointwise values;
no literal equality of the polynomial coefficient tables is asserted.
-/
theorem edge_value (boundaries : Sector.Boundaries) (index : Quadrant)
    (source : Turning.Prepared (boundaries.curve index 1) 0 1)
    (target : Turning.Prepared (curve boundaries index) 0 1) (time : Rational) :
    Turn.Path.value target.edge 1 time = Turn.Path.value source.edge.negativeConjugateSquare 1 time := by
  rewrite [target.value_eq 1 time (defined boundaries index time),
    source.negativeConjugateSquare_value time (boundaries.defined index 1 time),
    denominator_norm boundaries index time, position boundaries index source target time]
  rfl


section Frame

/-- The compact phase point equals the original overlap frame coordinates on the same quarter arc.

The original map differential, frame and coordinate expressions remain the
inputs. The equality follows from their equatorial coordinate law and the
actual conjugate-product curve, with no equation between their coefficient tables.
-/
theorem frame_point (boundaries : Sector.Boundaries) (index : Quadrant) (time : Rational)
    {admission : expressions.Admitted (boundaries.point index 1 time)}
    (mapData : RationalMap.Differential expressions (boundaries.point index 1 time) admission)
    {targetAdmitted : metric.Admitted mapData.image}
    {data : Field.Differential metric mapData.image targetAdmitted}
    (frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    {metricPartials : Field.Expressions metric}
    {connectionExpressions : Connection.Expressions metric metricPartials}
    {curvatureExpressions : Curvature.Expressions connectionExpressions}
    {scaled : Connection.Scaled curvatureExpressions densityFactor.factorization}
    (change : Connection.Scaled.FrameChange scaled pullback) :
    (⟨((curve boundaries index).point time).re, ((curve boundaries index).point time).im⟩ : Point Rational) =
      change.coordinates.eval (boundaries.point index 1 time) := by
  rewrite [frame_coordinates_unit mapData frame change (boundaries.arc_radius index time)]
  apply Point.ext
  · change ((curve boundaries index).point time).re = _
    rewrite [point boundaries index time]
    simp only [Canonical.mul_re, Canonical.mul_im, Canonical.neg_re, Canonical.neg_im,
      Canonical.one_re, Canonical.one_im, Canonical.conj]
    dsimp only [Sector.Boundaries.point]
    ring1
  · change ((curve boundaries index).point time).im = _
    rewrite [point boundaries index time]
    simp only [Canonical.mul_re, Canonical.mul_im, Canonical.neg_re, Canonical.neg_im,
      Canonical.one_re, Canonical.one_im, Canonical.conj]
    dsimp only [Sector.Boundaries.point]
    ring1

/-- The original quarter velocity is orthogonal to its original point at every rational parameter. -/
private theorem orthogonal (boundaries : Sector.Boundaries) (index : Quadrant)
    (source : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    (boundaries.point index 1 time).x * (source.chartTangent time).x +
      (boundaries.point index 1 time).y * (source.chartTangent time).y = 0 := by
  have fromEquation (original : RationalCurve) (same : original = Circle.circle (Sector.base index))
      (velocity : Differential original) :
      (original.point time).re * (velocity.tangent time).re +
        (original.point time).im * (velocity.tangent time).im = 0 := by
    cases same
    exact Circle.tangent_orthogonal _ velocity time
  exact fromEquation _ (boundaries.arc_curve index) source.differential

/-- The compact phase tangent equals the original frame partials contracted with the original quarter tangent.

Both original coordinate partials and the original source differential are
retained. Circle orthogonality removes the genuine radial frame variation;
the remaining two terms are the actual differentiated conjugate square.
-/
theorem frame_tangent (boundaries : Sector.Boundaries) (index : Quadrant)
    (source : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational)
    {admission : expressions.Admitted (boundaries.point index 1 time)}
    (mapData : RationalMap.Differential expressions (boundaries.point index 1 time) admission)
    {targetAdmitted : metric.Admitted mapData.image}
    {data : Field.Differential metric mapData.image targetAdmitted}
    (frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (connection : Connection data)
    {metricPartials : Field.Expressions metric}
    {connectionExpressions : Connection.Expressions metric metricPartials}
    {curvatureExpressions : Curvature.Expressions connectionExpressions}
    {scaled : Connection.Scaled curvatureExpressions densityFactor.factorization}
    (change : Connection.Scaled.FrameChange scaled pullback) :
    (⟨((differential boundaries index).tangent time).re,
      ((differential boundaries index).tangent time).im⟩ : Point Rational) =
      change.coordinateTangent (boundaries.point index 1 time) (source.chartTangent time) := by
  have first := frame_partials_on_circle mapData frame connection change (boundaries.arc_radius index time) 0
  have second := frame_partials_on_circle mapData frame connection change (boundaries.arc_radius index time) 1
  have xx := congrArg Point.x first
  have xy := congrArg Point.y first
  have yx := congrArg Point.x second
  have yy := congrArg Point.y second
  dsimp only [Point.environment] at xx xy yx yy
  simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
    ite_eq_left (show (1 : Fin 2) = 1 from rfl), ite_eq_right (show (1 : Fin 2) ≠ 0 from by decide),
    ite_eq_right (show (0 : Fin 2) ≠ 1 from by decide),
    ite_eq_left (show ((0 : Fin 2).val) = 0 from rfl),
    ite_eq_right (show ((1 : Fin 2).val) ≠ 0 from by decide)] at xx xy yx yy
  have phase := tangent boundaries index source.differential time
  have phaseX := congrArg Canonical.re phase
  have phaseY := congrArg Canonical.im phase
  simp only [Canonical.mul_re, Canonical.mul_im, Canonical.add_re, Canonical.add_im,
    Canonical.neg_re, Canonical.neg_im, Canonical.one_re, Canonical.one_im, Canonical.conj] at phaseX phaseY
  let x := ((boundaries.curve index 1).point time).re
  let y := ((boundaries.curve index 1).point time).im
  let vx := (source.differential.tangent time).re
  let vy := (source.differential.tangent time).im
  have radial : x * vx + y * vy = 0 := orthogonal boundaries index source time
  apply Point.ext
  · change ((differential boundaries index).tangent time).re = _
    dsimp only [Connection.Scaled.FrameChange.coordinateTangent]
    rewrite [phaseX, xx, yx]
    dsimp only [Point.environment, Sector.Boundaries.point, Turning.Prepared.chartTangent]
    calc
      _ = ((-2 * x * (y * y - x * x) - 2 * x) * vx +
          (-2 * y * (y * y - x * x) + 2 * y) * vy) +
          2 * (y * y - x * x) * (x * vx + y * vy) := by
        dsimp only [x, y, vx, vy]
        ring1
      _ = _ := by
        rewrite [radial]
        dsimp only [x, y, vx, vy]
        ring1
  · change ((differential boundaries index).tangent time).im = _
    dsimp only [Connection.Scaled.FrameChange.coordinateTangent]
    rewrite [phaseY, xy, yy]
    dsimp only [Point.environment, Sector.Boundaries.point, Turning.Prepared.chartTangent]
    calc
      _ = ((-2 * x * (2 * x * y) + 2 * y) * vx +
          (-2 * y * (2 * x * y) + 2 * x) * vy) +
          4 * x * y * (x * vx + y * vy) := by
        dsimp only [x, y, vx, vy]
        ring1
      _ = _ := by
        rewrite [radial]
        dsimp only [x, y, vx, vy]
        ring1

end Frame

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath.Phase

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Scan a separately retained phase edge using its actual pointwise quadratic readback.

The original circle preparation supplies the positive quadratic clearance.
The supplied phase edge retains its own tables and endpoints; its whole-path
coordinate identity transports that clearance without identifying the two
edges or reusing the original scan.
-/
@[expose] def comparisonOfQuadraticReadings {boundaries : Sector.Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (image : PolynomialEdge)
    (first : image.start = 0) (last : image.stop = 1)
    (same : ∀ time, Turn.Path.value image 1 time =
      Turn.Path.value prepared.edge.negativeConjugateSquare 1 time) :
    Turn.Path.Winding.Comparison image 1 :=
  let proper : image.start < image.stop := by rewrite [first, last]; decide
  let source := prepared.edge.negativeConjugateSquare_clearance (sourceClearance prepared)
  let clearance : Certificate image.realPart image.imagPart ⟨image.start, image.stop, proper.le⟩ :=
    ⟨source.bound, source.positive, by
      intro time inside
      have original : parameterBounds.Contains time := by
        change 0 ≤ time ∧ time ≤ 1
        change image.start ≤ time ∧ time ≤ image.stop at inside
        rewrite [first, last] at inside
        exact inside
      have real := congrArg (fun value => value.re) (same time)
      have imaginary := congrArg (fun value => value.im) (same time)
      change image.realPart.eval time = prepared.edge.negativeConjugateSquare.realPart.eval time at real
      change image.imagPart.eval time = prepared.edge.negativeConjugateSquare.imagPart.eval time at imaginary
      exact (source.lower time original).trans_eq (congrArg₂ (fun x y => x ^ 2 + y ^ 2) real imaginary).symm⟩
  Turn.Path.Winding.Comparison.scan image (by decide) proper clearance

namespace Phase

/-- Independently scan the compact phase of the same original quarter preparation.

The actual phase preparation owns the new edge. Its pointwise cleared-edge
readback transports the original quadratic clearance, while the scan constructs
its own resolution, cover and endpoint readings.
-/
@[expose] def comparison {boundaries : Sector.Boundaries} {index : Quadrant}
    (source : Turning.Prepared (boundaries.curve index 1) 0 1)
    (target : Turning.Prepared (curve boundaries index) 0 1) :
    Turn.Path.Winding.Comparison target.edge 1 :=
  comparisonOfQuadraticReadings source target.edge
    (by rewrite [target.edge_eq]; rfl) (by rewrite [target.edge_eq]; rfl)
    (edge_value boundaries index source target)

end Phase

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath
