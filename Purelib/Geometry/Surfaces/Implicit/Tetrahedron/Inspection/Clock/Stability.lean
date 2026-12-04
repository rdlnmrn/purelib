module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Tactic.Ring

/-! # Stability of the retained root samples across mixed fibers of an original tetrahedron -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt.Admitted

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {readings : VertexReadings equation box index} {attempt : MixedAttempt readings}

/-- One unit of normalized endpoint movement pays the three original coordinate secant costs. -/
@[expose] public def endpointSecantCost (attempt : MixedAttempt readings) : Rational :=
  SecantRanges.coordinatePairing (fun axis => (box.axis axis).magnitude)
    (fun axis => (attempt.secants axis).range.magnitude)

/-- The original coordinate and secant magnitudes give a nonnegative cost. -/
public theorem endpointSecantCost_nonneg (attempt : MixedAttempt readings) : 0 ≤ endpointSecantCost attempt := by
  have paid (axis : Fin 3) : 0 ≤ (box.axis axis).magnitude * (attempt.secants axis).range.magnitude :=
    Arithmetic.mul_nonneg_direct (box.axis axis).magnitude_nonneg (attempt.secants axis).range.magnitude_nonneg
  exact (show (0 : Rational) = 0 + 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (paid 0) (paid 1)) (paid 2))

/-- A retained clock bracket uses the original fiber and its exact cached endpoint readings. -/
private abbrev atDepth (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) :=
  Bracket.latest ((certificate.faceSigns.crossing point mixed).refine depth)

/-- The original signed bracket has width one in its normalized fiber clock. -/
private theorem initialWidth (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) : (certificate.faceSigns.crossing point mixed).interval.width = 1 := by
  let interval := (certificate.faceSigns.crossing point mixed).interval
  let cover := certificate.faceSigns.crossing_interval point mixed
  have lower : interval.lower = 0 := Basic.le_antisymm interval.lower 0
    ((cover 0).mpr ⟨Basic.le_refl _, by decide +kernel⟩).1
    ((cover interval.lower).mp ⟨Basic.le_refl _, interval.valid⟩).1
  have upper : interval.upper = 1 := Basic.le_antisymm interval.upper 1
    ((cover interval.upper).mp ⟨interval.valid, Basic.le_refl _⟩).2
    ((cover 1).mpr ⟨by decide +kernel, Basic.le_refl _⟩).2
  change interval.upper - interval.lower = 1
  rw [lower, upper]
  decide +kernel

/-- The depth of the retained subdivision bounds its original rational lower-clock uncertainty. -/
private theorem bracketWidth_le (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) :
    (certificate.atDepth point mixed depth).interval.width ≤ (1 / 2 : Rational) ^ depth := by
  have width := (certificate.faceSigns.crossing point mixed).refine_latest_width_sq depth
  rw [certificate.initialWidth point mixed, one_pow, quarterRadius_eq_mul_pow, one_mul,
    show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel, Fraction.Field.mul_pow_direct, ← pow_two] at width
  exact Arithmetic.nonnegative_le_of_sq_le_sq (Arithmetic.pow_nonneg_direct (by decide +kernel) _) width.le

/-- The retained lower reading has the original slope magnitude times the dyadic clock uncertainty. -/
private theorem bracketResidual_le (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) :
    Fraction.abs (certificate.atDepth point mixed depth).lowerValue ≤
      attempt.slope.magnitude * (1 / 2 : Rational) ^ depth := by
  have paid := certificate.crossingResidual point mixed depth
  dsimp only at paid
  rw [← (certificate.atDepth point mixed depth).lower_eq, certificate.initialWidth point mixed, one_pow,
    quarterRadius_eq_mul_pow, one_mul,
    show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel, Fraction.Field.mul_pow_direct,
    ← pow_two, ← Fraction.Field.mul_pow_direct, ← Bounds.Abs.abs_sq_direct] at paid
  exact Arithmetic.nonnegative_le_of_sq_le_sq
    (Arithmetic.mul_nonneg_direct attempt.slope.magnitude_nonneg
      (Arithmetic.pow_nonneg_direct (by decide +kernel) _)) paid

/-- The retained lower clock stays within the original unit clock. -/
private theorem bracketClock (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) :
    0 ≤ (certificate.atDepth point mixed depth).interval.lower ∧
      (certificate.atDepth point mixed depth).interval.lower ≤ 1 :=
  let saved := certificate.atDepth point mixed depth
  let nested := (certificate.faceSigns.crossing point mixed).refine_latest_refines depth
  (certificate.faceSigns.crossing_interval point mixed saved.interval.lower).mp
    ⟨nested.1, saved.interval.valid.trans nested.2⟩

/-- The distance of a clock from a covered bracket's lower end. -/
private theorem clockDistance_le {interval : Interval.Bounds} {clock radius : Rational}
    (covered : interval.lower - radius ≤ clock ∧ clock ≤ interval.upper + radius) :
    Fraction.abs (clock - interval.lower) ≤ interval.width + radius := by
  apply Basic.max_le
  · exact (Arithmetic.sub_le_sub_right_direct covered.2 interval.lower).trans_eq (by
      change interval.upper + radius - interval.lower = interval.upper - interval.lower + radius
      ring1)
  · have reflected := Arithmetic.sub_le_sub_left_direct covered.1 interval.lower
    calc
      _ = interval.lower - clock := by ring1
      _ ≤ interval.lower - (interval.lower - radius) := reflected
      _ = radius := by ring1
      _ ≤ _ := (zero_add radius).symm.trans_le
        (Arithmetic.add_le_add_direct interval.width_nonneg (Basic.le_refl _))

/-- Every retained tetrahedral vertex coordinate is bounded by the leaf axis magnitude. -/
private theorem vertexCoordinateBound (axis : Fin 3) (vertex : Fin 4) :
    Fraction.abs (box.tetrahedronCoordinate index axis vertex) ≤ (box.axis axis).magnitude := by
  have contained := box.tetrahedron_contains index (Barycentric.vertex vertex) axis
  change (box.axis axis).Contains ((Barycentric.vertex vertex).affine (box.tetrahedronCoordinate index axis))
    at contained
  rw [Barycentric.vertex_affine] at contained
  exact (box.axis axis).abs_le_magnitude contained

/-- The original sample's coordinate rate per unit change of normalized endpoint weights. -/
public def sampleEndpointRate (attempt : MixedAttempt readings) (axis : Fin 3) : Rational :=
  (box.axis axis).magnitude + (endpointSecantCost attempt / attempt.clockFloor) * (box.axis axis).width

/-- The coefficient of the dyadic clock uncertainty in a sample comparison. -/
public def sampleDepthRate (attempt : MixedAttempt readings) (axis : Fin 3) : Rational :=
  (1 + attempt.slope.magnitude / attempt.clockFloor) * (box.axis axis).width

/-- The endpoint coefficient of an admitted sample comparison is nonnegative. -/
public theorem sampleEndpointRate_nonneg (certificate : Admitted attempt) (axis : Fin 3) :
    0 ≤ sampleEndpointRate attempt axis :=
  (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (box.axis axis).magnitude_nonneg
      (Arithmetic.mul_nonneg_direct
        (Field.div_nonneg_direct (endpointSecantCost_nonneg attempt) certificate.clockPositive.le)
        (box.axis axis).width_nonneg))

/-- The finite-depth coefficient of an admitted sample comparison is nonnegative. -/
public theorem sampleDepthRate_nonneg (certificate : Admitted attempt) (axis : Fin 3) :
    0 ≤ sampleDepthRate attempt axis :=
  Arithmetic.mul_nonneg_direct ((show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1)
      (Field.div_nonneg_direct attempt.slope.magnitude_nonneg certificate.clockPositive.le)))
    (box.axis axis).width_nonneg

/-- Barycentric movement in one admitted tetrahedron bounds the actual original root samples.

The original mass floor bounds both normalization denominators. At a
fixed clock the original secants pay the residual caused by moving the
normalized endpoints. The admitted crossing converts that residual to
clock error. The remaining finite-depth allowance uses the original
lower observation and the width of the comparison bracket.
-/
public theorem lowerSample_distance (certificate : Admitted attempt)
    (first last : Barycentric) (firstMixed : first.Mixed readings.label) (lastMixed : last.Mixed readings.label)
    (floor : Rational) (positive : 0 < floor) (firstMass : floor ≤ first.mass readings.label false)
    (lastMass : floor ≤ first.mass readings.label true) (depth : Nat) (axis : Fin 3) :
    let values := box.tetrahedronCoordinate index axis
    Fraction.abs ((certificate.lowerSample first firstMixed depth).affine values -
      (certificate.lowerSample last lastMixed depth).affine values) ≤
      (2 * first.weightDistance last / floor) * sampleEndpointRate attempt axis +
        (1 / 2 : Rational) ^ depth * sampleDepthRate attempt axis := by
  let vertices := box.tetrahedronVertices index
  let left := first.fiber readings.label firstMixed
  let right := last.fiber readings.label lastMixed
  let leftBracket := certificate.atDepth first firstMixed depth
  let rightBracket := certificate.atDepth last lastMixed depth
  let start := leftBracket.interval.lower
  let finish := rightBracket.interval.lower
  let depthWidth := (1 / 2 : Rational) ^ depth
  let motion := 2 * first.weightDistance last / floor
  let leftUnit := certificate.bracketClock first firstMixed depth
  let rightUnit := certificate.bracketClock last lastMixed depth
  let point := left.atTime start leftUnit.1 leftUnit.2
  let carried := right.atTime start leftUnit.1 leftUnit.2
  let positions := fun (point : Barycentric) (axis : Fin 3) => point.affine (box.tetrahedronCoordinate index axis)
  have endpoint (axis : Fin 3) :
      Fraction.abs (positions left.first axis - positions right.first axis) ≤ motion * (box.axis axis).magnitude ∧
      Fraction.abs (positions left.last axis - positions right.last axis) ≤ motion * (box.axis axis).magnitude := by
    have normalized := first.fiber_distance last readings.label firstMixed lastMixed positive firstMass lastMass
    let bound := fun (left right : Barycentric) (paid : left.weightDistance right ≤ motion) =>
      (left.affine_distance right (box.tetrahedronCoordinate index axis) (box.axis axis).magnitude
        (vertexCoordinateBound (index := index) axis)).trans
          (Arithmetic.mul_le_mul_of_nonneg_right_direct paid (box.axis axis).magnitude_nonneg)
    exact ⟨bound left.first right.first normalized.1, bound left.last right.last normalized.2⟩
  have fixed (axis : Fin 3) : Fraction.abs (positions point axis - positions carried axis) ≤
      motion * (box.axis axis).magnitude := by
    have bound := left.atTime_affine_distance right (box.tetrahedronCoordinate index axis) start start
      leftUnit.1 leftUnit.2 leftUnit.1 leftUnit.2 (endpoint axis).1 (endpoint axis).2
    rw [sub_self start, abs_of_nonnegative (Basic.le_refl (0 : Rational)), zero_mul, add_zero] at bound
    exact bound
  have read (point : Barycentric) : spatialEval equation (point.position vertices) = equation.eval (positions point) :=
    (congrArg (spatialEval equation) (box.tetrahedron_position_eq index point)).trans
      (spatialEval_coordinates equation (positions point))
  have firstRead : leftBracket.lowerValue = equation.eval (positions point) :=
    leftBracket.lower_eq.trans ((left.restrict_atTime vertices (spatialEval equation) start leftUnit.1 leftUnit.2).trans
      (read point))
  have carriedRead : right.restrict vertices (spatialEval equation) start = equation.eval (positions carried) :=
    (right.restrict_atTime vertices (spatialEval equation) start leftUnit.1 leftUnit.2).trans (read carried)
  have changeValue :=
    attempt.secants.abs_eval_sub_le (box.tetrahedron_contains index point) (box.tetrahedron_contains index carried)
  have paired (axis : Fin 3) :
      Fraction.abs (positions carried axis - positions point axis) * (attempt.secants axis).range.magnitude ≤
        (motion * (box.axis axis).magnitude) * (attempt.secants axis).range.magnitude :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct ((abs_sub_comm_direct _ _).le.trans (fixed axis))
      (attempt.secants axis).range.magnitude_nonneg
  have shift : Fraction.abs (equation.eval (positions carried) - equation.eval (positions point)) ≤
      motion * endpointSecantCost attempt :=
    changeValue.trans ((Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (paired 0) (paired 1))
      (paired 2)).trans_eq (by unfold endpointSecantCost SecantRanges.coordinatePairing; ring1))
  let value := right.restrict vertices (spatialEval equation) start
  let error := attempt.slope.magnitude * depthWidth + motion * endpointSecantCost attempt
  have residual : Fraction.abs value ≤ error := by
    change Fraction.abs (right.restrict vertices (spatialEval equation) start) ≤ _
    rw [carriedRead]
    calc
      _ = Fraction.abs (equation.eval (positions point) +
          (equation.eval (positions carried) - equation.eval (positions point))) := by
        apply congrArg Fraction.abs
        ring1
      _ ≤ _ := (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
        ((congrArg Fraction.abs firstRead).symm.le.trans (certificate.bracketResidual_le first firstMixed depth)) shift)
  have reflected := Arithmetic.neg_le_neg_direct ((Basic.le_max_right value (-value)).trans residual)
  rw [neg_neg] at reflected
  have near := certificate.crossingNear last lastMixed start leftUnit error
    ((Arithmetic.abs_nonneg_direct value).trans residual)
    ⟨reflected, (Basic.le_max_left value (-value)).trans residual⟩ depth
  have clockDistance : Fraction.abs (start - finish) ≤ depthWidth + error / attempt.clockFloor :=
    (clockDistance_le near).trans (Arithmetic.add_le_add_direct
      (certificate.bracketWidth_le last lastMixed depth) (Basic.le_refl _))
  let values := box.tetrahedronCoordinate index axis
  have move := left.atTime_affine_distance right values start finish
    leftUnit.1 leftUnit.2 rightUnit.1 rightUnit.2 (endpoint axis).1 (endpoint axis).2
  have span := (box.axis axis).abs_sub_le_width (box.tetrahedron_contains index right.last axis)
    (box.tetrahedron_contains index right.first axis)
  have final := move.trans (Arithmetic.add_le_add_direct (Basic.le_refl _)
    (Arithmetic.mul_le_mul_direct clockDistance span (Arithmetic.abs_nonneg_direct _)
      ((Arithmetic.abs_nonneg_direct _).trans clockDistance)))
  dsimp only
  rw [certificate.lowerSample_affine first firstMixed depth values,
    certificate.lowerSample_affine last lastMixed depth values]
  rw [left.atTime_affine start leftUnit.1 leftUnit.2 values,
    right.atTime_affine finish rightUnit.1 rightUnit.2 values] at final
  exact final.trans_eq (by
    change motion * (box.axis axis).magnitude + (depthWidth + error / attempt.clockFloor) * (box.axis axis).width =
      motion * sampleEndpointRate attempt axis + depthWidth * sampleDepthRate attempt axis
    unfold sampleEndpointRate sampleDepthRate
    dsimp only [error]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1)

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt.Admitted
