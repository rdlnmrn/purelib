module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Clock
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-!
# Residual bounds for an admitted tetrahedral crossing

The original section keeps its computed positive slope range. Its upper
endpoint pays the residual at the retained bisection samples. Its lower
endpoint turns an original value residual into a clock enclosure.
-/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt.Admitted

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat
open Bounds.Abs (abs_mul_direct)
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection (VertexReadings MixedAttempt)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {readings : VertexReadings equation box index} {attempt : MixedAttempt readings}

/-- The squared polynomial residual at the retained lower sample is bounded at every depth. -/
public theorem crossingResidual (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) :
    let initial := certificate.faceSigns.crossing point mixed
    ((point.fiber readings.label mixed).restrict (box.tetrahedronVertices index) (spatialEval equation)
      (Bracket.latest (initial.refine depth)).interval.lower) ^ 2 ≤
      attempt.slope.magnitude ^ 2 * quarterRadius (initial.interval.width ^ 2) depth := by
  let signs := certificate.faceSigns
  exact signs.clockApproximation_residual point mixed (attempt.slope.magnitude ^ 2)
    (fun first last firstInside lastInside =>
      attempt.restrict_modulus (point.fiber readings.label mixed)
        ((signs.crossing_interval point mixed first).mp firstInside)
        ((signs.crossing_interval point mixed last).mp lastInside))
    depth

/-- An original clock with small polynomial residual is close to each retained bracket. -/
public theorem crossingNear (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (residual : Rational) (nonnegative : 0 ≤ residual)
    (small : -(residual) ≤
        (point.fiber readings.label mixed).restrict (box.tetrahedronVertices index) (spatialEval equation) time ∧
      (point.fiber readings.label mixed).restrict (box.tetrahedronVertices index) (spatialEval equation) time ≤
        residual) (depth : Nat) :
    let initial := certificate.faceSigns.crossing point mixed
    let saved := (Bracket.latest (initial.refine depth)).interval
    saved.lower - residual / attempt.clockFloor ≤ time ∧
      time ≤ saved.upper + residual / attempt.clockFloor := by
  let signs := certificate.faceSigns
  let initial := signs.crossing point mixed
  let fiber := point.fiber readings.label mixed
  let restrict := fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)
  have error : 0 - residual ≤ restrict time ∧ restrict time ≤ 0 + residual := by
    rw [show (0 : Rational) - residual = -residual by ring1,
      show (0 : Rational) + residual = residual by ring1]
    exact small
  cases mode : attempt.regularity with
  | none =>
    rw [attempt.clockFloor_of_none mode]
    have positive := certificate.clockPositive
    rw [attempt.clockFloor_of_none mode] at positive
    exact initial.contains_of_residual attempt.slope.lower positive
      (fun first last firstInside lastInside ordered =>
        attempt.restrict_floor fiber ((signs.crossing_interval point mixed first).mp firstInside)
          ((signs.crossing_interval point mixed last).mp lastInside) ordered.le)
      time ((signs.crossing_interval point mixed time).mpr inside) residual nonnegative error depth
  | some regularity =>
    rw [attempt.clockFloor_of_some mode]
    let saved := Bracket.latest (initial.refine depth)
    have nested := initial.refine_latest_refines depth
    have lower := ((signs.crossing_interval point mixed saved.interval.lower).mp
      ⟨nested.1, saved.interval.valid.trans nested.2⟩).1
    have upper := ((signs.crossing_interval point mixed saved.interval.upper).mp
      ⟨nested.1.trans saved.interval.valid, nested.2⟩).2
    have negated := Arithmetic.neg_le_neg_direct small.1
    rw [neg_neg] at negated
    exact regularity.near fiber saved lower upper time residual inside.1 inside.2
      (Basic.max_le small.2 negated)

/-- The actual point's residual pays its displacement from the retained crossing clock enclosure. -/
public theorem crossingNear_point (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (residual : Rational)
    (small : Fraction.abs (spatialEval equation (point.position (box.tetrahedronVertices index))) ≤ residual)
    (depth : Nat) :
    let initial := certificate.faceSigns.crossing point mixed
    let saved := (Bracket.latest (initial.refine depth)).interval
    saved.lower - residual / attempt.clockFloor ≤ point.mass readings.label true ∧
      point.mass readings.label true ≤ saved.upper + residual / attempt.clockFloor := by
  let reading := spatialEval equation (point.position (box.tetrahedronVertices index))
  have nonnegative := (Arithmetic.abs_nonneg_direct reading).trans small
  have lower : -residual ≤ reading := by
    have bounded : -reading ≤ residual := (Basic.le_max_right reading (-reading)).trans small
    have flipped := Arithmetic.neg_le_neg_direct bounded
    rw [neg_neg] at flipped
    exact flipped
  have upper : reading ≤ residual := (Basic.le_max_left reading (-reading)).trans small
  apply certificate.crossingNear point mixed (point.mass readings.label true)
    ⟨mixed.2.le, mixed.clock_lt_one.le⟩ residual nonnegative _ depth
  rw [(point.fiber readings.label mixed).restrict_atTime _ _ _ mixed.2.le mixed.clock_lt_one.le,
    FaceSigns.original_position point mixed]
  exact ⟨lower, upper⟩

/-- The retained lower clock belongs to the original fiber's closed unit interval. -/
private theorem lowerClock_inside (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) :
    let initial := certificate.faceSigns.crossing point mixed
    let saved := (Bracket.latest (initial.refine depth)).interval
    0 ≤ saved.lower ∧ saved.lower ≤ 1 := by
  let signs := certificate.faceSigns
  let initial := signs.crossing point mixed
  let saved := (Bracket.latest (initial.refine depth)).interval
  have refines := initial.refine_latest_refines depth
  exact (signs.crossing_interval point mixed saved.lower).mp ⟨refines.1, saved.valid.trans refines.2⟩

/-- The barycentric sample at the original bracket's lower clock. -/
public def lowerSample (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) : Barycentric :=
  let initial := certificate.faceSigns.crossing point mixed
  let saved := (Bracket.latest (initial.refine depth)).interval
  let inside := certificate.lowerClock_inside point mixed depth
  (point.fiber readings.label mixed).atTime saved.lower inside.1 inside.2

/-- The finite sample follows the exact retained affine clock at every original coordinate. -/
public theorem lowerSample_affine (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) (values : Fin 4 → Rational) :
    let fiber := point.fiber readings.label mixed
    let initial := certificate.faceSigns.crossing point mixed
    let time := (Bracket.latest (initial.refine depth)).interval.lower
    (certificate.lowerSample point mixed depth).affine values =
      (1 - time) * fiber.first.affine values + time * fiber.last.affine values :=
  let inside := certificate.lowerClock_inside point mixed depth
  (point.fiber readings.label mixed).atTime_affine _ inside.1 inside.2 values

/-- The finite sample uses the same affine clock on the original spatial segment. -/
public theorem lowerSample_position (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) :
    let fiber := point.fiber readings.label mixed
    let initial := certificate.faceSigns.crossing point mixed
    let time := (Bracket.latest (initial.refine depth)).interval.lower
    let vertices := box.tetrahedronVertices index
    (certificate.lowerSample point mixed depth).position vertices =
      Vector3.add (Vector3.scale (1 - time) (fiber.first.position vertices))
        (Vector3.scale time (fiber.last.position vertices)) :=
  let inside := certificate.lowerClock_inside point mixed depth
  (point.fiber readings.label mixed).atTime_position _ inside.1 inside.2 _

/-- The retained finite spatial sample satisfies the original squared residual bound. -/
public theorem lowerSample_residual (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (depth : Nat) :
    let initial := certificate.faceSigns.crossing point mixed
    (spatialEval equation ((certificate.lowerSample point mixed depth).position (box.tetrahedronVertices index))) ^
      2 ≤ attempt.slope.magnitude ^ 2 * quarterRadius (initial.interval.width ^ 2) depth := by
  let initial := certificate.faceSigns.crossing point mixed
  let saved := (Bracket.latest (initial.refine depth)).interval
  let inside := certificate.lowerClock_inside point mixed depth
  let fiber := point.fiber readings.label mixed
  change (spatialEval equation ((fiber.atTime saved.lower inside.1 inside.2).position _)) ^ 2 ≤ _
  rw [← fiber.restrict_atTime _ (spatialEval equation) saved.lower inside.1 inside.2]
  exact certificate.crossingResidual point mixed depth

/-- Bound the distance from the original point to its finite sample in each spatial coordinate.

The original residual divided by the certified slope floor pays the part
outside the retained root bracket. The bracket width pays the remaining
clock uncertainty. The original box width converts this to a spatial allowance.
-/
public theorem lowerSample_gap (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (residual : Rational)
    (small : Fraction.abs (spatialEval equation (point.position (box.tetrahedronVertices index))) ≤ residual)
    (depth : Nat) (axis : Fin 3) :
    let initial := certificate.faceSigns.crossing point mixed
    let saved := (Bracket.latest (initial.refine depth)).interval
    let values := box.tetrahedronCoordinate index axis
    Fraction.abs (point.affine values - (certificate.lowerSample point mixed depth).affine values) ≤
      (saved.width + residual / attempt.clockFloor) * (box.axis axis).width := by
  let fiber := point.fiber readings.label mixed
  let initial := certificate.faceSigns.crossing point mixed
  let saved := (Bracket.latest (initial.refine depth)).interval
  let values := box.tetrahedronCoordinate index axis
  let time := point.mass readings.label true
  let payment := residual / attempt.clockFloor
  have near : saved.lower - payment ≤ time ∧ time ≤ saved.upper + payment :=
    certificate.crossingNear_point point mixed residual small depth
  have clock : Fraction.abs (time - saved.lower) ≤ saved.width + payment := by
    apply Basic.max_le
    · have bounded := Arithmetic.sub_le_sub_right_direct near.2 saved.lower
      have right : saved.upper + payment - saved.lower = saved.width + payment := by
        change _ = saved.upper - saved.lower + payment
        ring1
      rwa [right] at bounded
    · have bounded := Arithmetic.sub_le_sub_left_direct near.1 saved.lower
      rw [show saved.lower - (saved.lower - payment) = payment by ring1] at bounded
      rw [show -(time - saved.lower) = saved.lower - time by ring1]
      have pay := Arithmetic.add_le_add_direct saved.width_nonneg (Basic.le_refl payment)
      rw [zero_add] at pay
      exact bounded.trans pay
  have original : point.affine values =
      (1 - time) * fiber.first.affine values + time * fiber.last.affine values := by
    calc
      _ = (fiber.atTime time mixed.2.le mixed.clock_lt_one.le).affine values :=
        sumFin_congr (fun vertex => congrArg (fun weight : Rational => weight * values vertex)
          (point.fiber_atTime_weight readings.label mixed vertex).symm)
      _ = _ := fiber.atTime_affine time mixed.2.le mixed.clock_lt_one.le values
  have displacement := (box.axis axis).abs_sub_le_width
    (box.tetrahedron_contains index fiber.last axis) (box.tetrahedron_contains index fiber.first axis)
  change Fraction.abs (point.affine values - (certificate.lowerSample point mixed depth).affine values) ≤ _
  rw [original, certificate.lowerSample_affine]
  change Fraction.abs ((1 - time) * fiber.first.affine values + time * fiber.last.affine values -
    ((1 - saved.lower) * fiber.first.affine values + saved.lower * fiber.last.affine values)) ≤ _
  rw [show (1 - time) * fiber.first.affine values + time * fiber.last.affine values -
    ((1 - saved.lower) * fiber.first.affine values + saved.lower * fiber.last.affine values) =
      (time - saved.lower) * (fiber.last.affine values - fiber.first.affine values) by ring1, abs_mul_direct]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct clock (Arithmetic.abs_nonneg_direct _)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct displacement ((Arithmetic.abs_nonneg_direct _).trans clock))

/-- Bound both complementary masses from the same original residual and face separation.

The smallest retained face clearance, less the original residual, is
the least required value change from either face. The retained upper
slope converts that value change into a mass floor. In particular, an
observation strictly below the face clearance has uniformly positive
denominators for both normalized face points.
-/
public theorem mass_floor (certificate : Admitted attempt) (point : Barycentric)
    (mixed : point.Mixed readings.label) (residual : Rational)
    (small : Fraction.abs (spatialEval equation (point.position (box.tetrahedronVertices index))) ≤ residual) :
    let clearance := min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower
    let floor := (clearance - residual) / attempt.slope.upper
    floor ≤ point.mass readings.label false ∧ floor ≤ point.mass readings.label true := by
  let clearance := min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower
  let vertices := box.tetrahedronVertices index
  let eval := spatialEval equation
  let fiber := point.fiber readings.label mixed
  let time := point.mass readings.label true
  let original := eval (point.position vertices)
  have interior : 0 ≤ time ∧ time ≤ 1 := ⟨mixed.2.le, mixed.clock_lt_one.le⟩
  have upperPositive := certificate.slopeUpper_pos
  have current : fiber.restrict vertices eval time = original := by
    rw [fiber.restrict_atTime vertices eval time interior.1 interior.2, FaceSigns.original_position point mixed]
  have residualLower : -residual ≤ original := by
    have negReading := (Basic.le_max_right original (-original)).trans small
    have reflected := Arithmetic.neg_le_neg_direct negReading
    rw [neg_neg] at reflected
    exact reflected
  have residualUpper : original ≤ residual := (Basic.le_max_left original (-original)).trans small
  have first := (attempt.firstRange.contains fiber.first
    (fun vertex outside => fiber.first_off vertex (complementaryLabel outside))).2
  have last := (attempt.lastRange.contains fiber.last
    (fun vertex outside => fiber.last_off vertex (complementaryLabel outside))).1
  have fromFirst : clearance - residual ≤ original - eval (fiber.first.position vertices) := by
    calc
      _ ≤ -attempt.firstRange.range.upper - residual :=
        Arithmetic.sub_le_sub_right_direct (Basic.min_le_left _ _) residual
      _ = -residual - attempt.firstRange.range.upper := by ring1
      _ ≤ _ := Arithmetic.sub_le_sub_direct residualLower first
  have toLast : clearance - residual ≤ eval (fiber.last.position vertices) - original :=
    (Arithmetic.sub_le_sub_right_direct (Basic.min_le_right _ _) residual).trans
      (Arithmetic.sub_le_sub_direct last residualUpper)
  obtain ⟨forward, forwardInside, forwardEq⟩ := attempt.restrict_factor fiber (first := 0) (last := time)
    ⟨Basic.le_refl _, by decide⟩ interior
  obtain ⟨backward, backwardInside, backwardEq⟩ := attempt.restrict_factor fiber (first := time) (last := 1)
    interior ⟨by decide, Basic.le_refl _⟩
  rw [current, fiber.restrict_zero, show time - 0 = time by ring1] at forwardEq
  rw [fiber.restrict_one, current] at backwardEq
  have massFalse : 1 - time = point.mass readings.label false := by
    calc
      _ = (point.mass readings.label false + time) - time :=
        congrArg (fun value : Rational => value - time) (point.mass_add readings.label).symm
      _ = _ := by ring1
  have forwardBound := (fromFirst.trans_eq forwardEq).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct forwardInside.2 interior.1)
  have backwardBound := (toLast.trans_eq backwardEq).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct backwardInside.2 (Arithmetic.sub_nonneg_direct interior.2))
  exact ⟨massFalse ▸ (Field.div_le_iff_pos upperPositive).mpr backwardBound,
    (Field.div_le_iff_pos upperPositive).mpr forwardBound⟩

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt.Admitted
