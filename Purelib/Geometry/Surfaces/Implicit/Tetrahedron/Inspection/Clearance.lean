module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Space.Tetrahedron.FaceBounds
import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Coordinates
import Purelib.Tactic.Ring

/-!
# Clearance for original tetrahedral sections

The retained signed ranges give an explicit distance from zero on the
whole excluded tetrahedron or on the two excluded faces of a crossing.
A point with residual below this distance must lie on a mixed fiber of
its actual admitted inspection.
-/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}

/-- Read the least signed separation from zero needed by the original inspection. -/
public def clearance : Inspection equation box index → Rational
  | .gridZero _ _ _ => 0
  | .oneSide _ _ _ _ range =>
    if 0 < range.range.lower then range.range.lower else -range.range.upper
  | .mixed _ attempt => min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower

/-- A mixed inspection's clearance reads the two original signed face bounds. -/
public theorem clearance_mixed (readings : VertexReadings equation box index) (attempt : MixedAttempt readings) :
    (mixed readings attempt).clearance =
      min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower := (rfl)

/-- A resolved inspection gives a positive exact clearance. -/
public theorem clearance_pos (inspection : Inspection equation box index) (ready : inspection.Resolved) :
    0 < inspection.clearance := by
  cases inspection with
  | gridZero _ _ _ => exact ready.elim
  | oneSide readings side nonzero all range =>
    change 0 < (if 0 < range.range.lower then range.range.lower else -range.range.upper)
    by_cases positive : 0 < range.range.lower
    · rw [ite_eq_left positive]
      exact positive
    · rw [ite_eq_right positive]
      have negative := ready.elim (fun lower => (positive lower).elim) id
      exact (StrictSign.margin_negative negative) ▸ (StrictSign.negative negative).margin_pos
  | mixed readings attempt =>
    exact Basic.lt_min
      (StrictSign.margin_negative ready.negative ▸ (StrictSign.negative ready.negative).margin_pos) ready.positive

set_option genInjectivity false in
/-- The original mixed inspection and its admitted fiber at a particular point. -/
public structure CrossingAt (inspection : Inspection equation box index) (point : Barycentric) where
  /-- The original two face ranges and slope range. -/
  attempt : MixedAttempt inspection.readings
  /-- The retained inspection was exactly this mixed attempt. -/
  original : inspection = .mixed inspection.readings attempt
  /-- The original attempt admits the oriented crossing. -/
  admitted : attempt.Admitted
  /-- The original point has positive mass on both complementary faces. -/
  mixed : point.Mixed inspection.readings.label

/-- Select the actual crossing from a resolved inspection using the point's original residual. -/
public def locateCrossing (inspection : Inspection equation box index) (ready : inspection.Resolved)
    (point : Barycentric)
    (small : Fraction.abs (spatialEval equation (point.position (box.tetrahedronVertices index))) <
      inspection.clearance) :
    inspection.CrossingAt point := by
  cases inspection with
  | gridZero _ _ _ => exact ready.elim
  | oneSide readings side nonzero all range =>
    have reading := range.contains point (fun vertex outside => (outside (all vertex)).elim)
    change _ < (if 0 < range.range.lower then range.range.lower else -range.range.upper) at small
    by_cases positive : 0 < range.range.lower
    · rw [ite_eq_left positive] at small
      have bounded := (StrictSign.positive positive).margin_le_abs reading
      rw [StrictSign.margin_positive] at bounded
      exact (small.2 bounded).elim
    · rw [ite_eq_right positive] at small
      have negative := ready.elim (fun lower => (positive lower).elim) id
      have bounded := (StrictSign.negative negative).margin_le_abs reading
      rw [StrictSign.margin_negative] at bounded
      exact (small.2 bounded).elim
  | mixed readings attempt =>
    refine ⟨attempt, rfl, ready, FaceSigns.mixed_of_face_exclusion point ?_ ?_⟩
    · intro support
      have reading := attempt.firstRange.contains point
        (fun vertex outside => support vertex (complementaryLabel outside))
      have bounded := (StrictSign.negative ready.negative).margin_le_abs reading
      rw [StrictSign.margin_negative] at bounded
      exact small.2 ((Basic.min_le_left _ _).trans bounded)
    · intro support
      have reading := attempt.lastRange.contains point
        (fun vertex outside => support vertex (complementaryLabel outside))
      have bounded := (StrictSign.positive ready.positive).margin_le_abs reading
      rw [StrictSign.margin_positive] at bounded
      exact small.2 ((Basic.min_le_right _ _).trans bounded)

/-- Select the actual crossing from an exact zero of the original vertex interpolant. -/
public def locateLinearCrossing (inspection : Inspection equation box index) (ready : inspection.Resolved)
    (point : Barycentric) (zero : point.affine inspection.readings.value = 0) : inspection.CrossingAt point := by
  cases inspection with
  | gridZero _ _ _ => exact ready.elim
  | oneSide readings side nonzero all _ =>
    cases side with
    | false =>
      have negative := point.affine_negative_of_all readings.value
        (fun vertex => readings.negative vertex (all vertex) (nonzero vertex))
      exact (negative.ne zero).elim
    | true =>
      have positive := point.affine_positive_of_all readings.value
        (fun vertex => readings.positive vertex (all vertex))
      exact (positive.ne' zero).elim
  | mixed readings attempt =>
    have original : point.affine (fun vertex => spatialEval equation (box.tetrahedronVertices index vertex)) = 0 :=
      (sumFin_congr (fun vertex =>
        congrArg (fun value => point.weight vertex * value) (readings.value_eq vertex).symm)).trans zero
    exact ⟨attempt, rfl, ready, ready.faceSigns.mixed_of_linear_zero point original⟩

/-- The original signed-face enclosure bounds its vertex interpolant on the same support. -/
private theorem affine_in_range (readings : VertexReadings equation box index) {side : Bool}
    {seed : {vertex : Fin 4 // readings.label vertex = side}}
    (range : FaceValueRange.Attempt equation box index side seed) (point : Barycentric)
    (support : ∀ vertex, readings.label vertex ≠ side → point.weight vertex = 0) :
    range.range.Contains (point.affine readings.value) := by
  apply point.affine_mem
  intro vertex active
  by_cases onSide : readings.label vertex = side
  · have inRange := range.contains (Barycentric.vertex vertex) (fun other outside => by
      have separate : other ≠ vertex := fun same => outside ((congrArg readings.label same).trans onSide)
      rw [Barycentric.vertex_weight, ite_eq_right separate])
    rw [Barycentric.vertex_position, ← readings.value_eq vertex] at inRange
    exact inRange
  · exact (active (support vertex onSide)).elim

/-- The actual mixed interpolant tube determines the original admitted fiber even off the zero section.

The retained interval on each pure-sign face encloses its affine vertex
interpolant. A reading within the same positive clearance therefore
has positive mass on both complementary faces of its original cell.
-/
public def locateAffineNear (inspection : Inspection equation box index) (ready : inspection.Resolved)
    (point : Barycentric) (small : Fraction.abs (point.affine inspection.readings.value) < inspection.clearance) :
    inspection.CrossingAt point := by
  cases inspection with
  | gridZero _ _ _ => exact ready.elim
  | oneSide readings side _ all range =>
    have reading := affine_in_range readings range point (fun vertex outside => (outside (all vertex)).elim)
    change _ < (if 0 < range.range.lower then range.range.lower else -range.range.upper) at small
    by_cases positive : 0 < range.range.lower
    · rw [ite_eq_left positive] at small
      have bounded := (StrictSign.positive positive).margin_le_abs reading
      rw [StrictSign.margin_positive] at bounded
      exact (small.2 bounded).elim
    · rw [ite_eq_right positive] at small
      have negative := ready.elim (fun lower => (positive lower).elim) id
      have bounded := (StrictSign.negative negative).margin_le_abs reading
      rw [StrictSign.margin_negative] at bounded
      exact (small.2 bounded).elim
  | mixed readings attempt =>
    refine ⟨attempt, rfl, ready, FaceSigns.mixed_of_face_exclusion point ?_ ?_⟩
    · intro support
      have reading := affine_in_range readings attempt.firstRange point
        (fun vertex outside => support vertex (complementaryLabel outside))
      have bounded := (StrictSign.negative ready.negative).margin_le_abs reading
      rw [StrictSign.margin_negative] at bounded
      exact small.2 ((Basic.min_le_left _ _).trans bounded)
    · intro support
      have reading := affine_in_range readings attempt.lastRange point
        (fun vertex outside => support vertex (complementaryLabel outside))
      have bounded := (StrictSign.positive ready.positive).margin_le_abs reading
      rw [StrictSign.margin_positive] at bounded
      exact small.2 ((Basic.min_le_right _ _).trans bounded)

/-- Mixed inspections over the same readings retain their original attempt injectively. -/
private theorem mixed_attempt_injective (readings : VertexReadings equation box index)
    (left right : MixedAttempt readings) (same : Inspection.mixed readings left = .mixed readings right) :
    left = right := by
  cases same
  rfl

/-- Two admitted points in the same inspection carry the exact same original mixed attempt. -/
public theorem CrossingAt.attempt_eq {inspection : Inspection equation box index} {first last : Barycentric}
    (left : inspection.CrossingAt first) (right : inspection.CrossingAt last) :
    left.attempt = right.attempt :=
  mixed_attempt_injective inspection.readings left.attempt right.attempt (left.original.symm.trans right.original)

/-- Both exact original affine endpoint values cover the retained signed face clearance. -/
public theorem CrossingAt.affineEndpoint_clearance {inspection : Inspection equation box index}
    {point : Barycentric} (saved : inspection.CrossingAt point) :
    let fiber := point.fiber inspection.readings.label saved.mixed
    fiber.first.affine inspection.readings.value ≤ -inspection.clearance ∧
      inspection.clearance ≤ fiber.last.affine inspection.readings.value := by
  let fiber := point.fiber inspection.readings.label saved.mixed
  have first := affine_in_range inspection.readings saved.attempt.firstRange fiber.first
    (fun vertex outside => fiber.first_off vertex (complementaryLabel outside))
  have last := affine_in_range inspection.readings saved.attempt.lastRange fiber.last
    (fun vertex outside => fiber.last_off vertex (complementaryLabel outside))
  have margin : inspection.clearance =
      min (-saved.attempt.firstRange.range.upper) saved.attempt.lastRange.range.lower :=
    (congrArg Inspection.clearance saved.original).trans (Inspection.clearance_mixed _ _)
  dsimp only
  rw [margin]
  have lower := Arithmetic.neg_le_neg_direct (Basic.min_le_left
    (-saved.attempt.firstRange.range.upper) saved.attempt.lastRange.range.lower)
  rw [neg_neg] at lower
  exact ⟨first.2.trans lower, (Basic.min_le_right _ _).trans last.1⟩

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {readings : VertexReadings equation box index}

/-- The largest possible difference of the affine readings of the two opposite original faces. -/
public def affineSpanCap (attempt : MixedAttempt readings) : Rational :=
  attempt.lastRange.range.upper - attempt.firstRange.range.lower

/-- The signs of the two retained original faces give a positive upper clock span. -/
public theorem affineSpanCap_pos {attempt : MixedAttempt readings} (ready : attempt.Admitted) :
    0 < attempt.affineSpanCap :=
  Arithmetic.sub_pos_direct ((attempt.firstRange.range.valid.trans_lt ready.negative).trans
    (ready.positive.trans_le attempt.lastRange.range.valid))

/-- The residual and affine face margins determine a common normalization denominator floor. -/
public def affineMassFloor (attempt : MixedAttempt readings) (residual : Rational) : Rational :=
  (min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower - residual) / attempt.affineSpanCap

/-- Inside the original affine clearance both normalization denominators are separated from zero. -/
public theorem affineMassFloor_pos {attempt : MixedAttempt readings} (ready : attempt.Admitted)
    {residual : Rational} (small : residual < min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower) :
    0 < attempt.affineMassFloor residual :=
  Field.div_pos_direct (Arithmetic.sub_pos_direct small) (attempt.affineSpanCap_pos ready)

/-- The original affine residual gives a lower bound on both actual complementary-face masses.

Each normalized endpoint has its retained original signed affine
range. The affine clock slope is at most their full span, so a small
residual requires enough mass on either side to leave the opposite face.
-/
public theorem affineMassFloor_le {attempt : MixedAttempt readings} (ready : attempt.Admitted)
    (point : Barycentric) (mixed : point.Mixed readings.label) (residual : Rational)
    (small : Fraction.abs (point.affine readings.value) ≤ residual) :
    attempt.affineMassFloor residual ≤ point.mass readings.label false ∧
      attempt.affineMassFloor residual ≤ point.mass readings.label true := by
  let cap := attempt.affineSpanCap
  let clearance := min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower
  let values := readings.value
  let fiber := point.fiber readings.label mixed
  let bottom := fiber.first.affine values
  let top := fiber.last.affine values
  let orig := point.affine values
  let time := point.mass readings.label true
  have first := Inspection.affine_in_range readings attempt.firstRange fiber.first
    (fun vertex outside => fiber.first_off vertex (complementaryLabel outside))
  have last := Inspection.affine_in_range readings attempt.lastRange fiber.last
    (fun vertex outside => fiber.last_off vertex (complementaryLabel outside))
  have seen : (fiber.atTime time mixed.2.le mixed.clock_lt_one.le).affine values = orig :=
    sumFin_congr (fun vertex => congrArg (fun weight => weight * values vertex)
      (point.fiber_atTime_weight readings.label mixed vertex))
  rw [fiber.atTime_affine] at seen
  have falseMass : point.mass readings.label false = 1 - time := by
    calc
      _ = (point.mass readings.label false + time) - time := by ring1
      _ = _ := congrArg (fun total : Rational => total - time) (point.mass_add readings.label)
  have below : -residual ≤ orig := by
    have reflected := Arithmetic.neg_le_neg_direct ((Basic.le_max_right orig (-orig)).trans small)
    rwa [neg_neg] at reflected
  have above : orig ≤ residual := (Basic.le_max_left orig (-orig)).trans small
  have span : top - bottom ≤ cap := Arithmetic.sub_le_sub_direct last.2 first.1
  have towardFirst : clearance - residual ≤ orig - bottom := by
    calc
      _ ≤ -attempt.firstRange.range.upper - residual :=
        Arithmetic.sub_le_sub_right_direct (Basic.min_le_left _ _) _
      _ = -residual - attempt.firstRange.range.upper := by ring1
      _ ≤ _ := Arithmetic.sub_le_sub_direct below first.2
  have towardLast : clearance - residual ≤ top - orig :=
    (Arithmetic.sub_le_sub_right_direct (Basic.min_le_right _ _) _).trans
      (Arithmetic.sub_le_sub_direct last.1 above)
  have start : orig - bottom = time * (top - bottom) := by
    rw [← seen]
    ring1
  have finish : top - orig = (1 - time) * (top - bottom) := by
    rw [← seen]
    ring1
  refine ⟨?_, (Field.div_le_iff_pos (attempt.affineSpanCap_pos ready)).mpr
    ((towardFirst.trans_eq start).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct span mixed.2.le))⟩
  rw [falseMass]
  exact (Field.div_le_iff_pos (attempt.affineSpanCap_pos ready)).mpr
    ((towardLast.trans_eq finish).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct span (Arithmetic.sub_nonneg_direct mixed.clock_lt_one.le)))

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt
