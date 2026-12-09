module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.DirectionalRange
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Regularity
import Purelib.Data.Fin.Check
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Tactic.Ring

/-!
# Bounded sign inspection of the tetrahedra of a rational box

The original polynomial is evaluated at each original vertex. Each
relevant face retains its own value range. A mixed tetrahedron also
retains the range of directional slopes on its original fibers.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Fraction (Rational)
open Fraction.Order
open Fraction.Order.Arithmetic (lt_of_sub_pos_direct mul_le_mul_of_nonneg_left_direct mul_pos_direct
  pow_le_pow_direct sq_nonneg_direct sub_nonneg_direct sub_pos_direct)
open Purelib.Data.Rat.Bounds.Abs (abs_of_nonnegative abs_of_nonpositive)
open Interval (Bounds)
open Purelib.Geometry.Space
open Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

namespace TetrahedronInspection

set_option genInjectivity false in
/-- The original polynomial values in the specified tetrahedron's original vertex order. -/
public structure VertexReadings (equation : Sparse Rational 3) (box : Box) (index : Fin 6) where
  /-- The four retained evaluations in the original order. -/
  values : VectorData Rational 4
  /-- Each evaluation belongs to the same original spatial vertex. -/
  values_eq : ∀ vertex, values.get vertex = spatialEval equation (box.tetrahedronVertices index vertex)

namespace VertexReadings

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}

/-- Read the cached value at the selected original vertex. -/
public abbrev value (readings : VertexReadings equation box index) (vertex : Fin 4) : Rational :=
  readings.values.get vertex

/-- The cached value has the original polynomial reading at the same spatial vertex. -/
public theorem value_eq (readings : VertexReadings equation box index) (vertex : Fin 4) :
    readings.value vertex = spatialEval equation (box.tetrahedronVertices index vertex) :=
  readings.values_eq vertex

/-- Materialize each supplied original vertex observation once in original order. -/
public def ofValues (read : Fin 4 → Rational)
    (readback : ∀ vertex, read vertex = spatialEval equation (box.tetrahedronVertices index vertex)) :
    VertexReadings equation box index :=
  ⟨VectorData.Basic.vectorOfFn read, fun vertex =>
    (VectorData.Basic.vectorOfFn_apply read vertex).trans (readback vertex)⟩

/-- The cached value agrees with the supplied observation at the same original index. -/
public theorem ofValues_value (read : Fin 4 → Rational)
    (readback : ∀ vertex, read vertex = spatialEval equation (box.tetrahedronVertices index vertex))
    (vertex : Fin 4) : (ofValues read readback).value vertex = read vertex :=
  VectorData.Basic.vectorOfFn_apply read vertex

/-- Evaluate the original polynomial once at each original spatial vertex. -/
public def ofEquation (equation : Sparse Rational 3) (box : Box) (index : Fin 6) :
    VertexReadings equation box index :=
  ofValues (fun vertex => spatialEval equation (box.tetrahedronVertices index vertex)) (fun _ => rfl)

/-- Label a vertex true exactly when its retained equation value is positive. -/
public def label (readings : VertexReadings equation box index) (vertex : Fin 4) : Bool :=
  decide (0 < readings.value vertex)

/-- Equal original spatial vertices have the same cached sign label for this equation. -/
public theorem label_eq_of_vertex_eq (left : VertexReadings equation box index)
    {other : Box} {otherIndex : Fin 6} (right : VertexReadings equation other otherIndex) (i j : Fin 4)
    (same : box.tetrahedronVertices index i = other.tetrahedronVertices otherIndex j) :
    left.label i = right.label j := by
  unfold label
  rw [left.value_eq i, right.value_eq j, same]

/-- A reported positive vertex has positive retained value. -/
public theorem positive (readings : VertexReadings equation box index) (vertex : Fin 4)
    (label : readings.label vertex = true) : 0 < readings.value vertex :=
  of_decide_eq_true label

/-- A reported nonpositive vertex with nonzero value has negative retained value. -/
public theorem negative (readings : VertexReadings equation box index) (vertex : Fin 4)
    (label : readings.label vertex = false) (nonzero : readings.value vertex ≠ 0) :
    readings.value vertex < 0 := by
  have nonpositive := Fraction.Order.Arithmetic.le_of_not_gt_direct
    (fun positive => Bool.false_ne_true (label.symm.trans (decide_eq_true positive)))
  exact ⟨nonpositive, fun nonnegative =>
    nonzero (Fraction.Order.Basic.le_antisymm _ _ nonpositive nonnegative)⟩

end VertexReadings

set_option genInjectivity false in
/-- The directional secant ranges and optional refinements for a mixed tetrahedron. -/
public structure MixedSlope (equation : Sparse Rational 3) (box : Box) (index : Fin 6)
    {readings : VertexReadings equation box index}
    (first : { vertex : Fin 4 // readings.label vertex = false })
    (last : { vertex : Fin 4 // readings.label vertex = true }) where
  /-- Original coordinate secant ranges on the enclosing box. -/
  secants : SecantRanges equation box
  /-- The original coarse directional interval from independent coordinate bounds. -/
  coarse : Bounds
  /-- The coarse range is computed from the retained secants and original face difference intervals. -/
  coarse_eq : coarse = secants.directional (faceDisplacements box index first last)
  /-- The directional interval from the projected faces, if the coarse lower endpoint was inconclusive. -/
  correlated : Option {range : Bounds // range = secants.correlatedDirection index first last}
  /-- The endpoint projections if neither cheaper lower endpoint was positive. -/
  endpoint : Option {range : Bounds // range = secants.endpointDirection index first last}

set_option genInjectivity false in
/-- The retained evidence for a tetrahedron with both negative and positive vertices. -/
public structure MixedAttempt {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    (readings : VertexReadings equation box index) where
  /-- All actual vertex values are nonzero. -/
  nonzero : ∀ vertex, readings.value vertex ≠ 0
  /-- A false-labeled original vertex to start the false-face range. -/
  first : { vertex : Fin 4 // readings.label vertex = false }
  /-- A true-labeled original vertex to start the true-face range. -/
  last : { vertex : Fin 4 // readings.label vertex = true }
  /-- The range on the box of the original false-labeled face. -/
  firstRange : FaceValueRange.Attempt equation box index false first
  /-- The range on the box of the original true-labeled face. -/
  lastRange : FaceValueRange.Attempt equation box index true last
  /-- The directional secant ranges and optional refinements. -/
  slopes : MixedSlope equation box index first last
  /-- A checked normalized crossing may supply uniform original clock and derivative bounds. -/
  regularity : Option (FiberRegularity equation box index readings.label)

namespace MixedAttempt

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {readings : VertexReadings equation box index}

/-- Original coordinate secant ranges on the enclosing box. -/
public abbrev secants (attempt : MixedAttempt readings) : SecantRanges equation box :=
  attempt.slopes.secants

/-- The original coarse directional interval from independent coordinate bounds. -/
public abbrev coarseSlope (attempt : MixedAttempt readings) : Bounds :=
  attempt.slopes.coarse

/-- The coarse range is computed from the retained secants and original face difference intervals. -/
public theorem coarseSlope_eq (attempt : MixedAttempt readings) :
    attempt.coarseSlope = attempt.secants.directional (faceDisplacements box index attempt.first attempt.last) :=
  attempt.slopes.coarse_eq

/-- The directional interval from the projected faces, if the coarse lower endpoint was inconclusive. -/
public abbrev correlatedSlope (attempt : MixedAttempt readings) :
    Option {range : Bounds // range = attempt.secants.correlatedDirection index attempt.first attempt.last} :=
  attempt.slopes.correlated

/-- The endpoint projections if neither cheaper lower endpoint was positive. -/
public abbrev endpointSlope (attempt : MixedAttempt readings) :
    Option {range : Bounds // range = attempt.secants.endpointDirection index attempt.first attempt.last} :=
  attempt.slopes.endpoint

/-- Read the last computed directional interval, keeping all earlier attempted ranges. -/
public def slope (attempt : MixedAttempt readings) : Bounds :=
  match attempt.slopes.endpoint with
  | some range => range.val
  | none =>
    match attempt.slopes.correlated with
    | some range => range.val
    | none => attempt.slopes.coarse

/-- Select the clock floor of the retained regularity check or the direct directional check. -/
public def clockFloor (attempt : MixedAttempt readings) : Rational :=
  match attempt.regularity with
  | some regularity => regularity.clockFloor
  | none => attempt.slope.lower

/-- Read the actual direct slope floor when no normalized regularity certificate was retained. -/
public theorem clockFloor_of_none (attempt : MixedAttempt readings) (same : attempt.regularity = none) :
    attempt.clockFloor = attempt.slope.lower := by
  rw [clockFloor, same]

/-- Read the exact clock floor from the retained normalized regularity certificate. -/
public theorem clockFloor_of_some (attempt : MixedAttempt readings)
    {regularity : FiberRegularity equation box index readings.label} (same : attempt.regularity = some regularity) :
    attempt.clockFloor = regularity.clockFloor := by
  rw [clockFloor, same]

/-- Compute the actual two face intervals and directional slope interval for the original tetrahedron. -/
public def inspect (readings : VertexReadings equation box index)
    (nonzero : ∀ vertex, readings.value vertex ≠ 0)
    (first : { vertex : Fin 4 // readings.label vertex = false })
    (last : { vertex : Fin 4 // readings.label vertex = true })
    (fallback : Option (FaceValueRange.Fallback equation) := none) : MixedAttempt readings :=
  let firstRange := FaceValueRange.Attempt.inspect equation box index false first readings.value readings.value_eq
    fallback
  let lastRange := FaceValueRange.Attempt.inspect equation box index true last readings.value readings.value_eq
    fallback
  let bank := DependentVector.ofFn (AxisSecants.ofEquation equation box)
  let secants : SecantRanges equation box := bank.get
  let coarse := secants.directional (faceDisplacements box index first last)
  let correlation : Option {range : Bounds // range = secants.correlatedDirection index first last} :=
    if 0 < coarse.lower then none else some ⟨secants.correlatedDirection index first last, rfl⟩
  let endpoint : Option {range : Bounds // range = secants.endpointDirection index first last} :=
    match correlation with
    | none => none
    | some previous =>
      if 0 < previous.val.lower then none else some ⟨secants.endpointDirection index first last, rfl⟩
  ⟨nonzero, first, last, firstRange, lastRange, ⟨secants, coarse, rfl, correlation, endpoint⟩, none⟩

set_option genInjectivity false in
/-- The signs and positive clock floor for the original tetrahedral bracket family. -/
public structure Admitted (attempt : MixedAttempt readings) : Prop where
  /-- The whole original false face lies below zero. -/
  negative : attempt.firstRange.range.upper < 0
  /-- The whole original true face lies above zero. -/
  positive : 0 < attempt.lastRange.range.lower
  /-- The retained check gives a positive quantitative floor for the original crossings. -/
  clockPositive : 0 < attempt.clockFloor

set_option genInjectivity false in
/-- The result of checking the three retained inequalities of the original attempt. -/
public inductive Outcome (attempt : MixedAttempt readings) where
  /-- The original tetrahedron has the retained oriented bracket family. -/
  | admitted (certificate : Admitted attempt)
  /-- The retained tests fail to establish an oriented bracket family. -/
  | inconclusive (unresolved : ¬ Admitted attempt)

/-- Verify the exact two face signs and the positive floor of the retained attempt. -/
public def verify (attempt : MixedAttempt readings) : Outcome attempt :=
  if signs : attempt.firstRange.range.upper < 0 ∧ 0 < attempt.lastRange.range.lower ∧ 0 < attempt.clockFloor then
    .admitted ⟨signs.1, signs.2.1, signs.2.2⟩
  else .inconclusive (fun certificate => signs ⟨certificate.negative, certificate.positive, certificate.clockPositive⟩)

/-- The chosen interval bounds the displacement pairing for any enclosed coordinate factors. -/
public theorem pairing_contains (attempt : MixedAttempt readings) (fiber : Tetrahedron.Fiber readings.label)
    (factors : Fin 3 → Rational) (inside : ∀ axis, (attempt.secants axis).range.Contains (factors axis)) :
    attempt.slope.Contains
      (SecantRanges.coordinatePairing (fiberDisplacement fiber (box.tetrahedronVertices index)) factors) := by
  cases chosen : attempt.slopes.endpoint with
  | some endpoint =>
    rw [slope, chosen]
    dsimp only
    rw [endpoint.property]
    exact attempt.secants.endpointDirection_contains index attempt.first attempt.last fiber factors inside
  | none =>
    cases selected : attempt.slopes.correlated with
    | none =>
      rw [slope, chosen, selected, attempt.slopes.coarse_eq]
      exact attempt.secants.directional_contains
        (faceDisplacements_contains box index attempt.first attempt.last fiber) inside
    | some correlated =>
      rw [slope, chosen, selected]
      dsimp only
      rw [correlated.property]
      exact attempt.secants.correlatedDirection_contains index attempt.first attempt.last fiber factors inside

/-- Every original fiber difference has an exact factor inside the retained slope interval. -/
public theorem restrict_factor (attempt : MixedAttempt readings) (fiber : Tetrahedron.Fiber readings.label)
    {first last : Rational} (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    ∃ slope, attempt.slope.Contains slope ∧
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last -
        fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first = (last - first) * slope := by
  rcases attempt.secants.restrict_coordinateFactors index fiber firstInside lastInside with ⟨factors, inside, read⟩
  exact ⟨_, attempt.pairing_contains fiber factors inside, read⟩

/-- The exact gradient pairing at an original in-box point lies in the chosen clock slope interval. -/
public theorem fiberDerivative_contains (attempt : MixedAttempt readings)
    (fiber : Tetrahedron.Fiber readings.label) {point : Fin 3 → Rational} (inside : box.Contains point) :
    attempt.slope.Contains (fiberDerivative equation fiber (box.tetrahedronVertices index) point) :=
  attempt.pairing_contains fiber _ (fun axis => (attempt.secants axis).derivative_contains inside)

/-- The retained lower slope bounds the original value increase on a forward clock interval. -/
public theorem restrict_floor (attempt : MixedAttempt readings) (fiber : Tetrahedron.Fiber readings.label)
    {first last : Rational}
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) (ordered : first ≤ last) :
    (last - first) * attempt.slope.lower ≤
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last -
        fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first := by
  rcases attempt.restrict_factor fiber firstInside lastInside with ⟨slope, inside, factor⟩
  rw [factor]
  exact mul_le_mul_of_nonneg_left_direct inside.1 (sub_nonneg_direct ordered)

/-- On the direct slope path the original derivative is positive throughout the box. -/
public theorem fiberDerivative_pos_of_slope (attempt : MixedAttempt readings) (positive : 0 < attempt.slope.lower)
    (fiber : Tetrahedron.Fiber readings.label) {point : Fin 3 → Rational} (inside : box.Contains point) :
    0 < fiberDerivative equation fiber (box.tetrahedronVertices index) point :=
  positive.trans_le (attempt.fiberDerivative_contains fiber inside).1

/-- The magnitude of the original two-sided retained directional slope range. -/
public def slopeMagnitude (attempt : MixedAttempt readings) : Rational :=
  attempt.slope.magnitude

/-- The original two-sided slope magnitude is nonnegative. -/
public theorem slopeMagnitude_nonnegative (attempt : MixedAttempt readings) : 0 ≤ attempt.slopeMagnitude :=
  attempt.slope.magnitude_nonneg

/-- The retained two-sided slope magnitude bounds changes in the original polynomial on its affine fiber. -/
public theorem restrict_abs_sub_le (attempt : MixedAttempt readings) (fiber : Tetrahedron.Fiber readings.label)
    {first last : Rational} (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last -
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first) ≤
      Fraction.abs (last - first) * attempt.slopeMagnitude := by
  rcases attempt.restrict_factor fiber firstInside lastInside with ⟨slope, within, read⟩
  rw [read, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (attempt.slope.abs_le_magnitude within) (Arithmetic.abs_nonneg_direct _)

/-- The original complementary face ranges give the two original strict fiber signs. -/
public theorem faceSignsOfRanges (attempt : MixedAttempt readings)
    (negative : attempt.firstRange.range.upper < 0) (positive : 0 < attempt.lastRange.range.lower) :
    FaceSigns (box.tetrahedronVertices index) readings.label (spatialEval equation) := by
  constructor
  · intro point off
    have actual := attempt.firstRange.contains point (fun vertex outside => off vertex (complementaryLabel outside))
    exact actual.2.trans_lt negative
  · intro point off
    have actual := attempt.lastRange.contains point (fun vertex outside => off vertex (complementaryLabel outside))
    exact positive.trans_le actual.1

/-- The original slope magnitude pays squared value variation in either clock direction. -/
public theorem restrict_modulus (attempt : MixedAttempt readings)
    (fiber : Tetrahedron.Fiber readings.label) {first last : Rational}
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last -
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first) ^ 2 ≤
      attempt.slope.magnitude ^ 2 * (last - first) ^ 2 := by
  have paid := pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
    (attempt.restrict_abs_sub_le fiber firstInside lastInside) 2
  rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct, Bounds.Abs.abs_sq_direct] at paid
  exact paid.trans_eq (Fraction.Field.mul_comm _ _)

namespace Admitted

/-- The certificate gives the original polynomial signs on the actual complementary faces. -/
public theorem faceSigns {attempt : MixedAttempt readings} (certificate : Admitted attempt) :
    FaceSigns (box.tetrahedronVertices index) readings.label (spatialEval equation) :=
  attempt.faceSignsOfRanges certificate.negative certificate.positive

/-- The original upper secant bound is positive because the opposite faces have strict signs. -/
public theorem slopeUpper_pos {attempt : MixedAttempt readings} (certificate : Admitted attempt) :
    0 < attempt.slope.upper := by
  let fiber := Tetrahedron.Fiber.ofEdge attempt.first.val attempt.last.val attempt.first.property attempt.last.property
  let vertices := box.tetrahedronVertices index
  obtain ⟨factor, inside, readback⟩ := attempt.restrict_factor fiber
    (first := 0) (last := 1) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  rw [fiber.restrict_zero, fiber.restrict_one, show (1 : Rational) - 0 = 1 by decide, one_mul] at readback
  have negative := certificate.faceSigns.negative fiber.first fiber.first_off
  have positive := certificate.faceSigns.positive fiber.last fiber.last_off
  have rise := sub_pos_direct (negative.trans positive)
  change 0 < spatialEval equation (fiber.last.position vertices) -
    spatialEval equation (fiber.first.position vertices) at rise
  rw [readback] at rise
  exact rise.trans_le inside.2

end Admitted
end MixedAttempt

set_option genInjectivity false in
/-- Check for an original vertex on the chosen side, or prove all vertices are on the other side. -/
private inductive SideSearch (labels : Fin 4 → Bool) (side : Bool) where
  | present (seed : { vertex : Fin 4 // labels vertex = side })
  | absent (all : ∀ vertex, labels vertex = !side)

/-- Find a seed in original vertex order using the project finite check. -/
private def findSide (labels : Fin 4 → Bool) (side : Bool) : SideSearch labels side :=
  match Purelib.Data.Fin.Check.check (fun vertex => labels vertex ≠ side) with
  | .invalid vertex onSide =>
      .present ⟨vertex, if same : labels vertex = side then same else (onSide same).elim⟩
  | .valid outside => .absent (fun vertex => by
      have different := outside vertex
      cases side <;> cases seen : labels vertex <;> first | exact rfl | exact (different seen).elim)

set_option genInjectivity false in
/-- The bounded inspection keeps the original observations for every classification.

A grid vertex equal to zero is a degeneracy of this attempt. An
enclosure may also remain unresolved although the original equation is regular.
-/
public inductive Inspection (equation : Sparse Rational 3) (box : Box) (index : Fin 6) where
  /-- An actual original vertex has equation value zero. -/
  | gridZero (readings : VertexReadings equation box index)
      (vertex : Fin 4) (zero : readings.value vertex = 0)
  /-- All original labels coincide. The retained range may exclude the whole tetrahedron. -/
  | oneSide (readings : VertexReadings equation box index) (side : Bool)
      (nonzero : ∀ vertex, readings.value vertex ≠ 0)
      (all : ∀ vertex, readings.label vertex = side)
      (range : FaceValueRange.Attempt equation box index side ⟨0, all 0⟩)
  /-- Both original labels are present and the actual face and slope ranges are retained. -/
  | mixed (readings : VertexReadings equation box index) (attempt : MixedAttempt readings)

namespace Inspection

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}

/-- Read the vertex table retained by any original inspection outcome. -/
@[expose] public def readings : Inspection equation box index → VertexReadings equation box index
  | .gridZero readings _ _ => readings
  | .oneSide readings _ _ _ _ => readings
  | .mixed readings _ => readings

/-- A resolved tetrahedron is excluded throughout or has an admitted crossing family. -/
@[expose] public def Resolved : Inspection equation box index → Prop
  | .gridZero _ _ _ => False
  | .oneSide _ _ _ _ range => 0 < range.range.lower ∨ range.range.upper < 0
  | .mixed _ attempt => attempt.Admitted

/-- Check resolution by the retained original ranges. -/
public instance (inspection : Inspection equation box index) : Decidable inspection.Resolved := by
  cases inspection with
  | gridZero _ _ _ => exact isFalse id
  | oneSide _ _ _ _ range =>
    exact inferInstanceAs (Decidable (0 < range.range.lower ∨ range.range.upper < 0))
  | mixed _ attempt =>
    cases attempt.verify with
    | admitted certificate => exact isTrue certificate
    | inconclusive unresolved => exact isFalse unresolved

/-- Every original sampled vertex has nonzero value in a resolved tetrahedron. -/
public theorem nonzero (inspection : Inspection equation box index) (ready : inspection.Resolved)
    (vertex : Fin 4) : inspection.readings.value vertex ≠ 0 := by
  cases inspection with
  | gridZero _ _ _ => exact False.elim ready
  | oneSide _ _ nonzero _ _ => exact nonzero vertex
  | mixed _ attempt => exact attempt.nonzero vertex

end Inspection

/-- Inspect the retained original vertex readings and compute the ranges required by their signs. -/
public def inspectReadings {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    (readings : VertexReadings equation box index)
    (fallback : Option (FaceValueRange.Fallback equation) := none) : Inspection equation box index :=
  match Purelib.Data.Fin.Check.check (fun vertex => readings.value vertex ≠ 0) with
  | .invalid vertex unresolved =>
      .gridZero readings vertex
        (if zero : readings.value vertex = 0 then zero else (unresolved zero).elim)
  | .valid nonzero =>
      match findSide readings.label false, findSide readings.label true with
      | .present first, .present last => .mixed readings (MixedAttempt.inspect readings nonzero first last fallback)
      | .absent all, _ =>
          .oneSide readings true nonzero all
            (FaceValueRange.Attempt.inspect equation box index true ⟨0, all 0⟩ readings.value readings.value_eq
              fallback)
      | _, .absent all =>
          .oneSide readings false nonzero all
            (FaceValueRange.Attempt.inspect equation box index false ⟨0, all 0⟩ readings.value readings.value_eq
              fallback)

/-- The ordinary clock floor is positive when the original correlated interval has a positive floor. -/
private theorem inspect_clockFloor_pos {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    (readings : VertexReadings equation box index) (nonzero : ∀ vertex, readings.value vertex ≠ 0)
    (first : { vertex : Fin 4 // readings.label vertex = false })
    (last : { vertex : Fin 4 // readings.label vertex = true })
    (fallback : Option (FaceValueRange.Fallback equation))
    (correlated : ∀ saved : SecantRanges equation box, 0 < (saved.correlatedDirection index first last).lower) :
    0 < (MixedAttempt.inspect readings nonzero first last fallback).clockFloor := by
  let secants : SecantRanges equation box := (DependentVector.ofFn (AxisSecants.ofEquation equation box)).get
  have correlatedReady := correlated secants
  let coarse := secants.directional (faceDisplacements box index first last)
  dsimp only [MixedAttempt.clockFloor, MixedAttempt.inspect, MixedAttempt.slope]
  by_cases ready : 0 < coarse.lower
  · rw [ite_eq_left ready]
    exact ready
  · rw [ite_eq_right ready]
    dsimp only
    rw [ite_eq_left correlatedReady]
    exact correlatedReady

/-- Original face margins and opposite vertex gaps suffice for ordinary inspection to resolve.

Each face pays its own interpolation allowance. Opposite vertex gaps pay
twice the actual directional variation allowance of the original box.
-/
public theorem inspectReadings_resolved_of_gaps {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    (readings : VertexReadings equation box index) (fallback : Option (FaceValueRange.Fallback equation))
    (nonzero : ∀ vertex, readings.value vertex ≠ 0)
    (positive : ∀ (seed : {vertex : Fin 4 // readings.label vertex = true}) (vertex : Fin 4),
      readings.label vertex = true →
        FaceValueRange.remainderBound equation (faceBox box index true seed) < readings.value vertex)
    (negative : ∀ (seed : {vertex : Fin 4 // readings.label vertex = false}) (vertex : Fin 4),
      readings.label vertex = false →
        readings.value vertex < -FaceValueRange.remainderBound equation (faceBox box index false seed))
    (gaps : ∀ (saved : SecantRanges equation box) (left right : Fin 4),
      readings.label left = false → readings.label right = true →
        saved.allowance + saved.allowance < readings.value right - readings.value left) :
    (inspectReadings readings fallback).Resolved := by
  let value := readings.value
  let read := readings.value_eq
  unfold inspectReadings
  split
  · rename_i vertex failure _
    exact (failure (nonzero vertex)).elim
  · rename_i vertexNonzero _
    split
    · rename_i first last _ _
      exact ⟨FaceValueRange.Attempt.inspect_negative false first value read fallback (negative first),
        FaceValueRange.Attempt.inspect_positive true last value read fallback (positive last),
        inspect_clockFloor_pos readings vertexNonzero first last fallback
          (fun saved => saved.correlatedDirection_lower_pos index first last value read (gaps saved))⟩
    · rename_i _ _ all _
      exact Or.inl (FaceValueRange.Attempt.inspect_positive true ⟨0, all 0⟩ value read fallback (positive _))
    · rename_i _ _ all _ _
      exact Or.inr (FaceValueRange.Attempt.inspect_negative false ⟨0, all 0⟩ value read fallback (negative _))

/-- A uniform positive margin in the original vertex readings suffices when it pays both computed errors. -/
public theorem inspectReadings_resolved_of_margin {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    (readings : VertexReadings equation box index) (fallback : Option (FaceValueRange.Fallback equation))
    {margin : Rational} (positive : 0 < margin) (observed : ∀ vertex, margin ≤ Fraction.abs (readings.value vertex))
    (facePaid : ∀ (side : Bool) (seed : {vertex : Fin 4 // readings.label vertex = side}),
      FaceValueRange.remainderBound equation (faceBox box index side seed) < margin)
    (variationPaid : ∀ saved : SecantRanges equation box, saved.allowance < margin) :
    (inspectReadings readings fallback).Resolved := by
  have nonzero (vertex : Fin 4) : readings.value vertex ≠ 0 := by
    intro zero
    have bound := observed vertex
    rw [zero, show Fraction.abs (0 : Rational) = 0 by decide +kernel] at bound
    exact positive.2 bound
  have above (vertex : Fin 4) (label : readings.label vertex = true) : margin ≤ readings.value vertex :=
    (observed vertex).trans_eq (abs_of_nonnegative (readings.positive vertex label).le)
  have below (vertex : Fin 4) (label : readings.label vertex = false) : margin ≤ -readings.value vertex :=
    (observed vertex).trans_eq (abs_of_nonpositive (readings.negative vertex label (nonzero vertex)).le)
  apply inspectReadings_resolved_of_gaps readings fallback nonzero
  · exact fun seed vertex label => (facePaid true seed).trans_le (above vertex label)
  · intro seed vertex label
    have strict := (facePaid false seed).trans_le (below vertex label)
    have reversed := Arithmetic.neg_lt_neg_direct strict
    rw [neg_neg] at reversed
    exact reversed
  · intro saved left right first last
    have negative := Arithmetic.neg_le_neg_direct (below left first)
    rw [neg_neg] at negative
    have paid := Arithmetic.sub_le_sub_direct (above right last) negative
    have twice := Arithmetic.add_lt_add_direct (variationPaid saved) (variationPaid saved)
    exact twice.trans_le ((show margin + margin = margin - -margin by ring1).le.trans paid)

/-- Every inspection outcome keeps the exact vertex cache supplied to it. -/
public theorem inspectReadings_readings {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    (readings : VertexReadings equation box index) (fallback : Option (FaceValueRange.Fallback equation) := none) :
    (inspectReadings readings fallback).readings = readings := by
  unfold inspectReadings
  split
  · rfl
  · split <;> rfl

/-- Inspect the original tetrahedron from freshly evaluated original vertex readings. -/
public def inspect (equation : Sparse Rational 3) (box : Box) (index : Fin 6)
    (fallback : Option (FaceValueRange.Fallback equation) := none) : Inspection equation box index :=
  inspectReadings (VertexReadings.ofEquation equation box index) fallback

/-- A strict retained range on the only labeled face excludes every original point of the tetrahedron. -/
public theorem oneSide_excludes {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    (readings : VertexReadings equation box index) (side : Bool)
    (all : ∀ vertex, readings.label vertex = side)
    (range : FaceValueRange.Attempt equation box index side ⟨0, all 0⟩)
    (sign : StrictSign range.range) (point : Barycentric) :
    spatialEval equation (point.position (box.tetrahedronVertices index)) ≠ 0 :=
  sign.ne_zero (range.contains point (fun vertex outside => (outside (all vertex)).elim))

end TetrahedronInspection

end Purelib.Geometry.Surfaces.Implicit
