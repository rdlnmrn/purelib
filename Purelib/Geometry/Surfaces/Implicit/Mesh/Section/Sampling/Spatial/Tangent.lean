module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial
import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent.Stability
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Actual tangent variation across the original implicit face parameters

The two actual samples start from the same retained corner differences.
The earlier spatial allowance pays the original endpoint and clock
changes. The common original normalization floor pays both slope
denominators in their exact cross-multiplied difference.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric Fiber)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {firstWeights lastWeights : ConvexWeights}

/-- The actual coordinate bank at the original tetrahedron containing the face. -/
private def sourceValues (seed : FaceLift prepared index weights) (axis : Fin 3) : Fin 4 → Rational :=
  (input.partition.leaves.get (divNat seed.cell)).tetrahedronCoordinate (modNat seed.cell) axis

/-- A retained bound for the magnitudes of all original vertex readings in this axis. -/
private def sourceMagnitude (seed : FaceLift prepared index weights) (axis : Fin 3) : Rational :=
  ((input.partition.leaves.get (divNat seed.cell)).axis axis).magnitude

/-- Both original derivative numerators are bounded using the fixed original signed parameter direction. -/
private def numeratorBound (seed : FaceLift prepared index weights) (direction : Fin 2)
    (side : Bool) (axis : Fin 3) : Rational :=
  Barycentric.faceSlopeNumeratorBound seed.readings.label side (seed.weightTangent direction)
    (sourceValues seed axis) (sourceMagnitude seed axis)

/-- The original tetrahedral coordinate bound contains every signed original vertex reading. -/
private theorem sourceValues_abs_le (seed : FaceLift prepared index weights) (axis : Fin 3) (vertex : Fin 4) :
    Fraction.abs (sourceValues seed axis vertex) ≤ sourceMagnitude seed axis := by
  let child := input.partition.leaves.get (divNat seed.cell)
  let native := modNat seed.cell
  have inside := child.tetrahedron_contains native (Barycentric.vertex vertex) axis
  change (child.axis axis).Contains ((Barycentric.vertex vertex).affine (sourceValues seed axis)) at inside
  rw [Barycentric.vertex_affine] at inside
  exact Interval.Bounds.abs_le_magnitude (interval := child.axis axis) inside

/-- The original endpoint numerator bounds and the common face-mass floor bound the carried tangent. -/
public def spatialTangentMagnitude (seed : FaceLift prepared index weights) (direction : Fin 2)
    (axis : Fin 3) : Rational :=
  numeratorBound seed direction false axis / seed.massFloor + numeratorBound seed direction true axis / seed.massFloor

/-- Every fixed-clock tangent on this reweighted face satisfies the original coordinate magnitude. -/
public theorem spatialTangent_abs_le (seed : FaceLift prepared index weights) (newWeights : ConvexWeights)
    (direction : Fin 2) (axis : Fin 3) (time : Rational) (clockInside : 0 ≤ time ∧ time ≤ 1) :
    Fraction.abs (spatialCoordinate ((seed.withWeights newWeights).chartTangent direction time) axis) ≤
      seed.spatialTangentMagnitude direction axis := by
  let lifted := seed.withWeights newWeights
  rw [lifted.chartTangent_coordinate_eq]
  change Fraction.abs (lifted.chartSlope direction time (sourceValues seed axis)) ≤ _
  rw [seed.reweight_chartSlope_eq newWeights.val newWeights.property.1 newWeights.property.2]
  exact Barycentric.fiberSlope_abs_le lifted.point seed.readings.label lifted.mixed
    (seed.weightTangent direction) (sourceValues seed axis) (sourceMagnitude seed axis) seed.massFloor time
    (sourceValues_abs_le seed axis) seed.massFloor_pos (seed.massFloor_le lifted.coordinates) clockInside

/-- The variation rate across the original normalized endpoint slopes. -/
private def endpointSlopeAllowance (seed : FaceLift prepared index weights) (direction : Fin 2)
    (side : Bool) (budget : Rational) (axis : Fin 3) : Rational :=
  (seed.endpointAllowance budget axis *
      Fraction.abs (Barycentric.faceMassSlope (seed.weightTangent direction) seed.readings.label side) +
    numeratorBound seed direction side axis * budget) / seed.massFloor ^ 2

/-- Scaling the original weight allowance scales the corresponding endpoint slope allowance. -/
private theorem endpointSlopeAllowance_scale (seed : FaceLift prepared index weights) (direction : Fin 2)
    (side : Bool) (axis : Fin 3) (budget scale : Rational) :
    endpointSlopeAllowance seed direction side (budget * scale) axis =
      endpointSlopeAllowance seed direction side budget axis * scale := by
  unfold endpointSlopeAllowance
  rw [seed.endpointAllowance_scale]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original endpoint derivatives and clock movement give a rational tangent coordinate allowance. -/
public def spatialTangentAllowance (seed : FaceLift prepared index weights) (direction : Fin 2)
    (budget firstResidual lastWidth : Rational) (axis : Fin 3) : Rational :=
  endpointSlopeAllowance seed direction false budget axis + endpointSlopeAllowance seed direction true budget axis +
    seed.spatialClockAllowance budget firstResidual lastWidth *
      (numeratorBound seed direction false axis / seed.massFloor +
        numeratorBound seed direction true axis / seed.massFloor)

/-- The actual two sampled tangents have the computed spatial variation bound.

The budgets pay the same original three weights, normalized endpoints,
clock and fixed parameter direction used to assemble the metric in the
signed curvature reading.
-/
public theorem spatialTangentGap_le (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (last : (seed.withWeights lastWeights).CrossingSample lastDepth)
    (budget : Rational) (paid : weightGap firstWeights lastWeights ≤ budget) (direction : Fin 2) (axis : Fin 3) :
    Fraction.abs
        (spatialCoordinate ((seed.withWeights firstWeights).chartTangent direction initial.bracket.interval.lower)
            axis -
          spatialCoordinate ((seed.withWeights lastWeights).chartTangent direction last.bracket.interval.lower)
            axis) ≤
      seed.spatialTangentAllowance direction budget initial.bracket.lowerValue last.bracket.interval.width axis := by
  let left := seed.withWeights firstWeights
  let right := seed.withWeights lastWeights
  let child := input.partition.leaves.get (divNat seed.cell)
  let values := sourceValues seed axis
  let magnitude := sourceMagnitude seed axis
  let change := seed.weightTangent direction
  let firstTime := initial.bracket.interval.lower
  let lastTime := last.bracket.interval.lower
  have vertexBound (vertex : Fin 4) : Fraction.abs (values vertex) ≤ magnitude := sourceValues_abs_le seed axis vertex
  have endpoints := seed.endpointGap_le firstWeights lastWeights budget paid axis
  have endpoint (side : Bool) : Fraction.abs ((left.fiber.endpoint side).affine values -
      (right.fiber.endpoint side).affine values) ≤ seed.endpointAllowance budget axis := by
    cases side
    · rw [Fiber.endpoint_false, Fiber.endpoint_false]
      exact endpoints.1
    · rw [Fiber.endpoint_true, Fiber.endpoint_true]
      exact endpoints.2
  have tangent := Barycentric.fiberSlope_gap_le left.point right.point seed.readings.label left.mixed right.mixed
    change values magnitude seed.massFloor (seed.endpointAllowance budget axis) firstTime lastTime
    vertexBound seed.massFloor_pos (seed.massFloor_le left.coordinates) (seed.massFloor_le right.coordinates)
    initial.clock endpoint
  have weighed := (seed.reweight_weightDistance_le firstWeights lastWeights).trans paid
  have nonneg (side : Bool) : 0 ≤ numeratorBound seed direction side axis :=
    Barycentric.faceSlopeNumeratorBound_nonneg _ _ _ _ _ (child.axis axis).magnitude_nonneg
  have gap (side : Bool) :
      (seed.endpointAllowance budget axis * Fraction.abs (Barycentric.faceMassSlope change seed.readings.label side) +
        numeratorBound seed direction side axis * left.point.weightDistance right.point) / seed.massFloor ^ 2 ≤
        endpointSlopeAllowance seed direction side budget axis :=
    Field.divide_mono (Arithmetic.add_le_add_direct (Basic.le_refl _)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct weighed (nonneg side)))
      (Arithmetic.exact_rational_sq_pos seed.massFloor_pos.ne')
  have span : 0 ≤ numeratorBound seed direction false axis / seed.massFloor +
      numeratorBound seed direction true axis / seed.massFloor :=
    (zero_add (0 : Rational)).symm.trans_le (Arithmetic.add_le_add_direct
      (Field.div_nonneg_direct (nonneg false) seed.massFloor_pos.le)
      (Field.div_nonneg_direct (nonneg true) seed.massFloor_pos.le))
  change Fraction.abs (spatialCoordinate (left.chartTangent direction firstTime) axis -
    spatialCoordinate (right.chartTangent direction lastTime) axis) ≤ _
  rw [left.chartTangent_coordinate_eq, right.chartTangent_coordinate_eq]
  rw [seed.reweight_chartSlope_eq, seed.reweight_chartSlope_eq]
  exact tangent.trans (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (gap false) (gap true))
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (spatialClockGap_le initial last budget paid) span))

/-- The same original fixed-coordinate tangent rate pays every genuine dyadic-cell comparison. -/
public def spatialTangentRate (seed : FaceLift prepared index weights) (direction : Fin 2) (axis : Fin 3) : Rational :=
  seed.spatialTangentAllowance direction 5 seed.attempt.slope.magnitude 1 axis

/-- The actual carried tangent changes geometrically once both clock depths reach the spatial depth. -/
public theorem spatialTangentGap_le_halfPower (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (last : (seed.withWeights lastWeights).CrossingSample lastDepth) (spatialDepth : Nat)
    (earlyDeep : spatialDepth ≤ firstDepth) (lateDeep : spatialDepth ≤ lastDepth)
    (paid : weightGap firstWeights lastWeights ≤ 5 * (1 / 2 : Rational) ^ spatialDepth)
    (direction : Fin 2) (axis : Fin 3) :
    Fraction.abs
        (spatialCoordinate ((seed.withWeights firstWeights).chartTangent direction initial.bracket.interval.lower)
            axis -
          spatialCoordinate ((seed.withWeights lastWeights).chartTangent direction last.bracket.interval.lower)
            axis) ≤
      seed.spatialTangentRate direction axis * (1 / 2 : Rational) ^ spatialDepth := by
  let scale := (1 / 2 : Rational) ^ spatialDepth
  let ceiling := seed.attempt.slope.magnitude
  let budget := 5 * scale
  have nonnegative : 0 ≤ scale := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have slopeMeasure (side : Bool) : 0 ≤ numeratorBound seed direction side axis :=
    Barycentric.faceSlopeNumeratorBound_nonneg _ _ _ _ _
      ((input.partition.leaves.get (divNat seed.cell)).axis axis).magnitude_nonneg
  have span : 0 ≤ numeratorBound seed direction false axis / seed.massFloor +
      numeratorBound seed direction true axis / seed.massFloor :=
    (zero_add (0 : Rational)).symm.trans_le (Arithmetic.add_le_add_direct
      (Field.div_nonneg_direct (slopeMeasure false) seed.massFloor_pos.le)
      (Field.div_nonneg_direct (slopeMeasure true) seed.massFloor_pos.le))
  have residual := initial.residual_abs_le_halfPower spatialDepth earlyDeep
  have width := last.width_le_halfPower spatialDepth lateDeep
  have comparison := seed.spatialClockAllowance_mono budget
    (residual.trans_eq (Bounds.Abs.abs_of_nonnegative (Arithmetic.mul_nonneg_direct
      seed.attempt.slope.magnitude_nonneg nonnegative)).symm) width
  have fixed := spatialTangentGap_le initial last budget paid direction axis
  refine fixed.trans ?_
  calc
    _ ≤ seed.spatialTangentAllowance direction budget (ceiling * scale) scale axis := by
      unfold spatialTangentAllowance
      exact Arithmetic.add_le_add_direct (Basic.le_refl _)
        (Arithmetic.mul_le_mul_of_nonneg_right_direct comparison span)
    _ = _ := by
      change seed.spatialTangentAllowance direction (5 * scale) (ceiling * scale) scale axis =
        seed.spatialTangentRate direction axis * scale
      unfold spatialTangentRate spatialTangentAllowance
      have clockScale := seed.spatialClockAllowance_scale 5 seed.attempt.slope.magnitude 1 scale nonnegative
      rw [one_mul] at clockScale
      rw [clockScale]
      rw [seed.endpointSlopeAllowance_scale direction false, seed.endpointSlopeAllowance_scale direction true]
      ring1

/-- The actual transversal moves by at most the two original normalized endpoint displacements. -/
public theorem spatialClockDirectionGap_le (seed : FaceLift prepared index weights) (first last : ConvexWeights)
    (budget : Rational) (paid : weightGap first last ≤ budget) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (seed.withWeights first).clockDirection axis -
      spatialCoordinate (seed.withWeights last).clockDirection axis) ≤ 2 * seed.endpointAllowance budget axis := by
  let left := seed.withWeights first
  let right := seed.withWeights last
  let values := sourceValues seed axis
  have endpoints := seed.endpointGap_le first last budget paid axis
  rw [left.clockDirection_coordinate_eq, right.clockDirection_coordinate_eq]
  change Fraction.abs ((left.fiber.last.affine values - left.fiber.first.affine values) -
    (right.fiber.last.affine values - right.fiber.first.affine values)) ≤ 2 * seed.endpointAllowance budget axis
  have split :
      (left.fiber.last.affine values - left.fiber.first.affine values) -
        (right.fiber.last.affine values - right.fiber.first.affine values) =
      (left.fiber.last.affine values - right.fiber.last.affine values) +
        -(left.fiber.first.affine values - right.fiber.first.affine values) := by ring1
  rw [split]
  have absolute := Bounds.Abs.abs_add_le_direct
    (left.fiber.last.affine values - right.fiber.last.affine values)
    (-(left.fiber.first.affine values - right.fiber.first.affine values))
  rw [Bounds.Abs.abs_neg_direct] at absolute
  exact (absolute.trans (Arithmetic.add_le_add_direct endpoints.2 endpoints.1)).trans_eq (by ring1)

/-- The transversal changes geometrically between the actual two original dyadic tags. -/
public theorem spatialClockDirectionGap_le_halfPower (seed : FaceLift prepared index weights)
    (first last : ConvexWeights) (spatialDepth : Nat)
    (paid : weightGap first last ≤ 5 * (1 / 2 : Rational) ^ spatialDepth) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (seed.withWeights first).clockDirection axis -
      spatialCoordinate (seed.withWeights last).clockDirection axis) ≤
      (2 * seed.endpointAllowance 5 axis) * (1 / 2 : Rational) ^ spatialDepth := by
  have bound := seed.spatialClockDirectionGap_le first last _ paid axis
  rw [seed.endpointAllowance_scale] at bound
  exact bound.trans_eq (mul_assoc _ _ _).symm

/-- The actual transversal coordinate is contained by the width of its original spatial axis. -/
public theorem spatialClockDirection_abs_le (lifted : FaceLift prepared index weights) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate lifted.clockDirection axis) ≤
      ((input.partition.leaves.get (divNat lifted.cell)).axis axis).width := by
  let child := input.partition.leaves.get (divNat lifted.cell)
  let native := modNat lifted.cell
  rw [lifted.clockDirection_coordinate_eq]
  exact (child.axis axis).abs_sub_le_width (child.tetrahedron_contains native lifted.fiber.last axis)
    (child.tetrahedron_contains native lifted.fiber.first axis)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
