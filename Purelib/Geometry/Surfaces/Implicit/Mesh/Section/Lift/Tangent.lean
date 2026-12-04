module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent
import Purelib.Geometry.Space.Box.Partition.Tetrahedra
import Purelib.Tactic.Ring

/-! # Tangents in the original lifted face parameters

A coordinate increment moves mass from slot zero to the selected one
of the other two slots in the original mesh face. Its derivative uses
the normalized complementary endpoints of those exact tetrahedral weights.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Box.Partition
open Purelib.Geometry.Space.Tetrahedron (Barycentric SectionCoordinates)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- The selected local triangle's corners read the original tetrahedral weights. -/
public abbrev corners (lifted : FaceLift prepared index weights) : Fin 3 → Barycentric :=
  (prepared.inventories.get lifted.cell).originalCorner lifted.face

/-- The retained original spatial vertices used by the selected crossing. -/
public abbrev vertices (lifted : FaceLift prepared index weights) : Fin 4 → Vector3 Rational :=
  (input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)

/-- The original crossing fiber through the selected linear face point. -/
public abbrev fiber (lifted : FaceLift prepared index weights) : Tetrahedron.Fiber lifted.readings.label :=
  lifted.point.fiber lifted.readings.label lifted.mixed

/-- The signed change in one face weight along a coordinate direction. -/
private def weightShift (direction : Fin 2) (slot : Fin 3) : Rational :=
  (if slot = direction.succ then 1 else 0) - (if slot = 0 then 1 else 0)

/-- Move by a rational step along an original local face coordinate. -/
public def shiftedWeights (weights : Fin 3 → Rational) (direction : Fin 2) (step : Rational)
    (slot : Fin 3) : Rational :=
  weights slot + step * weightShift direction slot

/-- A coordinate step transfers the same amount from slot zero to the designated slot. -/
public theorem shiftedWeights_apply (weights : Fin 3 → Rational) (direction : Fin 2)
    (step : Rational) (slot : Fin 3) :
    shiftedWeights weights direction step slot = weights slot +
      step * ((if slot = direction.succ then 1 else 0) - (if slot = 0 then 1 else 0)) :=
  (rfl)

/-- The original basis direction uses the difference of two actual corner weights. -/
public def weightTangent (lifted : FaceLift prepared index weights) (direction : Fin 2) (vertex : Fin 4) :
    Rational :=
  (lifted.corners direction.succ).weight vertex - (lifted.corners 0).weight vertex

/-- The basis direction reads the same original corner difference at every vertex. -/
public theorem weightTangent_eq (lifted : FaceLift prepared index weights) (direction : Fin 2) (vertex : Fin 4) :
    lifted.weightTangent direction vertex =
      (lifted.corners direction.succ).weight vertex - (lifted.corners 0).weight vertex :=
  (rfl)

/-- Distributing the two signed indicator weights reads the selected difference of entries. -/
private theorem sum_weightShift (direction : Fin 2) (entries : Fin 3 → Rational) :
    sumFin (fun slot => weightShift direction slot * entries slot) = entries direction.succ - entries 0 := by
  calc
    _ = sumFin (fun slot => (if slot = direction.succ then entries slot else 0) -
          (if slot = 0 then entries slot else 0)) := by
      apply sumFin_congr
      intro slot
      unfold weightShift
      rw [sub_mul]
      have mask (target : Fin 3) :
          (if slot = target then (1 : Rational) else 0) * entries slot =
            if slot = target then entries slot else 0 := by
        by_cases selected : slot = target
        · rw [ite_eq_left selected, one_mul, ite_eq_left selected]
        · rw [ite_eq_right selected, zero_mul, ite_eq_right selected]
      rw [mask direction.succ, mask 0]
    _ = _ := by rw [sumFin_sub, sumFin_ite_eq, sumFin_ite_eq]

/-- A step in an original coordinate preserves the total weight of the face. -/
public theorem shiftedWeights_total (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (step : Rational) : sumFin (shiftedWeights weights direction step) = 1 := by
  have total : sumFin weights = 1 :=
    (sumFin_congr lifted.weights_eq).symm.trans lifted.coordinates.property.2.1
  unfold shiftedWeights
  rw [sumFin_add, sumFin_mul_left, total]
  have shift : sumFin (weightShift direction) = 0 := by
    calc
      _ = sumFin (fun slot => weightShift direction slot * 1) := sumFin_congr (fun _ => (mul_one _).symm)
      _ = _ := (sum_weightShift direction (fun _ => 1)).trans (sub_self _)
  rw [shift, mul_zero, add_zero]

/-- Read a feasible coordinate step on the same original retained face. -/
@[expose] public def shiftedPoint (lifted : FaceLift prepared index weights) (direction : Fin 2) (step : Rational)
    (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot) : Barycentric :=
  SectionCoordinates.point lifted.corners (shiftedWeights weights direction step) feasible
    (lifted.shiftedWeights_total direction step)

/-- The actual shifted point changes each original tetrahedral weight by the same signed basis step. -/
public theorem shiftedPoint_weight (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (step : Rational) (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot) (vertex : Fin 4) :
    (lifted.shiftedPoint direction step feasible).weight vertex =
      lifted.point.weight vertex + step * lifted.weightTangent direction vertex := by
  let entry := fun slot => (lifted.corners slot).weight vertex
  have base : sumFin (fun slot => weights slot * entry slot) = lifted.point.weight vertex := by
    refine (sumFin_congr fun slot => ?_).trans (lifted.coordinates.property.2.2 vertex)
    exact congrArg (fun mass : Rational => mass * entry slot) (lifted.weights_eq slot).symm
  let weightsNext := shiftedWeights weights direction step
  let total := lifted.shiftedWeights_total direction step
  let coordinates := SectionCoordinates.ofWeights lifted.corners weightsNext feasible total
  unfold shiftedPoint
  rw [← coordinates.property.2.2 vertex]
  change sumFin (fun slot => coordinates.val slot * entry slot) =
    lifted.point.weight vertex + step * (entry direction.succ - entry 0)
  calc
    _ = sumFin (fun slot => weightsNext slot * entry slot) :=
      sumFin_congr (fun slot => congrArg (fun mass : Rational => mass * entry slot)
        (SectionCoordinates.ofWeights_val lifted.corners weightsNext feasible total slot))
    _ = sumFin (fun slot => weights slot * entry slot +
        step * (weightShift direction slot * entry slot)) := by
      apply sumFin_congr
      intro slot
      change (weights slot + step * weightShift direction slot) * entry slot = _
      ring1
    _ = _ := by rw [sumFin_add, sumFin_mul_left, base, sum_weightShift]

/-- The retained adjacent ambient position is the same original spatial vertex. -/
public theorem vertex_eq (lifted : FaceLift prepared index weights) (vertex : Fin 4) :
    prepared.ambient.proposal.positions (prepared.ambient.proposal.corner lifted.cell vertex) =
      lifted.vertices vertex := by
  refine (prepared.ambient.vertex_eq lifted.cell vertex).trans ?_
  have original := congrArg (Tetrahedra.vertices input.partition) (mkDivMod_divNat_modNat lifted.cell)
  exact congrFun (original.symm.trans
    (Tetrahedra.vertices_mkDivMod input.partition (divNat lifted.cell) (modNat lifted.cell))) vertex

/-- Convex coordinates in the same original triangle have a mixed complementary-face fiber. -/
public theorem coordinates_mixed (lifted : FaceLift prepared index weights) {point : Barycentric}
    (coordinates : SectionCoordinates point lifted.corners) : point.Mixed lifted.readings.label := by
  let readings := fun vertex => prepared.samples.values.get (prepared.ambient.proposal.corner lifted.cell vertex)
  have zero : point.affine readings = 0 :=
    coordinates.affine_zero _ ((prepared.inventories.get lifted.cell).originalCorner_zero lifted.face)
  refine lifted.admitted.faceSigns.mixed_of_linear_zero point ?_
  refine (sumFin_congr fun vertex => ?_).trans zero
  apply congrArg (fun value => point.weight vertex * value)
  exact ((prepared.samples.value_eq _).trans (congrArg (spatialEval equation) (vertex_eq lifted vertex))).symm

/-- The same signed crossing admits every feasible step on the selected original linear face. -/
public theorem shiftedPoint_mixed (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (step : Rational) (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot) :
    (lifted.shiftedPoint direction step feasible).Mixed lifted.readings.label :=
  lifted.coordinates_mixed (SectionCoordinates.ofWeights lifted.corners
    (shiftedWeights weights direction step) feasible (lifted.shiftedWeights_total direction step))

/-- Lift new convex coordinates using the same original retained triangle.

The same selected cell, local face and admitted inspection serve the new
point. Its fiber and bracket are the ones defined by those new weights.
-/
@[expose] public def reweight (lifted : FaceLift prepared index weights) (newWeights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ newWeights slot) (total : sumFin newWeights = 1) :
    FaceLift prepared index newWeights :=
  let point := SectionCoordinates.point lifted.corners newWeights nonnegative total
  let coordinates := SectionCoordinates.ofWeights lifted.corners newWeights nonnegative total
  ⟨lifted.cell, lifted.face, point, coordinates,
    SectionCoordinates.ofWeights_val lifted.corners _ nonnegative total, lifted.index_eq,
    ⟨lifted.attempt, lifted.retained.original, lifted.admitted, lifted.coordinates_mixed coordinates⟩⟩

/-- Lift a feasible parameter step in the same original section triangle.

The original local cell, triangle and admitted inspection are reused. Only
the face coordinates and their recovered crossing are moved with the step.
-/
@[expose] public def shifted (lifted : FaceLift prepared index weights) (direction : Fin 2) (step : Rational)
    (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot) :
    FaceLift prepared index (shiftedWeights weights direction step) :=
  lifted.reweight (shiftedWeights weights direction step) feasible (lifted.shiftedWeights_total direction step)

/-- The fixed-clock directional derivative of a reading of the original selected face. -/
public def chartSlope (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (time : Rational) (values : Fin 4 → Rational) : Rational :=
  lifted.point.fiberSlope lifted.readings.label lifted.mixed time (lifted.weightTangent direction) values

/-- The reweighted chart varies the same signed original corner direction. -/
public theorem reweight_chartSlope_eq (seed : FaceLift prepared index weights)
    (newWeights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ newWeights slot) (total : sumFin newWeights = 1)
    (direction : Fin 2) (time : Rational) (values : Fin 4 → Rational) :
    let lift := seed.reweight newWeights nonnegative total
    lift.chartSlope direction time values = lift.point.fiberSlope seed.readings.label lift.mixed time
      (seed.weightTangent direction) values :=
  (rfl)

/-- The spatial tangent varies one original mesh-face parameter with its clock held fixed. -/
public def chartTangent (lifted : FaceLift prepared index weights) (direction : Fin 2) (time : Rational) :
    Vector3 Rational :=
  lifted.point.fiberTangent lifted.readings.label lifted.mixed time (lifted.weightTangent direction) lifted.vertices

/-- The actual clock direction is the difference of the retained original fiber endpoints. -/
public def clockDirection (lifted : FaceLift prepared index weights) : Vector3 Rational :=
  (lifted.fiber.last.position lifted.vertices).sub (lifted.fiber.first.position lifted.vertices)

/-- Read the same ordered spatial endpoint difference from the retained original fiber. -/
public theorem clockDirection_eq (lifted : FaceLift prepared index weights) :
    lifted.clockDirection = (lifted.fiber.last.position lifted.vertices).sub
      (lifted.fiber.first.position lifted.vertices) :=
  (rfl)

/-- The actual transversal coordinate is the difference of the two retained affine endpoint readings. -/
public theorem clockDirection_coordinate_eq (lifted : FaceLift prepared index weights) (axis : Fin 3) :
    let values := (input.partition.leaves.get (divNat lifted.cell)).tetrahedronCoordinate (modNat lifted.cell) axis
    spatialCoordinate lifted.clockDirection axis = lifted.fiber.last.affine values -
      lifted.fiber.first.affine values := by
  let child := input.partition.leaves.get (divNat lifted.cell)
  let native := modNat lifted.cell
  let direction := fun slot => lifted.fiber.last.affine (child.tetrahedronCoordinate native slot) -
    lifted.fiber.first.affine (child.tetrahedronCoordinate native slot)
  have expected : lifted.clockDirection = ⟨direction 0, direction 1, direction 2⟩ := by
    rw [clockDirection_eq, child.tetrahedron_position_eq, child.tetrahedron_position_eq]
    rfl
  rw [expected]
  exact spatialCoordinate_assembled direction axis

/-- Changing only the clock moves along the same exact original clock direction. -/
public theorem clockDirection_displacement (lifted : FaceLift prepared index weights) (first last : Rational)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
    ((lifted.fiber.atTime last lastLower lastUpper).position lifted.vertices).sub
        ((lifted.fiber.atTime first firstLower firstUpper).position lifted.vertices) =
      lifted.clockDirection.scale (last - first) := by
  rw [Tetrahedron.Fiber.atTime_position, Tetrahedron.Fiber.atTime_position]
  let start := lifted.fiber.first.position lifted.vertices
  let finish := lifted.fiber.last.position lifted.vertices
  change ((start.scale (1 - last)).add (finish.scale last)).sub
    ((start.scale (1 - first)).add (finish.scale first)) = (finish.sub start).scale (last - first)
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.sub, Vector3.scale] <;> ring1

/-- The fixed-clock spatial tangent uses the original signed weight direction. -/
public theorem chartTangent_eq (lifted : FaceLift prepared index weights) (direction : Fin 2) (time : Rational) :
    lifted.chartTangent direction time = lifted.point.fiberTangent lifted.readings.label lifted.mixed time
      (lifted.weightTangent direction) lifted.vertices :=
  (rfl)

/-- The fixed-clock tangent reads the same original coordinate banks as the chart position. -/
public theorem chartTangent_coordinates (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (time : Rational) :
    lifted.chartTangent direction time =
      ⟨lifted.chartSlope direction time (fun vertex => (lifted.vertices vertex).t),
        lifted.chartSlope direction time (fun vertex => (lifted.vertices vertex).r),
        lifted.chartSlope direction time (fun vertex => (lifted.vertices vertex).s)⟩ :=
  lifted.point.fiberTangent_coordinates lifted.readings.label lifted.mixed time
    (lifted.weightTangent direction) lifted.vertices

/-- Each actual spatial tangent uses the corresponding original tetrahedral coordinate bank. -/
public theorem chartTangent_coordinate_eq (lifted : FaceLift prepared index weights)
    (direction : Fin 2) (time : Rational) (axis : Fin 3) :
    spatialCoordinate (lifted.chartTangent direction time) axis =
      lifted.chartSlope direction time
        ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronCoordinate (modNat lifted.cell) axis) := by
  let readings := fun slot => lifted.chartSlope direction time (fun vertex =>
    spatialCoordinate (lifted.vertices vertex) slot)
  have spatial : lifted.chartTangent direction time = ⟨readings 0, readings 1, readings 2⟩ :=
    lifted.chartTangent_coordinates direction time
  rw [spatial, spatialCoordinate_assembled]
  unfold readings chartSlope
  apply lifted.point.fiberSlope_congr_values
  intro vertex
  let child := input.partition.leaves.get (divNat lifted.cell)
  let native := modNat lifted.cell
  have same := child.tetrahedronVertices_eq native vertex
  exact (congrArg (fun value => spatialCoordinate value axis) same).trans
    (spatialCoordinate_assembled (fun slot => child.tetrahedronCoordinate native slot vertex) axis)

/-- At this exact original face point the local parameter tangent is affine in the fiber clock. -/
public theorem chartTangent_affine (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (time : Rational) :
    lifted.chartTangent direction time = ((lifted.chartTangent direction 0).scale (1 - time)).add
      ((lifted.chartTangent direction 1).scale time) := by
  unfold chartTangent
  exact lifted.point.fiberTangent_affine lifted.readings.label lifted.mixed time
    (lifted.weightTangent direction) lifted.vertices

/-- Every feasible original parameter step has the exact quadratic remainder of its actual fiber reading.

Both sides use the original selected tetrahedron, and the denominator of
each remainder is the corresponding face mass after the parameter step.
-/
public theorem chartSlope_remainder (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (step : Rational)
    (feasible : ∀ slot, 0 ≤ shiftedWeights weights direction step slot) (values : Fin 4 → Rational) :
    let next := lifted.shiftedPoint direction step feasible
    let nextFiber := next.fiber lifted.readings.label (lifted.shiftedPoint_mixed direction step feasible)
    let change := lifted.weightTangent direction
    (nextFiber.atTime time lower upper).affine values -
        (lifted.fiber.atTime time lower upper).affine values - step * lifted.chartSlope direction time values =
      (1 - time) * (-(step ^ 2 * Barycentric.faceMassSlope change lifted.readings.label false *
        lifted.point.faceSlope lifted.readings.label lifted.mixed false change values) /
          next.mass lifted.readings.label false) +
      time * (-(step ^ 2 * Barycentric.faceMassSlope change lifted.readings.label true *
        lifted.point.faceSlope lifted.readings.label lifted.mixed true change values) /
          next.mass lifted.readings.label true) :=
  lifted.point.fiberSlope_remainder _ lifted.readings.label lifted.mixed
    (lifted.shiftedPoint_mixed direction step feasible) time lower upper step
    (lifted.weightTangent direction) values (lifted.shiftedPoint_weight direction step feasible)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
