module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent.Frame
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Surfaces.Implicit.Mesh.Orientation
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Geometry.Space.Box.Partition
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Nonzero frames on the original lifted section faces

The original face orientation gives independent affine directions. The
original interpolant certifies transversality of the complementary-face
clock. Normalization preserves this frame at every interior rational time.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space
open Tetrahedron (Barycentric referenceDeterminant_normal orientationDeterminant)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- The actual signed basis direction preserves the tetrahedral weight total. -/
public theorem weightTangent_total (lifted : FaceLift prepared index weights) (direction : Fin 2) :
    sumFin (lifted.weightTangent direction) = 0 := by
  calc
    _ = sumFin (fun vertex => (lifted.corners direction.succ).weight vertex -
        (lifted.corners 0).weight vertex) := sumFin_congr (lifted.weightTangent_eq direction)
    _ = _ := by rw [sumFin_sub, (lifted.corners direction.succ).total, (lifted.corners 0).total, sub_self]

/-- The oriented original corner position reads the same spatial mesh key. -/
private theorem corner_position (lifted : FaceLift prepared index weights) (slot : Fin 3) :
    (lifted.corners slot).position lifted.vertices =
      ((prepared.inventories.get lifted.cell).keys lifted.face slot).position
        prepared.ambient.proposal.positions := by
  let point := lifted.corners slot
  let original := fun vertex =>
    prepared.ambient.proposal.positions (prepared.ambient.proposal.corner lifted.cell vertex)
  have projection (coordinate : Vector3 Rational → Rational) :
      point.affine (fun vertex => coordinate (lifted.vertices vertex)) =
        point.affine (fun vertex => coordinate (original vertex)) :=
    sumFin_congr (fun vertex => congrArg (fun position => point.weight vertex * coordinate position)
      (lifted.vertex_eq vertex).symm)
  have position : point.position lifted.vertices = point.position original :=
    Vector3.ext (projection Vector3.t) (projection Vector3.r) (projection Vector3.s)
  exact position.trans ((prepared.inventories.get lifted.cell).originalCorner_position lifted.face slot)

/-- Every original corner is a zero of the retained tetrahedron's affine interpolant. -/
public theorem corner_affine_zero (lifted : FaceLift prepared index weights) (slot : Fin 3) :
    (lifted.corners slot).affine (fun vertex => spatialEval equation (lifted.vertices vertex)) = 0 := by
  let point := lifted.corners slot
  let original := fun vertex => prepared.samples.values.get (prepared.ambient.proposal.corner lifted.cell vertex)
  have same (vertex : Fin 4) : original vertex = spatialEval equation (lifted.vertices vertex) :=
    (prepared.samples.value_eq _).trans (congrArg (spatialEval equation) (lifted.vertex_eq vertex))
  have value : point.affine (fun vertex => spatialEval equation (lifted.vertices vertex)) = point.affine original :=
    sumFin_congr (fun vertex => congrArg (fun value => point.weight vertex * value) (same vertex).symm)
  exact value.trans ((prepared.inventories.get lifted.cell).originalCorner_zero lifted.face slot)

/-- Both original weight tangents have zero reading for the retained affine interpolant. -/
public theorem weightTangent_affine_zero (lifted : FaceLift prepared index weights) (direction : Fin 2) :
    sumFin (fun vertex => lifted.weightTangent direction vertex * spatialEval equation (lifted.vertices vertex)) =
      0 := by
  let values := fun vertex => spatialEval equation (lifted.vertices vertex)
  calc
    _ = sumFin (fun vertex => ((lifted.corners direction.succ).weight vertex - (lifted.corners 0).weight vertex) *
        values vertex) :=
      sumFin_congr (fun vertex => congrArg (fun weight : Rational => weight * values vertex)
        (lifted.weightTangent_eq direction vertex))
    _ = (lifted.corners direction.succ).affine values - (lifted.corners 0).affine values :=
      Barycentric.direction_affine_sub (lifted.corners 0) (lifted.corners direction.succ) values
    _ = _ := by rw [corner_affine_zero lifted direction.succ, corner_affine_zero lifted 0, sub_self]

/-- The original clock direction preserves the total weight. -/
public theorem clockWeight_total (lifted : FaceLift prepared index weights) :
    sumFin (fun vertex => lifted.fiber.last.weight vertex - lifted.fiber.first.weight vertex) = 0 := by
  rw [sumFin_sub, lifted.fiber.last.total, lifted.fiber.first.total, sub_self]

/-- The actual affine weight direction is the corresponding oriented edge of the original section triangle. -/
private theorem affineDirection_position (lifted : FaceLift prepared index weights) (direction : Fin 2) :
    Barycentric.directionPosition (lifted.weightTangent direction) lifted.vertices =
      (((prepared.inventories.get lifted.cell).keys lifted.face direction.succ).position
        prepared.ambient.proposal.positions).sub
      (((prepared.inventories.get lifted.cell).keys lifted.face 0).position prepared.ambient.proposal.positions) := by
  calc
    _ = Barycentric.directionPosition
        (fun vertex => (lifted.corners direction.succ).weight vertex - (lifted.corners 0).weight vertex)
        lifted.vertices := Barycentric.directionPosition_congr lifted.vertices (lifted.weightTangent_eq direction)
    _ = ((lifted.corners direction.succ).position lifted.vertices).sub
        ((lifted.corners 0).position lifted.vertices) :=
      Barycentric.directionPosition_sub (lifted.corners 0) (lifted.corners direction.succ) lifted.vertices
    _ = _ := by rw [corner_position lifted direction.succ, corner_position lifted 0]

/-- The original affine face directions and positive clock follow the retained outward orientation. -/
public theorem affineFrame_pos (lifted : FaceLift prepared index weights) :
    0 < Vector3.determinant (Barycentric.directionPosition (lifted.weightTangent 0) lifted.vertices)
      (Barycentric.directionPosition (lifted.weightTangent 1) lifted.vertices) lifted.clockDirection := by
  let values := fun vertex => spatialEval equation (lifted.vertices vertex)
  let clock := fun vertex => lifted.fiber.last.weight vertex - lifted.fiber.first.weight vertex
  have clockTotal : sumFin clock = 0 := lifted.clockWeight_total
  have zero (direction : Fin 2) : sumFin (fun vertex => lifted.weightTangent direction vertex * values vertex) = 0 :=
    lifted.weightTangent_affine_zero direction
  let clockValue := sumFin (fun vertex => clock vertex * values vertex)
  have clockPositive : 0 < clockValue := by
    change 0 < sumFin (fun vertex =>
      (lifted.fiber.last.weight vertex - lifted.fiber.first.weight vertex) * values vertex)
    rw [Barycentric.direction_affine_sub]
    exact Arithmetic.sub_pos_direct
      ((lifted.admitted.faceSigns.affine_negative lifted.fiber).trans
        (lifted.admitted.faceSigns.affine_positive_last lifted.fiber))
  let inventory := prepared.inventories.get lifted.cell
  obtain ⟨slot, outward⟩ := inventory.outward lifted.face
  let reference := inventory.order.forward slot
  let corner := prepared.ambient.proposal.corner lifted.cell reference
  let origin := lifted.corners 0
  let away := fun vertex => origin.weight vertex - (Barycentric.vertex reference).weight vertex
  have awayTotal : sumFin away = 0 := by
    change sumFin (fun vertex => origin.weight vertex - (Barycentric.vertex reference).weight vertex) = 0
    rw [sumFin_sub, origin.total, Barycentric.total, sub_self]
  have referenceValue : values reference = prepared.samples.values.get corner :=
    ((prepared.samples.value_eq corner).trans (congrArg (spatialEval equation) (lifted.vertex_eq reference))).symm
  have awayValue : sumFin (fun vertex => away vertex * values vertex) = -prepared.samples.values.get corner := by
    change sumFin (fun vertex =>
      (origin.weight vertex - (Barycentric.vertex reference).weight vertex) * values vertex) =
      -prepared.samples.values.get corner
    rw [Barycentric.direction_affine_sub, corner_affine_zero lifted 0, Barycentric.vertex_affine, referenceValue]
    ring1
  let orientation := EdgeRoot.faceOrientation prepared.ambient.proposal.positions
    (prepared.ambient.proposal.positions corner) (inventory.keys lifted.face)
  have originalOrientation : Vector3.determinant
      (Barycentric.directionPosition (lifted.weightTangent 0) lifted.vertices)
      (Barycentric.directionPosition (lifted.weightTangent 1) lifted.vertices)
      (Barycentric.directionPosition away lifted.vertices) = orientation := by
    unfold orientation EdgeRoot.faceOrientation
    rw [affineDirection_position, affineDirection_position, Barycentric.directionPosition_sub,
      Barycentric.vertex_position, ← lifted.vertex_eq, corner_position, referenceDeterminant_normal,
      Vector3.scalar_triple_product]
    rfl
  have proper := input.partition.leaf_proper prepared.proper (List.getElem_mem (divNat lifted.cell).isLt)
  have nondegenerate : orientationDeterminant lifted.vertices ≠ 0 :=
    (input.partition.leaves.get (divNat lifted.cell)).tetrahedron_orientationDeterminant_ne_zero
      proper (modNat lifted.cell)
  have equality := Barycentric.directionPosition_det_mul_reading lifted.vertices values nondegenerate
    (lifted.weightTangent 0) (lifted.weightTangent 1) clock away (weightTangent_total lifted 0)
    (weightTangent_total lifted 1) clockTotal awayTotal (zero 0) (zero 1)
  rw [awayValue, originalOrientation, Barycentric.directionPosition_sub, ← lifted.clockDirection_eq] at equality
  let volume := Vector3.determinant (Barycentric.directionPosition (lifted.weightTangent 0) lifted.vertices)
    (Barycentric.directionPosition (lifted.weightTangent 1) lifted.vertices) lifted.clockDirection
  change volume * (-prepared.samples.values.get corner) = orientation * clockValue at equality
  have negPositive {value : Rational} (negative : value < 0) : 0 < -value := by
    have changed := Arithmetic.neg_lt_neg_direct negative
    rwa [show -(0 : Rational) = 0 by decide] at changed
  rcases outward with negative | positive
  · have originalValue : prepared.samples.values.get corner < 0 := negative.1
    have sign : 0 < orientation := negative.2
    have paid := Arithmetic.mul_pos_direct sign clockPositive
    rw [← equality, Purelib.Data.Rat.Fraction.Field.mul_comm] at paid
    exact Arithmetic.pos_of_mul_pos_right_direct paid (negPositive originalValue).le
  · have originalValue : 0 < prepared.samples.values.get corner := positive.1
    have sign : orientation < 0 := positive.2
    have paid := Arithmetic.mul_pos_direct (negPositive sign) clockPositive
    have reoriented : prepared.samples.values.get corner * volume = -orientation * clockValue := by
      calc
        _ = -(volume * (-prepared.samples.values.get corner)) := by ring1
        _ = -(orientation * clockValue) := congrArg Neg.neg equality
        _ = _ := by ring1
    rw [← reoriented] at paid
    exact Arithmetic.pos_of_mul_pos_right_direct paid originalValue.le

/-- Each original interior lift retains the positive frame of its original outward face. -/
public theorem chartFrame_pos (lifted : FaceLift prepared index weights) (time : Rational)
    (lower : 0 < time) (upper : time < 1) :
    0 < Vector3.determinant (lifted.chartTangent 0 time) (lifted.chartTangent 1 time) lifted.clockDirection := by
  have original := lifted.affineFrame_pos
  rw [lifted.clockDirection_eq] at original
  rw [chartTangent_eq, chartTangent_eq, clockDirection_eq]
  exact lifted.point.fiberTangent_determinant_pos lifted.readings.label lifted.mixed time lower upper
    (lifted.weightTangent 0) (lifted.weightTangent 1) (weightTangent_total lifted 0) (weightTangent_total lifted 1)
    lifted.vertices original

/-- The original two coordinate directions with the actual clock form a frame at all interior times. -/
public theorem chartFrame_ne_zero (lifted : FaceLift prepared index weights) (time : Rational)
    (lower : 0 < time) (upper : time < 1) :
    Vector3.determinant (lifted.chartTangent 0 time) (lifted.chartTangent 1 time) lifted.clockDirection ≠ 0 :=
  (lifted.chartFrame_pos time lower upper).ne'

/-- A positive margin on both ends of the original clock pays the exact outward frame's volume factor. -/
public theorem chartFrame_ge (lifted : FaceLift prepared index weights) (time margin : Rational)
    (positive : 0 < margin) (lower : margin ≤ time) (upper : margin ≤ 1 - time) :
    margin ^ 2 * Vector3.determinant (Barycentric.directionPosition (lifted.weightTangent 0) lifted.vertices)
      (Barycentric.directionPosition (lifted.weightTangent 1) lifted.vertices) lifted.clockDirection ≤
    Vector3.determinant (lifted.chartTangent 0 time) (lifted.chartTangent 1 time) lifted.clockDirection := by
  have directed := lifted.affineFrame_pos.le
  rw [lifted.clockDirection_eq] at directed
  rw [chartTangent_eq, chartTangent_eq, lifted.clockDirection_eq]
  exact lifted.point.fiberTangent_determinant_ge lifted.readings.label lifted.mixed time margin
    positive lower upper lifted.attempt.first lifted.attempt.last
    (lifted.weightTangent 0) (lifted.weightTangent 1) (lifted.weightTangent_total 0) (lifted.weightTangent_total 1)
    lifted.vertices directed

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
