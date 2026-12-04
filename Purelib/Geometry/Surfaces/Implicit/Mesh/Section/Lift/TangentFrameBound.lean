module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Stability
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Margin
import Purelib.Geometry.Space.Tetrahedron.FaceBounds
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Geometry.Space.Box.Partition
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A uniform oriented-volume floor on one original reweighted face

The affine frame stays in the ratio of the original signed linear clock
readings. Both endpoint readings are bounded by the original two vertex hulls.
Transport from the affine frame to an interior clock costs only the two
remaining normalization factors.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric orientationDeterminant)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- The affine interpolant's retained false-face vertex range. -/
private def linearFirstRange (lifted : FaceLift prepared index weights) : Bounds :=
  Barycentric.faceBounds lifted.readings.value lifted.readings.label false
    lifted.attempt.first.val lifted.attempt.first.property

/-- The affine interpolant's retained true-face vertex range. -/
private def linearLastRange (lifted : FaceLift prepared index weights) : Bounds :=
  Barycentric.faceBounds lifted.readings.value lifted.readings.label true
    lifted.attempt.last.val lifted.attempt.last.property

/-- Both opposite original interpolant ranges give a common signed clearance. -/
private def linearClearance (lifted : FaceLift prepared index weights) : Rational :=
  min (-lifted.linearFirstRange.upper) lifted.linearLastRange.lower

/-- The original nonzero vertex signs pay strictly positive interpolant clearance. -/
private theorem linearClearance_pos (lifted : FaceLift prepared index weights) : 0 < lifted.linearClearance := by
  obtain ⟨falseVertex, falseLabel, first⟩ := Barycentric.faceBounds_upper_attained
    lifted.readings.value lifted.readings.label false lifted.attempt.first.val lifted.attempt.first.property
  obtain ⟨trueVertex, trueLabel, last⟩ := Barycentric.faceBounds_lower_attained
    lifted.readings.value lifted.readings.label true lifted.attempt.last.val lifted.attempt.last.property
  have negative := lifted.readings.negative falseVertex falseLabel (lifted.attempt.nonzero falseVertex)
  have positive := lifted.readings.positive trueVertex trueLabel
  have negated := Arithmetic.neg_lt_neg_direct negative
  rw [show -(0 : Rational) = 0 by decide +kernel] at negated
  exact Basic.lt_min ((congrArg Neg.neg first).symm ▸ negated) (last.symm ▸ positive)

/-- The exact increase in the original vertex interpolant along the current fiber. -/
private def linearClockSpan (lifted : FaceLift prepared index weights) : Rational :=
  lifted.fiber.last.affine lifted.readings.value - lifted.fiber.first.affine lifted.readings.value

/-- The original vertex ranges pay the same lower affine-clock span on every original fiber. -/
private theorem linearClockSpan_ge (lifted : FaceLift prepared index weights) :
    2 * lifted.linearClearance ≤ lifted.linearClockSpan := by
  have first := lifted.fiber.first.faceBounds_affine lifted.readings.value lifted.readings.label false
    lifted.attempt.first.val lifted.attempt.first.property
    (fun vertex different => lifted.fiber.first_off vertex (complementaryLabel different))
  have last := lifted.fiber.last.faceBounds_affine lifted.readings.value lifted.readings.label true
    lifted.attempt.last.val lifted.attempt.last.property
    (fun vertex different => lifted.fiber.last_off vertex (complementaryLabel different))
  have firstRange : lifted.linearClearance ≤ -lifted.linearFirstRange.upper := Basic.min_le_left _ _
  have lastRange : lifted.linearClearance ≤ lifted.linearLastRange.lower := Basic.min_le_right _ _
  have signed := Arithmetic.neg_le_neg_direct firstRange
  have head := first.2.trans
    ((show lifted.linearFirstRange.upper = -(-lifted.linearFirstRange.upper) by ring1).trans_le signed)
  have tail := lastRange.trans last.1
  exact (show 2 * lifted.linearClearance = lifted.linearClearance - (-lifted.linearClearance) by ring1).trans_le
    (Arithmetic.sub_le_sub_direct tail head)

/-- The exact original linear interpolant increases along each crossing. -/
private theorem linearClockSpan_pos (lifted : FaceLift prepared index weights) : 0 < lifted.linearClockSpan :=
  (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) lifted.linearClearance_pos).trans_le
    lifted.linearClockSpan_ge

/-- The scalar clock difference reads the original physical vertex equation values. -/
private theorem linearClockSpan_read (lifted : FaceLift prepared index weights) :
    sumFin (fun vertex => (lifted.fiber.last.weight vertex - lifted.fiber.first.weight vertex) *
      spatialEval equation (lifted.vertices vertex)) = lifted.linearClockSpan := by
  have retained := sumFin_congr (fun vertex =>
    congrArg (fun value => (lifted.fiber.last.weight vertex - lifted.fiber.first.weight vertex) * value)
      (lifted.readings.value_eq vertex).symm)
  exact retained.trans (Barycentric.direction_affine_sub lifted.fiber.first lifted.fiber.last _)

/-- The untransported volume of the original affine face directions and clock. -/
private def affineFrameVolume (lifted : FaceLift prepared index weights) : Rational :=
  Vector3.determinant (Barycentric.directionPosition (lifted.weightTangent 0) lifted.vertices)
    (Barycentric.directionPosition (lifted.weightTangent 1) lifted.vertices) lifted.clockDirection

/-- The retained affine determinants are proportional to their actual signed clock readings. -/
private theorem reweight_affineFrameVolume_mul (seed : FaceLift prepared index weights) (coordinates : ConvexWeights) :
    let moved := seed.withWeights coordinates
    moved.affineFrameVolume * seed.linearClockSpan = seed.affineFrameVolume * moved.linearClockSpan := by
  let moved := seed.withWeights coordinates
  let values := fun vertex => spatialEval equation (seed.vertices vertex)
  let first := fun vertex => moved.fiber.last.weight vertex - moved.fiber.first.weight vertex
  let last := fun vertex => seed.fiber.last.weight vertex - seed.fiber.first.weight vertex
  have proper := input.partition.leaf_proper prepared.proper (List.getElem_mem (divNat seed.cell).isLt)
  have orientation : orientationDeterminant seed.vertices ≠ 0 :=
    (input.partition.leaves.get (divNat seed.cell)).tetrahedron_orientationDeterminant_ne_zero
      proper (modNat seed.cell)
  have related := Barycentric.directionPosition_det_mul_reading seed.vertices values orientation
    (seed.weightTangent 0) (seed.weightTangent 1) first last (seed.weightTangent_total 0)
    (seed.weightTangent_total 1) moved.clockWeight_total seed.clockWeight_total
    (seed.weightTangent_affine_zero 0) (seed.weightTangent_affine_zero 1)
  have firstRead : Barycentric.directionPosition first seed.vertices = moved.clockDirection :=
    (Barycentric.directionPosition_sub moved.fiber.first moved.fiber.last seed.vertices).trans
      moved.clockDirection_eq.symm
  have lastRead : Barycentric.directionPosition last seed.vertices = seed.clockDirection :=
    (Barycentric.directionPosition_sub seed.fiber.first seed.fiber.last seed.vertices).trans
      seed.clockDirection_eq.symm
  have firstSpan : sumFin (fun vertex => first vertex * values vertex) = moved.linearClockSpan :=
    moved.linearClockSpan_read
  have lastSpan : sumFin (fun vertex => last vertex * values vertex) = seed.linearClockSpan :=
    seed.linearClockSpan_read
  rw [firstRead, lastRead, firstSpan, lastSpan] at related
  have sameDirection (direction : Fin 2) :
      Barycentric.directionPosition (moved.weightTangent direction) moved.vertices =
        Barycentric.directionPosition (seed.weightTangent direction) seed.vertices := by
    apply Barycentric.directionPosition_congr
    intro vertex
    rw [moved.weightTangent_eq direction vertex, seed.weightTangent_eq direction vertex]
    rfl
  change moved.affineFrameVolume * seed.linearClockSpan = seed.affineFrameVolume * moved.linearClockSpan
  unfold affineFrameVolume
  rw [sameDirection 0, sameDirection 1]
  exact related

/-- A single positive affine volume lower bound depends only on the original seed face. -/
private def affineFrameFloor (seed : FaceLift prepared index weights) : Rational :=
  (seed.affineFrameVolume * (2 * seed.linearClearance)) / seed.linearClockSpan

/-- The original outward orientation and linear clock admit a positive affine-frame floor. -/
private theorem affineFrameFloor_pos (seed : FaceLift prepared index weights) : 0 < seed.affineFrameFloor :=
  Field.div_pos_direct (Arithmetic.mul_pos_direct seed.affineFrame_pos
    (Arithmetic.mul_pos_direct (by decide +kernel) seed.linearClearance_pos)) seed.linearClockSpan_pos

/-- Reweighting leaves the same original affine-frame floor valid. -/
private theorem affineFrameFloor_le (seed : FaceLift prepared index weights) (coordinates : ConvexWeights) :
    seed.affineFrameFloor ≤ (seed.withWeights coordinates).affineFrameVolume := by
  apply (Field.div_le_iff_pos seed.linearClockSpan_pos).2
  rw [seed.reweight_affineFrameVolume_mul coordinates]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (show 2 * seed.linearClearance ≤ (seed.withWeights coordinates).linearClockSpan from
      (seed.withWeights coordinates).linearClockSpan_ge) seed.affineFrame_pos.le

/-- The oriented lifted frame has one lower bound at the original clock margin. -/
public def chartFrameFloor (seed : FaceLift prepared index weights) : Rational :=
  seed.clockMargin ^ 2 * seed.affineFrameFloor

/-- The lifted original chart frame floor has positive sign. -/
public theorem chartFrameFloor_pos (seed : FaceLift prepared index weights) : 0 < seed.chartFrameFloor :=
  Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct seed.clockMargin_pos 2) seed.affineFrameFloor_pos

/-- Every actual reweighting and interior clock paid by the original clock margin retains the same frame bound. -/
public theorem chartFrameFloor_le (seed : FaceLift prepared index weights) (coordinates : ConvexWeights)
    (time : Rational) (lower : seed.clockMargin ≤ time) (upper : seed.clockMargin ≤ 1 - time) :
    let lifted := seed.withWeights coordinates
    seed.chartFrameFloor ≤ Vector3.determinant (lifted.chartTangent 0 time)
      (lifted.chartTangent 1 time) lifted.clockDirection := by
  let lifted := seed.withWeights coordinates
  have budget := Arithmetic.mul_le_mul_of_nonneg_left_direct (seed.affineFrameFloor_le coordinates)
    (Arithmetic.sq_nonneg_direct seed.clockMargin)
  exact budget.trans (lifted.chartFrame_ge time seed.clockMargin seed.clockMargin_pos lower upper)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
