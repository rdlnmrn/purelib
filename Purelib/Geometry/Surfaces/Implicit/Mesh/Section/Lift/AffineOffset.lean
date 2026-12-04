module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity
public import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.TangentComparisonBounds
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Signed displacements from the original affine section to its native curved samples -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (constant mul mul_contains)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {lifted : FaceLift prepared face weights} {depth : Nat}

/-- The magnitude of the original equation at the exact original affine section seed. -/
private def affineResidual (lifted : FaceLift prepared face weights) : Rational :=
  Fraction.abs (spatialEval equation (lifted.point.position lifted.vertices))

/-- The original affine seed's equation residual in the native normalized crossing clock. -/
public def affineClockError (lifted : FaceLift prepared face weights) : Rational :=
  affineResidual lifted / lifted.attempt.clockFloor

/-- The original signed equation residual and admitted clock floor pay a nonnegative error. -/
private theorem affineClockError_nonneg (lifted : FaceLift prepared face weights) :
    0 ≤ affineClockError lifted :=
  Field.div_nonneg_direct (Arithmetic.abs_nonneg_direct _) lifted.admitted.clockPositive.le

/-- The actual affine seed error is bounded by the original quadratic interpolation remainder. -/
public theorem affineClockError_le_remainder (lifted : FaceLift prepared face weights) :
    affineClockError lifted ≤ FaceValueRange.remainderBound equation
      (input.partition.leaves.get (divNat lifted.cell)) / lifted.attempt.clockFloor := by
  apply Field.divide_mono _ lifted.admitted.clockPositive
  let location := lifted.linearLocation
  have original := prepared.sections.abs_affineValue_sub_equation_le ⟨location.leaf, location.tetrahedron⟩
  rw [lifted.linearLocation_zero] at original
  unfold affineResidual
  rw [lifted.linearPosition_eq]
  let point := prepared.linearPosition face weights
  have assembled : point = (⟨spatialCoordinate point 0, spatialCoordinate point 1,
      spatialCoordinate point 2⟩ : Vector3 Rational) := by
    cases point
    rfl
  have read := (congrArg (spatialEval equation) assembled).trans
    (spatialEval_coordinates equation (spatialCoordinate point))
  rw [read]
  let value := equation.eval (spatialCoordinate point)
  have signed : Fraction.abs (0 - value) = Fraction.abs value :=
    (Bounds.Abs.abs_sub_comm_direct 0 value).trans (congrArg Fraction.abs (by ring1 : value - 0 = value))
  rw [signed] at original
  exact original

/-- The signed lower-clock displacement from the original linear section to the sampled curve.

The true bracket can be shifted by the equation residual at the original
affine section seed. The lower endpoint is additionally behind by at most the retained
bracket width, so the two ends of the offset interval differ.
-/
public def affineClockOffset (sample : lifted.CrossingSample depth) : Bounds :=
  let error := affineClockError lifted
  let nonnegative := affineClockError_nonneg lifted
  ⟨-sample.bracket.interval.width - error, error, by
    have negWidth := Arithmetic.neg_le_neg_direct sample.bracket.interval.width_nonneg
    have below : -sample.bracket.interval.width - error ≤ 0 :=
      (Arithmetic.sub_le_sub_direct (negWidth.trans_eq (by ring1)) nonnegative).trans_eq (sub_self (0 : Rational))
    exact below.trans nonnegative⟩

/-- The finite lower clock minus the clock of the exact original affine seed lies in its retained signed interval. -/
public theorem affineClockOffset_contains (sample : lifted.CrossingSample depth) :
    sample.affineClockOffset.Contains
      (sample.bracket.interval.lower - lifted.point.mass lifted.readings.label true) := by
  let residual := affineResidual lifted
  have enclosure : Fraction.abs (spatialEval equation (lifted.point.position lifted.vertices)) ≤ residual :=
    Basic.le_refl _
  have near := lifted.admitted.crossingNear_point lifted.point lifted.mixed residual enclosure depth
  dsimp only at near
  rw [← lifted.crossing_eq, ← sample.bracket_eq] at near
  change -sample.bracket.interval.width - affineClockError lifted ≤
      sample.bracket.interval.lower - lifted.point.mass lifted.readings.label true ∧
    sample.bracket.interval.lower - lifted.point.mass lifted.readings.label true ≤ affineClockError lifted
  constructor
  · refine ((show -sample.bracket.interval.width - affineClockError lifted =
      sample.bracket.interval.lower - (sample.bracket.interval.upper + affineClockError lifted) by
        change -(sample.bracket.interval.upper - sample.bracket.interval.lower) - affineClockError lifted = _
        ring1).trans_le ?_)
    exact Arithmetic.sub_le_sub_left_direct near.2 _
  · exact (Arithmetic.sub_le_sub_left_direct near.1 _).trans_eq (by
      change sample.bracket.interval.lower - (sample.bracket.interval.lower - affineClockError lifted) =
        affineClockError lifted
      ring1)

/-- The exact displacement from the affine seed is along the actual original clock direction. -/
public theorem affinePointOffset_eq (sample : lifted.CrossingSample depth) (axis : Fin 3) :
    sample.point axis - spatialCoordinate (prepared.linearPosition face weights) axis =
      (sample.bracket.interval.lower - lifted.point.mass lifted.readings.label true) *
        spatialCoordinate lifted.clockDirection axis := by
  let mass := lifted.point.mass lifted.readings.label true
  have offset := lifted.clockDirection_displacement mass sample.bracket.interval.lower
    lifted.mixed.2.le lifted.mixed.clock_lt_one.le sample.clock.1 sample.clock.2
  rw [← sample.position_eq_fiber, FaceSigns.original_position lifted.point lifted.mixed,
    lifted.linearPosition_eq] at offset
  have coordinate := congrArg (fun point => spatialCoordinate point axis) offset
  change spatialCoordinate (sample.position.sub (prepared.linearPosition face weights)) axis =
    spatialCoordinate (lifted.clockDirection.scale (sample.bracket.interval.lower - mass)) axis at coordinate
  rw [coordinate_sub, coordinate_scale, sample.position_eq, spatialCoordinate_assembled] at coordinate
  exact coordinate

/-- Compute the signed spatial displacement ranges using one original clock interval and direction. -/
public def affinePointOffsets (sample : lifted.CrossingSample depth) : Fin 3 → Bounds :=
  let clocks := sample.affineClockOffset
  let direction := lifted.clockDirection
  fun axis => mul clocks (constant (spatialCoordinate direction axis))

/-- Every original native sample coordinate minus its affine seed lies in the same retained signed range. -/
public theorem affinePointOffsets_contains (sample : lifted.CrossingSample depth) (axis : Fin 3) :
    (sample.affinePointOffsets axis).Contains
      (sample.point axis - spatialCoordinate (prepared.linearPosition face weights) axis) := by
  rw [sample.affinePointOffset_eq]
  exact mul_contains _ _ sample.affineClockOffset_contains ⟨Basic.le_refl _, Basic.le_refl _⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample
