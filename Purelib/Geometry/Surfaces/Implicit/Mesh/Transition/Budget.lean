module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition
public import Purelib.Geometry.Surfaces.Implicit.Segment.Residual
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Clock
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Common finite allowances for a return between independent implicit meshes -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition

open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open List.Maximum (nonnegativeMaximum nonnegativeMaximum_nonneg le_nonnegativeMaximum_of_mem)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}

/-- The total secant magnitude sums the three original root-box coordinate bounds. -/
private def secantMagnitude (saved : SecantRanges equation box) : Rational :=
  (saved 0).range.magnitude + (saved 1).range.magnitude + (saved 2).range.magnitude

set_option genInjectivity false in
/-- Positivity and payment laws for `ReturnBudget`. -/
public structure ReturnBudgetLaws (left : Prepared leftInput equation) (right : Prepared rightInput equation)
    (saved : SecantRanges equation box) (requestedGap gap clockWidth residual : Rational) : Prop where
  /-- The common displacement pays the requested gap. -/
  gap_le : gap ≤ requestedGap
  /-- The target width tolerance is positive. -/
  clockWidth_pos : 0 < clockWidth
  /-- The source residual tolerance is positive. -/
  residual_pos : 0 < residual
  /-- The first sample spends at most a quarter of the source clearance. -/
  source_paid : residual ≤ left.clearance.margin / 4
  /-- The first sample spends at most half of the target clearance. -/
  target_paid : residual ≤ right.clearance.margin / 2
  /-- The source residual over any admitted target floor pays the target clock tolerance. -/
  clock_paid : residual ≤ right.sections.clockFloor * clockWidth
  /-- Two target clock tolerances pay the common displacement on the original box axes. -/
  spatial_paid : ∀ axis, (clockWidth + clockWidth) * (box.axis axis).width ≤ gap
  /-- The common displacement spends at most a quarter of the source clearance over the original segment. -/
  segment_paid : gap * ((saved 0).range.magnitude + (saved 1).range.magnitude + (saved 2).range.magnitude) ≤
    left.clearance.margin / 4

set_option genInjectivity false in
/-- Common exact bounds for sampling and returning from every original source face.

The first residual pays both mesh clearances and an allowance on the
target clock. That allowance and the finite target width pay the same
physical displacement on every target leaf.
-/
public structure ReturnBudget (left : Prepared leftInput equation) (right : Prepared rightInput equation)
    (saved : SecantRanges equation box) (requestedGap : Rational) where
  /-- A common bound on each finite spatial displacement. -/
  gap : Rational
  /-- A positive tolerance for the target bracket width. -/
  clockWidth : Rational
  /-- The residual tolerance of the original source observation. -/
  residual : Rational
  /-- Positivity and payment laws for the retained tolerances. -/
  laws : ReturnBudgetLaws left right saved requestedGap gap clockWidth residual

namespace ReturnBudget

variable {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {saved : SecantRanges equation box} {requestedGap : Rational}

/-- The common displacement pays the requested gap. -/
public theorem gap_le (budget : ReturnBudget left right saved requestedGap) : budget.gap ≤ requestedGap :=
  budget.laws.gap_le

/-- The target width tolerance is positive. -/
public theorem clockWidth_pos (budget : ReturnBudget left right saved requestedGap) : 0 < budget.clockWidth :=
  budget.laws.clockWidth_pos

/-- The source residual tolerance is positive. -/
public theorem residual_pos (budget : ReturnBudget left right saved requestedGap) : 0 < budget.residual :=
  budget.laws.residual_pos

/-- The first sample spends at most a quarter of the source clearance. -/
public theorem source_paid (budget : ReturnBudget left right saved requestedGap) :
    budget.residual ≤ left.clearance.margin / 4 :=
  budget.laws.source_paid

/-- The first sample spends at most half of the target clearance. -/
public theorem target_paid (budget : ReturnBudget left right saved requestedGap) :
    budget.residual ≤ right.clearance.margin / 2 :=
  budget.laws.target_paid

/-- The source residual over any admitted target floor pays the target clock tolerance. -/
public theorem clock_paid (budget : ReturnBudget left right saved requestedGap) :
    budget.residual ≤ right.sections.clockFloor * budget.clockWidth :=
  budget.laws.clock_paid

/-- Two target clock tolerances pay the common displacement on the original box axes. -/
public theorem spatial_paid (budget : ReturnBudget left right saved requestedGap) :
    ∀ axis, (budget.clockWidth + budget.clockWidth) * (box.axis axis).width ≤ budget.gap :=
  budget.laws.spatial_paid

/-- The common displacement spends at most a quarter of the source clearance over the original segment. -/
public theorem segment_paid (budget : ReturnBudget left right saved requestedGap) :
    budget.gap * ((saved 0).range.magnitude + (saved 1).range.magnitude + (saved 2).range.magnitude) ≤
      left.clearance.margin / 4 :=
  budget.laws.segment_paid

/-- Compute common depth allowances from the actual prepared clearances, target floor and original box. -/
public def prepare (left : Prepared leftInput equation) (right : Prepared rightInput equation)
    (saved : SecantRanges equation box) (requestedGap : Rational) (positive : 0 < requestedGap) :
    ReturnBudget left right saved requestedGap := by
  let axes := fun axis : Fin 3 => (box.axis axis).width
  let span := nonnegativeMaximum (List.ofFn axes)
  let spanCap := span + 1
  let secantCap := secantMagnitude saved + 1
  let floor := right.sections.clockFloor
  let source := left.clearance.margin / 4
  let target := right.clearance.margin / 2
  have onePos : (0 : Rational) < 1 := by decide +kernel
  have fourPos : (0 : Rational) < 4 := by decide +kernel
  have twoPos : (0 : Rational) < 2 := by decide +kernel
  have sourcePos : 0 < source := Field.div_pos_direct left.clearance.positive fourPos
  have targetPos : 0 < target := Field.div_pos_direct right.clearance.positive twoPos
  have secantNonneg : 0 ≤ secantMagnitude saved := by
    have total := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (saved 0).range.magnitude_nonneg
      (saved 1).range.magnitude_nonneg) (saved 2).range.magnitude_nonneg
    exact (show (0 : Rational) = 0 + 0 + 0 by ring1).trans_le total
  have spanPos : 0 < spanCap := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (nonnegativeMaximum_nonneg _) onePos
  have secantPos : 0 < secantCap := Arithmetic.add_pos_of_nonneg_of_pos_direct secantNonneg onePos
  have widthDivisorPos : 0 < 2 * spanCap := Arithmetic.mul_pos_direct twoPos spanPos
  let gap := min requestedGap (source / secantCap)
  have gapPos : 0 < gap := Basic.lt_min positive (Field.div_pos_direct sourcePos secantPos)
  let width := gap / (2 * spanCap)
  have widthPos : 0 < width := Field.div_pos_direct gapPos widthDivisorPos
  have floorPos : 0 < floor := right.sections.clockFloor_pos right.sectionsReady
  let residual := min source (min target (floor * width))
  have residualPos : 0 < residual := Basic.lt_min sourcePos
    (Basic.lt_min targetPos (Arithmetic.mul_pos_direct floorPos widthPos))
  refine ⟨gap, width, residual, ⟨Basic.min_le_left _ _, widthPos, residualPos, Basic.min_le_left _ _,
    (Basic.min_le_right _ _).trans (Basic.min_le_left _ _),
    (Basic.min_le_right _ _).trans (Basic.min_le_right _ _), ?_, ?_⟩⟩
  · intro axis
    have toCap : (box.axis axis).width ≤ spanCap :=
      (le_nonnegativeMaximum_of_mem (values := List.ofFn axes) (mem_ofFn.mpr ⟨axis, rfl⟩)).trans
        ((show span = span + 0 by ring1).trans_le (Arithmetic.add_le_add_direct (Basic.le_refl _) onePos.le))
    have amount : 0 ≤ width + width :=
      (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct widthPos.le widthPos.le)
    calc
      _ ≤ (width + width) * spanCap := Arithmetic.mul_le_mul_of_nonneg_left_direct toCap amount
      _ = width * (2 * spanCap) := by ring1
      _ = gap := Fraction.Field.div_mul_cancel_of_ne _ _ widthDivisorPos.ne'
  · have cap : secantMagnitude saved ≤ secantCap :=
      (show secantMagnitude saved = secantMagnitude saved + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) onePos.le)
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct cap gapPos.le).trans
      ((Field.le_div_iff_pos secantPos).mp (Basic.min_le_right _ _))

/-- The two retained clearance quarters give the original half-clearance. -/
private theorem clearance_quarters :
    left.clearance.margin / 4 + left.clearance.margin / 4 = left.clearance.margin / 2 := by
  rw [show (4 : Rational) = 2 * 2 by decide +kernel]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  have two : (2 : Rational) * (2 : Rational)⁻¹ = 1 :=
    Fraction.Field.mul_inv_cancel _ (by decide +kernel)
  calc
    _ = left.clearance.margin * ((2 : Rational) * (2 : Rational)⁻¹) * (2 : Rational)⁻¹ := by ring1
    _ = _ := by rw [two, mul_one]

/-- A proportion of the original coordinate and residual budgets pays that same proportion of the half-clearance.

The computed allowance reads the actual first value and all three
original coordinate gaps. The factor may be zero.
-/
public theorem segmentAllowance_le_scaled (budget : ReturnBudget left right saved requestedGap)
    (first last : Fin 3 → Rational) (value factor : Rational) (nonnegative : 0 ≤ factor)
    (small : Fraction.abs value ≤ (left.clearance.margin / 4) * factor)
    (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ budget.gap * factor) :
    saved.segmentAllowance first last value ≤ (left.clearance.margin / 2) * factor := by
  have axisPaid (axis : Fin 3) : Fraction.abs (last axis - first axis) * (saved axis).range.magnitude ≤
      (budget.gap * factor) * (saved axis).range.magnitude :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (close axis) (saved axis).range.magnitude_nonneg
  have total := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (axisPaid 0) (axisPaid 1)) (axisPaid 2)
  rw [SecantRanges.segmentAllowance_eq]
  dsimp only [SecantRanges.coordinatePairing]
  calc
    _ ≤ (left.clearance.margin / 4) * factor +
        ((budget.gap * factor) * (saved 0).range.magnitude + (budget.gap * factor) * (saved 1).range.magnitude +
          (budget.gap * factor) * (saved 2).range.magnitude) := Arithmetic.add_le_add_direct small total
    _ = ((left.clearance.margin / 4) + budget.gap * secantMagnitude saved) * factor := by
      unfold secantMagnitude
      ring1
    _ ≤ ((left.clearance.margin / 4) + (left.clearance.margin / 4)) * factor :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl _) budget.segment_paid) nonnegative
    _ = _ := congrArg (fun amount : Rational => amount * factor) (clearance_quarters (left := left))

/-- The actual two observations and common displacement pay half the original mesh clearance. -/
public theorem segmentAllowance_le (budget : ReturnBudget left right saved requestedGap)
    (first last : Fin 3 → Rational) (value : Rational)
    (small : Fraction.abs value ≤ budget.residual)
    (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ budget.gap) :
    saved.segmentAllowance first last value ≤ left.clearance.margin / 2 :=
  (budget.segmentAllowance_le_scaled first last value 1 (by decide +kernel)
    ((small.trans budget.source_paid).trans_eq (mul_one _).symm)
    (fun axis => (close axis).trans_eq (mul_one _).symm)).trans_eq (mul_one _)

end ReturnBudget

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition
