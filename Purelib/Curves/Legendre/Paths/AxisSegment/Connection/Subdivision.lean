module

public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection
public import Purelib.Curves.Legendre.Paths.AxisSegment.Subdivision
import Purelib.Algebra.NatCast
import Purelib.Curves.Legendre.Periods.Jets.Connection.Euler
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Exact midpoint subdivision of an original safe axis Euler trace

The original affine restrictions keep the common midpoint and the original
outer endpoint indices. On each child the direction is halved and the
Euler step width is doubled. The two factors cancel at the matched
coefficient sample, so composition is the original parent execution.
-/

public section

namespace Purelib.Curves.Legendre.Paths.AxisSegment

open Purelib
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Vector.Basic (vector_ext)

variable {start finish : Canonical} (segment : AxisSegment start finish)

/-- Halving a rational grid fraction doubles its denominator. -/
private theorem fraction_half (count index : Nat) :
    (index : Rational) / (count : Rational) * (1 / 2) =
      (index : Rational) / ((count * 2 : Nat) : Rational) := by
  rewrite [Algebra.NatCast.mul (R := Rational) count 2]
  exact (Field.div_mul_div_direct _ _ 1 2).trans
    (congrArg (fun numerator : Rational => numerator / ((count : Rational) * 2)) (Field.mul_one_direct _))

/-- The second child begins after one half of the original uniform grid. -/
private theorem midpointGrid_shift (count index : Nat) (positive : 0 < count) :
    1 / 2 + (index : Rational) / (count : Rational) * (1 / 2) =
      ((count + index : Nat) : Rational) / ((count * 2 : Nat) : Rational) := by
  have nonzero := (Cast.Order.natCast_pos_direct (n := count) positive).ne'
  have midpoint : (count : Rational) / ((count * 2 : Nat) : Rational) = 1 / 2 := by
    rewrite [Algebra.NatCast.mul (R := Rational) count 2]
    exact (congrArg (fun value : Rational => value / ((count : Rational) * 2))
      (Field.mul_one_direct (count : Rational)).symm).trans
      (Field.mul_div_mul_left_direct _ 1 2 nonzero)
  rewrite [fraction_half, ← midpoint, Algebra.NatCast.add (R := Rational) count index]
  simp only [Field.div_eq_mul_inv_direct]
  ring1

/-- Equal samples and the half displacement make the actual parent and child Euler steps equal. -/
private theorem alignedHalf_step {source target : Canonical} (child : AxisSegment source target)
    (count parentIndex childIndex : Nat)
    (pointEq : child.pointAt ((childIndex : Rational) / (count : Rational)) =
      segment.pointAt ((parentIndex : Rational) / ((count * 2 : Nat) : Rational)))
    (directionEq : target - source = scale (1 / 2) (finish - start))
    (values : Vec Canonical 2) :
    Euler.step (child.connectionCoefficients count childIndex) (1 / (count : Rational)) values =
      Euler.step (segment.connectionCoefficients (count * 2) parentIndex)
        (1 / ((count * 2 : Nat) : Rational)) values := by
  apply vector_ext
  intro row
  have halfWidth : (1 : Rational) / (count : Rational) * (1 / 2) =
      1 / ((count * 2 : Nat) : Rational) := by
    simpa only [show ((1 : Nat) : Rational) = (1 : Rational) by decide +kernel] using fraction_half count 1
  unfold connectionCoefficients
  rw [Euler.step_apply, Euler.step_apply, Connection.alongMatrix_vector, Connection.alongMatrix_vector,
    pointEq, directionEq, Scale.scale_mul_product, Scale.scale_scale, halfWidth,
    Scale.scale_mul_product]

/-- At equal initial values, pointwise equality of the original Euler steps gives equal prefix traces. -/
private theorem trace_eq_of_steps (count : Nat)
    (coefficients otherCoefficients : Nat → LinearAlgebra.Matrix Canonical 2)
    (width otherWidth : Rational) (initial : Vec Canonical 2)
    (stepEq : ∀ index values, Euler.step (coefficients index) width values =
      Euler.step (otherCoefficients index) otherWidth values) :
    Euler.trace coefficients (fun _ => width) initial count =
      Euler.trace otherCoefficients (fun _ => otherWidth) initial count := by
  induction count with
  | zero => rfl
  | succ count prior =>
    rw [Euler.trace_succ, Euler.trace_succ, stepEq, prior]

/-- Two original midpoint-child traces compose to the parent trace on the matched grid.

The parent executes on twice the child count. The first child's actual
endpoint initializes the second child's original trace. No clearance or
nonzero movement assumption enters the oriented geometric step equality.
-/
theorem trace_midpoint_eq (count : Nat) (positive : 0 < count) (initial : Vec Canonical 2) :
    let width : Rational := 1 / (count : Rational)
    let parentWidth : Rational := 1 / ((count * 2 : Nat) : Rational)
    let junction := Euler.trace (segment.firstHalf.connectionCoefficients count) (fun _ => width) initial count
    Euler.trace (segment.connectionCoefficients (count * 2)) (fun _ => parentWidth) initial (count * 2) =
      Euler.trace (segment.secondHalf.connectionCoefficients count) (fun _ => width) junction count := by
  let parentCoeffs := segment.connectionCoefficients (count * 2)
  let firstCoeffs := segment.firstHalf.connectionCoefficients count
  let secondCoeffs := segment.secondHalf.connectionCoefficients count
  let width : Rational := 1 / (count : Rational)
  let parentWidth : Rational := 1 / ((count * 2 : Nat) : Rational)
  let junction := Euler.trace firstCoeffs (fun _ => width) initial count
  have firstEq : junction = Euler.trace parentCoeffs (fun _ => parentWidth) initial count :=
    trace_eq_of_steps count firstCoeffs parentCoeffs width parentWidth initial (fun index values =>
      segment.alignedHalf_step segment.firstHalf count index index
        ((segment.firstHalf_pointAt _).trans (congrArg segment.pointAt (fraction_half count index)))
        segment.firstHalf_direction values)
  have secondEq : Euler.trace secondCoeffs (fun _ => width) junction count =
      Euler.trace (fun index => parentCoeffs (count + index)) (fun _ => parentWidth) junction count :=
    trace_eq_of_steps count secondCoeffs _ width parentWidth junction (fun index values =>
      segment.alignedHalf_step segment.secondHalf count (count + index) index
        ((segment.secondHalf_pointAt _).trans (congrArg segment.pointAt (midpointGrid_shift count index positive)))
        segment.secondHalf_direction values)
  exact (congrArg (Euler.trace parentCoeffs (fun _ => parentWidth) initial) (Nat.mul_two count)).trans
    ((Euler.trace_add parentCoeffs (fun _ => parentWidth) initial count count).trans
      ((congrArg (fun values => Euler.trace (fun index => parentCoeffs (count + index))
        (fun _ => parentWidth) values count) firstEq.symm).trans secondEq.symm))

namespace Safe.ConnectionPreparation

variable {segment} {safe : AxisSegment.Safe segment} {initial : Vec Canonical 2}
variable {refinement firstRefinement secondRefinement : Nat}

/-- Matching retained counts identify the actual parent and composed original child endpoints.

The independently supplied parent and first child use the same original
initial vector. The second child consumes the literal cached first endpoint.
-/
theorem midpoint_value_eq (whole : safe.ConnectionPreparation refinement initial)
    (first : safe.firstHalf.ConnectionPreparation firstRefinement initial)
    (second : safe.secondHalf.ConnectionPreparation secondRefinement first.value)
    (wholeCount : whole.count = first.count * 2) (secondCount : second.count = first.count) :
    whole.value = second.value := by
  let count := first.count
  have parentGrid := congrArg (fun ticks : Nat => Euler.trace (segment.connectionCoefficients ticks)
    (fun _ => 1 / (ticks : Rational)) initial ticks) wholeCount
  have finalGrid := congrArg (fun ticks : Nat => Euler.trace (segment.secondHalf.connectionCoefficients ticks)
    (fun _ => 1 / (ticks : Rational)) first.value ticks) secondCount
  have join := congrArg (fun values => Euler.trace (segment.secondHalf.connectionCoefficients count)
    (fun _ => 1 / (count : Rational)) values count) first.value_eq.symm
  exact whole.value_eq.trans (parentGrid.trans
    ((segment.trace_midpoint_eq count first.count_positive initial).trans
      (join.trans (finalGrid.symm.trans second.value_eq.symm))))

end Safe.ConnectionPreparation

namespace Safe

variable {segment} (safe : AxisSegment.Safe segment)

set_option genInjectivity false in
/-- Three original connection caches on one matched midpoint subdivision.

The actual parent and first child begin at the supplied vector. The second
child begins at the literal first endpoint. The retained fine-count
equations are the common-grid relation between the three original caches.
-/
structure ConnectionSubdivision (initial : Vec Canonical 2) where
  /-- The actual refinement multiplier of the original parent executor. -/
  wholeRefinement : Nat
  /-- The actual refinement multiplier of the first child executor. -/
  firstRefinement : Nat
  /-- The actual refinement multiplier of the second child executor. -/
  secondRefinement : Nat
  /-- The original parent cache on its retained grid. -/
  whole : safe.ConnectionPreparation wholeRefinement initial
  /-- The original first child cache on its retained grid. -/
  first : safe.firstHalf.ConnectionPreparation firstRefinement initial
  /-- The original second child cache consuming the exact first endpoint. -/
  second : safe.secondHalf.ConnectionPreparation secondRefinement first.value
  /-- The parent count is twice the retained first child count. -/
  whole_count : whole.count = first.count * 2
  /-- The second child count is the same as the retained first child count. -/
  second_count : second.count = first.count

/-- Execute the parent and exact midpoint children on grids matched by their three original coarse selections.

Each fine count uses the product of the three original coarse selections
and the supplied positive multiplier. The parent uses twice that child
count. Each selector runs once, and each original executor consumes its
retained selection before the child endpoint initializes the second child.
-/
def prepareConnectionSubdivision (multiplier : Nat) (positive : 0 < multiplier)
    (initial : Vec Canonical 2) : safe.ConnectionSubdivision initial :=
  let firstSafe := safe.firstHalf
  let secondSafe := safe.secondHalf
  let wholeCoarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling
    safe.connectionCoefficientCeiling_nonnegative
  let firstCoarse := Euler.intervalCount 2 firstSafe.connectionCoefficientCeiling
    firstSafe.connectionCoefficientCeiling_nonnegative
  let secondCoarse := Euler.intervalCount 2 secondSafe.connectionCoefficientCeiling
    secondSafe.connectionCoefficientCeiling_nonnegative
  let wholeRefinement := (firstCoarse * (secondCoarse * multiplier)) * 2
  let firstRefinement := wholeCoarse * (secondCoarse * multiplier)
  let secondRefinement := wholeCoarse * (firstCoarse * multiplier)
  have wholePositive : 0 < wholeCoarse := Euler.intervalCount_positive 2 _ _
  have firstPositive : 0 < firstCoarse := Euler.intervalCount_positive 2 _ _
  have secondPositive : 0 < secondCoarse := Euler.intervalCount_positive 2 _ _
  let whole := safe.prepareConnectionFromCoarse ⟨wholeCoarse, rfl⟩ wholeRefinement
    (Nat.mul_pos (Nat.mul_pos firstPositive (Nat.mul_pos secondPositive positive)) (by decide +kernel)) initial
  let first := firstSafe.prepareConnectionFromCoarse ⟨firstCoarse, rfl⟩ firstRefinement
    (Nat.mul_pos wholePositive (Nat.mul_pos secondPositive positive)) initial
  let second := secondSafe.prepareConnectionFromCoarse ⟨secondCoarse, rfl⟩ secondRefinement
    (Nat.mul_pos wholePositive (Nat.mul_pos firstPositive positive)) first.value
  let childCount := wholeCoarse * (firstCoarse * (secondCoarse * multiplier))
  have firstGrid : first.count = childCount :=
    first.count_eq.trans (Nat.mul_left_comm firstCoarse wholeCoarse (secondCoarse * multiplier))
  have secondGrid : second.count = childCount :=
    second.count_eq.trans ((Nat.mul_left_comm secondCoarse wholeCoarse (firstCoarse * multiplier)).trans
      (congrArg (fun count : Nat => wholeCoarse * count) (Nat.mul_left_comm secondCoarse firstCoarse multiplier)))
  have wholeGrid : whole.count = childCount * 2 :=
    whole.count_eq.trans (Nat.mul_assoc wholeCoarse (firstCoarse * (secondCoarse * multiplier)) 2).symm
  ⟨wholeRefinement, firstRefinement, secondRefinement, whole, first, second,
    wholeGrid.trans (congrArg (fun count : Nat => count * 2) firstGrid.symm), secondGrid.trans firstGrid.symm⟩

/-- The original parent refinement selected with the two midpoint grids is at least the requested multiplier. -/
theorem prepareConnectionSubdivision_wholeRefinement_ge (multiplier : Nat) (positive : 0 < multiplier)
    (initial : Vec Canonical 2) : multiplier ≤
      (safe.prepareConnectionSubdivision multiplier positive initial).wholeRefinement := by
  let first := Euler.intervalCount 2 safe.firstHalf.connectionCoefficientCeiling
    safe.firstHalf.connectionCoefficientCeiling_nonnegative
  let second := Euler.intervalCount 2 safe.secondHalf.connectionCoefficientCeiling
    safe.secondHalf.connectionCoefficientCeiling_nonnegative
  have firstPositive : 0 < first := Euler.intervalCount_positive 2 _ _
  have secondPositive : 0 < second := Euler.intervalCount_positive 2 _ _
  change multiplier ≤ (first * (second * multiplier)) * 2
  exact (Nat.le_mul_of_pos_left _ secondPositive).trans
    ((Nat.le_mul_of_pos_left _ firstPositive).trans (Nat.le_mul_of_pos_right _ (by decide +kernel)))

/-- Both original midpoint child refinements meet the requested multiplier.

Each child keeps its own positive coarse count. Its refinement includes
the parent and the opposite child's positive coarse factors.
-/
theorem prepareConnectionSubdivision_childRefinements_ge (multiplier : Nat) (positive : 0 < multiplier)
    (initial : Vec Canonical 2) :
    multiplier ≤ (safe.prepareConnectionSubdivision multiplier positive initial).firstRefinement ∧
    multiplier ≤ (safe.prepareConnectionSubdivision multiplier positive initial).secondRefinement := by
  let whole := Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
  let first := Euler.intervalCount 2 safe.firstHalf.connectionCoefficientCeiling
    safe.firstHalf.connectionCoefficientCeiling_nonnegative
  let second := Euler.intervalCount 2 safe.secondHalf.connectionCoefficientCeiling
    safe.secondHalf.connectionCoefficientCeiling_nonnegative
  have wholePositive : 0 < whole := Euler.intervalCount_positive 2 _ _
  have firstPositive : 0 < first := Euler.intervalCount_positive 2 _ _
  have secondPositive : 0 < second := Euler.intervalCount_positive 2 _ _
  change multiplier ≤ whole * (second * multiplier) ∧ multiplier ≤ whole * (first * multiplier)
  exact ⟨(Nat.le_mul_of_pos_left _ secondPositive).trans (Nat.le_mul_of_pos_left _ wholePositive),
    (Nat.le_mul_of_pos_left _ firstPositive).trans (Nat.le_mul_of_pos_left _ wholePositive)⟩

namespace ConnectionSubdivision

variable {safe} {initial : Vec Canonical 2} (prepared : safe.ConnectionSubdivision initial)

/-- The actual full parent endpoint equals the final actual child endpoint on the retained grids. -/
theorem value_eq : prepared.whole.value = prepared.second.value :=
  prepared.whole.midpoint_value_eq prepared.first prepared.second prepared.whole_count prepared.second_count

/-- On a stationary parent the composed original child execution returns the exact input. -/
theorem stationary_value (same : finish = start) : prepared.second.value = initial :=
  prepared.value_eq.symm.trans (prepared.whole.stationary_value same)

end ConnectionSubdivision

end Safe

end Purelib.Curves.Legendre.Paths.AxisSegment

end
