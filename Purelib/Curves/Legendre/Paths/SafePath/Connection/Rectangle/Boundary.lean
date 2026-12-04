module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Traversal
public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Calculus.Linear.Euler.Blocks
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Read the true rectangle boundary through its ordinary safe axes -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Curves.Legendre.Periods.Jets.Connection (alongMatrix)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners
open Purelib.LinearAlgebra (Matrix)

/-- The common intermediate corner of one of the two original positive boundary orders. -/
@[expose] def boundaryJunction (box : Box) (horizontalFirst : Bool) : Canonical :=
  if horizontalFirst then lowerRight box else upperLeft box

/-- Select the initial parameter of the leading or trailing ordinary axis. -/
@[expose] def boundaryStart (box : Box) (horizontalFirst trailing : Bool) : Canonical :=
  if trailing then boundaryJunction box horizontalFirst else lowerLeft box

/-- Select the terminal parameter of the same leading or trailing ordinary axis. -/
@[expose] def boundaryFinish (box : Box) (horizontalFirst trailing : Bool) : Canonical :=
  if trailing then upperRight box else boundaryJunction box horizontalFirst

/-- The ordinary axis in the displayed position of the original boundary order. -/
@[expose] def boundaryAxis (box : Box) : (horizontalFirst trailing : Bool) →
    AxisSegment (boundaryStart box horizontalFirst trailing) (boundaryFinish box horizontalFirst trailing)
  | false, false => .vertical box.xLower box.yLower box.yUpper
  | false, true => .horizontal box.xLower box.xUpper box.yUpper
  | true, false => .horizontal box.xLower box.xUpper box.yLower
  | true, true => .vertical box.xUpper box.yLower box.yUpper

/-- Select the same first or last original route of the square sweep. -/
@[expose] def boundaryRoute (count : Nat) (horizontalFirst : Bool) : Fin (count * count + 1) :=
  if horizontalFirst then 0 else Fin.last (count * count)

/-- The original grid visit reached at this axis-relative index. -/
@[expose] def boundaryVisit {count : Nat} (trailing : Bool) (index : Fin (count + 1)) : Fin (count + count + 1) :=
  if trailing then ⟨count + index.val, by omega0⟩ else ⟨index.val, by omega0⟩

/-- The original grid step at this axis-relative index. -/
@[expose] def boundaryStep {count : Nat} (trailing : Bool) (index : Fin count) : Fin (count + count) :=
  if trailing then ⟨count + index.val, by omega0⟩ else ⟨index.val, by omega0⟩

/-- The start of the selected step is the same original axis-relative visit. -/
theorem boundaryStep_start {count : Nat} (trailing : Bool) (index : Fin count) :
    (boundaryStep trailing index).castSucc = boundaryVisit trailing index.castSucc := by
  cases trailing <;> rfl

/-- The successor of the selected step is the next original axis-relative visit. -/
private theorem boundaryStep_finish {count : Nat} (trailing : Bool) (index : Fin count) :
    (boundaryStep trailing index).succ = boundaryVisit trailing index.succ := by
  cases trailing <;> rfl

/-- Read both actual route coordinates at each named boundary visit. -/
private theorem boundaryCoordinates {count : Nat} (positive : 0 < count) (horizontalFirst trailing : Bool)
    (index : Fin (count + 1)) :
    let reached := route (boundaryRoute count horizontalFirst) (boundaryVisit trailing index)
    reached.1.val = (if horizontalFirst then (if trailing then count else index.val)
      else (if trailing then index.val else 0)) ∧
    reached.2.val = (if horizontalFirst then (if trailing then index.val else 0)
      else (if trailing then count else index.val)) := by
  let visit := boundaryVisit trailing index
  let progress := boundaryRoute count horizontalFirst
  have row := route_row progress visit
  have indexBound := Nat.le_of_lt_succ index.isLt
  cases horizontalFirst <;> cases trailing
  · have column := route_last visit
    change (route progress visit).1.val = index.val - count at column
    have read := column.trans (Nat.sub_eq_zero_of_le indexBound)
    exact ⟨read, by rw [row, read]; rfl⟩
  · have column := route_last visit
    change (route progress visit).1.val = count + index.val - count at column
    have read := column.trans (by omega0 : count + index.val - count = index.val)
    exact ⟨read, by rw [row, read]; change count + index.val - index.val = count; omega0⟩
  · have column := route_first positive positive visit
    change (route progress visit).1.val = min index.val count at column
    have read := column.trans (Nat.min_eq_left indexBound)
    exact ⟨read, by rw [row, read]; exact Nat.sub_self _⟩
  · have column := route_first positive positive visit
    change (route progress visit).1.val = min (count + index.val) count at column
    have read := column.trans (Nat.min_eq_right (Nat.le_add_right _ _))
    exact ⟨read, by rw [row, read]; change count + index.val - count = index.val; omega0⟩

/-- The uniform coordinate reads exactly the ordinary affine fraction at the same index. -/
private theorem coordinate_eq_fraction (first last : Rational) (count index : Nat) :
    coordinate first last count index = first + (last - first) * ((index : Rational) / (count : Rational)) := by
  unfold coordinate width
  rw [Field.div_eq_mul_inv_direct]
  ring1

/-- Every retained boundary sample is the actual ordinary-axis evaluation at its original fraction. -/
theorem boundaryPoint_eq (box : Box) {count : Nat} (positive : 0 < count) (horizontalFirst trailing : Bool)
    (index : Fin (count + 1)) :
    point box (boundaryRoute count horizontalFirst) (boundaryVisit trailing index) =
      (boundaryAxis box horizontalFirst trailing).pointAt ((index.val : Rational) / (count : Rational)) := by
  let reached := route (boundaryRoute count horizontalFirst) (boundaryVisit trailing index)
  have read := boundaryCoordinates positive horizontalFirst trailing index
  rw [point_eq_vertex]
  change vertex box reached.1 reached.2 = _
  cases horizontalFirst <;> cases trailing
  · apply Basic.ext
    · change coordinate box.xLower box.xUpper count reached.1.val = box.xLower
      rw [read.1]
      exact coordinate_start _ _ _
    · change coordinate box.yLower box.yUpper count reached.2.val = _
      rw [read.2]
      exact coordinate_eq_fraction _ _ _ _
  · apply Basic.ext
    · change coordinate box.xLower box.xUpper count reached.1.val = _
      rw [read.1]
      exact coordinate_eq_fraction _ _ _ _
    · change coordinate box.yLower box.yUpper count reached.2.val = box.yUpper
      rw [read.2]
      exact coordinate_finish _ _ positive
  · apply Basic.ext
    · change coordinate box.xLower box.xUpper count reached.1.val = _
      rw [read.1]
      exact coordinate_eq_fraction _ _ _ _
    · change coordinate box.yLower box.yUpper count reached.2.val = box.yLower
      rw [read.2]
      exact coordinate_start _ _ _
  · apply Basic.ext
    · change coordinate box.xLower box.xUpper count reached.1.val = box.xUpper
      rw [read.1]
      exact coordinate_finish _ _ positive
    · change coordinate box.yLower box.yUpper count reached.2.val = _
      rw [read.2]
      exact coordinate_eq_fraction _ _ _ _

/-- The direction of each actual boundary step is the original ordinary axis endpoint difference. -/
theorem boundaryDirection_eq (box : Box) {count : Nat} (positive : 0 < count)
    (horizontalFirst trailing : Bool) (index : Fin count) :
    (stepData box (boundaryRoute count horizontalFirst) (boundaryStep trailing index)).2 =
      boundaryFinish box horizontalFirst trailing - boundaryStart box horizontalFirst trailing := by
  let actual := boundaryStep trailing index
  let progress := boundaryRoute count horizontalFirst
  have firstRow := (boundaryCoordinates positive horizontalFirst trailing index.castSucc).2
  have lastRow := (boundaryCoordinates positive horizontalFirst trailing index.succ).2
  rw [← boundaryStep_start] at firstRow
  rw [← boundaryStep_finish] at lastRow
  cases horizontalFirst <;> cases trailing
  · have different : (route progress actual.succ).2 ≠ (route progress actual.castSucc).2 := fun same =>
      Nat.succ_ne_self index.val (lastRow.symm.trans ((congrArg Fin.val same).trans firstRow))
    rw [stepData_of_differentRow box progress actual different]
    apply Basic.ext
    · change 0 = box.xLower - box.xLower
      ring1
    · rfl
  · have same : (route progress actual.succ).2 = (route progress actual.castSucc).2 :=
      Fin.ext (lastRow.trans firstRow.symm)
    rw [stepData_of_sameRow box progress actual same]
    apply Basic.ext
    · rfl
    · change 0 = box.yUpper - box.yUpper
      ring1
  · have same : (route progress actual.succ).2 = (route progress actual.castSucc).2 :=
      Fin.ext (lastRow.trans firstRow.symm)
    rw [stepData_of_sameRow box progress actual same]
    apply Basic.ext
    · rfl
    · change 0 = box.yLower - box.yLower
      ring1
  · have different : (route progress actual.succ).2 ≠ (route progress actual.castSucc).2 := fun same =>
      Nat.succ_ne_self index.val (lastRow.symm.trans ((congrArg Fin.val same).trans firstRow))
    rw [stepData_of_differentRow box progress actual different]
    apply Basic.ext
    · change 0 = box.xUpper - box.xUpper
      ring1
    · rfl

/-- Each retained boundary coefficient reads the true ordinary-axis matrix on the matched grid. -/
private theorem boundaryCoefficient_eq (box : Box) {count : Nat} (positive : 0 < count)
    (horizontalFirst trailing : Bool) (index : Fin count) :
    coefficients box (boundaryRoute count horizontalFirst) (boundaryStep trailing index).val =
      (boundaryAxis box horizontalFirst trailing).connectionCoefficients count index.val := by
  rw [coefficients_at, boundaryStep_start, boundaryPoint_eq box positive horizontalFirst trailing,
    boundaryDirection_eq box positive horizontalFirst trailing]
  rfl

/-- The original boundary axis is safe under the rectangle's two retained outside margins. -/
def boundaryAxisSafe {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)
    (horizontalFirst trailing : Bool) : AxisSegment.Safe (boundaryAxis box horizontalFirst trailing) :=
  axisSafe zero one (boundaryAxis box horizontalFirst trailing)
    (by cases horizontalFirst <;> cases trailing
        · exact sideStart_inside box 0
        · exact sideStart_inside box 3
        · exact sideStart_inside box 0
        · exact sideStart_inside box 1)
    (by cases horizontalFirst <;> cases trailing
        · exact sideStart_inside box 3
        · exact sideStart_inside box 2
        · exact sideStart_inside box 1
        · exact sideStart_inside box 2)

/-- Split a whole Euler execution at the two original boundary-side index ranges.

Both component executions consume their own matched coefficient samples.
The trailing execution begins at the exact retained leading endpoint.
-/
theorem boundaryTrace_eq {count : Nat} (coefficients : Nat → Matrix Canonical 2) (widths : Nat → Rational)
    (axisCoefficients : Bool → Nat → Matrix Canonical 2) (initial : Vec Canonical 2)
    (coefficient_eq : ∀ trailing (index : Fin count),
      coefficients (boundaryStep trailing index).val = axisCoefficients trailing index.val)
    (width_eq : ∀ index, index < count + count → widths index = 1 / (count : Rational)) :
    Euler.trace coefficients widths initial (count + count) =
      Euler.trace (axisCoefficients true) (fun _ => 1 / (count : Rational))
        (Euler.trace (axisCoefficients false) (fun _ => 1 / (count : Rational)) initial count) count := by
  have leading : Euler.trace coefficients widths initial count =
      Euler.trace (axisCoefficients false) (fun _ => 1 / (count : Rational)) initial count := by
    apply trace_eq
    intro index before
    exact ⟨coefficient_eq false ⟨index, before⟩,
      width_eq index (Nat.lt_of_lt_of_le before (Nat.le_add_right _ _))⟩
  rw [Euler.trace_add, leading]
  apply trace_eq
  intro index before
  exact ⟨coefficient_eq true ⟨index, before⟩, width_eq _ (Nat.add_lt_add_left before count)⟩

/-- Both original rectangle boundary endpoints are their two ordinary-axis Euler executions on the matched count.

The two computations read the same affine fractions in the same order.
The trailing axis starts at the actual retained endpoint of the leading axis.
-/
theorem boundaryEndpoint_eq_axisTraces (box : Box) {count : Nat} (positive : 0 < count)
    (horizontalFirst : Bool) (initial : Vec Canonical 2) :
    endpoint box (boundaryRoute count horizontalFirst) initial =
      Euler.trace ((boundaryAxis box horizontalFirst true).connectionCoefficients count)
        (fun _ => 1 / (count : Rational))
        (Euler.trace ((boundaryAxis box horizontalFirst false).connectionCoefficients count)
          (fun _ => 1 / (count : Rational)) initial count) count := by
  let progress := boundaryRoute count horizontalFirst
  have width_eq : width count = 1 / (count : Rational) :=
    ((Field.div_eq_mul_inv_direct 1 _).trans (Field.one_mul _)).symm
  unfold endpoint
  rw [tracePrefix_eq_trace]
  exact boundaryTrace_eq (coefficients box progress) (widths box progress)
    (fun trailing => (boundaryAxis box horizontalFirst trailing).connectionCoefficients count) initial
    (boundaryCoefficient_eq box positive horizontalFirst)
    (fun index before => (widths_square box count progress index before).trans width_eq)

/-- Matched ordinary axis preparations read back the exact independent rectangular boundary endpoint. -/
theorem boundaryEndpoint_eq_preparations {box : Box} {count firstRefinement lastRefinement : Nat}
    (positive : 0 < count) (horizontalFirst : Bool) (initial : Vec Canonical 2)
    {leadingSafe : AxisSegment.Safe (boundaryAxis box horizontalFirst false)}
    {trailingSafe : AxisSegment.Safe (boundaryAxis box horizontalFirst true)}
    (leading : leadingSafe.ConnectionPreparation firstRefinement initial)
    (trailing : trailingSafe.ConnectionPreparation lastRefinement leading.value)
    (firstCount : leading.count = count) (lastCount : trailing.count = count) :
    endpoint box (boundaryRoute count horizontalFirst) initial = trailing.value := by
  rw [boundaryEndpoint_eq_axisTraces box positive horizontalFirst initial, trailing.value_eq, lastCount,
    leading.value_eq, firstCount]

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
