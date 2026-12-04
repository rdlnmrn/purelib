module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.PortsRefinement
-- The two coordinate side views read the exact original directed turn ports.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Reversible extension of shared port lifts across an original adjacent-turn leaf -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn.AtDepth

open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (observed : AtDepth cell depth)

/-- Read the two original adjacent-turn ports by their physical varying coordinate. -/
@[expose] public def sidePort : Axis → ContactPort model cell.sample.box
  | .x => ⟨.x, observed.turn.sideUpper .x, observed.turn.horizontal.rising, observed.horizontal⟩
  | .y => ⟨.y, observed.turn.sideUpper .y, observed.turn.vertical.rising, observed.vertical⟩

/-- The physical coordinate view is exactly the original directed entry or exit port. -/
public theorem sidePort_eq (exit : Bool) :
    let axis := if exit then observed.turn.exitAxis else observed.turn.entryAxis
    observed.sidePort axis = (ContactPiece.turn observed).port exit := by
  dsimp only [ContactPiece.port]
  cases (if exit then observed.turn.exitAxis else observed.turn.entryAxis) <;> rfl

/-- An original crossed side has a nondegenerate bracket strictly inside its physical pivot span. -/
@[expose] public def BandReady (axis : Axis) : Prop :=
  let port := observed.sidePort axis
  port.Placed ∧ port.bracket.interval.lower < port.bracket.interval.upper

/-- Decide strict placement and width using the two original endpoint comparisons. -/
public instance (axis : Axis) : Decidable (observed.BandReady axis) :=
  inferInstanceAs (Decidable ((observed.sidePort axis).Placed ∧
    (observed.sidePort axis).bracket.interval.lower < (observed.sidePort axis).bracket.interval.upper))

set_option genInjectivity false in
/-- The two actual port root bands permit a reversible extension on the original rectangle. -/
public structure Lift where
  /-- The original horizontal port has a strict interior root band. -/
  horizontal : observed.BandReady .x
  /-- The original vertical port has a strict interior root band. -/
  vertical : observed.BandReady .y

set_option genInjectivity false in
/-- Checked preparation retains the two actual bands or their unresolved finite comparison. -/
public inductive LiftCheck
  | ready (lift : Lift observed)
  | unresolved (failed : ¬ (observed.BandReady .x ∧ observed.BandReady .y))

/-- Check the actual two original port bands before using their improvement inside the leaf. -/
public def checkLift : LiftCheck observed :=
  if proved : observed.BandReady .x ∧ observed.BandReady .y then .ready ⟨proved.1, proved.2⟩
  else .unresolved proved

/-- The relative distance from the opposite face is zero there and one on the crossed face. -/
private def faceWeight (span : Bounds) (upper : Bool) (coordinate : Rational) : Rational :=
  if upper then (coordinate - span.lower) / (span.upper - span.lower)
  else (span.upper - coordinate) / (span.upper - span.lower)

/-- The relative distance of a contained coordinate belongs to the unit interval. -/
private theorem faceWeight_inside (span : Bounds) (upper : Bool) (proper : span.lower < span.upper)
    {coordinate : Rational} (inside : span.Contains coordinate) :
    0 ≤ faceWeight span upper coordinate ∧ faceWeight span upper coordinate ≤ 1 := by
  have width := Arithmetic.sub_pos_direct proper
  cases upper
  · refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.2) width.le, ?_⟩
    apply (Field.div_le_iff_pos width).mpr
    rw [Fraction.Field.one_mul]
    exact Arithmetic.sub_le_sub_left_direct inside.1 _
  · refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.1) width.le, ?_⟩
    apply (Field.div_le_iff_pos width).mpr
    rw [Fraction.Field.one_mul]
    exact Arithmetic.sub_le_sub_right_direct inside.2 _

/-- The actual selected and opposite faces have their two exact interpolation weights. -/
private theorem faceWeight_endpoints (axis : Axis) (box : Box) (upper : Bool)
    (proper : (axisSpan axis box).lower < (axisSpan axis box).upper) :
    faceWeight (axisSpan axis box) upper (faceCoordinate axis box upper) = 1 ∧
      faceWeight (axisSpan axis box) upper (faceCoordinate axis box (!upper)) = 0 := by
  let span := axisSpan axis box
  have width := Arithmetic.sub_pos_direct proper
  have unity : (span.upper - span.lower) / (span.upper - span.lower) = 1 :=
    Fraction.Field.mul_right_cancel_of_ne width.ne'
      ((Fraction.Field.div_mul_cancel_of_ne _ _ width.ne').trans (Fraction.Field.one_mul _).symm)
  cases upper
  · exact ⟨unity, show (span.upper - span.upper) / (span.upper - span.lower) = 0 by
      rw [show span.upper - span.upper = 0 by ring1, Fraction.Field.zero_div_direct]⟩
  · exact ⟨unity, show (span.lower - span.lower) / (span.upper - span.lower) = 0 by
      rw [show span.lower - span.lower = 0 by ring1, Fraction.Field.zero_div_direct]⟩

include observed in
/-- The actual rectangular coordinates transverse to the selected side have a nonzero span. -/
private theorem properAxis (axis : Axis) :
    (axisSpan axis cell.sample.box).lower < (axisSpan axis cell.sample.box).upper := by
  cases axis
  · exact observed.turn.proper.1
  · exact observed.turn.proper.2

/-- The interpolation weight at a retained rational time diminishes away from the selected original face. -/
private def weight (axis : Axis) (time coordinate : Rational) : Rational :=
  time * faceWeight (axisSpan axis.other cell.sample.box) (observed.turn.sideUpper axis) coordinate

/-- The interior interpolation keeps its weight between zero and one. -/
private theorem weight_inside (axis : Axis) {time coordinate : Rational} (clock : 0 ≤ time ∧ time ≤ 1)
    (inside : (axisSpan axis.other cell.sample.box).Contains coordinate) :
    0 ≤ observed.weight axis time coordinate ∧ observed.weight axis time coordinate ≤ 1 := by
  have bounds := faceWeight_inside _ (observed.turn.sideUpper axis) (observed.properAxis axis.other) inside
  exact ⟨Arithmetic.mul_nonneg_direct clock.1 bounds.1,
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 clock.1).trans
      ((Fraction.Field.mul_one_direct time).trans_le clock.2)⟩

/-- The actual turn leaf map first moves horizontally, then vertically, within their retained root bands.

The varying coordinate is transformed by the port's supported lift. The
fixed transverse coordinate supplies the interpolation weight. Both
opposite faces therefore have weight zero in their corresponding step.
-/
public def liftPoint (steps : Nat) (time : Rational) (point : Canonical) : Canonical :=
  let x := (observed.sidePort .x).liftAt steps (observed.weight .x time point.im) point.re
  let y := (observed.sidePort .y).liftAt steps (observed.weight .y time x) point.im
  ⟨x, y⟩

/-- Reverse both coordinate operations in their reverse order at the same original time. -/
public def liftPointBack (steps : Nat) (time : Rational) (point : Canonical) : Canonical :=
  let y := (observed.sidePort .y).liftBackAt steps (observed.weight .y time point.re) point.im
  let x := (observed.sidePort .x).liftBackAt steps (observed.weight .x time y) point.re
  ⟨x, y⟩

namespace Lift

variable {observed} (saved : Lift observed)
include saved

/-- The forward leaf lift keeps both coordinates inside their original rectangular intervals. -/
public theorem point_inside (steps : Nat) {time : Rational} (clock : 0 ≤ time ∧ time ≤ 1)
    {point : Canonical} (inside : cell.sample.box.Contains point) :
    cell.sample.box.Contains (observed.liftPoint steps time point) := by
  let x := (observed.sidePort .x).liftAt steps (observed.weight .x time point.im) point.re
  have boundX : (axisSpan .x cell.sample.box).Contains x :=
    ((observed.sidePort .x).liftAt_inside steps saved.horizontal.2
      (observed.weight_inside .x clock inside.2.2) saved.horizontal.1.refines ⟨inside.1, inside.2.1⟩).1
  have boundY := ((observed.sidePort .y).liftAt_inside steps saved.vertical.2
    (observed.weight_inside .y clock boundX) saved.vertical.1.refines inside.2.2).1
  exact ⟨boundX.1, boundX.2, boundY.1, boundY.2⟩

/-- The reverse lift also keeps the same actual original rectangle. -/
public theorem pointBack_inside (steps : Nat) {time : Rational} (clock : 0 ≤ time ∧ time ≤ 1)
    {point : Canonical} (inside : cell.sample.box.Contains point) :
    cell.sample.box.Contains (observed.liftPointBack steps time point) := by
  let y := (observed.sidePort .y).liftBackAt steps (observed.weight .y time point.re) point.im
  have boundY : (axisSpan .y cell.sample.box).Contains y :=
    ((observed.sidePort .y).liftAt_inside steps saved.vertical.2
      (observed.weight_inside .y clock ⟨inside.1, inside.2.1⟩) saved.vertical.1.refines inside.2.2).2
  have boundX := ((observed.sidePort .x).liftAt_inside steps saved.horizontal.2
    (observed.weight_inside .x clock boundY) saved.horizontal.1.refines ⟨inside.1, inside.2.1⟩).2
  exact ⟨boundX.1, boundX.2, boundY.1, boundY.2⟩

/-- The two leaf maps are inverse on the original rectangle at each retained rational time. -/
public theorem point_inverse (steps : Nat) {time : Rational} (clock : 0 ≤ time ∧ time ≤ 1)
    {point : Canonical} (inside : cell.sample.box.Contains point) :
    observed.liftPointBack steps time (observed.liftPoint steps time point) = point ∧
      observed.liftPoint steps time (observed.liftPointBack steps time point) = point := by
  let x := (observed.liftPoint steps time point).re
  let y := (observed.liftPointBack steps time point).im
  have first := saved.point_inside steps clock inside
  have last := saved.pointBack_inside steps clock inside
  have forwardX := ((observed.sidePort .x).liftAt_inverse steps saved.horizontal.2
    (observed.weight_inside .x clock inside.2.2) point.re).1
  have forwardY := ((observed.sidePort .y).liftAt_inverse steps saved.vertical.2
    (observed.weight_inside .y clock ⟨first.1, first.2.1⟩) point.im).1
  have reverseY := ((observed.sidePort .y).liftAt_inverse steps saved.vertical.2
    (observed.weight_inside .y clock ⟨inside.1, inside.2.1⟩) point.im).2
  have reverseX := ((observed.sidePort .x).liftAt_inverse steps saved.horizontal.2
    (observed.weight_inside .x clock last.2.2) point.re).2
  constructor
  · apply Basic.ext
    · change (observed.sidePort .x).liftBackAt steps
        (observed.weight .x time ((observed.sidePort .y).liftBackAt steps (observed.weight .y time x)
          ((observed.sidePort .y).liftAt steps (observed.weight .y time x) point.im))) x = point.re
      rw [forwardY]
      exact forwardX
    · exact forwardY
  · apply Basic.ext
    · exact reverseX
    · change (observed.sidePort .y).liftAt steps
        (observed.weight .y time ((observed.sidePort .x).liftAt steps (observed.weight .x time y)
          ((observed.sidePort .x).liftBackAt steps (observed.weight .x time y) point.re))) y = point.im
      rw [reverseX]
      exact reverseY

/-- The leaf interpolation starts at the identity on its whole original rectangle. -/
public theorem point_zero (steps : Nat) (point : Canonical) : observed.liftPoint steps 0 point = point := by
  have zero (axis : Axis) (coordinate : Rational) : observed.weight axis 0 coordinate = 0 := by
    unfold weight
    ring1
  unfold liftPoint
  dsimp only
  rw [zero, (observed.sidePort .x).liftAt_zero steps saved.horizontal.2,
    zero, (observed.sidePort .y).liftAt_zero steps saved.vertical.2]

/-- The side band occupies neither of the two original perpendicular walls. -/
private theorem clear_wall (axis : Axis) (upper : Bool) :
    ¬ (observed.sidePort axis).bracket.interval.Contains (faceCoordinate axis cell.sample.box upper) := by
  have placed : (axisSpan axis cell.sample.box).lower < (observed.sidePort axis).bracket.interval.lower ∧
      (observed.sidePort axis).bracket.interval.upper < (axisSpan axis cell.sample.box).upper := by
    cases axis
    · exact saved.horizontal.1
    · exact saved.vertical.1
  cases upper
  · exact fun inside => placed.1.2 inside.1
  · exact fun inside => placed.2.2 inside.2

omit saved in
/-- The blended weight restricts to the same time on the actual crossed face and zero on its opposite. -/
private theorem weight_face (axis : Axis) (crossed : Bool) (time : Rational) :
    let upper := if crossed then observed.turn.sideUpper axis else !observed.turn.sideUpper axis
    observed.weight axis time (faceCoordinate axis.other cell.sample.box upper) = if crossed then time else 0 := by
  have ends := faceWeight_endpoints axis.other cell.sample.box (observed.turn.sideUpper axis)
    (observed.properAxis axis.other)
  unfold weight
  cases crossed
  · change time * faceWeight _ _ (faceCoordinate _ _ (!observed.turn.sideUpper axis)) = 0
    rw [ends.2, Fraction.Field.mul_zero_direct]
  · change time * faceWeight _ _ (faceCoordinate _ _ (observed.turn.sideUpper axis)) = time
    rw [ends.1, Fraction.Field.mul_one_direct]

/-- The whole leaf lift restricts to the original supported side lift on each crossed face and fixes its opposite.

The parameter is the original physical pivot along the selected face.
The formula holds at the same rational time used throughout the leaf.
-/
public theorem point_side (axis : Axis) (crossed : Bool) (steps : Nat) (time pivot : Rational) :
    let upper := if crossed then observed.turn.sideUpper axis else !observed.turn.sideUpper axis
    let fixed := faceCoordinate axis.other cell.sample.box upper
    observed.liftPoint steps time (fiberPoint axis fixed pivot) =
      fiberPoint axis fixed (if crossed then (observed.sidePort axis).liftAt steps time pivot else pivot) := by
  cases axis
  · let level := if crossed then observed.turn.sideUpper .x else !observed.turn.sideUpper .x
    let fixed := faceCoordinate .y cell.sample.box level
    have wall (amount : Rational) :
        (observed.sidePort .y).liftAt steps amount fixed = fixed :=
      (observed.sidePort .y).liftAt_fixed steps amount (saved.clear_wall .y level)
    have weight : observed.weight .x time fixed = (if crossed then time else 0) :=
      weight_face (observed := observed) .x crossed time
    change (⟨(observed.sidePort .x).liftAt steps (observed.weight .x time fixed) pivot,
      (observed.sidePort .y).liftAt steps
        (observed.weight .y time ((observed.sidePort .x).liftAt steps (observed.weight .x time fixed) pivot))
        fixed⟩ : Canonical) = ⟨_, fixed⟩
    rw [wall, weight]
    cases crossed
    · exact congrArg (fun parameter => (⟨parameter, fixed⟩ : Canonical))
        ((observed.sidePort .x).liftAt_zero steps saved.horizontal.2 pivot)
    · rfl
  · let level := if crossed then observed.turn.sideUpper .y else !observed.turn.sideUpper .y
    let fixed := faceCoordinate .x cell.sample.box level
    have wall (amount : Rational) :
        (observed.sidePort .x).liftAt steps amount fixed = fixed :=
      (observed.sidePort .x).liftAt_fixed steps amount (saved.clear_wall .x level)
    have weight : observed.weight .y time fixed = (if crossed then time else 0) :=
      weight_face (observed := observed) .y crossed time
    let x := (observed.sidePort .x).liftAt steps (observed.weight .x time pivot) fixed
    change (⟨x, (observed.sidePort .y).liftAt steps (observed.weight .y time x) pivot⟩ : Canonical) = ⟨fixed, _⟩
    dsimp only [x]
    rw [wall, weight]
    cases crossed
    · exact congrArg (fun parameter => (⟨fixed, parameter⟩ : Canonical))
        ((observed.sidePort .y).liftAt_zero steps saved.vertical.2 pivot)
    · rfl

/-- The original directed port has the same supported side map at every interpolation fraction. -/
public theorem point_on_port (exit : Bool) (steps : Nat) (time pivot : Rational) :
    let port := (ContactPiece.turn observed).port exit
    observed.liftPoint steps time (port.point pivot) = port.point (port.liftAt steps time pivot) := by
  let axis := if exit then observed.turn.exitAxis else observed.turn.entryAxis
  have same : observed.sidePort axis = (ContactPiece.turn observed).port exit := observed.sidePort_eq exit
  dsimp only
  rw [← same]
  have axial := saved.point_side axis true steps time pivot
  dsimp only at axial
  generalize axis = chosen at axial ⊢
  cases chosen <;> exact axial

/-- At full time each crossed face uses exactly the seam-compatible lift of its original port. -/
public theorem point_crossed_side (axis : Axis) (steps : Nat) (pivot : Rational) :
    let port := observed.sidePort axis
    observed.liftPoint steps 1 (port.point pivot) = port.point (port.lift steps pivot) := by
  have readback := saved.point_side axis true steps 1 pivot
  have full := (observed.sidePort axis).liftAt_one steps pivot
  cases axis
  · exact readback.trans (congrArg (observed.sidePort .x).point full)
  · exact readback.trans (congrArg (observed.sidePort .y).point full)

/-- The actual admitted directed polygon endpoint is carried to its refined original side representative. -/
public theorem point_port (exit : Bool) (steps : Nat) :
    let port := (ContactPiece.turn observed).port exit
    observed.liftPoint steps 1 port.tag = port.refinedTag steps := by
  let axis := if exit then observed.turn.exitAxis else observed.turn.entryAxis
  let port := observed.sidePort axis
  have largest : port.bracket.interval.lower < port.bracket.interval.upper := by
    have admitted : observed.BandReady axis := by
      unfold axis
      generalize (if exit then observed.turn.exitAxis else observed.turn.entryAxis) = chosen
      cases chosen
      · exact saved.horizontal
      · exact saved.vertical
    exact admitted.2
  have onPort : observed.liftPoint steps 1 port.tag = port.refinedTag steps := by
    have actual := saved.point_crossed_side axis steps (Interval.Bisection.midpoint port.bracket.interval)
    exact actual.trans (port.lift_tag steps largest)
  have same : port = (ContactPiece.turn observed).port exit := observed.sidePort_eq exit
  dsimp only
  rw [← same]
  exact onPort

end Lift

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn.AtDepth
