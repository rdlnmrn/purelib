module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Boundary
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Square
public import Purelib.Curves.Legendre.Paths.SafePath.Connection
import Purelib.Data.Rat.Fraction.Field

/-! # Actual signed rectangle boundaries on the original ordered grid -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Orientation

open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Vector (zipWith)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners
open Purelib.LinearAlgebra.Gaussian

variable (orientation : Orientation) (box : Box)

/-- The actual original box corner from which the signed traversal starts. -/
@[expose] def start : Canonical :=
  gaussian (first orientation.reverseReal box.xLower box.xUpper)
    (first orientation.reverseImaginary box.yLower box.yUpper)

/-- The actual opposite original corner at which the signed traversal ends. -/
@[expose] def finish : Canonical :=
  gaussian (last orientation.reverseReal box.xLower box.xUpper)
    (last orientation.reverseImaginary box.yLower box.yUpper)

/-- The retained original corner between the two signed axes of a boundary order. -/
@[expose] def junction (horizontalFirst : Bool) : Canonical :=
  if horizontalFirst then gaussian (last orientation.reverseReal box.xLower box.xUpper)
    (first orientation.reverseImaginary box.yLower box.yUpper)
  else gaussian (first orientation.reverseReal box.xLower box.xUpper)
    (last orientation.reverseImaginary box.yLower box.yUpper)

/-- The first corner of the displayed signed boundary axis. -/
@[expose] def boundaryStart (horizontalFirst trailing : Bool) : Canonical :=
  if trailing then orientation.junction box horizontalFirst else orientation.start box

/-- The last corner of the displayed signed boundary axis. -/
@[expose] def boundaryFinish (horizontalFirst trailing : Bool) : Canonical :=
  if trailing then orientation.finish box else orientation.junction box horizontalFirst

/-- The actual signed axis between the corresponding original box corners. -/
@[expose] def boundaryAxis : (horizontalFirst trailing : Bool) →
    AxisSegment (orientation.boundaryStart box horizontalFirst trailing)
      (orientation.boundaryFinish box horizontalFirst trailing)
  | false, false => .vertical (first orientation.reverseReal box.xLower box.xUpper)
      (first orientation.reverseImaginary box.yLower box.yUpper)
      (last orientation.reverseImaginary box.yLower box.yUpper)
  | false, true => .horizontal (first orientation.reverseReal box.xLower box.xUpper)
      (last orientation.reverseReal box.xLower box.xUpper) (last orientation.reverseImaginary box.yLower box.yUpper)
  | true, false => .horizontal (first orientation.reverseReal box.xLower box.xUpper)
      (last orientation.reverseReal box.xLower box.xUpper) (first orientation.reverseImaginary box.yLower box.yUpper)
  | true, true => .vertical (last orientation.reverseReal box.xLower box.xUpper)
      (first orientation.reverseImaginary box.yLower box.yUpper)
      (last orientation.reverseImaginary box.yLower box.yUpper)

/-- The original starting corner of the increasing route gives the first signed corner. -/
private theorem start_read : orientation.onPoint box (lowerLeft box) = orientation.start box :=
  Basic.ext (onCoordinate_lower _ _ _) (onCoordinate_lower _ _ _)

/-- The original finishing corner of the increasing route gives the last signed corner. -/
private theorem finish_read : orientation.onPoint box (upperRight box) = orientation.finish box :=
  Basic.ext (onCoordinate_upper _ _ _) (onCoordinate_upper _ _ _)

/-- The corresponding increasing and signed orders use the same retained junction position. -/
private theorem junction_read (horizontalFirst : Bool) :
    orientation.onPoint box (boundaryJunction box horizontalFirst) = orientation.junction box horizontalFirst := by
  cases horizontalFirst
  · exact Basic.ext (onCoordinate_lower _ _ _) (onCoordinate_upper _ _ _)
  · exact Basic.ext (onCoordinate_upper _ _ _) (onCoordinate_lower _ _ _)

/-- The starting point of the symmetric signed axis is the corresponding original indexed corner. -/
private theorem boundaryStart_read (horizontalFirst trailing : Bool) :
    orientation.onPoint box (Rectangle.boundaryStart box horizontalFirst trailing) =
      orientation.boundaryStart box horizontalFirst trailing := by
  cases trailing
  · exact orientation.start_read box
  · exact orientation.junction_read box horizontalFirst

/-- The finishing point of the symmetric signed axis is the corresponding original indexed corner. -/
private theorem boundaryFinish_read (horizontalFirst trailing : Bool) :
    orientation.onPoint box (Rectangle.boundaryFinish box horizontalFirst trailing) =
      orientation.boundaryFinish box horizontalFirst trailing := by
  cases trailing
  · exact orientation.junction_read box horizontalFirst
  · exact orientation.finish_read box

/-- Each boundary visit is the actual signed ordinary axis at the original rational fraction. -/
theorem boundaryPoint_eq {count : Nat} (positive : 0 < count) (horizontalFirst trailing : Bool)
    (index : Fin (count + 1)) :
    orientation.point box (boundaryRoute count horizontalFirst) (boundaryVisit trailing index) =
      (orientation.boundaryAxis box horizontalFirst trailing).pointAt
        ((index.val : Rational) / (count : Rational)) := by
  let fraction := (index.val : Rational) / (count : Rational)
  let axis := Rectangle.boundaryAxis box horizontalFirst trailing
  have source := orientation.boundaryStart_read box horizontalFirst trailing
  have target := orientation.boundaryFinish_read box horizontalFirst trailing
  unfold point
  rw [Rectangle.boundaryPoint_eq box positive horizontalFirst trailing]
  apply Basic.ext
  · rw [pointAt_re]
    change onCoordinate orientation.reverseReal box.xLower box.xUpper (axis.pointAt fraction).re =
      (orientation.boundaryStart box horizontalFirst trailing).re +
        ((orientation.boundaryFinish box horizontalFirst trailing).re -
          (orientation.boundaryStart box horizontalFirst trailing).re) * fraction
    rw [pointAt_re, onCoordinate_interpolate, ← congrArg (·.re) source, ← congrArg (·.re) target]
    rfl
  · rw [pointAt_im]
    change onCoordinate orientation.reverseImaginary box.yLower box.yUpper (axis.pointAt fraction).im =
      (orientation.boundaryStart box horizontalFirst trailing).im +
        ((orientation.boundaryFinish box horizontalFirst trailing).im -
          (orientation.boundaryStart box horizontalFirst trailing).im) * fraction
    rw [pointAt_im, onCoordinate_interpolate, ← congrArg (·.im) source, ← congrArg (·.im) target]
    rfl

/-- Each signed boundary direction is the exact difference of its original corner endpoints. -/
theorem boundaryDirection_eq {count : Nat} (positive : 0 < count)
    (horizontalFirst trailing : Bool) (index : Fin count) :
    (orientation.stepData box (boundaryRoute count horizontalFirst) (boundaryStep trailing index)).2 =
      orientation.boundaryFinish box horizontalFirst trailing -
        orientation.boundaryStart box horizontalFirst trailing :=
  (congrArg orientation.onVector (Rectangle.boundaryDirection_eq box positive horizontalFirst trailing index)).trans
    ((orientation.onVector_sub box _ _).trans (congrArg₂ (· - ·)
      (orientation.boundaryFinish_read box horizontalFirst trailing)
      (orientation.boundaryStart_read box horizontalFirst trailing)))

/-- The matched coefficient sample is exactly the original signed ordinary-axis coefficient. -/
private theorem boundaryCoefficient_eq {count : Nat} (positive : 0 < count)
    (horizontalFirst trailing : Bool) (index : Fin count) :
    orientation.coefficients box (boundaryRoute count horizontalFirst) (boundaryStep trailing index).val =
      (orientation.boundaryAxis box horizontalFirst trailing).connectionCoefficients count index.val := by
  rw [orientation.coefficients_at, boundaryStep_start,
    orientation.boundaryPoint_eq box positive horizontalFirst trailing,
    orientation.boundaryDirection_eq box positive horizontalFirst trailing]
  rfl

/-- Both original endpoints of a signed boundary axis belong to the original box. -/
private theorem boundaryEndpoints_inside (horizontalFirst trailing : Bool) :
    box.Contains (orientation.boundaryStart box horizontalFirst trailing) ∧
      box.Contains (orientation.boundaryFinish box horizontalFirst trailing) :=
  ⟨orientation.boundaryStart_read box horizontalFirst trailing ▸
      orientation.onPoint_inside box (by cases horizontalFirst <;> cases trailing
                                         · exact sideStart_inside box 0
                                         · exact sideStart_inside box 3
                                         · exact sideStart_inside box 0
                                         · exact sideStart_inside box 1),
    orientation.boundaryFinish_read box horizontalFirst trailing ▸
      orientation.onPoint_inside box (by cases horizontalFirst <;> cases trailing
                                         · exact sideStart_inside box 3
                                         · exact sideStart_inside box 2
                                         · exact sideStart_inside box 1
                                         · exact sideStart_inside box 2)⟩

/-- An actual unit-interval reading of either signed boundary axis lies in its original box. -/
theorem boundaryAxis_inside (horizontalFirst trailing : Bool) (time : Rational)
    (nonnegative : 0 ≤ time) (atMostOne : time ≤ 1) :
    box.Contains ((orientation.boundaryAxis box horizontalFirst trailing).pointAt time) :=
  let endpoints := orientation.boundaryEndpoints_inside box horizontalFirst trailing
  axis_inside (orientation.boundaryAxis box horizontalFirst trailing) endpoints.1 endpoints.2
    time nonnegative atMostOne

/-- The two signed ordinary axes use the original two box clearances throughout their unit intervals. -/
def boundaryAxisSafe (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)
    (horizontalFirst trailing : Bool) : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst trailing) :=
  let endpoints := orientation.boundaryEndpoints_inside box horizontalFirst trailing
  axisSafe zero one (orientation.boundaryAxis box horizontalFirst trailing) endpoints.1 endpoints.2

/-- The actual signed ordinary path consists of the retained two directed boundary axes in their original order. -/
@[expose] def boundaryPath (horizontalFirst : Bool)
    (leading : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst false))
    (trailing : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst true)) :
    SafePath (orientation.start box) (orientation.finish box) :=
  .cons (orientation.boundaryAxis box horizontalFirst false) leading
    (.cons (orientation.boundaryAxis box horizontalFirst true) trailing (.nil (orientation.finish box)))

/-- The two actual signed boundary Euler endpoints execute the same original ordinary axes on their matched count. -/
theorem boundaryEndpoint_eq_axisTraces {count : Nat} (positive : 0 < count)
    (horizontalFirst : Bool) (initial : Vec Canonical 2) :
    orientation.endpoint box (boundaryRoute count horizontalFirst) initial =
      Euler.trace ((orientation.boundaryAxis box horizontalFirst true).connectionCoefficients count)
        (fun _ => 1 / (count : Rational))
        (Euler.trace ((orientation.boundaryAxis box horizontalFirst false).connectionCoefficients count)
          (fun _ => 1 / (count : Rational)) initial count) count := by
  let progress := boundaryRoute count horizontalFirst
  have width_eq : width count = 1 / (count : Rational) :=
    ((Field.div_eq_mul_inv_direct 1 _).trans (Field.one_mul _)).symm
  rw [orientation.endpoint_eq_trace]
  exact boundaryTrace_eq (orientation.coefficients box progress) (widths box progress)
    (fun trailing => (orientation.boundaryAxis box horizontalFirst trailing).connectionCoefficients count) initial
    (orientation.boundaryCoefficient_eq box positive horizontalFirst)
    (fun index before => (widths_square box count progress index before).trans width_eq)

/-- Matched original ordinary axis caches read back the actual signed grid endpoint, in their literal order. -/
theorem boundaryEndpoint_eq_preparations {count firstRefinement lastRefinement : Nat}
    (positive : 0 < count) (horizontalFirst : Bool) (initial : Vec Canonical 2)
    {leadingSafe : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst false)}
    {trailingSafe : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst true)}
    (leading : leadingSafe.ConnectionPreparation firstRefinement initial)
    (trailing : trailingSafe.ConnectionPreparation lastRefinement leading.value)
    (firstCount : leading.count = count) (lastCount : trailing.count = count) :
    orientation.endpoint box (boundaryRoute count horizontalFirst) initial = trailing.value := by
  rw [orientation.boundaryEndpoint_eq_axisTraces box positive horizontalFirst initial, trailing.value_eq, lastCount,
    leading.value_eq, firstCount]

/-- Read the literal ordinary whole-path factory endpoint when its two retained axis counts match the signed grid. -/
theorem boundaryEndpoint_eq_ordinaryPath {count refinement : Nat} (horizontalFirst : Bool)
    {leadingSafe : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst false)}
    {trailingSafe : AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst true)}
    {positive : 0 < refinement} {initial : Vec Canonical 2}
    (ordinary : (orientation.boundaryPath box horizontalFirst leadingSafe trailingSafe).ConnectionPreparation
      refinement positive initial)
    (firstCount : ordinary.head.count = count) (lastCount : ordinary.tail.head.count = count) :
    orientation.endpoint box (boundaryRoute count horizontalFirst) initial = ordinary.value :=
  (orientation.boundaryEndpoint_eq_preparations box (firstCount ▸ ordinary.head.count_positive) horizontalFirst initial
    ordinary.head ordinary.tail.head firstCount lastCount).trans
    ((ConnectionPreparation.cons_value ordinary).trans
      ((ConnectionPreparation.cons_value ordinary.tail).trans
        (ConnectionPreparation.nil_value ordinary.tail.tail))).symm

/-- The two actual signed boundary preparations obey the square-grid bound at their matched count.

Each order retains its own original leading and trailing ordinary axes.
Both trailing axes consume their own leading endpoints. The two box
margins pay the signed sweep, and all four retained fine counts read
its original grid.
-/
theorem boundaryPreparations_difference_le (zero : Box.OutsideSide.Prepared box 0)
    (one : Box.OutsideSide.Prepared box 1) (refinement : Nat) (positive : 0 < refinement)
    {safe : (horizontalFirst trailing : Bool) →
      AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst trailing)}
    {horizontalLeadingRefinement horizontalTrailingRefinement
      verticalLeadingRefinement verticalTrailingRefinement : Nat} (initial : Vec Canonical 2)
    (horizontalLeading : (safe true false).ConnectionPreparation horizontalLeadingRefinement initial)
    (horizontalTrailing : (safe true true).ConnectionPreparation horizontalTrailingRefinement horizontalLeading.value)
    (verticalLeading : (safe false false).ConnectionPreparation verticalLeadingRefinement initial)
    (verticalTrailing : (safe false true).ConnectionPreparation verticalTrailingRefinement verticalLeading.value) :
    let count := refinedCount zero one refinement
    horizontalLeading.count = count → horizontalTrailing.count = count →
      verticalLeading.count = count → verticalTrailing.count = count →
      Norm.vector (zipWith (· - ·) horizontalTrailing.value verticalTrailing.value) ≤
        endpointAllowance zero one initial * width count ^ 2 := by
  intro count horizontalLeadingCount horizontalTrailingCount verticalLeadingCount verticalTrailingCount
  have countPositive : 0 < count := refinedCount_positive zero one positive
  have horizontal := orientation.boundaryEndpoint_eq_preparations box countPositive true initial
    horizontalLeading horizontalTrailing horizontalLeadingCount horizontalTrailingCount
  have vertical := orientation.boundaryEndpoint_eq_preparations box countPositive false initial
    verticalLeading verticalTrailing verticalLeadingCount verticalTrailingCount
  have paid := Orientation.boundary_difference_le zero one orientation refinement positive initial
  change Norm.vector (zipWith (· - ·) (orientation.endpoint box (boundaryRoute count true) initial)
    (orientation.endpoint box (boundaryRoute count false) initial)) ≤
      endpointAllowance zero one initial * width count ^ 2 at paid
  rw [horizontal, vertical] at paid
  exact paid

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Orientation

end
