module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace.Refinement
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Clearance
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Residual
public import Purelib.Geometry.Rational.Polygon.Chain.Edges
public import Batteries.Data.List.Basic
import Purelib.RootIsolation.Power.Frame.Preparation.Segment
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.Geometry.Rational.Box.Segment

open Purelib.RootIsolation.Power.Frame.Preparation

/-! Retained power-root traces supply finite rational lift samples without
another preparation or continuation. One structural traversal retains the
actual terminal fibre, selected label, root centres and synchronized source
parameters. A stored lift reuses those same readings.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.Trace

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square.Centered.Affine (centeredSquare)
open Purelib.Polynomial
open Purelib.Riemann.Branches

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {start stop : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start stop}
  {budget : Budget segment degree}

/-- One actual sampled root edge approximates the affine radicand chord of its original parameter interval.

The relation retains both ordered edge owners. Every unit-interval point
uses the displayed positive power and the original segment's endpoint
polynomial values, with its same cached Newton residual budget.
-/
@[expose] def PowerResidual (budget : Budget segment degree)
    (rootEdge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (parameterEdge : ClearSheetContinuation.Subdivision.ParameterEdge) : Prop :=
  ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
    Gaussian.Norm.Basic.normSq
      ((Affine.line rootEdge.1 (rootEdge.2 - rootEdge.1) time) ^ degree.value -
        Affine.line (polynomial.eval (segment.pointAt parameterEdge.left.parameter))
          (polynomial.eval (segment.pointAt parameterEdge.right.parameter) -
            polynomial.eval (segment.pointAt parameterEdge.left.parameter)) time) ≤ 4096 * budget.residualBound

set_option genInjectivity false in
/-- Exact terminal fibre, selected label, root centres and parameters of one original finite trace.

The terminal fibre has the trace's original endpoint type. The root and
parameter words retain the same traversal positions and original labels.
-/
structure Readings {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) : Type 1 where
  /-- The actual terminal fibre at the trace endpoint. -/
  terminal : Fibre budget trace.endpoint
  /-- The selected terminal sheet label. -/
  finish : Fin degree.value
  /-- The ordered sampled root centres along the trace. -/
  vertices : List Gaussian.Basic.Canonical
  /-- The synchronized target endpoints along the trace. -/
  parameters : List ClearSheetContinuation.Subdivision.Endpoint

/-- Follow each original stored matching once and read the same retained target fibre's selected centre.

One recursive result retains the terminal fibre and label together with
both ordered sample words. The original target fibre is passed to its same
retained tail, and no frame or matching is reconstructed.
-/
@[expose] def follow {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first} :
    (trace : Trace budget first source) → Fin degree.value → Readings trace
  | .nil _ last, sheet => ⟨last, sheet, [], []⟩
  | .cons next nextFibre _ _ move remaining, sheet =>
      let nextSheet := move.targetIndex sheet
      let tail := follow remaining nextSheet
      ⟨tail.terminal, tail.finish, Budget.FibreAt.center nextFibre nextSheet :: tail.vertices,
        next :: tail.parameters⟩

/-- Following the original trace retains its same actual terminal fibre. -/
private theorem follow_fibre {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) (sheet : Fin degree.value) :
    (trace.follow sheet).terminal = trace.lastFibre := by
  induction trace generalizing sheet with
  | nil => rfl
  | cons next nextFibre ordered small move remaining ih => exact ih (move.targetIndex sheet)

/-- The retained final label is the original trace matching's action on that same starting label. -/
private theorem follow_finish {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) (sheet : Fin degree.value) :
    (trace.follow sheet).finish = trace.matching.forward sheet := by
  induction trace generalizing sheet with
  | nil => exact (Preparation.Budget.Trace.matching_nil _ _ sheet).symm
  | cons next nextFibre ordered small move remaining ih =>
      exact (ih (move.targetIndex sheet)).trans
        (Preparation.Budget.Trace.matching_cons next nextFibre ordered small move remaining sheet).symm

/-- Every original trace target parameter appears once at the same retained lift-sample position. -/
private theorem follow_parameters {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) (sheet : Fin degree.value) :
    (trace.follow sheet).parameters = trace.targets := by
  induction trace generalizing sheet with
  | nil => rfl
  | cons next nextFibre ordered small move remaining ih => exact congrArg (List.cons next) (ih (move.targetIndex sheet))

/-- One root-centre reading is retained for each original continuation node. -/
private theorem follow_length {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) (sheet : Fin degree.value) :
    (trace.follow sheet).vertices.length = trace.length := by
  induction trace generalizing sheet with
  | nil => rfl
  | cons next nextFibre ordered small move remaining ih => exact congrArg Nat.succ (ih (move.targetIndex sheet))

/-- The actual sampled polygon ends at the same retained terminal fibre and selected label. -/
private theorem follow_terminal {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) (sheet : Fin degree.value) :
    Polygon.Chain.terminal (Budget.FibreAt.center source sheet) (trace.follow sheet).vertices =
      Budget.FibreAt.center (trace.follow sheet).terminal (trace.follow sheet).finish := by
  induction trace generalizing sheet with
  | nil => rfl
  | cons next nextFibre ordered small move remaining ih => exact ih (move.targetIndex sheet)

/-- Every actual sample edge stays within three original preparation radii of its retained source centre.

Each edge follows its original stored move at its actual selected label.
The common segment budget supplies the same radius throughout the trace;
the numerical move bound is consumed without another comparison.
-/
private theorem follow_bound {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) (sheet : Fin degree.value)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Polygon.Chain.edges (Budget.FibreAt.center source sheet) (trace.follow sheet).vertices) :
    (centeredSquare edge.1 (3 * budget.radius)
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).Contains edge.2 := by
  induction trace generalizing sheet edge with
  | nil => nomatch member
  | cons next nextFibre ordered small move remaining ih =>
      rcases Membership.mem_cons.mp member with same | member
      · cases same
        exact Budget.FibreAt.move_centers_close _ nextFibre move sheet
      · exact ih (move.targetIndex sheet) edge member

/-- Every point of each original sampled edge pays the same retained root-coordinate quadrance floor. -/
private theorem follow_clearance {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) (sheet : Fin degree.value)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Polygon.Chain.edges (Budget.FibreAt.center source sheet) (trace.follow sheet).vertices)
    {time : Fraction.Rational} (timeInside : 0 ≤ time ∧ time ≤ 1) :
    budget.rootQuadranceFloor ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  induction trace generalizing sheet edge with
  | nil => nomatch member
  | @cons first fibre next nextFibre ordered small move remaining ih =>
      rcases Membership.mem_cons.mp member with same | member
      · cases same
        have sourceInside := (centeredSquare (Budget.FibreAt.center fibre sheet) (3 * budget.radius)
          (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).contains_center
        rewrite [Box.CenteredSquare.centeredSquare_center] at sourceInside
        exact Budget.FibreAt.near_center_normSq_lower fibre sheet
          (Box.contains_line sourceInside
            (Budget.FibreAt.move_centers_close fibre nextFibre move sheet) timeInside)
      · exact ih (move.targetIndex sheet) edge member

/-- The original joint traversal preserves the power-residual bound at every matching parameter position. -/
private theorem follow_residual {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) (sheet : Fin degree.value) :
    List.Forall₂ (PowerResidual budget)
      (Polygon.Chain.edges (Budget.FibreAt.center source sheet) (trace.follow sheet).vertices)
      trace.parameterEdges := by
  induction trace generalizing sheet with
  | nil => exact .nil
  | @cons first fibre next nextFibre ordered small move remaining ih =>
      exact .cons (fun time inside => FibreAt.move_power_residual fibre nextFibre move sheet inside)
        (ih (move.targetIndex sheet))

/-- Cached readings of the same original source fibre, trace and starting sheet.

The base point and complete joint traversal result are retained once.
Every later projection reads those same values, including the actual
terminal fibre, both sample words and original selected final label.
-/
@[expose] def Lift {first : ClearSheetContinuation.Subdivision.Endpoint} (source : Fibre budget first)
    (trace : Trace budget first source) (sheet : Fin degree.value) : Type 1 :=
  (base : Gaussian.Basic.Canonical) ×
    {readings : Readings trace // base = Budget.FibreAt.center source sheet ∧ readings = trace.follow sheet}

namespace Lift

/-- Cache one same-source rational lift by one structural traversal of the original retained trace. -/
def ofTrace {first : ClearSheetContinuation.Subdivision.Endpoint} (source : Fibre budget first)
    (trace : Trace budget first source) (sheet : Fin degree.value) : Lift source trace sheet :=
  let base := Budget.FibreAt.center source sheet
  let readings := trace.follow sheet
  ⟨base, readings, rfl, rfl⟩

variable {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
  {trace : Trace budget first source} {sheet : Fin degree.value}

/-- Read the same retained starting root centre without consulting the source frame again. -/
@[expose] def base (lifted : Lift source trace sheet) : Gaussian.Basic.Canonical := lifted.1

/-- Read the same retained actual terminal fibre without traversing the trace again. -/
@[expose] def terminal (lifted : Lift source trace sheet) : Fibre budget trace.endpoint := lifted.2.val.terminal

/-- Read the same cached original terminal label without composing the trace matching again. -/
@[expose] def finish (lifted : Lift source trace sheet) : Fin degree.value := lifted.2.val.finish

/-- Read the same cached ordered root-centre word without following the original matches again. -/
@[expose] def vertices (lifted : Lift source trace sheet) : List Gaussian.Basic.Canonical := lifted.2.val.vertices

/-- Read the same cached synchronized source-parameter word without traversing the original trace. -/
@[expose] def parameters (lifted : Lift source trace sheet) :
    List ClearSheetContinuation.Subdivision.Endpoint := lifted.2.val.parameters

/-- The stored starting point is its same original retained source-frame centre. -/
theorem base_eq (lifted : Lift source trace sheet) :
    lifted.base = Budget.FibreAt.center source sheet := lifted.2.property.1

/-- The complete stored channels are the same joint traversal result of the original trace and source label. -/
private theorem readings_eq (lifted : Lift source trace sheet) :
    ⟨lifted.terminal, lifted.finish, lifted.vertices, lifted.parameters⟩ = trace.follow sheet := lifted.2.property.2

/-- The stored terminal fibre is the actual original trace terminal, retaining its original endpoint type. -/
theorem terminal_eq (lifted : Lift source trace sheet) : lifted.terminal = trace.lastFibre :=
  (congrArg Readings.terminal lifted.readings_eq).trans (trace.follow_fibre sheet)

/-- The stored final label agrees with the same original matching on the same initial label. -/
theorem finish_eq (lifted : Lift source trace sheet) : lifted.finish = trace.matching.forward sheet :=
  (congrArg Readings.finish lifted.readings_eq).trans (trace.follow_finish sheet)

/-- The retained parameter word is the exact original trace target spine. -/
theorem parameters_eq (lifted : Lift source trace sheet) : lifted.parameters = trace.targets :=
  (congrArg Readings.parameters lifted.readings_eq).trans (trace.follow_parameters sheet)

/-- The stored root-centre word has exactly the same original continuation-node count. -/
theorem length (lifted : Lift source trace sheet) : lifted.vertices.length = trace.length :=
  (congrArg (fun readings => readings.vertices.length) lifted.readings_eq).trans (trace.follow_length sheet)

/-- The retained root and parameter channels have the same original ordered positions. -/
theorem synchronized (lifted : Lift source trace sheet) : lifted.vertices.length = lifted.parameters.length := by
  rewrite [lifted.length, lifted.parameters_eq]
  exact trace.length_eq_targets_length

/-- The original parameter word ends at the same trace's retained terminal coordinate. -/
private theorem targets_endpoint {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) :
    Polygon.Chain.terminal (segment.pointAt first.parameter)
      (trace.targets.map fun endpoint => segment.pointAt endpoint.parameter) =
        segment.pointAt trace.endpoint.parameter := by
  induction trace with
  | nil => rfl
  | cons next nextFibre ordered small move remaining ih => exact ih

/-- The cached synchronized base polygon ends at its original trace's retained terminal coordinate. -/
theorem parameter_endpoint (lifted : Lift source trace sheet) :
    Polygon.Chain.terminal (segment.pointAt first.parameter)
      (lifted.parameters.map fun endpoint => segment.pointAt endpoint.parameter) =
        segment.pointAt trace.endpoint.parameter := by
  rewrite [lifted.parameters_eq]
  exact targets_endpoint trace

/-- The stored polygon ends at its same cached terminal fibre and original retained final label. -/
theorem endpoint (lifted : Lift source trace sheet) :
    Polygon.Chain.terminal lifted.base lifted.vertices =
      Budget.FibreAt.center lifted.terminal lifted.finish := by
  rcases lifted with ⟨base, readings, sameBase, sameReadings⟩
  cases sameBase
  cases sameReadings
  exact trace.follow_terminal sheet

/-- Every edge of the same cached polygon satisfies its original three-radius move payment. -/
theorem bounded (lifted : Lift source trace sheet) (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Polygon.Chain.edges lifted.base lifted.vertices) :
    (centeredSquare edge.1 (3 * budget.radius)
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).Contains edge.2 := by
  rcases lifted with ⟨base, readings, sameBase, sameReadings⟩
  cases sameBase
  cases sameReadings
  exact trace.follow_bound sheet edge member

/-- Every point of every retained rational lift edge has the same positive coordinate quadrance floor.

The original source fibre and actual stored move control each edge's
whole affine segment. The bound retains the common original preparation
budget and requires no additional root refinement or nonvanishing witness.
-/
theorem edge_normSq_lower (lifted : Lift source trace sheet)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Polygon.Chain.edges lifted.base lifted.vertices)
    {time : Fraction.Rational} (timeInside : 0 ≤ time ∧ time ≤ 1) :
    budget.rootQuadranceFloor ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rcases lifted with ⟨base, readings, sameBase, sameReadings⟩
  cases sameBase
  cases sameReadings
  exact trace.follow_clearance sheet edge member timeInside

/-- Every cached root edge approximates its corresponding original parameter interval's radicand chord.

The ordered relation includes every original continuation position and
uses the same retained source fibre, selected move labels and parameter
pairs. The Newton residual and complete chord comparison are constructed
internally for the original sampled path.
-/
theorem power_residual (lifted : Lift source trace sheet) :
    List.Forall₂ (PowerResidual budget) (Polygon.Chain.edges lifted.base lifted.vertices) trace.parameterEdges := by
  rcases lifted with ⟨base, readings, sameBase, sameReadings⟩
  cases sameBase
  cases sameReadings
  exact trace.follow_residual sheet

end Lift

end Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.Trace
