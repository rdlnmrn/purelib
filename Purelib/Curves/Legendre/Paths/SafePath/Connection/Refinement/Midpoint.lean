module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection
public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Subdivision

/-! # Midpoint subdivision on the ordered Legendre connection path

Each original segment contributes its two actual midpoint restrictions in
order. A matched pair of grid counts transfers the original axis endpoint
equality through the whole retained path.
-/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Replace each original safe axis by its two actual midpoint restrictions in order. -/
@[expose] def subdivideMidpoints : {start finish : Canonical} →
    SafePath start finish → SafePath start finish
  | _, _, .nil point => .nil point
  | _, _, .cons segment safe rest =>
      .cons segment.firstHalf safe.firstHalf
        (.cons segment.secondHalf safe.secondHalf (subdivideMidpoints rest))

/-- Subdividing a path concatenation preserves the order of both original subpaths. -/
theorem subdivideMidpoints_append {start middle finish : Canonical}
    (first : SafePath start middle) (last : SafePath middle finish) :
    (first.append last).subdivideMidpoints = first.subdivideMidpoints.append last.subdivideMidpoints := by
  induction first with
  | nil _ => rfl
  | cons segment safe _ prior =>
    exact congrArg (fun rest => SafePath.cons segment.firstHalf safe.firstHalf
      (.cons segment.secondHalf safe.secondHalf rest)) (prior last)

namespace ConnectionPreparation

variable {refinement refined : Nat} {positive : 0 < refinement} {refinedPositive : 0 < refined}

/-- Match the actual Euler grids of the original path and its midpoint subdivision.

For each original segment the parent has twice the number of steps of the
first child, and the second child uses that same child count. The relation
reads the two retained cache spines in path order and admits stationary axes.
-/
@[expose] def MidpointGrids : {start finish : Canonical} → {path : SafePath start finish} →
    {initial firstChildInitial : Vec Canonical 2} →
    path.ConnectionPreparation refinement positive initial →
    path.subdivideMidpoints.ConnectionPreparation refined refinedPositive firstChildInitial → Prop
  | _, _, .nil _, _, _, _, _ => True
  | _, _, .cons _ _ rest, _, _, original, children =>
      original.head.count = children.head.count * 2 ∧
        children.tail.head.count = children.head.count ∧
        MidpointGrids (path := rest) original.tail children.tail.tail

/-- Read the actual endpoint of every axis in its original order. -/
def axisEndpoints : {start finish : Canonical} → {path : SafePath start finish} →
    {initial : Vec Canonical 2} → path.ConnectionPreparation refinement positive initial →
    List (Vec Canonical 2)
  | _, _, .nil _, _, _ => []
  | _, _, .cons _ _ rest, _, prepared =>
      prepared.head.value :: axisEndpoints (path := rest) prepared.tail

/-- Read the original axis endpoints from the actual second children in order. -/
def midpointEndpoints : {start finish : Canonical} → {path : SafePath start finish} →
    {initial : Vec Canonical 2} →
    path.subdivideMidpoints.ConnectionPreparation refined refinedPositive initial → List (Vec Canonical 2)
  | _, _, .nil _, _, _ => []
  | _, _, .cons _ _ rest, _, children =>
      children.tail.head.value :: midpointEndpoints (path := rest) children.tail.tail

variable {start finish : Canonical} {path : SafePath start finish}
    {initial firstChildInitial : Vec Canonical 2}

/-- Matching the retained midpoint grids identifies every original endpoint of both executions.

The original and subdivided paths keep their own preparations. At each
seam, the two restricted children consume the first actual child endpoint.
The original midpoint law identifies the final child value with the original
axis value before the proof continues through both saved tails.
-/
theorem midpoint_values_eq
    (original : path.ConnectionPreparation refinement positive initial)
    (children : path.subdivideMidpoints.ConnectionPreparation refined refinedPositive firstChildInitial)
    (sameInitial : initial = firstChildInitial) (grids : MidpointGrids original children) :
    original.axisEndpoints = midpointEndpoints (path := path) children ∧ original.value = children.value := by
  induction path generalizing initial firstChildInitial with
  | nil point =>
    exact ⟨rfl, (nil_value original).trans (sameInitial.trans (nil_value children).symm)⟩
  | cons segment safe remaining prior =>
    cases sameInitial
    have counts : original.head.count = children.head.count * 2 ∧
        children.tail.head.count = children.head.count ∧
        MidpointGrids original.tail children.tail.tail := grids
    have reached := original.head.midpoint_value_eq children.head children.tail.head counts.1 counts.2.1
    have remainingValues := prior original.tail children.tail.tail reached counts.2.2
    exact ⟨congrArg₂ List.cons reached remainingValues.1, remainingValues.2⟩

end ConnectionPreparation
end Purelib.Curves.Legendre.Paths.SafePath

end
