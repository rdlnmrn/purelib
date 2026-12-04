module

public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Subdivision
public import Purelib.Curves.Legendre.Paths

/-! # Matched Euler grid allocation for an ordered safe Legendre path

Each original axis allocates its parent grid and both midpoint grids from
its own three coarse selections. Both executions retain their original
endpoints in order, with agreement at each original axis junction.
-/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The ordered paired execution of a path and its midpoint axes on internally matched grids.

Each original axis retains its complete three-cache subdivision. The tail
uses the actual parent endpoint, certified to agree with the final midpoint
child endpoint. Both executions consume the same input on an empty path.
-/
@[expose] def ConnectionSubdivision : {start finish : Canonical} → SafePath start finish →
    Vec Canonical 2 → Type
  | _, _, .nil _, initial => {value : Vec Canonical 2 // value = initial}
  | _, _, .cons _ safe remaining, initial =>
    (head : safe.ConnectionSubdivision initial) × ConnectionSubdivision remaining head.whole.value

/-- Execute the original axes and their exact midpoint restrictions using locally matched grids.

The positive multiplier controls the additional refinement on every axis.
Every original axis uses its own existing midpoint factory and its three
original coarse counts. No coarse selection or Euler execution is repeated
by the path assembly.
-/
def prepareConnectionSubdivision {start finish : Canonical} (path : SafePath start finish)
    (multiplier : Nat) (positive : 0 < multiplier) (initial : Vec Canonical 2) :
    path.ConnectionSubdivision initial :=
  match path with
  | .nil _ => ⟨initial, rfl⟩
  | .cons _ safe remaining =>
    let head := safe.prepareConnectionSubdivision multiplier positive initial
    ⟨head, remaining.prepareConnectionSubdivision multiplier positive head.whole.value⟩

namespace ConnectionSubdivision

variable {start finish : Canonical} {initial : Vec Canonical 2}

/-- Read the two retained endpoint vectors at every original junction in path order.

The first entry of each pair is the original parent endpoint. The second is
the endpoint of the actual second midpoint child, after its first child.
-/
def junctions : {start finish : Canonical} → {path : SafePath start finish} →
    {initial : Vec Canonical 2} → path.ConnectionSubdivision initial →
    List (Vec Canonical 2 × Vec Canonical 2)
  | _, _, .nil _, _, _ => []
  | _, _, .cons _ _ remaining, _, prepared =>
    (prepared.1.whole.value, prepared.1.second.value) :: junctions (path := remaining) prepared.2

/-- Read the two final cached vectors, including the same retained input for empty paths. -/
def values : {start finish : Canonical} → {path : SafePath start finish} →
    {initial : Vec Canonical 2} → path.ConnectionSubdivision initial → Vec Canonical 2 × Vec Canonical 2
  | _, _, .nil _, _, prepared => (prepared.val, prepared.val)
  | _, _, .cons _ _ (.nil _), _, prepared => (prepared.1.whole.value, prepared.1.second.value)
  | _, _, .cons _ _ (.cons segment safe remaining), _, prepared =>
    values (path := .cons segment safe remaining) prepared.2

/-- Every pair at an original junction agrees, including axes with zero displacement. -/
theorem junctions_agree {path : SafePath start finish} (prepared : path.ConnectionSubdivision initial) :
    ∀ pair ∈ prepared.junctions, pair.1 = pair.2 := by
  induction path generalizing initial with
  | nil _ => exact fun _ member => nomatch member
  | cons segment safe remaining prior =>
    intro pair member
    change pair ∈ (prepared.1.whole.value, prepared.1.second.value) :: prepared.2.junctions at member
    cases member with
    | head => exact prepared.1.value_eq
    | tail _ member => exact prior prepared.2 pair member

/-- The original path and the midpoint execution return the same final cached vector. -/
theorem values_agree {path : SafePath start finish} (prepared : path.ConnectionSubdivision initial) :
    prepared.values.1 = prepared.values.2 := by
  induction path generalizing initial with
  | nil _ => rfl
  | cons segment safe remaining prior =>
    cases remaining with
    | nil _ => exact prepared.1.value_eq
    | cons _ _ _ => exact prior prepared.2

/-- The original parent ending value of an empty subdivision is the original input. -/
theorem nil_value {point : Canonical} (prepared : (SafePath.nil point).ConnectionSubdivision initial) :
    prepared.values.1 = initial := prepared.property

/-- The original parent ending value of a nonempty subdivision reads the original retained tail. -/
theorem cons_value {middle : Canonical} {segment : AxisSegment start middle}
    {safe : segment.Safe} {remaining : SafePath middle finish}
    (prepared : (SafePath.cons segment safe remaining).ConnectionSubdivision initial) :
    prepared.values.1 = (ConnectionSubdivision.values (path := remaining) prepared.2).1 := by
  cases remaining with
  | nil _ => exact prepared.2.property.symm
  | cons _ _ _ => rfl

/-- Every original parent grid of a locally subdivided execution attains the requested refinement floor. -/
@[expose] def RefinesAtLeast (floor : Nat) :
    {start finish : Canonical} → {path : SafePath start finish} →
    {initial : Vec Canonical 2} → path.ConnectionSubdivision initial → Prop
  | _, _, .nil _, _, _ => True
  | _, _, .cons _ _ remaining, _, prepared =>
    floor ≤ prepared.1.wholeRefinement ∧ RefinesAtLeast floor (path := remaining) prepared.2

/-- A lower floor holds along the entire original paired preparation at its requested common multiplier. -/
theorem prepareConnectionSubdivision_refinesAtLeast {path : SafePath start finish}
    (multiplier : Nat) (positive : 0 < multiplier) :
    (path.prepareConnectionSubdivision multiplier positive initial).RefinesAtLeast multiplier := by
  induction path generalizing initial with
  | nil _ => exact True.intro
  | cons _ safe remaining prior =>
    exact ⟨safe.prepareConnectionSubdivision_wholeRefinement_ge multiplier positive initial,
      prior⟩

/-- A refinement floor for the original parent grids also supplies every lower floor. -/
theorem RefinesAtLeast.lower {path : SafePath start finish} {prepared : path.ConnectionSubdivision initial}
    {first last : Nat} (paid : prepared.RefinesAtLeast first) (order : last ≤ first) :
    prepared.RefinesAtLeast last := by
  induction path generalizing initial with
  | nil _ => exact True.intro
  | cons _ _ remaining prior =>
    let seam : first ≤ prepared.1.wholeRefinement ∧ RefinesAtLeast first (path := remaining) prepared.2 := paid
    exact ⟨order.trans seam.1, prior seam.2⟩

/-- Read a common lower floor on both actual midpoint children of every original axis. -/
@[expose] def ChildrenRefineAtLeast (floor : Nat) :
    {start finish : Canonical} → {path : SafePath start finish} →
    {initial : Vec Canonical 2} → path.ConnectionSubdivision initial → Prop
  | _, _, .nil _, _, _ => True
  | _, _, .cons _ _ remaining, _, prepared =>
    floor ≤ prepared.1.firstRefinement ∧ floor ≤ prepared.1.secondRefinement ∧
      ChildrenRefineAtLeast floor (path := remaining) prepared.2

/-- The same supplied multiplier bounds every actual midpoint child grid in the retained allocation. -/
theorem prepareConnectionSubdivision_childrenRefineAtLeast {path : SafePath start finish}
    (multiplier : Nat) (positive : 0 < multiplier) :
    (path.prepareConnectionSubdivision multiplier positive initial).ChildrenRefineAtLeast multiplier := by
  induction path generalizing initial with
  | nil _ => exact True.intro
  | cons _ safe _ prior =>
    have children := safe.prepareConnectionSubdivision_childRefinements_ge multiplier positive initial
    exact ⟨children.1, children.2, prior⟩

/-- Original child grids that meet a floor meet every lower floor. -/
theorem ChildrenRefineAtLeast.lower {path : SafePath start finish} {prepared : path.ConnectionSubdivision initial}
    {first last : Nat} (paid : prepared.ChildrenRefineAtLeast first) (order : last ≤ first) :
    prepared.ChildrenRefineAtLeast last := by
  induction path generalizing initial with
  | nil _ => exact True.intro
  | cons _ _ remaining prior =>
    let head : first ≤ prepared.1.firstRefinement ∧ first ≤ prepared.1.secondRefinement ∧
        ChildrenRefineAtLeast first (path := remaining) prepared.2 := paid
    exact ⟨order.trans head.1, order.trans head.2.1, prior head.2.2⟩

end ConnectionSubdivision
end Purelib.Curves.Legendre.Paths.SafePath

end
