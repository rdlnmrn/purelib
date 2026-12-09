module

public import Purelib.Polynomial.Geometry.Grid.FromStates
public import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.List.Membership
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained frame banks on the original clear-grid vertices

One finite Cartesian traversal materializes each displayed vertex frame.
Exact coordinate lookup returns the same retained frame and transports only
its point index. The bank's coverage binds all queries to its actual entries
without rerunning the supplied frame constructor.
-/

public section

namespace Purelib.RootIsolation.Grid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid

universe u

namespace FrameBank

set_option genInjectivity false in
/-- One exact rational base point with its original retained frame indexed by that same point. -/
structure Entry (Frame : Gaussian.Basic.Canonical → Type u) where
  /-- The actual original coordinate of the retained frame. -/
  point : Gaussian.Basic.Canonical
  /-- The frame originally constructed at this same coordinate. -/
  frame : Frame point

constructive_injectivity Entry

namespace Entry

variable {Frame : Gaussian.Basic.Canonical → Type u}

/-- Transport the original retained frame along equality of its exact base point. -/
@[expose] def frameAt (entry : Entry Frame) (base : Gaussian.Basic.Canonical) (equal : entry.point = base) :
    Frame base := equal ▸ entry.frame

/-- Read the first retained frame at a coordinate, building a frame only after certified absence from the original bank.

Exact comparisons scan the same original entry spine. A matching entry
returns its unchanged frame with only point-index transport; on a complete
miss the supplied builder receives proof of absence from that actual spine.
-/
@[expose] def lookupOrBuild (base : Gaussian.Basic.Canonical) : (entries : List (Entry Frame)) →
    (base ∉ entries.map Entry.point → Frame base) → Frame base
  | [], make => make List.not_mem_nil
  | head :: tail, make =>
      if equal : base = head.point then head.frameAt base equal.symm
      else lookupOrBuild base tail (fun absent => make (by
        intro member
        rcases Membership.mem_cons.mp member with same | remaining
        · exact equal same
        · exact absent remaining))

/-- Look up the first retained frame at the supplied coordinate using only exact coordinate comparisons. -/
@[expose] def lookup (base : Gaussian.Basic.Canonical) (entries : List (Entry Frame))
    (member : base ∈ entries.map Entry.point) : Frame base :=
  lookupOrBuild base entries (fun absent => (absent member).elim)

/-- At a retained coordinate, both builders return the same original frame regardless of their absent-case actions. -/
private theorem lookupOrBuild_eq_of_mem (base : Gaussian.Basic.Canonical) :
    ∀ (entries : List (Entry Frame)) (_member : base ∈ entries.map Entry.point)
      (first last : base ∉ entries.map Entry.point → Frame base),
      lookupOrBuild base entries first = lookupOrBuild base entries last
  | [], member, _, _ => (List.not_mem_nil member).elim
  | head :: tail, member, first, last => by
      unfold lookupOrBuild
      by_cases same : base = head.point
      · rewrite [dite_eq_left same, dite_eq_left same]; rfl
      · rewrite [dite_eq_right same, dite_eq_right same]
        apply lookupOrBuild_eq_of_mem base tail
        rcases Membership.mem_cons.mp member with equal | remaining
        · exact (same equal).elim
        · exact remaining

/-- A certified retained coordinate reads the same original lookup and never calls its absent-case builder. -/
theorem lookupOrBuild_eq_lookup (base : Gaussian.Basic.Canonical) (entries : List (Entry Frame))
    (member : base ∈ entries.map Entry.point) (make : base ∉ entries.map Entry.point → Frame base) :
    lookupOrBuild base entries make = lookup base entries member :=
  lookupOrBuild_eq_of_mem base entries member make _

/-- An original matching prefix makes appended entries and the absent-case builder irrelevant. -/
private theorem lookupOrBuild_append_of_mem (base : Gaussian.Basic.Canonical) (added : List (Entry Frame)) :
    ∀ (entries : List (Entry Frame)) (member : base ∈ entries.map Entry.point)
      (make : base ∉ (entries ++ added).map Entry.point → Frame base),
      lookupOrBuild base (entries ++ added) make = lookup base entries member
  | [], member, _ => (List.not_mem_nil member).elim
  | head :: tail, member, make => by
      change (if equal : base = head.point then head.frameAt base equal.symm
        else lookupOrBuild base (tail ++ added) _) =
          (if equal : base = head.point then head.frameAt base equal.symm
            else lookupOrBuild base tail _)
      by_cases same : base = head.point
      · rewrite [dite_eq_left same, dite_eq_left same]
        rfl
      · rewrite [dite_eq_right same, dite_eq_right same]
        have inTail : base ∈ tail.map Entry.point := by
          rcases Membership.mem_cons.mp member with equal | remaining
          · exact (same equal).elim
          · exact remaining
        exact (lookupOrBuild_append_of_mem base added tail inTail _).trans
          (lookupOrBuild_eq_lookup base tail inTail _).symm

/-- Appending entries preserves the complete original first matching frame.

The original coordinate already occurs in the prefix. Exact lookup keeps
its first-match branches, independently of the appended frames and both
erased membership witnesses; no absent-case frame builder is executed.
-/
theorem lookup_append (base : Gaussian.Basic.Canonical) (entries added : List (Entry Frame))
    (original : base ∈ entries.map Entry.point) (combined : base ∈ (entries ++ added).map Entry.point) :
    lookup base (entries ++ added) combined = lookup base entries original :=
  lookupOrBuild_append_of_mem base added entries original _

/-- Rejecting the original prefix reads the same first appended frame independently of the absent-case builder. -/
private theorem lookupOrBuild_appended_first (base : Gaussian.Basic.Canonical) (after : List (Entry Frame))
    (frame : Frame base) :
    ∀ (before : List (Entry Frame)) (_absent : base ∉ before.map Entry.point)
      (make : base ∉ (before ++ (⟨base, frame⟩ :: after)).map Entry.point → Frame base),
      lookupOrBuild base (before ++ (⟨base, frame⟩ :: after)) make = frame
  | [], _, make => by
      change (if equal : base = base then (⟨base, frame⟩ : Entry Frame).frameAt base equal.symm
        else lookupOrBuild base after _) = frame
      rewrite [dite_eq_left rfl]
      rfl
  | head :: tail, absent, make => by
      have different : base ≠ head.point := by
        intro same
        exact absent (Membership.mem_cons.mpr (Or.inl same))
      have remaining : base ∉ tail.map Entry.point := by
        intro member
        exact absent (Membership.mem_cons.mpr (Or.inr member))
      change (if equal : base = head.point then head.frameAt base equal.symm
        else lookupOrBuild base (tail ++ (⟨base, frame⟩ :: after)) _) = frame
      rewrite [dite_eq_right different]
      exact lookupOrBuild_appended_first base after frame tail remaining _

/-- The first appended occurrence returns its complete retained frame when the earlier prefix rejects its point.

The actual entry order and point-indexed frame family are unchanged. Only
the original coordinate decisions run before that retained occurrence;
neither another frame nor an absent-case replacement is prepared.
-/
theorem lookup_appended_first (base : Gaussian.Basic.Canonical) (before after : List (Entry Frame))
    (frame : Frame base) (absent : base ∉ before.map Entry.point)
    (member : base ∈ (before ++ (⟨base, frame⟩ :: after)).map Entry.point) :
    lookup base (before ++ (⟨base, frame⟩ :: after)) member = frame :=
  lookupOrBuild_appended_first base after frame before absent _

/-- Materialize one supplied frame at each point in the original finite coordinate order. -/
@[expose] def ofPoints : (coordinates : List Gaussian.Basic.Canonical) →
    (∀ point, point ∈ coordinates → Frame point) → List (Entry Frame)
  | [], _ => []
  | head :: tail, make => ⟨head, make head List.mem_cons_self⟩ ::
      ofPoints tail (fun point member => make point (List.mem_cons_of_mem head member))

/-- The materialized frame spine reads back the same coordinate order and multiplicities. -/
theorem ofPoints_points : ∀ (coordinates : List Gaussian.Basic.Canonical)
    (make : ∀ point, point ∈ coordinates → Frame point),
    (ofPoints coordinates make).map Entry.point = coordinates
  | [], _ => rfl
  | head :: tail, make => congrArg (List.cons head)
      (ofPoints_points tail (fun point member => make point (List.mem_cons_of_mem head member)))

/-- Exact lookup in a point-materialized bank returns the same frame produced for that original point. -/
theorem lookup_ofPoints : ∀ (coordinates : List Gaussian.Basic.Canonical)
    (make : ∀ point, point ∈ coordinates → Frame point) (base : Gaussian.Basic.Canonical)
    (member : base ∈ coordinates),
    lookup base (ofPoints coordinates make) ((ofPoints_points coordinates make).symm ▸ member) = make base member
  | [], _, _, member => (List.not_mem_nil member).elim
  | head :: tail, make, base, member => by
      change (if equal : base = head then
        (⟨head, make head List.mem_cons_self⟩ : Entry Frame).frameAt base equal.symm
        else lookupOrBuild base (ofPoints tail (fun point membership =>
          make point (List.mem_cons_of_mem head membership))) _) = make base member
      by_cases same : base = head
      · subst base
        rewrite [dite_eq_left rfl]
        rfl
      · rewrite [dite_eq_right same]
        have inTail : base ∈ tail := by
          rcases Membership.mem_cons.mp member with equal | remaining
          · exact (same equal).elim
          · exact remaining
        let tailMake := fun point membership => make point (List.mem_cons_of_mem head membership)
        exact (lookupOrBuild_eq_lookup base (ofPoints tail tailMake)
          ((ofPoints_points tail tailMake).symm ▸ inTail) _).trans (lookup_ofPoints tail tailMake base inTail)

/-- Construct one original frame at the intersection of the supplied retained clear grid lines. -/
@[expose] def ofLines
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (make : ∀ base : Gaussian.Basic.Canonical, polynomial.eval base ≠ 0 → Frame base)
    (vertical : ClearGrid.VerticalLine polynomial ambient) (horizontal : ClearGrid.HorizontalLine polynomial ambient) :
    Entry Frame :=
  let point := Gaussian.Components.Basic.point vertical.coordinate horizontal.coordinate
  let segment : Geometry.ClearPath.ClearSegment polynomial ambient point point :=
    .horizontal vertical.coordinate vertical.coordinate horizontal.coordinate
      vertical.inside.1 vertical.inside.2 vertical.inside.1 vertical.inside.2 horizontal.clearance
  ⟨point, make point segment.start_eval_ne_zero⟩

end Entry

end FrameBank

set_option genInjectivity false in
/-- A retained frame bank covering every exact vertex of its original clear grid.

The grid and point-indexed frame family remain parameters. The original
entry spine and its coordinate coverage bind every later lookup to the
same materialized frame without replacing its mathematical owner.
-/
structure FrameBank {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (grid : ClearGrid polynomial ambient) (Frame : Gaussian.Basic.Canonical → Type u) where
  /-- The materialized original frames in their retained coordinate order. -/
  entries : List (FrameBank.Entry Frame)
  /-- Every original grid vertex has a retained occurrence in the same entry bank. -/
  covers : ∀ base, FromStates.ContainsVertex grid base → base ∈ entries.map FrameBank.Entry.point

constructive_injectivity FrameBank

namespace FrameBank

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {Frame : Gaussian.Basic.Canonical → Type u}

/-- Materialize each original clear-grid vertex frame once in the retained Cartesian axis order. -/
@[expose] def build (grid : ClearGrid polynomial ambient)
    (make : ∀ base : Gaussian.Basic.Canonical, polynomial.eval base ≠ 0 → Frame base) : FrameBank grid Frame := by
  let entries := grid.vertical.flatMap fun vertical =>
    grid.horizontal.map fun horizontal => Entry.ofLines make vertical horizontal
  refine ⟨entries, ?_⟩
  intro base member
  rcases Map.mem_map.mp member.1 with ⟨vertical, verticalMember, verticalEq⟩
  rcases Map.mem_map.mp member.2 with ⟨horizontal, horizontalMember, horizontalEq⟩
  apply Map.mem_map.mpr
  refine ⟨Entry.ofLines make vertical horizontal, ?_, ?_⟩
  · exact Flatten.mem_flatMap.mpr ⟨vertical, verticalMember,
      Map.mem_map.mpr ⟨horizontal, horizontalMember, rfl⟩⟩
  · exact Gaussian.Basic.ext verticalEq horizontalEq

/-- Read the actual retained frame at an original grid vertex using its same materialized entry bank. -/
@[expose] def frameAt (frames : FrameBank grid Frame) (base : Gaussian.Basic.Canonical)
    (member : FromStates.ContainsVertex grid base) : Frame base :=
  Entry.lookup base frames.entries (frames.covers base member)

end FrameBank

end Purelib.RootIsolation.Grid
