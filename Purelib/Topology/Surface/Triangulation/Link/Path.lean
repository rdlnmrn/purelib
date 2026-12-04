module

public import Purelib.Topology.Surface.Triangulation.Link.Endpoints
public import Purelib.Topology.Surface.Triangulation.Link.Occurrence
import Purelib.Data.List.Append
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.OfFn.Basic

/-!
# Paths through original vertex-link occurrences

Each step retains the actual original internal cell and its orientation.
Constructors read the original nonempty link order and its checked successor
laws, including the original closing step for a closed link.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Incidence

open Purelib.Topology.Polygon
open OccurrenceIncidence (Source)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {certificate : Prop} [OccurrenceIncidence.Source gluing certificate]
  {checked : certificate}

set_option genInjectivity false in
/-- An ordered path retains actual original corner endpoints and the original cell of every successor step. -/
inductive Path (checked : certificate) : Corner owner → Corner owner → Type
  /-- The empty path at the same original corner. -/
  | nil (corner : Corner owner) : Path checked corner corner
  /-- One actual original crossing followed by its retained corner path. -/
  | cons {first next last : Corner owner} (crossing : Crossing checked first next)
      (tail : Path checked next last) : Path checked first last

constructive_injectivity Path

namespace Path

/-- Change only the displayed endpoint indices of the same original corner path. -/
@[expose] def cast {first last otherFirst otherLast : Corner owner} (first_eq : first = otherFirst)
    (last_eq : last = otherLast) (path : Path checked first last) : Path checked otherFirst otherLast := by
  cases first_eq
  cases last_eq
  exact path

/-- Read every actual target corner in the original crossing order. -/
@[expose] def targets : {first last : Corner owner} → Path checked first last → List (Corner owner)
  | _, _, .nil _ => []
  | _, _, .cons (next := next) _ tail => next :: tail.targets

/-- Read every actual source corner in the original crossing order. -/
@[expose] def sources : {first last : Corner owner} → Path checked first last → List (Corner owner)
  | _, _, .nil _ => []
  | first, _, .cons _ tail => first :: tail.sources

/-- The original source and target occurrence lists share each retained intermediate corner. -/
theorem sources_targets {first last : Corner owner} (path : Path checked first last) :
    path.sources ++ [last] = first :: path.targets := by
  induction path with
  | nil corner => rfl
  | cons crossing tail retained => exact congrArg (List.cons _) retained

/-- Read the same bounded original cells and orientations in their retained corner-path crossing order. -/
@[expose] def crossings : {first last : Corner owner} → Path checked first last →
    List (Fin owner.internalEdges.length × Bool)
  | _, _, .nil _ => []
  | _, _, .cons crossing tail => (crossing.cell, crossing.reversed) :: tail.crossings

/-- The same original source-slot cache reads every retained path cell and orientation in exact occurrence order. -/
theorem source_slots {first last : Corner owner} (path : Path checked first last) :
    path.sources.map (Source.occurrence (gluing := gluing) checked).slot =
      path.crossings.map (fun occurrence => Slot.interior occurrence.1 occurrence.2) := by
  induction path with
  | nil corner => rfl
  | cons crossing tail retained => exact congrArg₂ List.cons crossing.slot_eq retained

/-- Exact original source-slot readings determine every retained bounded path cell and its orientation. -/
theorem crossings_eq_of_source_slots {first last : Corner owner} (path : Path checked first last)
    (entries : List (Fin owner.internalEdges.length × Bool))
    (same : path.sources.map (Source.occurrence (gluing := gluing) checked).slot =
      entries.map (fun occurrence => Slot.interior occurrence.1 occurrence.2)) :
    path.crossings = entries := by
  have retained := path.source_slots.symm.trans same
  have injective : Function.Injective (fun occurrence : Fin owner.internalEdges.length × Bool =>
      (Slot.interior occurrence.1 occurrence.2 : Slot owner)) := by
    intro left right same
    exact Prod.ext (Slot.interior.inj same).1 (Slot.interior.inj same).2
  exact (Purelib.Data.List.Map.map_inj_right injective).mp retained

/-- Endpoint transport keeps the same actual original cell occurrences and orientations. -/
theorem cast_crossings {first last otherFirst otherLast : Corner owner} (first_eq : first = otherFirst)
    (last_eq : last = otherLast) (path : Path checked first last) :
    (path.cast first_eq last_eq).crossings = path.crossings := by
  cases first_eq
  cases last_eq
  rfl

/-- Endpoint transport keeps the same actual ordered source-corner occurrences. -/
theorem cast_sources {first last otherFirst otherLast : Corner owner} (first_eq : first = otherFirst)
    (last_eq : last = otherLast) (path : Path checked first last) :
    (path.cast first_eq last_eq).sources = path.sources := by
  cases first_eq
  cases last_eq
  rfl

/-- Displayed endpoint transport preserves the same actual target-corner word. -/
theorem cast_targets {first last otherFirst otherLast : Corner owner} (first_eq : first = otherFirst)
    (last_eq : last = otherLast) (path : Path checked first last) :
    (path.cast first_eq last_eq).targets = path.targets := by
  cases first_eq
  cases last_eq
  rfl

/-- Paths with the same original source and ordered target corners read the same retained cell occurrences. -/
theorem crossings_eq_of_targets {first last otherLast : Corner owner}
    (left : Path checked first last) (right : Path checked first otherLast) (same : left.targets = right.targets) :
    left.crossings = right.crossings := by
  induction left generalizing otherLast with
  | nil corner =>
      cases right with
      | nil => rfl
      | cons crossing tail => cases same
  | cons crossing tail retained =>
      cases right with
      | nil => cases same
      | cons other rest =>
          have aligned := List.cons.inj same
          cases aligned.1
          have slots := ((Source.occurrence (gluing := gluing) checked).slot_corner
            (.interior crossing.cell crossing.reversed)).symm.trans
            ((congrArg (Source.occurrence (gluing := gluing) checked).slot
              (crossing.source_eq.trans other.source_eq.symm)).trans
              ((Source.occurrence (gluing := gluing) checked).slot_corner (.interior other.cell other.reversed)))
          have entries := Slot.interior.inj slots
          exact congrArg₂ List.cons (congrArg₂ Prod.mk entries.1 entries.2) (retained rest aligned.2)

/-- Equal original source-corner words with the same actual endpoints give equal ordered target-corner words. -/
theorem targets_eq_of_sources {first last : Corner owner} (left right : Path checked first last)
    (same : left.sources = right.sources) : left.targets = right.targets := by
  exact (List.cons.inj (left.sources_targets.symm.trans
    ((congrArg (fun values => values ++ [last]) same).trans right.sources_targets))).2

/-- Concatenate two paths sharing the same original intermediate corner. -/
@[expose] def append {first middle last : Corner owner} (left : Path checked first middle)
    (right : Path checked middle last) : Path checked first last :=
  match left with
  | .nil _ => right
  | .cons crossing tail => .cons crossing (tail.append right)

/-- Concatenation retains both original ordered target-corner words. -/
theorem targets_append {first middle last : Corner owner} (left : Path checked first middle)
    (right : Path checked middle last) : (left.append right).targets = left.targets ++ right.targets := by
  induction left with
  | nil corner => rfl
  | cons crossing tail retained => exact congrArg (List.cons _) (retained right)

/-- Concatenation retains both original ordered source-corner words. -/
theorem sources_append {first middle last : Corner owner} (left : Path checked first middle)
    (right : Path checked middle last) : (left.append right).sources = left.sources ++ right.sources := by
  induction left with
  | nil corner => rfl
  | cons crossing tail retained => exact congrArg (List.cons _) (retained right)

/-- Concatenation retains both actual original crossing occurrence lists in their original order. -/
theorem crossings_append {first middle last : Corner owner} (left : Path checked first middle)
    (right : Path checked middle last) : (left.append right).crossings = left.crossings ++ right.crossings := by
  induction left with
  | nil corner => rfl
  | cons crossing tail retained => exact congrArg (List.cons (crossing.cell, crossing.reversed)) (retained right)

set_option genInjectivity false in
/-- A cut retains the original prefix, selected crossing and suffix with their exact path reconstruction. -/
structure Cut {first last : Corner owner} (path : Path checked first last) (corner : Corner owner) where
  /-- The same actual target corner of the selected retained original crossing. -/
  next : Corner owner
  /-- The same selected original cell with its retained source and target occurrence certificates. -/
  crossing : Crossing checked corner next
  /-- The exact retained original path prefix ending at the selected source occurrence. -/
  before : Path checked first corner
  /-- The exact retained original suffix after the selected cell. -/
  after : Path checked next last
  /-- Joining the retained prefix, selected original crossing and suffix restores the same original path. -/
  original_eq : path = before.append (.cons crossing after)

/-- Cut an actual original path at its first retained source occurrence of the supplied original corner. -/
@[expose] def cutAtSource : {first last : Corner owner} → (path : Path checked first last) →
    (corner : Corner owner) → corner ∈ path.sources → Cut path corner
  | _, _, .nil _, _, member => False.elim (by cases member)
  | first, _, .cons (next := next) crossing tail, corner, member =>
      if same : first = corner then by
        cases same
        exact ⟨next, crossing, .nil first, tail, rfl⟩
      else
        let remaining : corner ∈ tail.sources := by
          cases member with
          | head => exact False.elim (same rfl)
          | tail _ retained => exact retained
        let retained := cutAtSource tail corner remaining
        ⟨retained.next, retained.crossing, .cons crossing retained.before, retained.after,
          congrArg (fun rest => Path.cons crossing rest) retained.original_eq⟩

/-- Read the actual internal cell at every step of the original finite successor chain. -/
@[expose] def ofChain (checked : certificate) (first : Corner owner) (remaining : List (Corner owner))
    (chain : (first :: remaining).IsChain (fun source target =>
      (Source.occurrence (gluing := gluing) checked).successor source = some target)) :
    Path checked first (remaining.getLastD first) :=
  match remaining with
  | [] => .nil first
  | next :: tail =>
      let stepped : (Source.occurrence (gluing := gluing) checked).successor first = some next :=
        Chain.step chain ⟨0, Nat.zero_lt_succ _⟩
        (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      let rest := ofChain checked next tail (by cases chain with | cons_cons _ retained => exact retained)
      (Path.cons (Crossing.ofSuccessor checked stepped) rest).cast rfl
        (List.getLastD_cons (a := first) (b := next) (l := tail)).symm

/-- The chain constructor retains the same original remaining corner list literally. -/
theorem ofChain_targets (checked : certificate) (first : Corner owner) (remaining : List (Corner owner))
    (chain : (first :: remaining).IsChain (fun source target =>
      (Source.occurrence (gluing := gluing) checked).successor source = some target)) :
    (ofChain checked first remaining chain).targets = remaining := by
  induction remaining generalizing first with
  | nil => rfl
  | cons next tail retained =>
      rewrite [ofChain, cast_targets]
      exact congrArg (List.cons next) (retained next _)

end Path

end Purelib.Topology.Surface.Triangulation.Incidence

public section

namespace Purelib.Topology.Surface.Triangulation.Incidence.Path

open Purelib.Topology.Polygon
open OccurrenceIncidence (Source)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {certificate : Prop} [OccurrenceIncidence.Source gluing certificate]
  {checked : certificate}

/-- Read an actual original corner occurrence, including the source before its first crossing.

The bounded index belongs to the same retained crossing word. Structural
recursion reads only the original source or tail; no new path, crossing,
chart or canonical corner is constructed.
-/
@[expose] def cornerAt : {first last : Corner owner} → (path : Path checked first last) →
    Fin (path.crossings.length + 1) → Corner owner
  | first, _, .nil _, _ => first
  | first, _, .cons _ tail, index => Fin.cases first (fun next => cornerAt tail next) index

/-- The initial bounded occurrence is the same actual original source corner. -/
theorem cornerAt_zero {first last : Corner owner} (path : Path checked first last) :
    path.cornerAt ⟨0, Nat.zero_lt_succ _⟩ = first := by
  cases path <;> rfl

/-- Reading after an actual original crossing follows the same retained tail. -/
theorem cornerAt_cons_succ {first next last : Corner owner} (crossing : Crossing checked first next)
    (tail : Path checked next last) (index : Fin (tail.crossings.length + 1)) :
    (Path.cons crossing tail).cornerAt index.succ = tail.cornerAt index := rfl

/-- The final bounded occurrence is the same actual original terminal corner. -/
theorem cornerAt_last {first last : Corner owner} (path : Path checked first last) :
    path.cornerAt (Fin.last path.crossings.length) = last := by
  induction path with
  | nil => rfl
  | cons crossing tail retained => exact retained

/-- Read the SAME retained crossing between its exact original adjacent bounded corner occurrences.

Only an erased endpoint-index transport is needed at the first entry. The
actual cell, orientation and source/target witnesses are adopted unchanged;
successor reads continue into the same original tail.
-/
@[expose] def crossingAt : {first last : Corner owner} → (path : Path checked first last) →
    (index : Fin path.crossings.length) → Crossing checked (path.cornerAt index.castSucc) (path.cornerAt index.succ)
  | _, _, .nil _, index => Fin.elim0 index
  | first, _, .cons crossing tail, index => Fin.cases
      (Eq.ndrec (motive := fun target => Crossing checked first target) crossing (cornerAt_zero tail).symm)
      (fun next => crossingAt tail next) index

/-- Erased target-index transport preserves the complete actual original crossing certificate. -/
private theorem target_retained {first next other : Corner owner} (crossing : Crossing checked first next)
    (same : next = other) : HEq (Eq.ndrec (motive := fun target => Crossing checked first target) crossing same)
      crossing := by
  cases same
  exact HEq.rfl

/-- The first getter retains the complete original crossing object with only its erased endpoint transport. -/
theorem crossingAt_cons_zero {first next last : Corner owner} (crossing : Crossing checked first next)
    (tail : Path checked next last) :
    HEq ((Path.cons crossing tail).crossingAt ⟨0, Nat.zero_lt_succ _⟩) crossing :=
  target_retained crossing (cornerAt_zero tail).symm

/-- Erased endpoint transport preserves both actual original executable crossing fields. -/
private theorem target_fields {first next other : Corner owner} (crossing : Crossing checked first next)
    (same : next = other) :
    (Eq.ndrec (motive := fun target => Crossing checked first target) crossing same).cell = crossing.cell ∧
      (Eq.ndrec (motive := fun target => Crossing checked first target) crossing same).reversed =
        crossing.reversed := by
  cases same
  exact ⟨rfl, rfl⟩

/-- The first bounded crossing reads its same original cell and orientation through erased endpoint transport. -/
theorem crossingAt_cons_zero_fields {first next last : Corner owner} (crossing : Crossing checked first next)
    (tail : Path checked next last) :
    ((Path.cons crossing tail).crossingAt ⟨0, Nat.zero_lt_succ _⟩).cell = crossing.cell ∧
      ((Path.cons crossing tail).crossingAt ⟨0, Nat.zero_lt_succ _⟩).reversed = crossing.reversed :=
  target_fields crossing (cornerAt_zero tail).symm

/-- Every successor getter adopts the same complete crossing from the retained original tail. -/
theorem crossingAt_cons_succ {first next last : Corner owner} (crossing : Crossing checked first next)
    (tail : Path checked next last) (index : Fin tail.crossings.length) :
    HEq ((Path.cons crossing tail).crossingAt index.succ) (tail.crossingAt index) := HEq.rfl

end Purelib.Topology.Surface.Triangulation.Incidence.Path

end

public section

namespace Purelib.Topology.Surface.Triangulation.Incidence.Path

open Purelib.Topology.Polygon
open OccurrenceIncidence (Source)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {certificate : Prop} [OccurrenceIncidence.Source gluing certificate]
  {checked : certificate}

/-- The bounded original occurrence getters enumerate the source followed by the same ordered target corners. -/
theorem cornerAt_list {first last : Corner owner} (path : Path checked first last) :
    List.ofFn path.cornerAt = first :: path.targets := by
  induction path with
  | nil first => rfl
  | cons crossing tail retained =>
      rewrite [OfFn.Basic.ofFn_succ]
      exact congrArg (List.cons _) retained

end Purelib.Topology.Surface.Triangulation.Incidence.Path

end


public section

namespace Purelib.Topology.Surface.Triangulation.VertexLink

open Purelib.Topology.Polygon
open OccurrenceIncidence (Source)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- The original nonempty link decomposes into its same first corner and original tail. -/
theorem corners_eq_first_cons_tail (link : VertexLink checked vertex order) :
    order.corners = link.first :: order.corners.tail := by
  cases same : order.corners with
  | nil => exact False.elim (link.nonempty same)
  | cons first remaining =>
      have first_eq : link.first = first := List.getElem_of_eq (i := 0) same link.length_pos
      exact congrArg (fun head => head :: remaining) first_eq.symm

/-- Construct the actual first-to-last corner path from the same original checked nonempty link. -/
@[expose] def path (link : VertexLink checked vertex order) : Incidence.Path checked link.first link.last :=
  let retained := Incidence.Path.ofChain checked link.first order.corners.tail (by
    rewrite [← link.corners_eq_first_cons_tail]
    exact link.chain)
  retained.cast rfl (by
    have last_eq := link.last_eq_getLastD link.first
    rewrite [link.corners_eq_first_cons_tail, List.getLastD_cons] at last_eq
    exact last_eq.symm)

/-- The constructed original link path reads precisely the retained order after its first corner. -/
theorem path_targets (link : VertexLink checked vertex order) : link.path.targets = order.corners.tail := by
  exact (Incidence.Path.cast_targets rfl _ _).trans
    (Incidence.Path.ofChain_targets checked link.first order.corners.tail _)

/-- Close the actual original link path using the original final successor cell. -/
@[expose] def closedPath (link : VertexLink checked vertex order) (closed : order.closed = true) :
    Incidence.Path checked link.first link.first :=
  let closing := Incidence.Crossing.ofSuccessor checked (link.successor_last_of_closed closed)
  link.path.append (.cons closing (.nil link.first))

/-- Closing the original link retains its original tail followed by its same first corner. -/
theorem closedPath_targets (link : VertexLink checked vertex order) (closed : order.closed = true) :
    (link.closedPath closed).targets = order.corners.tail ++ [link.first] :=
  (Incidence.Path.targets_append link.path _).trans
    (congrArg (fun tail => tail ++ [link.first]) link.path_targets)

/-- The original closed link path reads every retained corner exactly once as its ordered source occurrences. -/
theorem closedPath_sources (link : VertexLink checked vertex order) (closed : order.closed = true) :
    (link.closedPath closed).sources = order.corners := by
  have joined := (link.closedPath closed).sources_targets
  rewrite [link.closedPath_targets closed] at joined
  change (link.closedPath closed).sources ++ [link.first] =
    (link.first :: order.corners.tail) ++ [link.first] at joined
  rewrite [← link.corners_eq_first_cons_tail] at joined
  exact Append.append_cancel_right _ _ _ joined

end Purelib.Topology.Surface.Triangulation.VertexLink

public section

namespace Purelib.Topology.Surface.Triangulation.VertexLink

open Purelib.Topology.Polygon
open OccurrenceIncidence (Source)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing}
  {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- The actual cut link path enumerates every same original corner once in its retained order. -/
theorem path_cornerAt_list (link : VertexLink checked vertex order) :
    List.ofFn link.path.cornerAt = order.corners :=
  link.path.cornerAt_list.trans ((congrArg (List.cons link.first) link.path_targets).trans
    link.corners_eq_first_cons_tail.symm)

end Purelib.Topology.Surface.Triangulation.VertexLink

end

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceIncidence.VertexLink

open Purelib.Topology.Surface.Triangulation.Incidence
open Purelib.Topology.Polygon
open OccurrenceIncidence (Source)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : OccurrenceIncidence gluing}
  {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- The original order decomposes into its own first corner and tail. -/
theorem corners_eq_first_cons_tail (link : checked.VertexLink vertex order) :
    order.corners = link.first :: order.corners.tail := by
  cases same : order.corners with
  | nil => exact False.elim (link.nonempty same)
  | cons first remaining =>
      have first_eq : link.first = first := List.getElem_of_eq (i := 0) same link.length_pos
      exact congrArg (fun head => head :: remaining) first_eq.symm

/-- Construct the first-to-last path from the same checked original occurrence order. -/
@[expose] def path (link : checked.VertexLink vertex order) : Path checked link.first link.last :=
  let retained := Path.ofChain checked link.first order.corners.tail (by
    rewrite [← link.corners_eq_first_cons_tail]
    exact link.chain)
  retained.cast rfl (by
    rw [link.last_eq_getLastD link.first]
    have retained := congrArg (fun corners => corners.getLastD link.first) link.corners_eq_first_cons_tail
    have tail_eq : (link.first :: order.corners.tail).getLastD link.first =
        order.corners.tail.getLastD link.first := by
      cases order.corners.tail <;> rfl
    exact (retained.trans tail_eq).symm)

/-- The path reads exactly the original order after its first corner. -/
theorem path_targets (link : checked.VertexLink vertex order) : link.path.targets = order.corners.tail :=
  (Path.cast_targets rfl _ _).trans (Path.ofChain_targets checked link.first order.corners.tail _)

/-- Close the original path with its actual checked final successor crossing. -/
@[expose] def closedPath (link : checked.VertexLink vertex order) (closed : order.closed = true) :
    Path checked link.first link.first :=
  link.path.append (.cons (Crossing.ofSuccessor checked (link.successor_last_of_closed closed)) (.nil link.first))

/-- The original closed path reads the tail followed by the same first corner. -/
theorem closedPath_targets (link : checked.VertexLink vertex order) (closed : order.closed = true) :
    (link.closedPath closed).targets = order.corners.tail ++ [link.first] :=
  (Path.targets_append link.path _).trans (congrArg (fun tail => tail ++ [link.first]) link.path_targets)

/-- The closed path's sources are exactly the original checked corner order. -/
theorem closedPath_sources (link : checked.VertexLink vertex order) (closed : order.closed = true) :
    (link.closedPath closed).sources = order.corners := by
  have joined := (link.closedPath closed).sources_targets
  rewrite [link.closedPath_targets closed] at joined
  change (link.closedPath closed).sources ++ [link.first] =
    (link.first :: order.corners.tail) ++ [link.first] at joined
  rewrite [← link.corners_eq_first_cons_tail] at joined
  exact Append.append_cancel_right _ _ _ joined

end Purelib.Topology.Surface.Triangulation.OccurrenceIncidence.VertexLink

end
