module

public import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Data.List.Membership
public import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Polygon.Stokes
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Checking actual original vertex-link orders

A submitted cyclic or boundary-path order retains original corner occurrences.
Preparation checks nonemptiness, uniqueness, the original vertex at every
entry, exhaustive incident-corner coverage and every actual gluing step.
Failure retains the submitted order and identifies its precise violated
condition; no failed order asserts that another order cannot exist.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

set_option genInjectivity false in
/-- An original corner order submitted as a closed vertex cycle or an open boundary-vertex path. -/
structure LinkOrder (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- True requests a closed link cycle; false requests a boundary link path. -/
  closed : Bool
  /-- The retained original corner occurrences in their submitted link order. -/
  corners : List (Corner owner)

constructive_injectivity LinkOrder

namespace LinkOrder

/-- Submit the same displayed original corners as a closed link cycle. -/
@[expose] def cycle (corners : List (Corner owner)) : LinkOrder owner := ⟨true, corners⟩

/-- Submit the same displayed original corners as an open boundary-vertex link path. -/
@[expose] def path (corners : List (Corner owner)) : LinkOrder owner := ⟨false, corners⟩

/-- Read the original vertex at one retained bounded position of the submitted corner order. -/
@[expose] def AtVertex (vertex : Fin vertexCount) (order : LinkOrder owner) (index : Fin order.corners.length) : Prop :=
  (order.corners[index.val]'index.isLt).vertex = vertex

/-- Every original incident corner must occur in the same submitted order. -/
@[expose] def Covered (vertex : Fin vertexCount) (order : LinkOrder owner) (index : Fin (faceCount * 3)) : Prop :=
  (Corner.ofCode owner index).vertex = vertex → Corner.ofCode owner index ∈ order.corners

/-- Decide whether the original corner at this bounded submitted position has the required vertex. -/
instance atVertexDecidable (vertex : Fin vertexCount) (order : LinkOrder owner) (index : Fin order.corners.length) :
    Decidable (AtVertex vertex order index) :=
  inferInstanceAs (Decidable ((order.corners[index.val]'index.isLt).vertex = vertex))

/-- Decide coverage of this original face-corner occurrence in the submitted order. -/
instance coveredDecidable (vertex : Fin vertexCount) (order : LinkOrder owner) (index : Fin (faceCount * 3)) :
    Decidable (Covered vertex order index) := inferInstanceAs
  (Decidable ((Corner.ofCode owner index).vertex = vertex → Corner.ofCode owner index ∈ order.corners))

end LinkOrder

namespace OccurrenceIncidence

/-- A following entry is reached by the actual occurrence successor. -/
@[expose] def Adjacent {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (index : Fin order.corners.length) : Prop :=
  if following : index.val + 1 < order.corners.length then
    checked.successor (order.corners[index.val]'index.isLt) = some (order.corners[index.val + 1]'following)
  else True

/-- A cycle closes by the original successor; a path has absent endpoint steps. -/
@[expose] def Endpoints {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) (order : LinkOrder owner) :
    Prop :=
  match order.corners with
  | [] => False
  | first :: remaining =>
      let last := remaining.getLastD first
      if order.closed then checked.successor last = some first
      else checked.predecessor first = none ∧ checked.successor last = none

/-- Decide one original following-corner condition. -/
instance adjacentDecidable {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (index : Fin order.corners.length) : Decidable (checked.Adjacent order index) := by
  unfold Adjacent
  split
  · infer_instance
  · exact .isTrue True.intro

/-- Decide the original cycle closure or boundary-path endpoint conditions. -/
instance endpointsDecidable {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (order : LinkOrder owner) : Decidable (checked.Endpoints order) := by
  unfold Endpoints
  cases order.corners with
  | nil => exact .isFalse (fun impossible => impossible)
  | cons first remaining => split <;> infer_instance

set_option genInjectivity false in
/-- An exhaustive, nonempty original-corner cycle or path at one original vertex. -/
structure VertexLink {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) (vertex : Fin vertexCount)
    (order : LinkOrder owner) : Prop where
  /-- The submitted original corner order is nonempty. -/
  nonempty : order.corners ≠ []
  /-- No original corner occurs twice. -/
  unique : order.corners.Nodup
  /-- Every submitted corner has the specified original vertex. -/
  atVertex : ∀ index, order.AtVertex vertex index
  /-- Every original corner at that vertex occurs in the submitted order. -/
  covered : ∀ index, order.Covered vertex index
  /-- Every adjacent pair follows the actual occurrence successor. -/
  adjacent : ∀ index, checked.Adjacent order index
  /-- The actual endpoint steps satisfy the requested cycle or path. -/
  endpoints : checked.Endpoints order

/-- Every actual retained member of a checked original occurrence vertex link has that same original vertex. -/
theorem VertexLink.member_vertex {gluing : Gluing owner} {checked : OccurrenceIncidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner} (link : checked.VertexLink vertex order)
    (corner : Corner owner) (member : corner ∈ order.corners) : corner.vertex = vertex := by
  rcases Purelib.Data.List.Membership.getElem_of_mem member with ⟨index, bound, located⟩
  exact (congrArg Corner.vertex located.symm).trans (link.atVertex ⟨index, bound⟩)

end OccurrenceIncidence

namespace LinkOrder

/-- Each actual following position uses the successor defined by the original checked gluing. -/
abbrev Adjacent {gluing : Gluing owner} (checked : Incidence gluing) (order : LinkOrder owner)
    (index : Fin order.corners.length) : Prop :=
  checked.toOccurrenceIncidence.Adjacent order index

/-- A cycle closes by its actual successor, while a boundary path has absent incoming and outgoing steps. -/
abbrev Endpoints {gluing : Gluing owner} (checked : Incidence gluing) (order : LinkOrder owner) : Prop :=
  checked.toOccurrenceIncidence.Endpoints order

end LinkOrder

/-- Follow a displayed word of original incident corners in successor order.

An open link starts at the first corner with no predecessor. A closed
link starts at the first incident corner in the original face order.
The incident count bounds the traversal for any checked incidence.
Use `VertexLink.prepare` to certify the resulting order.
-/
@[expose] def Incidence.linkOrderUsing {gluing : Gluing owner} (checked : Incidence gluing)
    (corners : List (Corner owner)) : LinkOrder owner :=
  let boundary := corners.find? (fun corner => (checked.predecessor corner).isNone)
  let rec follow : Nat → Option (Corner owner) → List (Corner owner)
    | 0, _ => []
    | _ + 1, none => []
    | remaining + 1, some corner => corner :: follow remaining (checked.successor corner)
  match boundary with
  | some first => LinkOrder.path (follow corners.length (some first))
  | none => LinkOrder.cycle (follow corners.length corners.head?)

/-- Follow the incident corner occurrences of one original vertex in successor order. -/
@[expose] def Incidence.linkOrder {gluing : Gluing owner} (checked : Incidence gluing)
    (vertex : Fin vertexCount) : LinkOrder owner :=
  checked.linkOrderUsing ((List.ofFn (Corner.ofCode owner)).filter (fun corner => decide (corner.vertex = vertex)))

/-- The submitted order is an exhaustive nonempty cycle or boundary path at this original vertex. -/
abbrev VertexLink {gluing : Gluing owner} (checked : Incidence gluing) (vertex : Fin vertexCount)
    (order : LinkOrder owner) : Prop :=
  checked.toOccurrenceIncidence.VertexLink vertex order

namespace VertexLink

variable {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- Every actual retained member of a checked original vertex link has that same original vertex. -/
theorem member_vertex (link : VertexLink checked vertex order) (corner : Corner owner)
    (member : corner ∈ order.corners) : corner.vertex = vertex :=
  OccurrenceIncidence.VertexLink.member_vertex link corner member

set_option genInjectivity false in
/-- The checked submitted vertex link retains its certificate or the particular violated input condition. -/
inductive Preparation (checked : Incidence gluing) (vertex : Fin vertexCount) (order : LinkOrder owner) where
  /-- The original order exhausts the original incident corners and follows their actual gluing. -/
  | link (value : VertexLink checked vertex order)
  /-- The same submitted link order is empty. -/
  | empty (violation : order.corners = [])
  /-- The same submitted link order repeats an original corner occurrence. -/
  | duplicate (violation : ¬ order.corners.Nodup)
  /-- This original bounded submitted position belongs to a different original vertex. -/
  | wrongVertex (index : Fin order.corners.length) (violation : ¬ order.AtVertex vertex index)
  /-- This original incident corner was omitted from the same submitted order. -/
  | missing (corner : Corner owner) (incident : corner.vertex = vertex) (violation : corner ∉ order.corners)
  /-- This original bounded position fails its actual following-corner gluing condition. -/
  | adjacency (index : Fin order.corners.length) (violation : ¬ order.Adjacent checked index)
  /-- The same submitted order fails its requested cycle or boundary-path endpoint condition. -/
  | endpoints (violation : ¬ order.Endpoints checked)

constructive_injectivity Preparation

namespace Preparation

/-- The retained original vertex-link outcome identifies a violated submitted-order condition. -/
@[expose] def Rejected : Preparation checked vertex order → Prop
  | .link _ => False
  | _ => True

end Preparation

/-- Check the original link, using the supplied check of incident coverage after the position checks. -/
@[expose] def prepareWithCoverage (checked : Incidence gluing) (vertex : Fin vertexCount) (order : LinkOrder owner)
    (coverage : Unit → Purelib.Data.Fin.Check (order.Covered vertex)) : Preparation checked vertex order :=
  if empty : order.corners = [] then .empty empty
  else if unique : order.corners.Nodup then
    match Purelib.Data.Fin.Check.check (order.AtVertex vertex) with
    | .invalid index violation => .wrongVertex index violation
    | .valid atVertex =>
        match coverage () with
        | .invalid index violation =>
            let original := Corner.ofCode owner index
            if incident : original.vertex = vertex then
              .missing original incident (fun member => violation (fun _ => member))
            else False.elim (violation (fun equality => False.elim (incident equality)))
        | .valid covered =>
            match Purelib.Data.Fin.Check.check (order.Adjacent checked) with
            | .invalid index violation => .adjacency index violation
            | .valid adjacent =>
                if endpoints : order.Endpoints checked then
                  .link ⟨empty, unique, atVertex, covered, adjacent, endpoints⟩
                else .endpoints endpoints
  else .duplicate unique

/-- Check the submitted order against its original vertex and retained gluing, keeping a concrete failed condition. -/
@[expose] def prepare (checked : Incidence gluing) (vertex : Fin vertexCount) (order : LinkOrder owner) :
    Preparation checked vertex order :=
  prepareWithCoverage checked vertex order fun _ => Purelib.Data.Fin.Check.check (order.Covered vertex)

/-- Check the retained original incident words, using their exact completeness and original order. -/
@[expose] def coveredUsing (vertex : Fin vertexCount) (order : LinkOrder owner) (corners : List (Corner owner))
    (original : corners = (List.ofFn (Corner.ofCode owner)).filter (fun corner => decide (corner.vertex = vertex))) :
    Purelib.Data.Fin.Check (order.Covered vertex) :=
  let present := fun index : Fin corners.length => corners[index.val]'index.isLt ∈ order.corners
  match Purelib.Data.Fin.Check.check present with
  | .invalid index absent =>
    let corner := corners[index.val]'index.isLt
    have belongs : corner ∈ (List.ofFn (Corner.ofCode owner)).filter (fun c => decide (c.vertex = vertex)) :=
      original ▸ List.getElem_mem index.isLt
    have atVertex : corner.vertex = vertex := of_decide_eq_true (Purelib.Data.List.Filter.mem_filter.mp belongs).2
    .invalid corner.code (fun all => by
      unfold LinkOrder.Covered at all
      rw [Corner.ofCode_code] at all
      exact absent (all atVertex))
  | .valid found => .valid fun code atVertex => by
    have present : Corner.ofCode owner code ∈ corners := original.symm ▸ Purelib.Data.List.Filter.mem_filter.mpr
      ⟨Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨code, rfl⟩, decide_eq_true atVertex⟩
    obtain ⟨index, bound, same⟩ := Purelib.Data.List.Membership.getElem_of_mem present
    exact same ▸ found ⟨index, bound⟩

/-- Check a link using the exact retained incident corners of its original vertex. -/
@[expose] def prepareUsing (checked : Incidence gluing) (vertex : Fin vertexCount) (order : LinkOrder owner)
    (corners : List (Corner owner))
    (original : corners = (List.ofFn (Corner.ofCode owner)).filter (fun corner => decide (corner.vertex = vertex))) :
    Preparation checked vertex order :=
  prepareWithCoverage checked vertex order (fun _ => coveredUsing vertex order corners original)

/-- The actual public vertex-link checker admits a retained certificate on its same original order and incidence. -/
theorem prepare_of_link (link : VertexLink checked vertex order) :
    prepare checked vertex order = .link link := by
  unfold prepare prepareWithCoverage
  split
  · rename_i empty
    exact False.elim (link.nonempty empty)
  · split
    · split
      · rename_i index violation checking
        exact False.elim (violation (link.atVertex index))
      · split
        · rename_i index violation checking
          exact False.elim (violation (link.covered index))
        · split
          · rename_i index violation checking
            exact False.elim (violation (link.adjacent index))
          · split
            · rfl
            · rename_i missing
              exact False.elim (missing link.endpoints)
    · rename_i duplicate
      exact False.elim (duplicate link.unique)

/-- Every original corner at this vertex belongs to its same validated submitted link word.

The original bounded corner code and the retained exhaustive-coverage
certificate give membership without searching or rebuilding the word.
-/
theorem member_of_vertex (link : VertexLink checked vertex order) (corner : Corner owner)
    (incident : corner.vertex = vertex) : corner ∈ order.corners := by
  have original := link.covered corner.code
  change (Corner.ofCode owner corner.code).vertex = vertex →
    Corner.ofCode owner corner.code ∈ order.corners at original
  rewrite [Corner.ofCode_code] at original
  exact original incident

end VertexLink

end Purelib.Topology.Surface.Triangulation
