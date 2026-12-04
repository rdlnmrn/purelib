module

public import Purelib.Topology.Surface.Triangulation.Link.Preparation
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Triangulation.Link.SuccessorOrder
public import Purelib.Data.List.Permutation
import Purelib.Data.List.Filter
import Purelib.Data.List.FilterMap
import Purelib.Data.Vector.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Preparation of all original surface vertices

The same original incidence and submitted link-order caches are checked at
every bounded vertex. The first rejection retains its full original diagnostic
without repeating that check. Success gives a surface refinement of the
original triangulation and retains every original vertex, cell and corner.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

namespace VertexLink

set_option genInjectivity false in
/-- Checking a displayed original vertex list retains every link certificate or its first original diagnostic. -/
inductive ListPreparation (checked : Incidence gluing) (orders : VectorData (LinkOrder owner) vertexCount)
    (vertices : List (Fin vertexCount)) where
  /-- Every displayed original vertex has its checked original link order. -/
  | links (all : ∀ vertex ∈ vertices, VertexLink checked vertex (orders vertex))
  /-- The displayed original vertex retains its actual rejected link-check result. -/
  | rejected (vertex : Fin vertexCount) (member : vertex ∈ vertices)
      (result : VertexLink.Preparation checked vertex (orders vertex)) (violation : result.Rejected)

constructive_injectivity ListPreparation

/-- Inspect each original vertex once with its fixed link checker and checked diagnostics. -/
@[expose] def prepareListUsing (checked : Incidence gluing) (orders : VectorData (LinkOrder owner) vertexCount)
    (check : (vertex : Fin vertexCount) → VertexLink.Preparation checked vertex (orders vertex)) :
    (vertices : List (Fin vertexCount)) → ListPreparation checked orders vertices
  | [] => .links (fun _ impossible => by nomatch impossible)
  | vertex :: remaining =>
      match check vertex with
      | .link current =>
          match prepareListUsing checked orders check remaining with
          | .rejected failed member result violation =>
              .rejected failed (List.Mem.tail vertex member) result violation
          | .links tail => .links (fun next member => by
              cases member with
              | head => exact current
              | tail _ member => exact tail next member)
      | result@(.empty _) => .rejected vertex (List.Mem.head remaining) result (by subst result; exact True.intro)
      | result@(.duplicate _) => .rejected vertex (List.Mem.head remaining) result (by subst result; exact True.intro)
      | result@(.wrongVertex _ _) =>
          .rejected vertex (List.Mem.head remaining) result (by subst result; exact True.intro)
      | result@(.missing _ _ _) => .rejected vertex (List.Mem.head remaining) result (by subst result; exact True.intro)
      | result@(.adjacency _ _) => .rejected vertex (List.Mem.head remaining) result (by subst result; exact True.intro)
      | result@(.endpoints _) => .rejected vertex (List.Mem.head remaining) result (by subst result; exact True.intro)

/-- Inspect each original vertex once, retaining the same link-order cache and first full diagnostic. -/
@[expose] def prepareList (checked : Incidence gluing) (orders : VectorData (LinkOrder owner) vertexCount)
    (vertices : List (Fin vertexCount)) : ListPreparation checked orders vertices :=
  prepareListUsing checked orders (fun vertex => VertexLink.prepare checked vertex (orders vertex)) vertices

/-- The original list procedure admits the same retained link certificates at every displayed vertex. -/
theorem prepareList_of_links (checked : Incidence gluing) (orders : VectorData (LinkOrder owner) vertexCount)
    (vertices : List (Fin vertexCount)) (all : ∀ vertex ∈ vertices, VertexLink checked vertex (orders vertex)) :
    prepareList checked orders vertices = .links all := by
  induction vertices with
  | nil => rfl
  | cons vertex remaining retained =>
      dsimp only [prepareList, prepareListUsing]
      rewrite [prepare_of_link (all vertex (List.Mem.head remaining))]
      have checkedTail := retained (fun next member => all next (List.Mem.tail vertex member))
      dsimp only [prepareList] at checkedTail
      rewrite [checkedTail]
      rfl

end VertexLink

set_option genInjectivity false in
/-- A surface refinement keeps original incidence and a nonempty exhaustive original vertex link at every vertex. -/
structure Manifold (gluing : Gluing owner) (orders : VectorData (LinkOrder owner) vertexCount) : Prop where
  /-- The same original gluing has its checked occurrence correspondence. -/
  incidence : Incidence gluing
  /-- Every original vertex has its actual checked cycle or boundary path. -/
  links : ∀ vertex, VertexLink incidence vertex (orders vertex)

namespace Manifold

variable {orders : VectorData (LinkOrder owner) vertexCount}

/-- Construct the surface refinement from checks on those same original incidence and link-order caches. -/
theorem ofChecks (incidence : Incidence gluing) (links : ∀ vertex, VertexLink incidence vertex (orders vertex)) :
    Manifold gluing orders := ⟨incidence, links⟩

/-- Project the unchanged original nominal triangulation from its surface refinement. -/
@[expose] def original (_surface : Manifold gluing orders) : Stokes.Triangulation vertexCount faceCount := owner

/-- Read the first actual retained incident corner of an original vertex from its nonempty checked link. -/
@[expose] def firstCorner (surface : Manifold gluing orders) (vertex : Fin vertexCount) :
    { corner : Corner owner // corner.vertex = vertex } :=
  match cornersEq : (orders vertex).corners with
  | [] => False.elim ((surface.links vertex).nonempty cornersEq)
  | first :: remaining => ⟨first, by
      have bound : 0 < (orders vertex).corners.length := by
        rewrite [cornersEq]
        exact Nat.zero_lt_succ remaining.length
      have located := (surface.links vertex).atVertex ⟨0, bound⟩
      unfold LinkOrder.AtVertex at located
      have head := List.getElem_of_eq (i := 0) cornersEq bound
      exact (congrArg Corner.vertex head).symm.trans located⟩

/-- Every retained original vertex belongs to an actual original face-corner occurrence. -/
theorem vertex_incident (surface : Manifold gluing orders) (vertex : Fin vertexCount) :
    ∃ corner : Corner owner, corner.vertex = vertex :=
  ⟨surface.firstCorner vertex |>.val, surface.firstCorner vertex |>.property⟩

/-- The surface's actual original incidence derives the boundary/internal edge count. -/
theorem cell_count (surface : Manifold gluing orders) :
    3 * faceCount = owner.boundary.length + 2 * owner.internalEdges.length := surface.incidence.cell_count

set_option genInjectivity false in
/-- Manifold preparation retains all original checks or the first rejected original gluing or vertex-link result. -/
inductive Preparation (gluing : Gluing owner) (orders : VectorData (LinkOrder owner) vertexCount) where
  /-- All original face, cell and vertex-link conditions hold. -/
  | surface (checked : Manifold gluing orders)
  /-- The original gluing's own rejected diagnostic is retained intact. -/
  | incidence (result : Triangulation.Preparation gluing) (violation : result.Rejected)
  /-- The first rejected original vertex retains its actual link-order diagnostic. -/
  | link (incidence : Incidence gluing) (vertex : Fin vertexCount)
      (result : VertexLink.Preparation incidence vertex (orders vertex)) (violation : result.Rejected)

constructive_injectivity Preparation

namespace Preparation

/-- The retained original manifold-preparation result contains the complete successful topology refinement. -/
@[expose] def Accepted : Preparation gluing orders → Prop
  | .surface _ => True
  | _ => False

/-- Read the same complete original topology certificate from its retained successful preparation. -/
theorem value (result : Preparation gluing orders) (accepted : result.Accepted) : Manifold gluing orders := by
  cases result with
  | surface checked => exact checked
  | incidence => exact False.elim accepted
  | link => exact False.elim accepted

end Preparation

/-- Certify the submitted orders at every vertex of the same checked incidence. -/
@[expose] def prepareLinks (checked : Incidence gluing) (orders : VectorData (LinkOrder owner) vertexCount) :
    Preparation gluing orders :=
  let vertices := List.ofFn (fun vertex : Fin vertexCount => vertex)
  match VertexLink.prepareList checked orders vertices with
  | .rejected vertex _ result violation => .link checked vertex result violation
  | .links links => .surface ⟨checked, fun vertex =>
      links vertex (Purelib.Data.List.Permutation.ofFn_mem (fun vertex : Fin vertexCount => vertex) vertex)⟩

/-- Construct and check the successor orders of the same original triangulation.

The retained orders use the original corners and incidence. A failed
link check identifies a violated condition of its constructed order.
-/
@[expose] def prepareFromIncidence (checked : Incidence gluing) :
    Preparation gluing (vectorOfFn checked.linkOrder) :=
  prepareLinks checked _

/-- Read the corners with a selected cached original vertex, in their stored order. -/
@[expose] def cornersAt (vertex : Fin vertexCount) (readings : List (Corner owner × Fin vertexCount)) :
    List (Corner owner) :=
  readings.filterMap fun row => if row.2 = vertex then some row.1 else none

/-- Filtering cached vertex readings gives the same original corner occurrences in the same order. -/
theorem cornersAt_eq (vertex : Fin vertexCount) : (corners : List (Corner owner)) →
    cornersAt vertex (corners.map (fun corner => (corner, corner.vertex))) =
      corners.filter (fun corner => decide (corner.vertex = vertex))
  | [] => rfl
  | corner :: tail => by
    by_cases same : corner.vertex = vertex
    · have selected : (if (corner, corner.vertex).2 = vertex then some (corner, corner.vertex).1 else none) =
          some corner := ite_eq_left same
      rw [cornersAt, List.map_cons, Purelib.Data.List.FilterMap.filterMap_cons_some
        (function := fun row : Corner owner × Fin vertexCount => if row.2 = vertex then some row.1 else none) selected,
        Purelib.Data.List.Filter.filter_cons_of_pos (predicate := fun c : Corner owner => decide (c.vertex = vertex))
          (decide_eq_true same)]
      exact congrArg (List.cons corner) (cornersAt_eq vertex tail)
    · have selected : (if (corner, corner.vertex).2 = vertex then some (corner, corner.vertex).1 else none) =
          none := ite_eq_right same
      rw [cornersAt, List.map_cons, Purelib.Data.List.FilterMap.filterMap_cons_none
        (function := fun row : Corner owner × Fin vertexCount => if row.2 = vertex then some row.1 else none) selected,
        Purelib.Data.List.Filter.filter_cons_of_neg (predicate := fun c : Corner owner => decide (c.vertex = vertex))
          (fun accepted => same (of_decide_eq_true accepted))]
      exact cornersAt_eq vertex tail

/-- Construct and check the same successor orders using one cache of original corner-vertex readings.

Each generated corner word equals the original code-ordered incident filter.
The same words check coverage of each generated order without reevaluating
other original vertices' incident corners.
-/
@[expose] def prepareFromIncidenceUsingCorners (checked : Incidence gluing) :
    { retained : (orders : VectorData (LinkOrder owner) vertexCount) × Preparation gluing orders //
      retained.1 = vectorOfFn checked.linkOrder } := by
  let all := List.ofFn (Corner.ofCode owner)
  let read := all.map (fun corner => (corner, corner.vertex))
  let corners := vectorOfFn (fun vertex => cornersAt vertex read)
  have readback (vertex : Fin vertexCount) : corners.get vertex =
      all.filter (fun corner => decide (corner.vertex = vertex)) :=
    (vectorOfFn_apply _ vertex).trans (cornersAt_eq vertex all)
  let orders := vectorOfFn (fun vertex => checked.linkOrderUsing (corners.get vertex))
  have same : orders = vectorOfFn checked.linkOrder := by
    apply vector_ext
    intro vertex
    rw [show orders.get vertex = checked.linkOrderUsing (corners.get vertex) from
      vectorOfFn_apply _ vertex,
      show (vectorOfFn checked.linkOrder).get vertex = checked.linkOrder vertex from
        vectorOfFn_apply _ vertex, readback]
    rfl
  let vertices := List.ofFn (fun vertex : Fin vertexCount => vertex)
  let check := fun vertex => VertexLink.prepareUsing checked vertex (orders vertex) (corners.get vertex)
    (readback vertex)
  have outcome : Preparation gluing orders :=
    match VertexLink.prepareListUsing checked orders check vertices with
    | .rejected vertex _ result violation => .link checked vertex result violation
    | .links links => .surface ⟨checked, fun vertex =>
        links vertex (Purelib.Data.List.Permutation.ofFn_mem (fun vertex : Fin vertexCount => vertex) vertex)⟩
  exact ⟨⟨orders, outcome⟩, same⟩

/-- A manifold with checked links is accepted by successor-generated preparation.

Every generated link keeps the original incidence and exhausts the same
original corners. An open link also keeps its exact order.
-/
theorem prepareFromIncidence_accepted (surface : Manifold gluing orders) :
    (prepareFromIncidence surface.incidence).Accepted := by
  let checked := surface.incidence
  let derived := vectorOfFn checked.linkOrder
  let vertices := List.ofFn (fun vertex : Fin vertexCount => vertex)
  have links : ∀ vertex ∈ vertices, VertexLink checked vertex (derived vertex) := by
    intro vertex _
    change VertexLink checked vertex ((vectorOfFn checked.linkOrder) vertex)
    rw [vectorOfFn_apply]
    exact (surface.links vertex).linkOrder_valid
  change (match VertexLink.prepareList checked derived vertices with
    | .rejected vertex _ result violation => Preparation.link checked vertex result violation
    | .links all => Preparation.surface ⟨checked, fun vertex =>
        all vertex (Purelib.Data.List.Permutation.ofFn_mem (fun vertex : Fin vertexCount => vertex) vertex)⟩).Accepted
  rw [VertexLink.prepareList_of_links checked derived vertices links]
  exact True.intro

/-- Check original incidence and every original vertex using the existing caches and retained nested diagnostics. -/
@[expose] def prepare (gluing : Gluing owner) (orders : VectorData (LinkOrder owner) vertexCount) :
    Preparation gluing orders :=
  match Triangulation.prepare gluing with
  | .incidence incidence => prepareLinks incidence orders
  | result@(.repeatedFace _ _) => .incidence result (by subst result; exact True.intro)
  | result@(.cornerInverse _ _) => .incidence result (by subst result; exact True.intro)
  | result@(.slotInverse _ _) => .incidence result (by subst result; exact True.intro)
  | result@(.endpoints _ _) => .incidence result (by subst result; exact True.intro)

/-- The actual public surface checker admits the same original gluing and vertex-order caches from their certificate. -/
theorem prepare_of_manifold (surface : Manifold gluing orders) :
    prepare gluing orders = .surface surface := by
  unfold prepare
  rewrite [Triangulation.prepare_of_incidence surface.incidence]
  dsimp only [prepareLinks]
  let vertices := List.ofFn (fun vertex : Fin vertexCount => vertex)
  have links : ∀ vertex ∈ vertices, VertexLink surface.incidence vertex (orders vertex) :=
    fun vertex _ => surface.links vertex
  rewrite [VertexLink.prepareList_of_links surface.incidence orders vertices links]
  rfl

end Manifold

end Purelib.Topology.Surface.Triangulation
