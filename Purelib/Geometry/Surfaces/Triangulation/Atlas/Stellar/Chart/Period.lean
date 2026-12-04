module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Geometry.Rational.Polygon.Vertical.Period.Reader
-- The boundary inventory proof reduces the original directed loop enumerator.
import Purelib.Geometry.Rational.Polygon.Vertical
-- The clock comparison reads the original edge's affine parameterization.
import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Data.Fin.Cases
import Purelib.Data.List.CountWhere
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
import Purelib.Tactic.Ring

/-! # Original requested period readings on a chart's oriented parameter triangle -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Rectangle.Partition

/-- The oriented exterior loop of the original chart parameter triangle. -/
@[expose] public def boundaryLoop (triangle : Triangle) : List (List (Point Rational)) :=
  [[triangle.first, triangle.second, triangle.third]]

/-- The original directed polygon edge at the named triangle occurrence. -/
@[expose] public def boundaryEdge (triangle : Triangle) (position : Fin 3) : Vertical.Edge :=
  ⟨0, position.val, triangle.vertex position, triangle.vertex (Corner.nextPosition position)⟩

/-- The polygon reader sees exactly the three original directed triangle edges once. -/
public theorem boundaryLoop_edges (triangle : Triangle) :
    Vertical.edges triangle.boundaryLoop 0 = [triangle.boundaryEdge 0, triangle.boundaryEdge 1,
      triangle.boundaryEdge 2] :=
  (rfl)

/-- An exterior polygon clock reads the same original chart edge at every parameter. -/
public theorem boundaryEdge_point (triangle : Triangle) (position : Fin 3) (time : Rational) :
    (triangle.boundaryEdge position).point time =
      ⟨(triangle.edge position time).x, (triangle.edge position time).y⟩ := by
  unfold Vertical.Edge.point boundaryEdge Triangle.edge
  dsimp only [PreparedSegmentCuts.point, Affine.affineCombination]
  apply Purelib.Data.Gaussian.Basic.Canonical.ext <;> ring1

/-- Each original vertex is the transition from its preceding directed edge to its own directed edge. -/
private theorem sourceVertex_member (triangle : Triangle) (region : Vertical.Region triangle.boundaryLoop)
    (vertex : Fin 3) :
    (triangle.boundaryEdge (Corner.previousPosition vertex), triangle.boundaryEdge vertex) ∈
      region.triangles.sourceTransitions.map (fun pair => (pair.1.edge, pair.2.edge)) := by
  have original := region.sweep.edges_eq.trans triangle.boundaryLoop_edges
  have word := region.triangles.sourceTransitions_threeEdges rfl (triangle.boundaryEdge 0)
    (triangle.boundaryEdge 1) (triangle.boundaryEdge 2) original rfl rfl rfl
  rw [word]
  rcases Purelib.Data.Fin.Cases.three vertex with first | second | third
  · rw [first]
    exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr (Membership.mem_append.mpr
      (.inr (Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr List.mem_cons_self)))))))))
  · rw [second]
    exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl List.mem_cons_self)))
  · rw [third]
    exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr (Membership.mem_append.mpr
      (.inr (Membership.mem_append.mpr (.inl List.mem_cons_self)))))))

/-- Test the preceding and outgoing source labels of one original vertex. -/
private def meetsVertex (vertex : Fin 3) (pair : Vertical.Edge × Vertical.Edge) : Bool :=
  decide (pair.1.position = (Corner.previousPosition vertex).val ∧ pair.2.position = vertex.val)

/-- An actual source transition either subdivides one edge or passes one of the three original vertices. -/
public theorem sourceTransition_same_or_vertex (triangle : Triangle) (region : Vertical.Region triangle.boundaryLoop)
    (index : Fin region.triangles.sourceTransitions.length) :
    let pair := region.triangles.sourceTransitions.get index
    pair.1.edge = pair.2.edge ∨ ∃ vertex : Fin 3,
      pair.1.edge.position = (Corner.previousPosition vertex).val ∧ pair.2.edge.position = vertex.val := by
  let segment := region.triangles.sourceTransitions.get index
  let pair : Vertical.Edge × Vertical.Edge := (segment.1.edge, segment.2.edge)
  change pair.1 = pair.2 ∨ ∃ vertex : Fin 3,
    pair.1.position = (Corner.previousPosition vertex).val ∧ pair.2.position = vertex.val
  have original := region.sweep.edges_eq.trans triangle.boundaryLoop_edges
  have word := region.triangles.sourceTransitions_threeEdges rfl (triangle.boundaryEdge 0)
    (triangle.boundaryEdge 1) (triangle.boundaryEdge 2) original rfl rfl rfl
  have member : pair ∈ region.triangles.sourceTransitions.map (fun entry => (entry.1.edge, entry.2.edge)) :=
    Map.mem_map.mpr ⟨segment, List.getElem_mem index.isLt, rfl⟩
  rw [word] at member
  have within (edge : Vertical.Edge) (count : Nat)
      (repeated : pair ∈ List.replicate count (edge, edge)) : pair.1 = pair.2 := by
    induction count with
    | zero => cases repeated
    | succ count previous =>
      rw [List.replicate_succ] at repeated
      rcases Membership.mem_cons.mp repeated with head | tail
      · rw [head]
      · exact previous tail
  rcases Membership.mem_append.mp member with first | rest
  · exact .inl (within _ _ first)
  rcases Membership.mem_append.mp rest with next | rest
  · rw [Membership.mem_singleton.mp next]
    exact .inr ⟨1, rfl, rfl⟩
  rcases Membership.mem_append.mp rest with second | rest
  · exact .inl (within _ _ second)
  rcases Membership.mem_append.mp rest with next | rest
  · rw [Membership.mem_singleton.mp next]
    exact .inr ⟨2, rfl, rfl⟩
  rcases Membership.mem_append.mp rest with third | last
  · exact .inl (within _ _ third)
  · rw [Membership.mem_singleton.mp last]
    exact .inr ⟨0, rfl, rfl⟩

/-- An inserted clock transition along one original edge passes no original vertex. -/
private theorem meetsVertex_same (vertex : Fin 3) (edge : Vertical.Edge) : meetsVertex vertex (edge, edge) = false := by
  apply decide_eq_false
  intro same
  have distinct : ∀ index : Fin 3, Corner.previousPosition index ≠ index := by decide +kernel
  exact distinct vertex (Fin.ext (same.1.symm.trans same.2))

/-- Exactly one original transition has the directed label pair of the specified triangle vertex. -/
private theorem sourceVertex_count (triangle : Triangle) (region : Vertical.Region triangle.boundaryLoop)
    (vertex : Fin 3) :
    CountWhere.listCountWhere region.triangles.sourceTransitions
      (fun pair => meetsVertex vertex (pair.1.edge, pair.2.edge)) = 1 := by
  have original := region.sweep.edges_eq.trans triangle.boundaryLoop_edges
  have word := region.triangles.sourceTransitions_threeEdges rfl (triangle.boundaryEdge 0)
    (triangle.boundaryEdge 1) (triangle.boundaryEdge 2) original rfl rfl rfl
  rw [← CountWhere.listCountWhere_map _ _ (meetsVertex vertex), word]
  unfold CountWhere.listCountWhere
  simp only [Filter.filter_append, Filter.filter_replicate, meetsVertex_same,
    ite_eq_right (by decide +kernel : ¬ false = true), List.nil_append]
  rcases Purelib.Data.Fin.Cases.three vertex with first | second | third
  · subst vertex; rfl
  · subst vertex; rfl
  · subst vertex; rfl

/-- A Boolean scan retaining one accepted occurrence has only one accepted bounded index. -/
private theorem accepted_index_unique {Entry : Type} (entries : List Entry) (accept : Entry → Bool)
    (count : CountWhere.listCountWhere entries accept = 1) (first last : Fin entries.length)
    (firstPaid : accept (entries.get first) = true) (lastPaid : accept (entries.get last) = true) :
    first = last := by
  let indices := List.ofFn fun index : Fin entries.length => index
  let reads (index : Fin entries.length) := entries.get index
  let actual (index : Fin entries.length) := accept (reads index)
  have same : indices.map reads = entries := by
    rw [OfFn.Basic.map_ofFn]
    exact OfFn.Basic.ofFn_getElem entries
  have one : (indices.filter actual).length = 1 :=
    (CountWhere.listCountWhere_map indices reads accept).symm.trans
      ((congrArg (fun retained => CountWhere.listCountWhere retained accept) same).trans count)
  have selected (index : Fin entries.length) (paid : actual index = true) : index ∈ indices.filter actual :=
    Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, paid⟩
  have firstMember := selected first firstPaid
  have lastMember := selected last lastPaid
  cases found : indices.filter actual with
  | nil => rw [found] at firstMember; cases firstMember
  | cons value remaining =>
    rw [found] at one firstMember lastMember
    cases remaining with
    | nil =>
      have firstEq := Membership.mem_singleton.mp firstMember
      have lastEq := Membership.mem_singleton.mp lastMember
      exact firstEq.trans lastEq.symm
    | cons next tail =>
      have empty : Nat.succ tail.length = 0 := Nat.succ.inj one
      exact False.elim (Nat.noConfusion empty)

/-- Select the actual source-clock transition at an original vertex.

The finite scan reads original edge positions. It retains the same original
incoming segment and its successor in the prepared source word, even when
each original edge has several segment clocks.
-/
public def sourceVertex (triangle : Triangle) (region : Vertical.Region triangle.boundaryLoop) (vertex : Fin 3) :
    {index : Fin region.triangles.sourceTransitions.length //
      (let pair := region.triangles.sourceTransitions.get index
       pair.1.edge.position = (Corner.previousPosition vertex).val ∧ pair.2.edge.position = vertex.val) ∧
      ∀ other : Fin region.triangles.sourceTransitions.length,
        (let pair := region.triangles.sourceTransitions.get other
         pair.1.edge.position = (Corner.previousPosition vertex).val ∧ pair.2.edge.position = vertex.val) →
        other = index} := by
  let accept (pair : Vertical.SourceSegment × Vertical.SourceSegment) :=
    pair.1.edge.position = (Corner.previousPosition vertex).val ∧ pair.2.edge.position = vertex.val
  have present : ∃ pair ∈ region.triangles.sourceTransitions, accept pair := by
    obtain ⟨pair, member, same⟩ := Map.mem_map.mp (triangle.sourceVertex_member region vertex)
    refine ⟨pair, member, ?_⟩
    exact ⟨congrArg (fun value : Vertical.Edge × Vertical.Edge => value.1.position) same,
      congrArg (fun value : Vertical.Edge × Vertical.Edge => value.2.position) same⟩
  let found := (Search.firstAccepted accept (fun _ => inferInstance) _ present).val
  have kept : accept (region.triangles.sourceTransitions.get found.index) := by
    change accept (region.triangles.sourceTransitions[found.index.val]'found.index.isLt)
    rw [← found.entry_eq]
    exact found.accepted
  refine ⟨found.index, kept, fun other paid => ?_⟩
  exact accepted_index_unique _ (fun pair => meetsVertex vertex (pair.1.edge, pair.2.edge))
    (triangle.sourceVertex_count region vertex) other found.index (decide_eq_true paid) (decide_eq_true kept)

/-- Decompose the original oriented chart triangle and read the selected intrinsic metric.

The original parameter vertices select the checked polygon sweep, the
actual generated faces and their exterior. The returned result retains
all geometry or metric obstructions, or the paid original signed terms.
-/
public def readPeriod (triangle : Triangle) (metric : Field) (request : Request) (metricDepth : Nat) :
    Vertical.Region.LoopsRequestedPeriodOutcome triangle.boundaryLoop metric request metricDepth :=
  Vertical.Region.readLoopsRequested triangle.boundaryLoop metric request metricDepth

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
