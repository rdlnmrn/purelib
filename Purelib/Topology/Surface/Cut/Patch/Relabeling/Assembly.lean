module

public import Purelib.Topology.Surface.Cut.Patch.Relabeling.Seams
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.Reindex
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic

/-! # Relabel the original checked assembly using its same retained cut splits -/

public section

namespace Purelib.Topology.Surface.Cut.Patch.CutPatch.Assembly

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open PolygonSewing
open SewingProjection
open SewnPrimitiveContacts (SourceContact sourceContacts)

/-- Relabeling both retained endpoint banks commutes with the original combined projection. -/
private theorem project_read {firstCount lastCount source target : Nat}
    (oldFirst : Fin firstCount → Fin source) (oldLast : Fin lastCount → Fin source)
    (newFirst : Fin firstCount → Fin target) (newLast : Fin lastCount → Fin target)
    (vertex : Fin source → Fin target)
    (firstRead : ∀ index, newFirst index = vertex (oldFirst index))
    (lastRead : ∀ index, newLast index = vertex (oldLast index)) (index : Fin (firstCount + lastCount)) :
    VertexSewing.EndpointGluing.project newFirst newLast index =
      vertex (VertexSewing.EndpointGluing.project oldFirst oldLast index) := by
  unfold VertexSewing.EndpointGluing.project
  by_cases before : index.val < firstCount
  · rw [dite_eq_left before, dite_eq_left before]
    exact firstRead _
  · rw [dite_eq_right before, dite_eq_right before]
    exact lastRead _

variable {source target count : Nat} {faces : Fin count → OrientedTriangle source}
  (vertex : Fin source → Fin target) (surface : Fin count → OrientedTriangle target)
  (reading : ∀ index, surface index = VertexSewing.OrientedTriangle.map vertex (faces index))

/-- The original cut triangle's three saved labels project to the same mapped surface corners. -/
private theorem triangle_labels (index : Fin count) :
    (CutPatch.triangle surface index).vertexLabels =
      ((CutPatch.triangle faces index).relabel vertex surface reading).vertexLabels := by
  apply Vector.Basic.vector_ext
  intro slot
  have sideCases : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide
  rcases sideCases slot with rfl | rfl | rfl
  · exact (congrArg OrientedTriangle.first (reading index)).trans
      (((CutPatch.triangle faces index).relabel_vertex vertex surface reading (0 : Fin 3)).symm)
  · exact (congrArg OrientedTriangle.second (reading index)).trans
      (((CutPatch.triangle faces index).relabel_vertex vertex surface reading (1 : Fin 3)).symm)
  · exact (congrArg OrientedTriangle.third (reading index)).trans
      (((CutPatch.triangle faces index).relabel_vertex vertex surface reading (2 : Fin 3)).symm)

/-- Transport the same cut assembly and its original selected cut splits into the new label projection.

The retained cut slots and both exact chosen seam occurrences are read
at every existing join. The surface embedding affects only projected
labels and the surface-indexed proof fields.
-/
def relabel : {indices : List (Fin count)} → {boundary : List (OrientedEdge source)} →
    {patch : CutPatch faces indices boundary} → Assembly faces patch →
      Assembly surface (patch.relabel vertex surface reading)
  | _, _, _, .triangle index =>
    Assembly.of_data
      (first := CutPatch.triangle surface index)
      (last := (CutPatch.triangle faces index).relabel vertex surface reading)
      rfl ((congrArg OrientedTriangle.boundary (reading index)).trans
        (VertexSewing.OrientedTriangle.boundary_map vertex (faces index))) rfl
      (heq_of_eq (triangle_labels vertex surface reading index))
      (HEq.refl _) (HEq.refl _) (HEq.refl _) (HEq.refl _) (.triangle index)
  | _, _, _, @Assembly.sew _ _ _ firstIndices lastIndices _ _ first last left right
      firstBase lastBase opposite seam =>
    let firstMapped := first.relabel vertex surface reading
    let lastMapped := last.relabel vertex surface reading
    let firstSplit := BoundarySplit.map vertex firstBase
    let lastSplit := BoundarySplit.map vertex lastBase
    let edgeMap := VertexSewing.OrientedEdge.map vertex
    have turned : lastSplit.edge = firstSplit.edge.reverse :=
      (congrArg edgeMap opposite).trans (VertexSewing.OrientedEdge.map_reverse vertex firstBase.edge)
    let mappedSeam := seam.relabel vertex surface reading
    let mapped := firstMapped.sew lastMapped firstSplit lastSplit turned mappedSeam
    let joined := first.sew last firstBase lastBase opposite seam
    have rim : firstSplit.rest ++ lastSplit.rest = (firstBase.rest ++ lastBase.rest).map edgeMap :=
      (congrArg₂ List.append (BoundarySplit.map_rest vertex firstBase)
        (BoundarySplit.map_rest vertex lastBase)).trans (Map.map_append edgeMap _ _).symm
    have labels : mapped.vertexLabels = (joined.relabel vertex surface reading).vertexLabels := by
      apply Vector.Basic.vector_ext
      intro index
      have oldRead := Vector.Basic.vectorOfFn_apply
        (VertexSewing.EndpointGluing.project first.vertexLabels last.vertexLabels) index
      have newRead := Vector.Basic.vectorOfFn_apply
        (VertexSewing.EndpointGluing.project firstMapped.vertexLabels lastMapped.vertexLabels) index
      exact newRead.trans ((project_read first.vertexLabels last.vertexLabels
        firstMapped.vertexLabels lastMapped.vertexLabels vertex
        (first.relabel_vertex vertex surface reading) (last.relabel_vertex vertex surface reading) index).trans
          ((congrArg vertex oldRead.symm).trans (joined.relabel_vertex vertex surface reading index).symm))
    Assembly.of_data (first := mapped) (last := joined.relabel vertex surface reading)
      rfl rim rfl (heq_of_eq labels) (HEq.refl _) (HEq.refl _) (HEq.refl _) (HEq.refl _)
      (.sew (relabel left) (relabel right) firstSplit lastSplit turned mappedSeam)

/-- The same local cut slots retain each original ordered source pair under ambient relabeling.

The two lifts of every original assembly node still designate the same
finite local boundary occurrences. The original face indices and the
actual source lookup on each unchanged cut triangle list are preserved.
-/
theorem sourceContact_pairs_relabel
    {indices : List (Fin count)} {boundary : List (OrientedEdge source)}
    {patch : CutPatch faces indices boundary} (assembly : Assembly faces patch) :
    (sourceContacts (assembly.relabel vertex surface reading)).map (fun contact => (contact.left, contact.right)) =
      (sourceContacts assembly).map (fun contact => (contact.left, contact.right)) := by
  induction assembly with
  | triangle index =>
      rw [Assembly.relabel]
      erw [Assembly.sourceContacts_of_data]
      rfl
  | @sew firstIndices lastIndices firstBoundary lastBoundary first last left right
      firstBase lastBase opposite seam ihLeft ihRight =>
      rw [Assembly.relabel]
      erw [Assembly.sourceContacts_of_data]
      change (SourceContact.ofSeam (seam.relabel vertex surface reading) _ :: _).map _ =
        (SourceContact.ofSeam seam opposite :: _).map _
      rw [List.map_cons, List.map_cons, Map.map_append, Map.map_append, ihLeft, ihRight]
      rfl

end Purelib.Topology.Surface.Cut.Patch.CutPatch.Assembly

end
