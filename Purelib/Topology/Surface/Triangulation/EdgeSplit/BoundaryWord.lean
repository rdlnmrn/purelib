module

public import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Topology.Chain.PathBoundary.Cycle
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Incidence
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Incidence

/-! # Transport of the original directed boundary words under both edge splits -/

namespace Purelib.Topology.Surface.Triangulation.BoundaryWord

open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Insertion (oldVertex)
open Purelib.Data renaming Vector → VectorData

variable {vertices faces : Nat}

/-- Read the original bounded boundary occurrence's starting vertex. -/
@[expose] public def start (mesh : Triangulation vertices faces) (edge : Fin mesh.boundary.length) : Fin vertices :=
  (mesh.boundary.get edge).start

/-- Read the original bounded boundary occurrence's ending vertex. -/
@[expose] public def finish (mesh : Triangulation vertices faces) (edge : Fin mesh.boundary.length) : Fin vertices :=
  (mesh.boundary.get edge).finish

/-- An actual ordered list of bounded boundary occurrences with its checked closing endpoint. -/
public abbrev Closed (mesh : Triangulation vertices faces) :=
  Σ word : List (Fin mesh.boundary.length),
    {anchor : Fin vertices // PathEndpoints (start mesh) (finish mesh) word anchor anchor}

/-- Read all the actual retained component words without reconstructing the traversal. -/
public def ofComponents {mesh : Triangulation vertices faces} {gluing : Gluing mesh}
    {orders : VectorData (LinkOrder mesh) vertices} {surface : Manifold gluing orders}
    (boundary : BoundaryComponents surface) : List (Closed mesh) :=
  boundary.decomposition.components.map fun component =>
    let chain := Purelib.Topology.Chain.PathBoundary.componentPath component
    let anchor := start mesh component.start
    let expanded : PathEndpoints (start mesh) (finish mesh)
        (component.nodes.flatMap fun edge => [edge]) anchor anchor :=
      chain.flatMap (start mesh) (fun edge => [edge]) fun edge =>
        (PathEndpoints.cons (PathEndpoints.nil (finish mesh edge))).castFinish
          (boundary.traversal_endpoints edge).symm
    ⟨component.nodes, ⟨anchor, by
      have same : component.nodes.flatMap (fun edge => [edge]) = component.nodes := by
        induction component.nodes with
        | nil => rfl
        | cons head tail afterward => exact congrArg (List.cons head) afterward
      rw [same] at expanded
      exact expanded⟩⟩

variable {owner : Triangulation vertices (faces + 1)} {source : Gluing owner}
variable (checked : Incidence source)

/-- The original boundary cell keeps its old occurrence or is replaced by its two directed halves. -/
public def splitSlot (selected index : Fin owner.boundary.length) :
    List (Fin (EdgeSplit.ofBoundary checked selected).boundary.length) :=
  if same : index = selected then
    [EdgeSplit.halfIndex checked selected 0, EdgeSplit.halfIndex checked selected 1]
  else [EdgeSplit.oldBoundaryIndex checked selected index same]

/-- The actual replacement path has the same mapped endpoints as its original edge. -/
public theorem splitSlot_path (selected index : Fin owner.boundary.length) :
    let target := EdgeSplit.ofBoundary checked selected
    PathEndpoints (start target) (finish target) (splitSlot checked selected index)
      (oldVertex (start owner index)) (oldVertex (finish owner index)) := by
  let target := EdgeSplit.ofBoundary checked selected
  by_cases same : index = selected
  · subst index
    let first := EdgeSplit.halfIndex checked selected 0
    let last := EdgeSplit.halfIndex checked selected 1
    let original := checked.corner (.boundary selected)
    have begins : original.vertex = start owner selected :=
      congrArg OrientedEdge.start (checked.corner_edge (.boundary selected))
    have ends : original.next.vertex = finish owner selected :=
      congrArg OrientedEdge.finish (checked.corner_edge (.boundary selected))
    have a := EdgeSplit.half_readback checked selected 0
    have b := EdgeSplit.half_readback checked selected 1
    have beginTag : start target first = oldVertex (start owner selected) :=
      (congrArg OrientedEdge.start a).trans (congrArg oldVertex begins)
    have finishTag : finish target last = oldVertex (finish owner selected) :=
      (congrArg OrientedEdge.finish b).trans (congrArg oldVertex ends)
    have joined : finish target first = start target last :=
      (congrArg OrientedEdge.finish a).trans (congrArg OrientedEdge.start b).symm
    have tail : PathEndpoints (start target) (finish target) [last] (start target last) (finish target last) :=
      .cons (.nil _)
    change PathEndpoints (start target) (finish target) (splitSlot checked selected selected) _ _
    unfold splitSlot
    rw [dite_eq_left rfl]
    exact (((PathEndpoints.cons (tail.castStart joined.symm)).castStart beginTag).castFinish finishTag)
  · let slot := EdgeSplit.oldBoundaryIndex checked selected index same
    have original := EdgeSplit.oldBoundary_readback checked selected index same
    have begins : start target slot = oldVertex (start owner index) := congrArg OrientedEdge.start original
    have ends : finish target slot = oldVertex (finish owner index) := congrArg OrientedEdge.finish original
    change PathEndpoints (start target) (finish target) (splitSlot checked selected index) _ _
    unfold splitSlot
    rw [dite_eq_right same]
    exact ((PathEndpoints.cons (PathEndpoints.nil (finish target slot))).castStart begins).castFinish ends

/-- Transport an entire actual closed boundary word through a single checked exterior split. -/
public def splitBoundary (selected : Fin owner.boundary.length) (loop : Closed owner) :
    Closed (EdgeSplit.ofBoundary checked selected) :=
  ⟨loop.1.flatMap (splitSlot checked selected), ⟨oldVertex loop.2.1,
    loop.2.2.flatMap oldVertex (splitSlot checked selected) (splitSlot_path checked selected)⟩⟩

/-- An interior split retains every original boundary occurrence in its original directed order. -/
public def splitInterior (selected : Fin owner.internalEdges.length) (loop : Closed owner) :
    Closed (EdgeSplit.Interior.ofEdge checked selected) :=
  let target := EdgeSplit.Interior.ofEdge checked selected
  let retained := EdgeSplit.Interior.oldBoundaryIndex checked selected
  let keep (edge : Fin owner.boundary.length) := [retained edge]
  let path := loop.2.2.flatMap oldVertex keep fun edge =>
    let a : start target (retained edge) = oldVertex (start owner edge) :=
      congrArg OrientedEdge.start (EdgeSplit.Interior.oldBoundary_readback checked selected edge)
    let b : finish target (retained edge) = oldVertex (finish owner edge) :=
      congrArg OrientedEdge.finish (EdgeSplit.Interior.oldBoundary_readback checked selected edge)
    ((PathEndpoints.cons (PathEndpoints.nil (finish target (retained edge)))).castStart a).castFinish b
  ⟨loop.1.flatMap keep, ⟨oldVertex loop.2.1, path⟩⟩

end Purelib.Topology.Surface.Triangulation.BoundaryWord
