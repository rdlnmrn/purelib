module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.Holes.RightSource
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Topology.Polygon.Stokes.EdgeReordering

/-! # The original cap host opposite the exact retained inward right-side source -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveBoundary (TriangleEdgeOwner)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors (HoleBoundary)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}

/-- The opposite of a retained signed hole occurrence belongs to the saved cap triangles.

Membership follows the same original finer boundary reordering and the
same saved triangulation incidence, preserving the mapped orientation.
-/
public theorem boundaryCapEdge_mem
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) :
    (family : Fin caps.counts.count) →
      (position : Fin (caps.boundaries.get (Fin.cast caps.counts.count_eq family)).keys.length) →
      (inward : Fin sheets) →
    let hole := Fin.cast caps.counts.count_eq family
    let boundary := caps.boundaries.get hole
    let map := VertexSewing.OrientedEdge.map (Fin.castAdd (n := fineRealized.vertices.count) caps.counts.total)
    let native := fineRealized.identified.occurrenceEdge (boundary.occurrence position) inward
    (map native).reverse ∈ (rowTriangles fineRealized caps family).flatMap OrientedTriangle.boundary := by
  intro family position inward
  let hole := Fin.cast caps.counts.count_eq family
  let boundary := caps.boundaries.get hole
  let identified := fineRealized.identified
  let native := identified.occurrenceEdge (boundary.occurrence position) inward
  let map := VertexSewing.OrientedEdge.map (Fin.castAdd (n := fineRealized.vertices.count) caps.counts.total)
  let edge := (map native).reverse
  let triangles := rowTriangles fineRealized caps family
  let indexed := rowIndexed fineRealized caps family
  let originals := boundary.indexedEdges identified
  have member : native ∈ originals :=
    (boundary.mem_indexedEdges identified native).mpr ⟨position, inward, rfl⟩
  have forward : map native ∈ originals.map map := Map.mem_map_of_mem member
  have backwards : map native ∈ (originals.map map).reverse := (Reverse.mem_reverse _).mpr forward
  let row := saved.2.2.get hole
  have ordering := PreparedCapAt.boundary_reordering
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) (caps.get hole) boundary
  have onCap : edge ∈ indexed.triangulation.boundary :=
    (EdgeReordering.mem_iff ordering edge).mpr
      (Map.mem_map_of_mem (f := OrientedEdge.reverse) backwards)
  have occurrences : triangleEdgeOccurrences indexed.triangulation.faces =
      triangles.flatMap OrientedTriangle.boundary :=
    congrArg (fun rows : List (OrientedTriangle _) => rows.flatMap OrientedTriangle.boundary)
      ((OfFn.Basic.ofFn_congr indexed.triangulation_faces).trans indexed.faces_eq)
  have incident : edge ∈ triangles.flatMap OrientedTriangle.boundary :=
    occurrences ▸ (EdgeReordering.mem_iff indexed.triangulation.incidence edge).mpr
      (Membership.mem_append.mpr (.inl onCap))
  exact incident

/-- The exact opposite of a lifted inward right-side occurrence belongs to the saved cap triangle spine.

Membership follows the same original finer boundary reordering and the
same saved triangulation incidence, preserving the mapped orientation.
-/
public theorem rightCapEdge_mem
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count)
    (child : Fin (2 ^ (prepared.cells.depth + fine.1))) (inward : Fin sheets) :
    let hole := Fin.cast caps.counts.count_eq family
    let boundary := caps.boundaries.get hole
    let source := boundary.rightSource child
    let map := VertexSewing.OrientedEdge.map (Fin.castAdd (n := fineRealized.vertices.count) caps.counts.total)
    let native := fineRealized.identified.occurrenceEdge (boundary.occurrence source.val) inward
    (map native).reverse ∈ (rowTriangles fineRealized caps family).flatMap OrientedTriangle.boundary :=
  let boundary := caps.boundaries.get (Fin.cast caps.counts.count_eq family)
  boundaryCapEdge_mem fineRealized caps family (boundary.rightSource child).val inward

/-- Locate the original cap triangle at the upward counterpart of the actual retained inward right-side occurrence.

The original cap family index and the bounded right-side child select the
same finer hole word. The supplied inward sheet selects its original
ordinary lift. Its opposite directed edge belongs to the same retained
cap, so the original triangle finder supplies both ordered cap corners.
-/
public def prepareRightCapHost
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count)
    (child : Fin (2 ^ (prepared.cells.depth + fine.1))) (inward : Fin sheets) :
    let hole := Fin.cast caps.counts.count_eq family
    let boundary := caps.boundaries.get hole
    let source := boundary.rightSource child
    let map := VertexSewing.OrientedEdge.map (Fin.castAdd (n := fineRealized.vertices.count) caps.counts.total)
    let native := fineRealized.identified.occurrenceEdge (boundary.occurrence source.val) inward
    (edge : {value : OrientedEdge (fineRealized.vertices.count + caps.counts.total) //
      value = (map native).reverse}) ×
    {host : TriangleEdgeOwner (rowTriangles fineRealized caps family) edge.val //
      ((rowTriangles fineRealized caps family)[host.position.val]'host.position.isLt).edge host.first = edge.val} := by
  let hole := Fin.cast caps.counts.count_eq family
  let boundary := caps.boundaries.get hole
  let source := boundary.rightSource child
  let identified := fineRealized.identified
  let native := identified.occurrenceEdge (boundary.occurrence source.val) inward
  let map := VertexSewing.OrientedEdge.map (Fin.castAdd (n := fineRealized.vertices.count) caps.counts.total)
  let edge := (map native).reverse
  let triangles := rowTriangles fineRealized caps family
  have incident : edge ∈ triangles.flatMap OrientedTriangle.boundary :=
    rightCapEdge_mem fineRealized caps family child inward
  let host := TriangleEdgeOwner.find edge triangles incident
  exact ⟨⟨edge, rfl⟩, ⟨host, TriangleEdgeOwner.find_edge edge triangles incident⟩⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
