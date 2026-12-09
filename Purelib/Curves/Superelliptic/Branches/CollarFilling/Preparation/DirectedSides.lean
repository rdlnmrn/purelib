module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.LabelInjectivity
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement.Edges
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Directed side uniqueness of a saved refined cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Geometry.Rational (Box)
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {square : Box}
  {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- Mapped face readbacks transport duplicate-freeness of the original positive edge spine. -/
private theorem mapped_occurrences_nodup {source target nativeCount mappedCount : Nat}
    (native : Fin nativeCount → Stokes.OrientedTriangle source)
    (mapped : Fin mappedCount → Stokes.OrientedTriangle target)
    (size : nativeCount = mappedCount) (labels : Fin source → Fin target)
    (read : ∀ old, mapped (Fin.cast size old) = VertexSewing.OrientedTriangle.map labels (native old))
    (injective : Function.Injective labels) (unique : (Stokes.triangleEdgeOccurrences native).Nodup) :
    (Stokes.triangleEdgeOccurrences mapped).Nodup := by
  let mappedNative := fun index => VertexSewing.OrientedTriangle.map labels (native index)
  have table : List.ofFn mapped = List.ofFn mappedNative :=
    OfFn.Basic.ofFn_congr_size size.symm _ _ (fun first last scalar =>
      (congrArg mapped (show first = Fin.cast size last from Fin.ext scalar)).trans (read last))
  have spine : Stokes.triangleEdgeOccurrences mapped =
      (Stokes.triangleEdgeOccurrences native).map (VertexSewing.OrientedEdge.map labels) :=
    (congrArg (fun triangles : List (Stokes.OrientedTriangle target) =>
      triangles.flatMap Stokes.OrientedTriangle.boundary) table).trans
      (Stokes.triangleEdgeOccurrences_map labels native)
  exact Eq.mpr (congrArg List.Nodup spine)
    (Nodup.nodup_map_of_injective (VertexSewing.OrientedEdge.map_injective labels injective) unique)

/-- One actual mapped branch cap has a duplicate-free complete original directed edge spine.

The native annular and inner incidence already distinguishes every
directed occurrence. The same retained injective global labels map the
full original sequence into its unchanged saved Indexed faces.
-/
theorem edgeOccurrences_nodup
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (boundary : fineExteriors.HoleBoundary neighbors hole) :
    (Stokes.triangleEdgeOccurrences cap.indexed.triangulation.faces).Nodup := by
  let filling := cap.subdivisionTail.fillingTail
  let closure := filling.closureTail
  let result := closure.labelledResult
  let indexed := cap.indexed
  let labels := cap.labels
  let closed := closure.closed
  have native := InnerFilling.refined_edgeOccurrences_nodup polygon collar filling.inner.1.val
    filling.inner.1.property filling.inner.2 cap.interior filling.rows
    filling.cut.val filling.cut.property filling.pair.val filling.pair.property
    filling.cancelled.val filling.cancelled.property closure.inward.val closure.inward.property
    closure.outerEdges.val closure.innerEdges.val closure.outerEdges.property closure.innerEdges.property
    closed.val closed.property.1
  have read (index : Fin _) :
      indexed.triangulation.faces (Fin.cast result.triangles_length.symm index) =
        VertexSewing.OrientedTriangle.map labels (closed.val.faces index) :=
    (indexed.triangulation_faces _).trans ((result.2.2.2.property.1 index).trans
      (congrArg (VertexSewing.OrientedTriangle.map labels) (closed.property.2 index).symm))
  exact mapped_occurrences_nodup closed.val.faces indexed.triangulation.faces
    result.triangles_length.symm labels read
    (cap.labels_injective boundary) native

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
