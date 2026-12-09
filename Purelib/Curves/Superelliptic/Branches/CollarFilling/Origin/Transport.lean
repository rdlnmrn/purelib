module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
public import Purelib.Geometry.Rational.Polygon.Ear.Filling.Insertion.Relabeling
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement

/-! # Inserted ear faces at the original branch cap labels -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface
open Purelib.Geometry.Rational.Polygon.Ear.Filling
open Framed (ChartDomains)
open PuncturedFaces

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

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

namespace PreparedCapAt

variable {blockSize_eq : collar.count = blockSizes block.val}

/-- Follow an original ear vertex into the same cap's retained native label bank. -/
@[expose] public def innerNativeLabel
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    Fin polygon.joinedReadings.length → Fin (refinedVertexCount collar.count cap.interior) :=
  let depth := cap.interior
  fun vertex => retainVertex depth (innerIndex (Fin.cast collar.count_eq.symm vertex))

/-- Map the actual inserted ear into the enlarged native label bank of the same cap.

The old labels follow the original inner inclusion. Only the inserted
origin uses the additional final label.
-/
public def nativeInsertedInner
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (inserted : Certificate.InsertionResult cap.subdivisionTail.fillingTail.inner.2.val.1.val) :
    Stokes.Triangulation (refinedVertexCount collar.count cap.interior + 1) (collar.count - 3 + 3) :=
  inserted.val.1.map (Certificate.insertionLabels cap.innerNativeLabel)

/-- Each installed inner face reads the exact retained child triangle under its extended labels. -/
public theorem nativeInsertedInner_face
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (inserted : Certificate.InsertionResult cap.subdivisionTail.fillingTail.inner.2.val.1.val)
    (face : Fin (collar.count - 3 + 3)) :
    (cap.nativeInsertedInner inserted).faces face =
      VertexSewing.OrientedTriangle.map (Certificate.insertionLabels cap.innerNativeLabel)
        (inserted.val.1.faces face) :=
  Stokes.Triangulation.map_faces inserted.val.1 (Certificate.insertionLabels cap.innerNativeLabel) face

/-- The old face selected by the origin still reads the original installed ordered labels.

The bounded ear face is included at the same appended cap position. Its
corners use the exact native inner label map and the saved global labels.
-/
public theorem installedOriginFace
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (located : cap.subdivisionTail.fillingTail.inner.2.val.1.Location (0 : Canonical)) :
    cap.indexed.triangulation.faces (cap.innerFaceIndex located.1) =
      VertexSewing.OrientedTriangle.map (fun vertex => cap.labels (cap.innerNativeLabel vertex))
        (cap.subdivisionTail.fillingTail.inner.2.val.1.val.faces located.1) :=
  (cap.indexed.triangulation_faces (cap.innerFaceIndex located.1)).trans
    (cap.indexed_inner_face located.1)

/-- The inserted ear preserves the exact opposite of the cap's saved annular inner word.

The same retained ear boundary is moved through its old label map. Its
signed order is the reverse of the actual stored attachment word under
the inclusion into the enlarged native vertex bank.
-/
public theorem nativeInsertedInner_boundary
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (inserted : Certificate.InsertionResult cap.subdivisionTail.fillingTail.inner.2.val.1.val) :
    let closure := cap.subdivisionTail.fillingTail.closureTail
    (cap.nativeInsertedInner inserted).boundary =
      (closure.innerEdges.val.reverse.map Stokes.OrientedEdge.reverse).map
        (VertexSewing.OrientedEdge.map Triangulation.Insertion.oldVertex) := by
  let filled := cap.subdivisionTail.fillingTail.inner
  let original := filled.2.val.1.val
  let closure := cap.subdivisionTail.fillingTail.closureTail
  let embedEdge := VertexSewing.OrientedEdge.map
    (Triangulation.Insertion.oldVertex (vertexCount := refinedVertexCount collar.count cap.interior))
  let old := InnerFilling.inRefinement polygon collar filled.2 cap.interior
  have oldMap : (original.map cap.innerNativeLabel).boundary = old.boundary :=
    (Stokes.Triangulation.map_boundary original cap.innerNativeLabel).trans
      (InnerFilling.inRefinement_boundary polygon collar filled.2 cap.interior).symm
  have installed : old.boundary = closure.innerEdges.val.reverse.map Stokes.OrientedEdge.reverse :=
    (InnerFilling.inRefinement_boundary_eq polygon collar filled.1.val filled.1.property filled.2 cap.interior).trans
      (congrArg (fun word => word.reverse.map Stokes.OrientedEdge.reverse) closure.innerEdges.property.symm)
  exact (Certificate.mapInsertion_boundary original inserted cap.innerNativeLabel).trans
    (congrArg (List.map embedEdge) (oldMap.trans installed))

end PreparedCapAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
