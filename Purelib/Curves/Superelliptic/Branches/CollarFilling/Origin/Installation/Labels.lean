module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin.Installation
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.NativeBoundary
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Polygon.Stokes.Family

/-! # The original indexed branch cap with its appended origin -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Mesh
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

set_option cleanup.letToHave false in
/-- The reattached origin retains the installed exterior, annular labels, and marked inner child. -/
@[expose] public def InstalledOriginCap
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (inserted : Certificate.InsertionResult cap.subdivisionTail.fillingTail.inner.2.val.1.val) : Type :=
  let annularCount := Fin.Family.total collar.count (fun _ => cap.interior + 2)
  let innerCount := collar.count - 3 + 3
  {mesh : Stokes.Triangulation (fineVertices.count + blockTotal + 1) (annularCount + innerCount) //
    mesh.boundary = cap.indexed.triangulation.boundary.map
      (VertexSewing.OrientedEdge.map Triangulation.Insertion.oldVertex) ∧
    (∀ (row : Fin collar.count) (face : Fin (cap.interior + 2)),
      mesh.faces (Fin.castAdd innerCount (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨row, face⟩)) =
        VertexSewing.OrientedTriangle.map Triangulation.Insertion.oldVertex
          (cap.indexed.triangulation.faces (cap.annularIndex row face))) ∧
    CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces (Fin.natAdd annularCount inserted.val.2))
      (Triangulation.Insertion.newVertex (fineVertices.count + blockTotal))}

set_option cleanup.letToHave false in
/-- Install the refined native cap in the original ambient label order.

The same stored global label map transports all old vertices. The
indexed cap's exact exterior word is retained, each saved annular face
uses its original installed position, and the chosen child of the ear
refinement contains the appended origin label.
-/
public def prepareInstalledOriginCap
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (inserted : Certificate.InsertionResult cap.subdivisionTail.fillingTail.inner.2.val.1.val)
    (native : cap.NativeOriginCap inserted) :
    cap.InstalledOriginCap inserted := by
  let annularCount := Fin.Family.total collar.count (fun _ => cap.interior + 2)
  let innerCount := collar.count - 3 + 3
  let closure := cap.subdivisionTail.fillingTail.closureTail
  let labels := cap.labels
  let enlarged := Certificate.insertionLabels labels
  let mapped := native.val.map enlarged
  let old := Triangulation.Insertion.oldVertex (vertexCount := fineVertices.count + blockTotal)
  let edgeMap := VertexSewing.OrientedEdge.map old
  let outside := cap.indexed.triangulation.boundary.map edgeMap
  have raw := (Stokes.Triangulation.map_boundary native.val enlarged).trans
    ((congrArg (List.map (VertexSewing.OrientedEdge.map enlarged)) native.property.1).trans
      (Certificate.mapInsertionEdges_old labels closure.outerEdges.val))
  have canonical := raw.trans (congrArg (fun word => (word.map (VertexSewing.OrientedEdge.map labels)).map edgeMap)
    closure.outerEdges.property)
  have order : Stokes.EdgeReordering mapped.boundary outside :=
    Eq.mpr (congrArg (fun word => Stokes.EdgeReordering word outside) canonical)
      (Stokes.EdgeReordering.map old cap.native_boundary_reordering.symm)
  let closed := mapped.withBoundaryReordering outside order
  have readFace (index : Fin (annularCount + innerCount)) : closed.faces index =
      VertexSewing.OrientedTriangle.map enlarged (native.val.faces index) :=
    (Stokes.Triangulation.withBoundaryReordering_faces mapped outside order index).trans
      (Stokes.Triangulation.map_faces native.val enlarged index)
  refine ⟨closed, rfl, ?_, ?_⟩
  · intro row face
    let encoded := Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨row, face⟩
    let rows := cap.subdivisionTail.fillingTail.rows
    let annular := rows.mesh.faces encoded
    have oldFace := (cap.indexed.triangulation_faces (cap.annularIndex row face)).trans
      (cap.indexed_annular_face row face)
    exact (readFace (Fin.castAdd innerCount encoded)).trans
      ((congrArg (VertexSewing.OrientedTriangle.map enlarged) (native.property.2.1 encoded)).trans
        ((Certificate.mapInsertionTriangle_old labels annular).trans
          (congrArg (VertexSewing.OrientedTriangle.map old) oldFace.symm)))
  · let child := inserted.val.2
    let nativeLabels := Certificate.insertionLabels cap.innerNativeLabel
    let oldChild := inserted.val.1.faces child
    let rawOrigin := Triangulation.Insertion.newVertex polygon.joinedReadings.length
    have originally : CornerWalks.OrientedTriangle.ContainsVertex oldChild rawOrigin := by
      rcases inserted.property.2.2 with first | second | third
      · exact .inl first.symm
      · exact .inr (.inl second.symm)
      · exact .inr (.inr third.symm)
    have twoMaps := (originally.map nativeLabels).map enlarged
    have originRead := (congrArg enlarged (Certificate.insertionLabels_new cap.innerNativeLabel)).trans
      (Certificate.insertionLabels_new labels)
    have earRead := (native.property.2.2 child).trans
      (cap.nativeInsertedInner_face inserted child)
    have faceRead := (readFace (Fin.natAdd annularCount child)).trans
      (congrArg (VertexSewing.OrientedTriangle.map enlarged) earRead)
    exact Eq.mpr (congrArg (fun triangle => CornerWalks.OrientedTriangle.ContainsVertex triangle _) faceRead)
      (originRead ▸ twoMaps)

end PreparedCapAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
