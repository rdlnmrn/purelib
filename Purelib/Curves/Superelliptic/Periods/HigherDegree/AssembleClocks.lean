module

public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts

import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Complete
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.DirectedBoundary
import Purelib.Curves.Superelliptic.Branches.Closure.DirectedSides
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFanNative
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeRimContacts
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SplitAssemble
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces

/-! # Pure-geometry `ClosedSurfaceWedgeProofs` bundle on the attached closed surface -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FrameAttachment edgeOccurrences_nodup)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
  (componentOrdinaryHost)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

attribute [local irreducible]
  Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation.attachSource
  Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation.embedSource
  ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.localPreparation
  ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt.annularIndex
  BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.CollarPreparation.outerFanHostSource

set_option cleanup.letToHave false in
/-- Outer-fan mixed contact location in the exact `ClosedSurfaceWedgeProofs` shape. -/
private theorem freeCut_fanLoc {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized start requested squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    (attached : FrameAttachment fineRealized caps)
    (fineCoords : Coordinates fine.2.val)
    (c : SourceContact attached.1.val.family.attachment.indexed.faces)
    (hL : c.left.source.val < attached.1.val.assembly.count)
    (hR : attached.1.val.assembly.count ≤ c.right.source.val)
    (hCyc : c.left.last = cyclicSuccessor (by decide) c.left.first ∧
      c.right.last = cyclicSuccessor (by decide) c.right.first) :
    ∃ (r : Fin caps.counts.count)
      (i : Fin (collars.2.2.get
        (Fin.cast caps.counts.count_eq r)).geometry.collar.count)
      (k : Fin ((caps.get (Fin.cast caps.counts.count_eq r)).interior + 1)),
      c.left = attached.1.val.family.attachSource
        ((collars.2.2.get (Fin.cast caps.counts.count_eq r)).outerFanHostSource
          (caps.get (Fin.cast caps.counts.count_eq r)) i k attached.1.val.assembly) ∧
      c.right = attached.1.val.family.embedSource
        (.inr ⟨r, ⟨(caps.get (Fin.cast caps.counts.count_eq r)).annularIndex i k.castSucc, 0, 1⟩⟩) :=
  attached_outerFan_native_sources attached.1.val fineCoords c hL hR hCyc

set_option cleanup.letToHave false in
/-- Infinity-rim mixed contact location in the exact `ClosedSurfaceWedgeProofs` shape. -/
private theorem freeCut_rimLoc {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized start requested squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (fineCoords : Coordinates fine.2.val)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (hCyc : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first)
    (finSide diskSide : SourceEdge closed.2.val.attachment.triangles.length)
    (orient : (finSide = contact.left ∧ diskSide = contact.right) ∨
      (finSide = contact.right ∧ diskSide = contact.left))
    (inFin : finSide.source.val < attached.1.val.family.attachment.triangles.length)
    (inDisk : attached.1.val.family.attachment.triangles.length ≤ diskSide.source.val) :
    ∃ (c : Fin perimeter.decomposition.components.length) (p : Fin (perimeter.componentWordAt c).length),
      finSide = closed.2.val.attachSource (attached.1.val.family.attachSource
        (let packet := perimeter.decomposition.components.get c
         let addr := perimeter.componentSourceAt packet p
         let occ := attached.2.2.get addr.val.2
         Coordinates.sourceOfHost fine.2.val attached.1.val.assembly occ.face
           (componentOrdinaryHost (attached := attached) perimeter c p))) ∧
      diskSide = closed.2.val.embedSource
        (.inr ⟨c, ⟨Fin.cast (closed.1.get c).word_length.symm p, 1, 2⟩⟩) := by
  rcases mixed_rim_native_sources perimeter closed fineCoords contact hCyc finSide diskSide orient inFin inDisk
    with ⟨c, p, h1, h2⟩
  exact ⟨c, p, h1, h2⟩

set_option cleanup.letToHave false in
/-- Prove the pure-geometry `ClosedSurfaceWedgeProofs` bundle on `attached`, `perimeter`, `closed`. -/
public theorem freeCut_wedgeGeometryProofs {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized start requested squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (fineCoords : Coordinates fine.2.val) :
    ClosedSurfaceWedgeProofs attached.1.val.family closed
      (fun r => (collars.2.2.get
        (Fin.cast caps.counts.count_eq r)).geometry.collar.count)
      (fun r _ => (caps.get (Fin.cast caps.counts.count_eq r)).interior + 1)
      (fun r i k => (collars.2.2.get (Fin.cast caps.counts.count_eq r)).outerFanHostSource
        (caps.get (Fin.cast caps.counts.count_eq r)) i k attached.1.val.assembly)
      (fun r i k => ⟨(caps.get (Fin.cast caps.counts.count_eq r)).annularIndex i k.castSucc, 0, 1⟩)
      (fun c => (perimeter.componentWordAt c).length)
      (fun c p =>
        let packet := perimeter.decomposition.components.get c
        let addr := perimeter.componentSourceAt packet p
        let occ := attached.2.2.get addr.val.2
        Coordinates.sourceOfHost fine.2.val attached.1.val.assembly occ.face
          (componentOrdinaryHost (attached := attached) perimeter c p))
      (fun c p => ⟨Fin.cast (closed.1.get c).word_length.symm p, 1, 2⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h => Fin.ext (Fin.mk.inj h)
  · exact attached.frame_reverse_absent (edgeOccurrences_nodup attached.1.val fineCoords)
  · exact perimeter.closed_edgeOccurrences_nodup closed fineCoords
  · exact freeCut_fanLoc attached fineCoords
  · exact freeCut_rimLoc attached perimeter closed fineCoords

end Purelib.Curves.Superelliptic.Periods.HigherDegree
