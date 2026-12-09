module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Complete
import Purelib.Topology.Polygon.Stokes.Occurrences.Injectivity
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.RootIsolation.Power.MeshCoords.Exterior

/-! # The original ordinary triangle of a signed residual frame source -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Polygon.Stokes (OrientedEdge edge_indices_eq_of_nodup)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- A positive finite source of the retained frame is the original attached ordinary host.

The common map uses the same original bounded frame source and sheet.
Directed-side uniqueness fixes the finite source's exact face and both
corners, so the comparison uses the caller's saved ordinary host.
-/
public theorem frameHostSource_eq (attached : FrameAttachment fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    (source : Fin attached.2.1.positions.length) (sheet : Fin sheets) :
    let occurrence := attached.2.2.get source
    let originalEdge := occurrence.entry.1.indexedEdge occurrence.entry.2 sheet
    let family : FamilyPreparation attached.1.val.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.1.val.family
    ∀ (host : LiftedWord.HostEntry (fine.2.val.mesh occurrence.face) originalEdge)
      (actual : SourceEdge family.attachment.triangles.length)
      (_cyclic : actual.last = cyclicSuccessor (by decide) actual.first)
      (_projected : actual.project family.attachment.indexed.triangulation.faces =
        VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
          (fineRealized.identified.occurrenceEdge occurrence sheet)),
      actual = FamilyPreparation.attachSource family
        (Coordinates.sourceOfHost fine.2.val attached.1.val.assembly occurrence.face host) := by
  intros occurrence originalEdge family host actual cyclic projected
  let assembly := attached.1.val.assembly
  let native := Coordinates.sourceOfHost fine.2.val assembly occurrence.face host
  let expected := FamilyPreparation.attachSource family native
  let lift := (Fin.castAdd caps.counts.total :
    Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total))
  have hostCyclic : expected.last = cyclicSuccessor (by decide) expected.first :=
    Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.host_last_eq_cyclic
      (fine.2.val.mesh occurrence.face) host
  have hostProject : native.project assembly.triangulation.faces =
      fineRealized.identified.occurrenceEdge occurrence sheet :=
    (Coordinates.sourceOfHost_project fine.2.val assembly occurrence.face host).trans
      (congrArg (VertexSewing.OrientedEdge.map (fineRealized.identified.cellMap occurrence.face)) host.edge_eq)
  have expectedProject : expected.project family.attachment.indexed.triangulation.faces =
      VertexSewing.OrientedEdge.map lift (fineRealized.identified.occurrenceEdge occurrence sheet) :=
    (FamilyPreparation.embedSource_project family (rowIndexed fineRealized caps) (.inl native)).trans
      (congrArg (VertexSewing.OrientedEdge.map lift) hostProject)
  have unique := Caps.edgeOccurrences_nodup
    (domains := domains) (prepared := prepared) (realized := realized) (saved := saved) (fine := fine)
    (fineRealized := fineRealized) (caps := caps) attached.1.val coordinates
  exact SourceEdge.eq_of_native_project actual expected cyclic hostCyclic
    (edge_indices_eq_of_nodup _ unique actual.source expected.source actual.first expected.first)
    (projected.trans expectedProject.symm)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
