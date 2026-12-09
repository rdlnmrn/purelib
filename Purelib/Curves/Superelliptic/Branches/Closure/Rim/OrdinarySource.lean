module

import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.HostSource
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.Closure.Rim
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Disks

/-! # The original ordinary host of the projected signed disk rim -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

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
/-- A projected positive rim edge reads the original host triangle of its retained frame occurrence and sheet.

The original rim slot selects the signed frame occurrence and incoming
sheet of the original ordinary face. The same positive corners survive
the branch attachment.
-/
public theorem rimHost_of_project
    (perimeter : attached.Perimeter)
    (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length)
    (coordinates : fine.2.val.Coordinates)
    (native : SourceEdge attached.1.val.family.attachment.triangles.length)
    (cyclic : native.last = cyclicSuccessor (by decide) native.first)
    (read : native.project attached.1.val.family.attachment.indexed.triangulation.faces =
      (perimeter.componentWordAt component).get position) :
    let packet := perimeter.decomposition.components.get component
    let address := perimeter.componentSourceAt packet position
    let sheet := (perimeter.incoming.values address.val.2).forward (packet.2.get address.val.1)
    let occurrence := attached.2.2.get address.val.2
    ∀ host : LiftedWord.HostEntry (fine.2.val.mesh occurrence.face)
        (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet),
      let ordinary := Coordinates.sourceOfHost fine.2.val attached.1.val.assembly occurrence.face host
      native = attached.1.val.family.attachSource ordinary := by
  intros packet address sheet occurrence host ordinary
  have physical := perimeter.componentWordAt_native_source component position
  exact attached.frameHostSource_eq coordinates address.val.2 sheet host native cyclic (read.trans physical)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
