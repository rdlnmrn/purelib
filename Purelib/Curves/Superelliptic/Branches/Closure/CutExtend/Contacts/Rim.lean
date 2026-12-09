module

public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
public import Purelib.Curves.Superelliptic.Branches.Closure.Rim
import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Cyclic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Order
import Purelib.Data.Rat.Fraction

/-! # Native mixed finite and disk sources of a retained closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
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

/-- Read the original signed finite segment and disk rim of an actual mixed closed-cut contact.

Either enumeration order retains the same two positive source edges.
The disk source names its exact original rim position. The finite
side reads that same signed perimeter word edge from the original
capped face bank.
-/
public theorem prepareClosedCut_mixed_rim_sources
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (member : contact ∈ sourceContacts (perimeter.prepareClosedCut closed coordinates finite).2.patch.assembly)
    (finiteSide diskSide : SourceEdge closed.2.val.attachment.triangles.length)
    (orientation :
      (finiteSide = contact.left ∧ diskSide = contact.right) ∨ (finiteSide = contact.right ∧ diskSide = contact.left))
    (inFinite : finiteSide.source.val < attached.1.val.family.attachment.triangles.length)
    (inDisk : attached.1.val.family.attachment.triangles.length ≤ diskSide.source.val) :
    let native := (closed.2.val.ordinaryPreimage finiteSide inFinite).val
    let appended := (closed.2.val.readAppendedSource diskSide inDisk).val
    let position := Fin.cast (closed.1.get appended.1).word_length appended.2.source
    let edge := native.project attached.1.val.family.attachment.indexed.triangulation.faces
    closed.2.val.attachSource native = finiteSide ∧
      edge = (perimeter.componentWordAt appended.1).get position ∧
      diskSide = closed.rimSource appended.1 position :=
  perimeter.mixed_rim_sources_of_cyclic closed contact (sourceContacts_cyclic _ contact member)
    finiteSide diskSide orientation inFinite inDisk

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
