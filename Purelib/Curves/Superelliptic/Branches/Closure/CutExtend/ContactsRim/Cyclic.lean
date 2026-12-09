module

public import Purelib.Curves.Superelliptic.Branches.Closure.Rim
import Purelib.Topology.Surface.DiskClosure.Rim.Contacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides.Swap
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

/-- Orient the two displayed seam sides from the finite source to the opposite rim source. -/
private theorem oriented_rim_sides {vertices faces : Nat} {table : Fin faces → OrientedTriangle vertices}
    (contact : SourceContact table)
    (ordered : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first)
    (finite disk : SourceEdge faces)
    (orientation : (finite = contact.left ∧ disk = contact.right) ∨ (finite = contact.right ∧ disk = contact.left)) :
    (disk.last = cyclicSuccessor (by decide) disk.first) ∧
      disk.project table = (finite.project table).reverse := by
  rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ordered.2, contact.opposite⟩
  · exact ⟨ordered.1, contact.swap.opposite⟩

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

/-- A cyclic mixed contact reads its original finite segment and the matching disk rim.

The two corner-order certificates apply to the original opposite
source edges. The finite preimage and rim position retain the exact
closed attachment and original signed perimeter edge.
-/
public theorem mixed_rim_sources_of_cyclic
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (ordered : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first)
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
      diskSide = closed.rimSource appended.1 position := by
  let family := closed.2.val
  let native := family.ordinaryPreimage finiteSide inFinite
  have directed := oriented_rim_sides contact ordered finiteSide diskSide orientation
  have read := closed.mixed_rim_sources finiteSide diskSide inFinite inDisk directed.1 directed.2
  exact ⟨native.property, read.1, read.2⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
