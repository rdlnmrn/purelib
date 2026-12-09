module

import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Rows
public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.Fin.Cases

/-! # Native cap rows of retained contacts between appended faces -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The starting vertex of a directed triangle side is its original indexed corner. -/
private theorem edge_start {vertexCount : Nat} (face : Stokes.OrientedTriangle vertexCount) (side : Fin 3) :
    (face.edge side).start = corner face side := by
  rcases Fin.Cases.three side with rfl | rfl | rfl <;> rfl

set_option cleanup.letToHave false in
/-- The sides of an attached contact between appended faces belong to the same original cap.

The finish of the left edge is the start of the right edge. Their two
retained cap faces share that vertex after exact source decoding, so the
original disjointness of different cap rows identifies the rows.
-/
public theorem capRows_eq_of_contact (attached : AttachmentPreparation fineRealized caps) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    ∀ (actual : SourceContact family.attachment.indexed.faces)
      (leftAppended : attached.assembly.count ≤ actual.left.source.val)
      (rightAppended : attached.assembly.count ≤ actual.right.source.val),
    (family.readAppendedSource actual.left leftAppended).val.1 =
      (family.readAppendedSource actual.right rightAppended).val.1 := by
  intro family actual leftAppended rightAppended
  let left := family.readAppendedSource actual.left leftAppended
  let right := family.readAppendedSource actual.right rightAppended
  let indexed := rowIndexed fineRealized caps
  let leftFace := (indexed left.val.1).triangulation.faces left.val.2.source
  let rightFace := (indexed right.val.1).triangulation.faces right.val.2.source
  by_cases different : left.val.1 = right.val.1
  · exact different
  · have native := family.projectNative_contact indexed actual (.inr left.val) (.inr right.val)
      left.property right.property
    have endpoint := congrArg Stokes.OrientedEdge.start native
    have shared : corner leftFace left.val.2.last = corner rightFace right.val.2.first := endpoint.symm
    have starts := (edge_start leftFace left.val.2.last).trans
      (shared.trans (edge_start rightFace right.val.2.first).symm)
    exact (row_starts_ne (caps := caps) left.val.1 right.val.1 different
      left.val.2.source right.val.2.source left.val.2.last right.val.2.first starts).elim

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
