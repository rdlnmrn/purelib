module

public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Incidence
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Superelliptic.Branches.Attachment.RowIncidence
import Purelib.Geometry.Rational.Box.Basic

/-! # Actual face incidence of appended branch-cap labels -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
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
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- Every appended label starts side two of a face in the actual attached cap family.

Decoding the original retained inner-size table selects the saved hole
and its local collar label. The face is included by the same retained
attachment's cap-face embedding.
-/
theorem appended_label_attachment_face (attached : AttachmentPreparation fineRealized caps)
    (entry : Fin caps.counts.total) :
    ∃ face : Fin attached.family.attachment.triangles.length,
      ((attached.family.attachment.indexed.triangulation.faces face).edge 2).start =
        Fin.natAdd fineRealized.vertices.count entry := by
  let assembly := attached.assembly
  let family := attached.family
  exact @FamilyPreparation.appended_start_occurs
    fineRealized.vertices.count caps.counts.total assembly.count caps.counts.count
    assembly.triangulation _ _ (rowTriangles fineRealized caps)
    family (rowIndexed fineRealized caps) caps.counts.sizes caps.counts.total_eq 2
    (@appended_row_face sheets DegreeShape curve neighborhoods higher original domains prepared realized
      start requested squareAt saved fine fineRealized caps) entry

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
