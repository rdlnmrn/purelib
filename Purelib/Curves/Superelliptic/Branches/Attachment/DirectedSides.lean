module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.DirectedSides

/-! # Directed ordinary source owners in the actual cap attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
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

/-- Equal directed edges of two retained ordinary attachment faces recover the original face and side.

Both finite positions belong to the actual ordinary prefix of this
attachment. Its original common vertex inclusion is injective, so the
same ordinary incidence and cached leaf coordinates identify the owners.
-/
public theorem ordinary_face_edge_injective (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates) :
    let family := attached.family
    ∀ (first last : Fin family.attachment.triangles.length) (firstSide lastSide : Fin 3),
      first.val < attached.assembly.count → last.val < attached.assembly.count →
      (family.attachment.indexed.faces first).edge firstSide = (family.attachment.indexed.faces last).edge lastSide →
      first = last ∧ firstSide = lastSide := by
  intro family
  have inclusion : Function.Injective
      (Fin.castAdd caps.counts.total : Fin fineRealized.vertices.count →
        Fin (fineRealized.vertices.count + caps.counts.total)) := by
    intro first last same
    have value := congrArg (fun index : Fin (fineRealized.vertices.count + caps.counts.total) => index.val) same
    exact Fin.ext value
  exact family.source_face_edge_injective (Caps.rowIndexed fineRealized caps) inclusion
    (fun first last firstSide lastSide =>
      attached.assembly.face_edge_injective coordinates first last firstSide lastSide)

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
