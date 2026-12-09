module

public import Purelib.Curves.Superelliptic.Branches.Closure.Compact
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Data.Rat.Fraction

/-! # Original ordinary faces in the compact closure -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

/-- A finite index map preserving positions has distinct values. -/
private theorem position_injective {source target : Nat} (map : Fin source → Fin target)
    (same : ∀ index, (map index).val = index.val) : Function.Injective map :=
  fun first last equal => Fin.ext ((same first).symm.trans ((congrArg Fin.val equal).trans (same last)))

/-- The image of a position-preserving finite map is its exact initial segment. -/
private theorem position_image {source target : Nat} (map : Fin source → Fin target)
    (same : ∀ index, (map index).val = index.val) (face : Fin target) :
    (∃ index, map index = face) ↔ face.val < source :=
  ⟨fun ⟨index, read⟩ => ((same index).symm.trans (congrArg Fin.val read)) ▸ index.isLt,
    fun bound => ⟨⟨face.val, bound⟩, Fin.ext (same ⟨face.val, bound⟩)⟩⟩

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}
  {perimeter : attached.Perimeter}

/-- Embed an original ordinary face in its retained position through both attachments. -/
@[expose] public def compactOrdinaryFace (closed : perimeter.Closure) (index : Fin attached.1.val.assembly.count) :
    Fin closed.2.val.attachment.triangles.length :=
  let family := attached.1.val.family
  let finite := FamilyPreparation.sourceIndex attached.1.val.assembly.count caps.counts.count family index
  FamilyPreparation.sourceIndex family.attachment.triangles.length perimeter.decomposition.components.length
    closed.2.val finite

/-- Neither attachment changes the natural position of an original ordinary face. -/
private theorem compactOrdinaryFace_val (closed : perimeter.Closure) (index : Fin attached.1.val.assembly.count) :
    (compactOrdinaryFace closed index).val = index.val := (rfl)

/-- The original ordinary face positions remain distinct in the same complete compact closure. -/
public theorem compactOrdinaryFace_injective (closed : perimeter.Closure) :
    Function.Injective (compactOrdinaryFace closed) :=
  position_injective (compactOrdinaryFace closed) (compactOrdinaryFace_val closed)

/-- The original ordinary block is precisely the initial segment of the same closed face table. -/
public theorem compactOrdinaryFace_mem_iff (closed : perimeter.Closure)
    (face : Fin closed.2.val.attachment.triangles.length) :
    (∃ index : Fin attached.1.val.assembly.count, compactOrdinaryFace closed index = face) ↔
      face.val < attached.1.val.assembly.count :=
  position_image (compactOrdinaryFace closed) (compactOrdinaryFace_val closed) face

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
