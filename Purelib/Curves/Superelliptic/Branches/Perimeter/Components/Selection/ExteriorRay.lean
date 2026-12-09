module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Ray
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-! # The original disk position at an actual capped exterior ray -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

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

/-- Read a retained position at the given seed and its original incoming sheet. -/
@[inline] private def locatedAtSeed {Position : Type} {width : Nat}
    (read : Position → Fin width) (incoming : Fin width → Fin width) (position : Position)
    (seed : Fin width) (same : read position = seed) :
    {located : {original : Position // incoming (read original) = incoming seed} //
      read located.val = seed ∧ incoming seed = incoming seed} :=
  ⟨⟨position, congrArg incoming same⟩, same, rfl⟩

set_option cleanup.letToHave false in
/-- Locate an exterior query on the actual capped perimeter at its original initial seed.

The square's physical ray locator supplies the signed fine occurrence and
clock. At that same source, the retained incoming action reads the physical
sheet, and the saved position table returns the original disk packet and round.
-/
public def locateExteriorSeed (perimeter : attached.Perimeter)
    (positions : perimeter.decomposition.Positions) (seed : Fin sheets) (query : Canonical)
    (outside : ¬ domains.val.bank.ambient.StrictContains query) :
    (ray : attached.2.2.ExteriorRay query) ×
      (sheet : Fin sheets) ×
        {located : perimeter.SourcePosition ray.2.1 sheet //
          perimeter.decomposition.read located.val = seed ∧
            (perimeter.incoming.values ray.2.1).forward seed = sheet} := by
  let ray := attached.2.2.intersectExteriorRay query outside
  let incoming := perimeter.incoming.values ray.2.1
  let sheet := incoming.forward seed
  let position := positions.get seed
  have read := positions.read_get seed
  let located := locatedAtSeed perimeter.decomposition.read incoming.forward position seed read
  exact ⟨ray, sheet, located⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
