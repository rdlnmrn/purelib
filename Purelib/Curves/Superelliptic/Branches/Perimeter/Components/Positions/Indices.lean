module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components
import Purelib.Data.Rat.Fraction

/-! # Bounded source indices within the original ordered component words -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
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
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- The actual word position of a bounded orbit round and the same fine signed source. -/
def componentSourcePosition (perimeter : attached.Perimeter) (component : perimeter.Component)
    (round : Fin component.2.labels.length) (source : Fin attached.2.1.positions.length) :
    Fin (perimeter.componentWord component).length :=
  let count := attached.2.1.positions.length
  have belowRound : round.val * count + source.val < (round.val + 1) * count :=
    (Nat.add_lt_add_left source.isLt _).trans_eq (Nat.succ_mul round.val count).symm
  have withinWord := belowRound.trans_le (Nat.mul_le_mul_right count round.isLt)
  ⟨round.val * count + source.val, withinWord.trans_eq (perimeter.componentWord_length component).symm⟩

/-- The retained round and fine source keep their exact scalar row-major position. -/
theorem componentSourcePosition_val (perimeter : attached.Perimeter) (component : perimeter.Component)
    (round : Fin component.2.labels.length) (source : Fin attached.2.1.positions.length) :
    (perimeter.componentSourcePosition component round source).val =
      round.val * attached.2.1.positions.length + source.val := (rfl)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
