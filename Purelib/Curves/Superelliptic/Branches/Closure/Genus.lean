module

public import Purelib.Curves.Superelliptic.Branches.Closure.Compact
public import Purelib.Curves.Superelliptic.Differentials.Basic
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.AbsoluteEuler
import Purelib.Curves.Superelliptic.Topology.Profile
import Purelib.Data.Rat.Fraction
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Box.Basic

/-! # Genus and differential dimension of the original closed capped frame -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}
  {perimeter : attached.Perimeter}

/-- The capped Euler arithmetic is the signed form of the original corrected genus balance. -/
private theorem eulerOfGenusBalance (sheets degree divisor genus : Nat)
    (sheetsPositive : 0 < sheets) (degreePositive : 0 < degree) (divisorPositive : 0 < divisor)
    (balance : 2 * genus + (divisor - 1) = (sheets - 1) * (degree - 1)) :
    (sheets : Int) * (1 - (degree : Int)) + (degree : Int) + (divisor : Int) = 2 - 2 * (genus : Int) := by
  have restore : sheets - 1 + 1 = sheets := Nat.sub_add_cancel (Nat.succ_le_of_lt sheetsPositive)
  have product : sheets * (degree - 1) = (sheets - 1) * (degree - 1) + (degree - 1) :=
    (congrArg (· * (degree - 1)) restore.symm).trans (Nat.succ_mul _ _)
  have signed : (1 : Int) - (degree : Int) = -((degree - 1 : Nat) : Int) := by omega0
  have expanded : (sheets : Int) * (1 - (degree : Int)) = -((sheets * (degree - 1) : Nat) : Int) :=
    (congrArg (fun value : Int => (sheets : Int) * value) signed).trans
      (Int.ofNat_mul_negOfNat sheets (degree - 1))
  rewrite [expanded]
  omega0

/-- The original defect balance gives the signed form of Riemann–Hurwitz. -/
private theorem eulerOfDefectBalance (sheets defect genus : Nat)
    (balance : defect + 2 = 2 * sheets + 2 * genus) :
    (2 : Int) - 2 * (genus : Int) = 2 * (sheets : Int) - (defect : Int) := by
  omega0

/-- The original compact closed attachment realizes the genus profile when the same fine return has the divisor count.

The old compact frame supplies its absolute finite-branch count. The
new compact incidence supplies one disk per original fine return; the
supplied count is for precisely that same retained decomposition.
-/
public theorem compactClosure_eulerCharacteristic_eq_genus (closed : perimeter.Closure)
    (count : perimeter.decomposition.components.length = curve.ramificationDivisor) :
    (compactClosure closed).eulerCharacteristic = 2 - 2 * (curve.genusCertificate.genus : Int) := by
  have closedRead := compactClosure_eulerCharacteristic_eq closed
  have cappedRead := FrameAttachment.compact_eulerCharacteristic_eq_degree attached
  have infinityRead := congrArg Int.ofNat count
  have arithmetic := eulerOfGenusBalance sheets curve.polynomial.natDegree curve.ramificationDivisor
    curve.genusCertificate.genus
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo)
    curve.degreePositive curve.ramificationDivisor_pos curve.twice_genus_add_ramification
  exact closedRead.trans ((congr (congrArg Int.add cappedRead) infinityRead).trans arithmetic)

/-- The original compact closed attachment has the Euler count of the same curve's differential index dimension. -/
public theorem compactClosure_eulerCharacteristic_eq_differentialDimension (closed : perimeter.Closure)
    (count : perimeter.decomposition.components.length = curve.ramificationDivisor) :
    (compactClosure closed).eulerCharacteristic = 2 - 2 * (curve.differentialDimension : Int) :=
  (compactClosure_eulerCharacteristic_eq_genus closed count).trans
    (congrArg (fun genus : Nat => (2 : Int) - 2 * (genus : Int)) curve.differentialDimension_eq_genus.symm)

/-- The same closed compact frame has Euler characteristic twice the sheet count minus its total ramification defect. -/
public theorem compactClosure_eulerCharacteristic_eq_riemannHurwitz (closed : perimeter.Closure)
    (count : perimeter.decomposition.components.length = curve.ramificationDivisor) :
    (compactClosure closed).eulerCharacteristic = 2 * (sheets : Int) - (curve.branchProfile.totalDefect : Int) := by
  have twice := curve.genusCertificate.twice_genus_eq_numerator.trans curve.genusCertificate_numerator
  have balance := curve.branchProfile_defect_balance.trans (congrArg (2 * sheets + ·) twice.symm)
  exact (compactClosure_eulerCharacteristic_eq_genus closed count).trans
    (eulerOfDefectBalance sheets curve.branchProfile.totalDefect curve.genusCertificate.genus balance)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
