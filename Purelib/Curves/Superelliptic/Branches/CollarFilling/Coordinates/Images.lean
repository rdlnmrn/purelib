module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Images.Readback
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates
import Purelib.Curves.Superelliptic.Charts.Branch.Cap

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-! Saved cap-face images retain the original annular StripCoordinate or
inner Cap.Point. Their complete curve comparisons consume those same
original image programs and original coordinate caches. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery

/-- Retarget both original channels through equalities of the actual retained image pairs. -/
private def channels_of_image_eq
    (firstOriginal lastOriginal firstSaved lastSaved : CoherentNamed × CoherentNamed)
    (firstSame : firstSaved = firstOriginal) (lastSame : lastSaved = lastOriginal)
    (compared : NamedEquivalent firstOriginal.1.name lastOriginal.1.name ×
      NamedEquivalent firstOriginal.2.name lastOriginal.2.name) :
    NamedEquivalent firstSaved.1.name lastSaved.1.name ×
      NamedEquivalent firstSaved.2.name lastSaved.2.name :=
  ⟨compared.1.transport
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) firstSame.symm)
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) lastSame.symm),
    compared.2.transport
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name) firstSame.symm)
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name) lastSame.symm)⟩

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
  {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
  {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

/-- The exact complete paired comparison along the same retained annular diagonal.

This exposed function type retains the original row, clock, unit bound and
both saved face queries in their original order. Both channel comparisons
keep the original image owners and finite-request programs.
-/
@[expose] def DiagonalImageComparison
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    : Type 2 :=
  ∀ (index : Fin G.collar.count) (outer : Fraction.Rational)
    (unit : 0 ≤ outer ∧ outer ≤ 1)
    (first : FaceQuery G cap (cap.annularIndex index
      (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc) outer 1 unit
      (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩))
    (last : FaceQuery G cap (cap.annularIndex index (Fin.last (cap.interior + 1))) outer 0 unit
      (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)),
    NamedEquivalent (image G cap first).1.name (image G cap last).1.name ×
      NamedEquivalent (image G cap first).2.name (image G cap last).2.name

/-- Both actual saved cap-face images agree along their complete unchanged diagonal.

The original automatic comparison is consumed once at the same row and
clocks. Scalar readbacks change only its displayed image owners; both
original channels, retained queries and comparison requests are preserved.
-/
def diagonal_image_comparison
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) : DiagonalImageComparison G cap := by
  intro index outer unit first last
  exact channels_of_image_eq
    (AnnularQuery.image G cap (annular G cap index
      (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc outer 1 unit
      (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩) first))
    (AnnularQuery.image G cap (annular G cap index (Fin.last (cap.interior + 1)) outer 0 unit
      (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩) last))
    (image G cap first) (image G cap last)
    (annular_image G cap index
      (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc outer 1 unit
      (show (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩) first)
    (annular_image G cap index (Fin.last (cap.interior + 1)) outer 0 unit
      (show (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩) last)
    (diagonal_images G cap index outer unit first last)

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
