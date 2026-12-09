module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Prepared
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant.Total
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-! # Read the original cap loss on its coarse packet word -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Algebra.FiniteSum.Fin

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

open ParameterPath.Polygon.BoundaryCurve.Preparation.StripCoordinate

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}

set_option cleanup.letToHave false in
/-- The original cap loss reads the full short-side term on its coarse packet word.

The exact formula retains the separate diagonal charge for every second
strip triangle and every original inner filling face.
-/
public theorem capCornerLoss_eq_packet_sum (G : SeparatedBalancedPreparation cycle overlaps requested)
    (polynomial : CoefficientPolynomial) (support envelope : Box) :
    let count := G.collar.count
    let slope := Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial envelope
    let packets := sumFin (fun index => outerPacketScale cycle index)
    capCornerLoss G polynomial support envelope =
      slope * packets * (support.widthX + support.widthY) +
        ((count + (count - 3 + 1) : Nat) : Fraction.Rational) * (slope * support.diagonalSq) := by
  intro count slope packets
  let collar := G.collar
  let long := support.widthX + support.widthY
  let diagonal := slope * support.diagonalSq
  let short (row : Fin count) := outerSecantScale G (Fin.cast collar.count_eq row)
  let charge (row : Fin count) := slope * short row * long
  have shortSum : sumFin short = packets :=
    (sumFin_cast collar.count_eq (outerSecantScale G)).trans (sum_outerSecantScale G)
  have span : sumFin charge = slope * packets * long := by
    calc
      _ = sumFin (fun row => slope * short row) * long := sumFin_mul_right _ _
      _ = (slope * sumFin short) * long := congrArg (· * long) (sumFin_mul_left slope short)
      _ = _ := congrArg (fun value => slope * value * long) shortSum
  have annular :
      sumFin (fun row : Fin count => charge row + diagonal) =
        slope * packets * long + (count : Fraction.Rational) * diagonal :=
    (sumFin_add charge (fun _ => diagonal)).trans
      (congrArg₂ (· + ·) span (Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant count diagonal))
  have inner :=
    Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant (count - 3 + 1) diagonal
  change sumFin (fun row => charge row + diagonal) + sumFin (fun _ : Fin (count - 3 + 1) => diagonal) = _
  calc
    _ = (slope * packets * long + (count : Fraction.Rational) * diagonal) +
        ((count - 3 + 1 : Nat) : Fraction.Rational) * diagonal := congrArg₂ (· + ·) annular inner
    _ = _ := by rw [Fraction.Cast.natCast_add_direct count (count - 3 + 1)]; ring1

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
