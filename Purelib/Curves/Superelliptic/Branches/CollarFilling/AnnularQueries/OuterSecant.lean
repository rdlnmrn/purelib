module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
import Purelib.Data.Gaussian.Norm.Bounds

/-! # Paid secants at the saved outer annular clocks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Rational
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    (G : SeparatedBalancedPreparation cycle overlaps requested)

namespace AnnularQuery.AtParameters

/-- The two supplied outer annular query samples use their original short-side payment.

The two expected unit clock pairs identify the times and fibre one.
The actual coordinate and sample stage of each supplied query are kept.
-/
public theorem outer_secant_normSq
    (index : Fin G.polygon.joinedReadings.length)
    {expectedLeft expectedRight : {pair : Fraction.Rational × Fraction.Rational //
      (0 ≤ pair.1 ∧ pair.1 ≤ 1) ∧ (0 ≤ pair.2 ∧ pair.2 ≤ 1)}}
    (leftQuery : AtParameters G index expectedLeft) (rightQuery : AtParameters G index expectedRight)
    {left right : Fraction.Rational}
    (left_eq : expectedLeft.val = (left, 1)) (right_eq : expectedRight.val = (right, 1))
    (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter right -
        (BoundaryCurve.chord G.polygon index).parameter left) ^ 2) ^ 2 / 2))
    {leftStage rightStage : Nat} (leftLater : request.stage ≤ leftStage) (rightLater : request.stage ≤ rightStage) :
    Gaussian.Norm.Basic.normSq (leftQuery.2.2.input.sample leftStage - rightQuery.2.2.input.sample rightStage) ≤
      (BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G index * (right - left)) ^ 2 := by
  let pair := fun (p : {pair : Fraction.Rational × Fraction.Rational //
    (0 ≤ pair.1 ∧ pair.1 ≤ 1) ∧ (0 ≤ pair.2 ∧ pair.2 ≤ 1)}) => p.val
  have left := (congrArg pair leftQuery.1.property).trans left_eq
  have right := (congrArg pair rightQuery.1.property).trans right_eq
  have sourceTime := congrArg Prod.fst left
  have targetTime := congrArg Prod.fst right
  have short := BoundaryCurve.Preparation.StripCoordinate.outer_secant_normSq index leftQuery.2.2 rightQuery.2.2
    (congrArg Prod.snd left) (congrArg Prod.snd right) sourceTime.symm targetTime.symm
    request leftLater rightLater
  exact (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (short.trans_eq
    (congrArg (fun difference =>
      (BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G index * difference) ^ 2)
      (congrArg₂ (· - ·) targetTime sourceTime)))

end AnnularQuery.AtParameters
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
