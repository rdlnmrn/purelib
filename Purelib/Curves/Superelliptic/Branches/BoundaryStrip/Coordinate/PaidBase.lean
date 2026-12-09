module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Observations
public import Purelib.Curves.Superelliptic.Charts.Branch.Inverse

/-! # The paid strip base reading in the original grid ambient -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Framed (ChartDomains)
variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

namespace StripCoordinate

variable {G : Collar.SeparatedBalancedPreparation cycle overlaps requested}
  {index : Fin G.polygon.joinedReadings.length}
  {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {prepared : Preparation G.polygon index time unit} {fibreTime : Fraction.Rational}

set_option cleanup.letToHave false in
/-- Bound the original strip's paid base at the retained coordinate and observed host.

The comparison is the original exact-host comparison at the supplied
cap stage. Transport of the chosen coordinate to an equal neighborhood
retains the paid base. Every such base lies in the fixed grid ambient.
-/
public theorem paid_base_observation (retained : StripCoordinate G prepared fibreTime)
    {host : Canonical} {baseStart hostStart : Nat} {baseTarget : Fraction.Rational}
    (baseComparison : Comparison retained.coordinate.geometric.toApproximation
      (GeometricApproximation.exact host).toApproximation baseStart hostStart baseTarget)
    {capStage : Nat} (afterBase : baseComparison.leftIndex ≤ capStage) (pointStage : Nat)
    {supportNeighborhoods : Neighborhoods curve} (same : overlaps.cap.neighborhoods = supportNeighborhoods) :
    let coordinate := (retained.coordinateAt capStage).castNeighborhoods same
    let base := coordinate.paidReading pointStage
    domains.val.bank.ambient.Contains base ∧
      normSq (base - host) ≤ 2 * (retained.coordinate.geometric.errorScale *
        (quarterRadius 1 pointStage + quarterRadius 1 capStage) + baseTarget) := by
  intros coordinate base
  have sameBase : base = (retained.coordinateAt capStage).paidReading pointStage :=
    (retained.coordinateAt capStage).castNeighborhoods_paidReading same pointStage
  exact ⟨domains.val.bank.root_refines_ambient.contains (coordinate.paidReading_inside_largeSquare higher pointStage),
    (congrArg (fun point : Canonical => normSq (point - host)) sameBase).trans_le
      (retained.paid_reading_near_exact_base baseComparison (inputStage := capStage) afterBase pointStage)⟩

end StripCoordinate
end Preparation
end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
