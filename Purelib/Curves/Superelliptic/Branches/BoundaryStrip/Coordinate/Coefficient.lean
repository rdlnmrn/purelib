module

public import Purelib.Curves.Superelliptic.Charts.Branch.Inverse

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.PaidBase
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Observations
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Observation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Field

/-! # The same-source tangent coefficient on a paid original strip observation -/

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
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Gaussian.Field
open Cap.FixedSlopeSupport (ordinaryTangentCoefficientError ordinary_tangentCoefficient_gap_le_of_observation)
open Curve.RowPolynomials.BoundaryPrimitive (ReciprocalObservation)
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
/-- Pay the native ordinary tangent coefficient from the same original strip and host observation.

Both retained payments refer to the supplied host point. The reciprocal
observations use this strip's exact input stream and selected cap stage.
The base and slope use the same transported coordinate and inverse stage.
-/
public theorem paid_tangent_coefficient_gap_le (retained : StripCoordinate G prepared fibreTime)
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    {host : Canonical} {baseStart hostStart : Nat} {baseTarget : Fraction.Rational}
    (baseComparison : Comparison retained.coordinate.geometric.toApproximation
      (GeometricApproximation.exact host).toApproximation baseStart hostStart baseTarget)
    {capStage : Nat} (afterBase : baseComparison.leftIndex ≤ capStage) (pointStage : Nat)
    {supportNeighborhoods : Neighborhoods curve} (same : overlaps.cap.neighborhoods = supportNeighborhoods)
    (inverse ordinaryPolynomial : CoefficientPolynomial)
    (ordinaryRead : ordinaryPolynomial = rows.reciprocalPolynomial inverse)
    (hostInside : domains.val.bank.ambient.Contains host)
    {ordinary : GeometricApproximation} {ordinaryLower tolerance : Fraction.Rational}
    {capStart ordinaryStart : Nat} {reciprocalTarget : Fraction.Rational}
    (observed : ReciprocalObservation retained.input ordinary (inverse.eval host) ordinaryLower tolerance
      capStart ordinaryStart reciprocalTarget)
    (afterReciprocal : observed.1.leftIndex ≤ capStage) :
    let coordinate := (retained.coordinateAt capStage).castNeighborhoods same
    let base := coordinate.paidReading pointStage
    let slope := coordinate.paidSlope.sample pointStage
    let reading := sumFin (fun row =>
      (rows.val row).eval base * (retained.input.sample capStage)⁻¹ ^ (row.val + 1))
    let baseError := 2 * (retained.coordinate.geometric.errorScale *
      (quarterRadius 1 pointStage + quarterRadius 1 capStage) + baseTarget)
    normSq (reading * slope - ordinaryPolynomial.eval host * slope) ≤
      ordinaryTangentCoefficientError rows domains.val.bank.ambient observed.2.2.val baseError
        (2 * (tolerance + reciprocalTarget)) slope := by
  intro coordinate base slope reading baseError
  have paid := retained.paid_base_observation baseComparison afterBase pointStage same
  exact ordinary_tangentCoefficient_gap_le_of_observation rows coordinate pointStage inverse ordinaryPolynomial
    ordinaryRead domains.val.bank.ambient host hostInside paid.1 observed afterReciprocal baseError paid.2

end StripCoordinate
end Preparation
end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
