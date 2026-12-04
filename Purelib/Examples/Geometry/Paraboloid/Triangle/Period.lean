module

public import Purelib.Examples.Geometry.Paraboloid.Triangle.Chart
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Euler
public import Purelib.Geometry.Rational.Polygon.Vertical.Period.Preparation
import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Period

/-! # Signed curvature and Euler readings of the original trimmed paraboloid -/

namespace Purelib.Examples.Geometry.Paraboloid.Triangle

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodSources RequestedPeriodReading)
open Purelib.Geometry.Surfaces.Implicit
open Graph (Patch)

/-- Each source clock of the actual polygon boundary maps into the original trimmed level set. -/
public theorem sourceEdge_position (patch : Patch equation ambient 2) (side : Fin 3) {time : Rational}
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let native := (trim.boundaryEdge side).point time
    Trimmed patch (position ⟨native.re, native.im⟩) := by
  dsimp only
  rw [trim.boundaryEdge_point]
  exact edge_position patch side lower upper

/-- Prepare the original triangle with the exact induced metric and its global unit floors. -/
public def preparePeriod : Region.LoopsPeriodPreparation trim.boundaryLoop metric 0 :=
  Graph.preparePolynomialPeriod height trim.boundaryLoop

/-- Read the original trim's smooth area, oriented sides and corners with its exact induced metric.

The result retains the original polygon decomposition and its derivative,
clock and metric certificates. The positive target controls the normalized
sum of the actual signed terms.
-/
public def readPeriod (request : Request) :
    Region.LoopsRequestedPeriodOutcome trim.boundaryLoop metric request 0 :=
  Graph.readPolynomialPeriod height trim.boundaryLoop request

/-- The signed readings of the original trimmed level set pay the requested squared distance from one. -/
public theorem readPeriod_accurate {region : Region trim.boundaryLoop} {metricDepth : Nat}
    {sources : PeriodSources region metric metricDepth} {request : Request}
    (saved : RequestedPeriodReading sources request) :
    (saved.observation.total - (1 : Rational)) ^ 2 < request.targetSq := by
  have paid := saved.accurate
  rw [trim.euler_eq_one sources] at paid
  exact paid

end Purelib.Examples.Geometry.Paraboloid.Triangle
