module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback

/-! # Reuse the cached original rim programs in the second reciprocal model -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace DiskRimPreparation

open Purelib.Data
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {original count : Nat} {component : Fin count}
  {word : List (OrientedEdge original)} {disk : Disk component word}
  {chart : Fin prepared.components.components.length}
  {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
  {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
  {firstStart lastStart : Nat}
  {firstRetained : ReciprocalPreparation charts firstRows firstStart}
  {lastRetained : ReciprocalPreparation charts lastRows lastStart}
  {firstRim : Fin word.length → ChartParameter firstRetained chart}
  {observationStage firstStage : Nat}

set_option cleanup.letToHave false in
/-- Reuse the exact cached rim program in the second Model with the same physical domain. -/
public def reuseRimStart
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstStage)
    (sameDomain : (firstRetained.seed chart).domain = (lastRetained.seed chart).domain)
    (position : Fin word.length) :
    {restaged : ChartParameter lastRetained chart // restaged.val = (firstRim position).val} := by
  let cache : ChartParameter firstRetained chart := left.1.val (Fin.cast disk.word_length.symm position)
  let source (parameter : ChartParameter firstRetained chart) : GeometricApproximation := parameter.val
  have physical : cache = firstRim position :=
    rimProgram_eq (retained := firstRetained) (chart := chart) (disk := disk) (rim := firstRim) left position
  let restaged : ChartParameter lastRetained chart :=
    ⟨cache.val, fun stage =>
      Eq.mp (congrArg (fun domain : Box => domain.Contains (cache.val.sample stage)) sameDomain)
        (cache.property stage)⟩
  exact ⟨restaged, congrArg source physical⟩

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
