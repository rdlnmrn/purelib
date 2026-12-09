module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial.Request
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PairedStarts

/-! # Refine the original disk wedge using both actual primitive models -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace DiskRimPreparation

open Purelib.Data
open Rat.Fraction (Rational)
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
/-- Refine both original disk primitives at one observation using the first held row's cached programs. -/
public def preparePairedRefinement
    (actual : ComponentCoordinates prepared)
    {firstRetained : ReciprocalPreparation actual firstRows firstStart}
    (lastRetained : ReciprocalPreparation actual lastRows lastStart)
    {chart : Fin prepared.components.components.length}
    {firstRim : Fin word.length → ChartParameter firstRetained chart}
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstStage)
    (sameDomain : (firstRetained.seed chart).domain = (lastRetained.seed chart).domain)
    (lastStage radialFloor : Nat) (target : Rational) (targetPositive : 0 < target) :
    let rim := fun position => (left.reuseRimStart (lastRetained := lastRetained) sameDomain position).val
    (right : lastRetained.DiskRimPreparation chart disk rim observationStage lastStage) ×
      RefinedPairedAreaSelection left right radialFloor target := by
  intro rim
  let right : lastRetained.DiskRimPreparation chart disk rim observationStage lastStage :=
    prepareDiskFromRimStarts actual lastRetained chart disk rim observationStage lastStage
  let radial : RefinedPairedAreaSelection left right radialFloor target :=
    left.prepareRefinedPairedAreaDepth right radialFloor target targetPositive
  exact ⟨right, radial⟩

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
