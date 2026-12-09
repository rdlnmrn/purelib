module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial.PairedRefinement
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial.Request
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PairedStarts
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial.PaidRim
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Prepare the second original disk model from the retained first rim and pay their paired wedge -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace DiskRimPreparation

open Purelib.Data
open Gaussian.Norm.Basic (normSq)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint triangleWedgeArea)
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

/-- Both actual models, one radial depth and the attained original oriented wedge budget. -/
public abbrev PairedAreaPreparation
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstStage)
    (sameDomain : (firstRetained.seed chart).domain = (lastRetained.seed chart).domain)
    (lastStage radialFloor : Nat) (target : Rational) : Type :=
  let rim := fun position => (left.reuseRimStart (lastRetained := lastRetained) sameDomain position).val
  (right : lastRetained.DiskRimPreparation chart disk rim observationStage lastStage) ×
  {_radial : RefinedPairedAreaSelection left right radialFloor (target / 4) //
    let area (face : Fin disk.1.length) :=
      let pair (corner : Fin 3) : PrimitivePoint := ⟨left.2.2.2.val face corner, right.2.2.2.val face corner⟩
      triangleWedgeArea (pair 0) (pair 1) (pair 2)
    normSq (sumFin area) < target}

set_option cleanup.letToHave false in
/-- Prepare and pay a second original disk primitive on the same saved rim and observation stage.

The second chart model consumes the actual first row's retained parameter
programs. Only the original geometric chord and length payments are needed
to pay the effect of keeping the coarse original rim.
-/
public def preparePairedArea
    (actual : ComponentCoordinates prepared)
    {firstRetained : ReciprocalPreparation actual firstRows firstStart}
    (lastRetained : ReciprocalPreparation actual lastRows lastStart)
    {chart : Fin prepared.components.components.length}
    {firstRim : Fin word.length → ChartParameter firstRetained chart}
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstStage)
    (sameDomain : (firstRetained.seed chart).domain = (lastRetained.seed chart).domain)
    (lastStage radialFloor : Nat) {target maximum : Rational} (targetPositive : 0 < target)
    (wordPositive : 0 < word.length) (maximumNonnegative : 0 ≤ maximum)
    (chords : ∀ position : Fin word.length,
      coordinateLength ((firstRim position).val.sample observationStage -
        (firstRim (cyclicSuccessor wordPositive position)).val.sample observationStage) ≤ maximum)
    (length : left.rimLength ≤ (sheets : Rational) * 1024 + 1)
    (maximumPaid :
      2 * max (firstRetained.stagePrimitiveCeiling firstStage) (lastRetained.stagePrimitiveCeiling lastStage) *
        maximum * ((sheets : Rational) * 1024 + 1) < min 1 (target / 4)) :
    PairedAreaPreparation (lastRetained := lastRetained) left sameDomain lastStage radialFloor target := by
  have targetQuarter : 0 < target / 4 := Field.div_pos_direct targetPositive (by decide)
  let paired := preparePairedRefinement actual lastRetained left sameDomain lastStage radialFloor
    (target / 4) targetQuarter
  let right := paired.1
  let radial := paired.2
  have samePrograms (position : Fin word.length) :=
    (left.reuseRimStart (lastRetained := lastRetained) sameDomain position).property
  have bound := left.pairedAreaSum_lt_at_paid_rim right samePrograms
    wordPositive radial maximumNonnegative chords length maximumPaid
  exact ⟨right, radial, bound⟩

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
