module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Side
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.Reference
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The signed paired-side error of the original atlas observations -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation.Reading

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature span)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face}
  {edge : Fin mesh.owner.internalEdges.length}
  {forward : mesh.SeamChange edge false} {backward : mesh.SeamChange edge true}
  {grid clock : Quadrature}

/-- The native dyadic error coefficient on one paired edge of the original mesh.

The clock remainder and retagging of the affine references contribute the
first three factors. Each chart's original projective side contributes its
uniform magnitude and slope once, with the exact two-half factor.
-/
public abbrev seamNativeRate (remainder clockSlope firstMagnitude firstSlope lastMagnitude lastSlope : Rational) :
    Rational :=
  remainder * lastMagnitude + lastSlope * (2 * clockSlope + 1) +
    2 * (firstMagnitude + firstSlope) + 2 * (lastMagnitude + lastSlope)

/-- Bound the actual pair of opposite signed atlas geodesic observations.

Each raw native side compares with its own affine reference. The exact
mate clock aligns those two separately tagged references. Both retained
original observations use the same positive period denominator.
-/
public theorem seamResidual_error (reading : Reading prepared ready grid clock)
    (firstRates : mesh.SeamClockRates edge false forward) (lastRates : mesh.SeamClockRates edge true backward)
    (firstBounds : let corner := (mesh.surface.incidence.internalCornerPair edge).1
      (mesh.triangles corner.face).EdgeGeodesicBounds (prepared.sources corner.face (ready corner.face)).2.connection
        corner.position)
    (lastBounds : let corner := (mesh.surface.incidence.internalCornerPair edge).2
      (mesh.triangles corner.face).EdgeGeodesicBounds (prepared.sources corner.face (ready corner.face)).2.connection
        corner.position)
    (coefficientError : Rational)
    (pointwise : ∀ time, span.Contains time →
      let first := (mesh.surface.incidence.internalCornerPair edge).1
      let last := (mesh.surface.incidence.internalCornerPair edge).2
      let firstSource := (prepared.sources first.face (ready first.face)).2
      let lastSource := (prepared.sources last.face (ready last.face)).2
      let speed := ((mesh.seamClockProgram edge false forward).derivativeEval (ofCoordinate time)).re
      Fraction.abs ((mesh.triangles first.face).edgeGeodesicCoefficient firstSource.connection grid
        first.position time - speed * (mesh.triangles last.face).edgeGeodesicCoefficient lastSource.connection grid
          last.position (mesh.clock first time)) ≤ coefficientError) :
    Fraction.abs (reading.samples.seamResidual (mesh.surface.incidence.internalCornerPair edge)) ≤
      coefficientError + (1 / 2 : Rational) ^ clock.depth *
        seamNativeRate firstRates.2.remainder firstRates.2.slope firstBounds.weighted.value firstBounds.weighted.slope
          lastBounds.weighted.value lastBounds.weighted.slope := by
  let pair := mesh.surface.incidence.internalCornerPair edge
  let first := pair.1
  let last := pair.2
  let firstSource := (prepared.sources first.face (ready first.face)).2
  let lastSource := (prepared.sources last.face (ready last.face)).2
  let firstCoefficient := (mesh.triangles first.face).edgeGeodesicCoefficient firstSource.connection grid first.position
  let lastCoefficient := (mesh.triangles last.face).edgeGeodesicCoefficient lastSource.connection grid last.position
  let firstReference := Cell.taggedReading clock.cells firstCoefficient
  let lastReference := Cell.taggedReading clock.cells lastCoefficient
  let denominator := grid.fullTurnDenominator
  let firstValue := reading.samples.geodesic first
  let lastValue := reading.samples.geodesic last
  let firstRaw := firstValue * denominator
  let lastRaw := lastValue * denominator
  have firstError := reading.geodesicReference_error first firstBounds
  have lastError := reading.geodesicReference_error last lastBounds
  have changeError := mesh.seamReference_error firstRates lastRates clock firstCoefficient lastCoefficient
    coefficientError lastBounds.weighted.value lastBounds.weighted.slope lastBounds.slopeNonnegative pointwise
    (fun time inside => lastBounds.magnitude grid time inside.1 inside.2)
    (fun i j iInside jInside => lastBounds.secant grid i j iInside.1 iInside.2 jInside.1 jInside.2)
  have firstEquation : firstRaw + lastRaw =
      (firstRaw - firstReference) + (firstReference + lastReference) + (lastRaw - lastReference) := by ring1
  have raw := calc
    Fraction.abs (firstRaw + lastRaw) ≤
        Fraction.abs (firstRaw - firstReference) + Fraction.abs (firstReference + lastReference) +
          Fraction.abs (lastRaw - lastReference) := by
      rw [firstEquation]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans
        (Arithmetic.add_le_add_right_direct (Bounds.Abs.abs_add_le_direct _ _) _)
    _ ≤ _ := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstError changeError) lastError
  have denominatorOne : (1 : Rational) ≤ denominator :=
    (by decide +kernel : (1 : Rational) ≤ 4).trans grid.four_le_fullTurnDenominator
  have denomNonnegative : (0 : Rational) ≤ denominator :=
    (by decide +kernel : (0 : Rational) ≤ 1).trans denominatorOne
  rw [reading.samples.seamResidual_eq]
  change Fraction.abs (firstValue + lastValue) ≤ _
  calc
    _ = Fraction.abs (firstValue + lastValue) * 1 := (Fraction.Field.mul_one_direct _).symm
    _ ≤ Fraction.abs (firstValue + lastValue) * denominator :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorOne (Arithmetic.abs_nonneg_direct _)
    _ = Fraction.abs (firstRaw + lastRaw) := by
      rw [show firstRaw + lastRaw = (firstValue + lastValue) * denominator by
          dsimp only [firstRaw, lastRaw]; ring1, Bounds.Abs.abs_mul_direct,
        Bounds.Abs.abs_of_nonnegative denomNonnegative]
    _ ≤ _ := raw.trans_eq (by unfold seamNativeRate; ring1)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation.Reading
