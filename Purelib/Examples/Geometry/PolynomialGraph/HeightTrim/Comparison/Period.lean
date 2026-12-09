module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Period
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Preparation
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Truncation
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Corner.Comparison
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.BankComparison
-- The original self-stage read reduces its own two extension spans without changing the retained clocks.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Enclosure
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Reading
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Enclosure
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Reading
-- Read the original signed total of the exact checked winding samples.
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Geometry
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The original capped Gauss–Bonnet reading and its checked intrinsic period -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.Data.List.Rat.Linear (sum_congr sum_zero)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing (OmittedArc)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialMetric)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)
variable {grid clock : Quadrature} {spatial : Nat}

/-- A collapsed original span retains its tags but contributes zero from their exact zero weights. -/
private theorem taggedReading_zero_width (span : Bounds) (width : span.width = 0) (stage : Nat)
    (source : Rational → Rational) :
    Clock.taggedReading (Clock.dyadic span stage) source = 0 := by
  let cells := Clock.dyadic span stage
  unfold Clock.taggedReading
  calc
    _ = (cells.map fun _ => (0 : Rational)).sum := by
      apply sum_congr
      intro cell member
      rw [Clock.dyadic_signedLength span stage member, width, Fraction.Field.zero_mul_direct,
        Fraction.Field.zero_mul_direct]
    _ = _ := sum_zero cells

/-- The retained bottom extension from a stage to itself has no missing span. -/
public theorem readBottomExtension_self (grid : Quadrature) (endpointDepth : Nat) :
    saved.readBottomExtension saved (Nat.le_refl _) grid endpointDepth = 0 := by
  unfold readBottomExtension readHorizontal
  apply taggedReading_zero_width
  dsimp only [bottomExtension, Bounds.width]
  ring1

/-- The retained level arc's additional endpoint span from a stage to itself has zero length. -/
public theorem extendedArcReading_self (grid : Quadrature) (clockDepth endpointDepth : Nat) :
    saved.extendedArcReading saved (Nat.le_refl _) grid clockDepth endpointDepth = saved.readArc grid clockDepth := by
  unfold extendedArcReading
  have collapsed :
      (saved.omittedArc grid (saved.arcExtension saved (Nat.le_refl _))
        (saved.arcExtension_refines saved (Nat.le_refl _)) endpointDepth).total = 0 := by
    unfold omittedArc OmittedArc.read
    apply taggedReading_zero_width
    dsimp only [arcExtension, Bounds.width]
    ring1
  rw [collapsed]
  ring1

/-- The original capped reading has the unchanged area, three smooth sides and five actual corners. -/
public theorem cappedGaussBonnetReading_eq_terms (grid cornerClock lowerClock upperClock : Quadrature)
    (verticalDepth clockDepth endpointDepth : Nat) (extra : Rational) :
    saved.cappedGaussBonnetReading grid cornerClock lowerClock upperClock verticalDepth clockDepth endpointDepth extra =
      saved.truncationAreaReading grid verticalDepth extra +
        (readHorizontal grid 1 0 saved.bottomSpan clockDepth + saved.readArc grid clockDepth +
          readHorizontal grid (-1) 1 topSpan clockDepth) +
        (rationalCorners grid cornerClock + saved.capCorners grid lowerClock upperClock) := by
  unfold cappedGaussBonnetReading gaussBonnetTerms
  rw [saved.readBottomExtension_self, saved.extendedArcReading_self]
  ring1

/-- Pay the three original comparisons independently on their actual signed tagged terms. -/
public def cappedPeriodReadbackAllowance (grid clock cornerClock lowerClock upperClock : Quadrature)
    (verticalDepth spatial : Nat) (extra : Rational) : Rational :=
  let area := saved.truncationAreaComparisonAllowance proper grid verticalDepth spatial extra
  let bottom := saved.bottomSpan.width * (bottomReadingSlope * (saved.bottomSpan.width *
    ((1 / 2 : Rational) ^ clock.depth + (1 / 2 : Rational) ^ clock.depth)))
  let corners := ((List.ofFn fun index : Fin 6 => index).map
    (saved.sewnDiskCornerAllowance grid clock cornerClock lowerClock upperClock)).sum
  area + (bottom + corners)

/-- The old full capped reading and the actual certified atlas samples agree up to their explicit retagging costs.

The original signed terms keep their individual labels and clock
schedules. The area uses its actual overlap and fiber weights. The
smooth comparison only retags the original bottom across the seam,
and each of the original corners pays its separate exact ray clock.
-/
public theorem cappedGaussBonnetReading_sub_periodSamples_le
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (cornerClock lowerClock upperClock : Quadrature) (verticalDepth endpointDepth : Nat) (extra : Rational) :
    Fraction.abs (saved.cappedGaussBonnetReading grid cornerClock lowerClock upperClock
        verticalDepth clock.depth endpointDepth extra - (samples.curvature + samples.geodesic + samples.corners)) ≤
      saved.cappedPeriodReadbackAllowance proper grid clock cornerClock lowerClock upperClock verticalDepth spatial
        extra := by
  let area := saved.truncationAreaReading grid verticalDepth extra
  let curved := readHorizontal grid 1 0 saved.bottomSpan clock.depth + saved.readArc grid clock.depth +
    readHorizontal grid (-1) 1 topSpan clock.depth
  let turns := rationalCorners grid cornerClock + saved.capCorners grid lowerClock upperClock
  have areaPaid := saved.truncationArea_sub_periodCurvature_le proper samples verticalDepth extra
  have smoothPaid := saved.periodGeodesic_sub_le proper samples clock.depth
  have cornerPaid := saved.periodCorners_sub_le proper samples cornerClock lowerClock upperClock
  rw [saved.cappedGaussBonnetReading_eq_terms]
  change Fraction.abs ((area + curved + turns) - (samples.curvature + samples.geodesic + samples.corners)) ≤ _
  rw [show (area + curved + turns) - (samples.curvature + samples.geodesic + samples.corners) =
    (area - samples.curvature) + ((curved - samples.geodesic) + (turns - samples.corners)) by ring1]
  have rest := (abs_add_le_direct (curved - samples.geodesic) (turns - samples.corners)).trans
    (Arithmetic.add_le_add_direct ((abs_sub_comm_direct curved samples.geodesic).trans_le smoothPaid)
      ((abs_sub_comm_direct turns samples.corners).trans_le cornerPaid))
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct areaPaid rest)

/-- The checked winding's original Euler payment controls the old signed capped reading with its own retagging cost. -/
public theorem cappedPeriod_legacy_paid
    (native : Sewing.NativeWinding (saved.sewnDiskRegion proper))
    (banks : Sewing.CheckedBanks (saved.sewnDiskLayout proper)) (request : Request)
    (cornerClock lowerClock upperClock : Quadrature) (verticalDepth endpointDepth : Nat) (extra : Rational) :
    let reading := cappedPeriod native banks request
    let grid := reading.grid
    let clock := reading.clock
    let spatial := clock.depth
    let old := saved.cappedGaussBonnetReading grid cornerClock lowerClock upperClock
      verticalDepth clock.depth endpointDepth extra
    let retag := saved.cappedPeriodReadbackAllowance proper grid clock cornerClock lowerClock upperClock
      verticalDepth spatial extra
    Fraction.abs (old - 1) ≤ retag + Fraction.abs (reading.total - 1) ∧ (reading.total - 1) ^ 2 < request.targetSq := by
  let reading := cappedPeriod native banks request
  let samples := reading.samples
  let old := saved.cappedGaussBonnetReading reading.grid cornerClock lowerClock upperClock
    verticalDepth reading.clock.depth endpointDepth extra
  let retag := saved.cappedPeriodReadbackAllowance proper reading.grid reading.clock cornerClock lowerClock upperClock
    verticalDepth reading.clock.depth extra
  change Fraction.abs (old - 1) ≤ retag + Fraction.abs (reading.total - 1) ∧
    (reading.total - 1) ^ 2 < request.targetSq
  have paid := saved.cappedGaussBonnetReading_sub_periodSamples_le proper samples cornerClock lowerClock upperClock
    verticalDepth endpointDepth extra
  change Fraction.abs (old - reading.total) ≤ retag at paid
  rw [show old - 1 = (old - reading.total) + (reading.total - 1) by ring1]
  refine ⟨(abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct paid le_rfl), ?_⟩
  exact cappedPeriod_paid native banks request

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
