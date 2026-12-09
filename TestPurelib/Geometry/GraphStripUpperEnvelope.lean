module

import Purelib.Examples.Geometry.GraphStrip.QuadraticCrossings
import Purelib.Examples.Geometry.GraphStrip.LineParabola.Reading
import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Comparison
import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Reading
import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Observation
import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Triangulation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Preparation
meta import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Reading
meta import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Incidence
meta import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Two rational brackets of the original nonrational upper-envelope corner -/

namespace TestPurelib.Geometry.GraphStripUpperEnvelope

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Examples.Geometry.GraphStrip.UpperEnvelope
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Integration.Partition renaming Interval → Clock

/-- The first two retained stages use different rational cuts of the original crossing. -/
example : cut 0 = 29 / 40 ∧ cut 1 = 57 / 80 := cut_zero_one

/-- The original graphs reject an early bracket and retain both exact observations and all three checks. -/
example :
    let proposed : Bounds := ⟨1 / 4, 1 / 2, by decide +kernel⟩
    let attempt := UpperCrossing.prepare extent horizontal parabola proposed
    attempt.lowerValue = -(7 / 16 : Rational) ∧ attempt.upperValue = -(1 / 4 : Rational) ∧
      match attempt.check with
      | .rejected (.isTrue _) (.isTrue _) (.isFalse _) _ => True
      | _ => False := by
  change heightDifference horizontal parabola (1 / 4) = -(7 / 16 : Rational) ∧
    heightDifference horizontal parabola (1 / 2) = -(1 / 4 : Rational) ∧ True
  decide +kernel

/-- Both bracket readings retain the same original checked exterior and Euler count. -/
example : boundary.decomposition.components.length = 1 ∧ triangulation.eulerCharacteristic = 1 := topology

/-- The original corner uses the same clock on both approximations. -/
private def clock : List Clock := [⟨0, 1⟩]

/-- The displayed clock is the entire original unit segment. -/
private theorem clockChain : Clock.Chain 0 1 clock := .cons (.nil 1)

/-- The single original clock cell is forward and lies in the unit interval. -/
private theorem clockInside (cell : Clock) (member : cell ∈ clock) :
    0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1 := by
  cases member with
  | head => decide +kernel
  | tail _ after => cases after

/-- The two readings enclose the same genuine signed corner, which does not vanish at either stage. -/
example :
    Fraction.abs (Clock.taggedReading clock (cornerCoefficient (cut 1)) -
      Clock.taggedReading clock (cornerCoefficient (cut 0))) ≤ 10 * ((1 / 2 : Rational) ^ 0 * (1 / 20)) ∧
      Clock.taggedReading clock (cornerCoefficient (cut 0)) ≤ -(1 / 4 : Rational) ∧
      Clock.taggedReading clock (cornerCoefficient (cut 1)) ≤ -(1 / 4 : Rational) :=
  ⟨two_brackets_corner (by decide +kernel : 0 ≤ 1) clockChain clockInside,
    corner_tagged_negative 0 clockChain clockInside, corner_tagged_negative 1 clockChain clockInside⟩

/-- The unit density exercises both actual masks on one common physical mesh. -/
private def source (_ : Canonical) : Rational := 1

/-- The same physical density is bounded uniformly at every admitted tag. -/
private theorem sourceBound (point : Canonical) : Fraction.abs (source point) ≤ 1 := by
  change Fraction.abs (1 : Rational) ≤ 1
  decide +kernel

/-- Retain both original mask observations and the same computed shared mesh content allowance. -/
private def paired :=
  compareArea 0 1 (extra := 1 / 16) (ceiling := 1) (by decide +kernel) (by decide +kernel) source
    (fun point _ => sourceBound point)

/-- Both actual masked totals use the same positively paid shrinking-boundary cover. -/
example : -paired.allowance ≤ paired.first.total - paired.last.total ∧
    paired.first.total - paired.last.total ≤ paired.allowance :=
  ⟨paired.lower_bound, paired.upper_bound⟩

/-- The chosen test point is in the exact original positive-height region. -/
private theorem physical_inside : Contains ⟨1 / 2, 1 / 4⟩ := by
  refine ⟨by decide +kernel, ?_⟩
  exact (by decide +kernel : (1 / 4 : Rational) ≤ 1 / 2).trans (height_lower _)

/-- Both selected reference decompositions give original indexed coverage of the same physical point. -/
example : InPhysicalFace 0 (locateFace 0 ⟨1 / 2, 1 / 4⟩ physical_inside).val ⟨1 / 2, 1 / 4⟩ ∧
    InPhysicalFace 1 (locateFace 1 ⟨1 / 2, 1 / 4⟩ physical_inside).val ⟨1 / 2, 1 / 4⟩ :=
  ⟨(locateFace 0 _ physical_inside).property, (locateFace 1 _ physical_inside).property⟩

/-- The original productive corner samples are genuine nonzero signed readings at two different depths. -/
example : (cornerObservation.sample 0).re ≤ -(1 / 4 : Rational) ∧
    (cornerObservation.sample 1).re ≤ -(1 / 4 : Rational) := by
  rw [cornerObservation_sample, cornerObservation_sample]
  exact ⟨(readCorner_bounds 0).2, (readCorner_bounds 1).2⟩

/-- Finite exhaustion preserves the original crossed arcs and the still-wide actual first bracket. -/
example : (crossing.inspect 0 (1 / 1000)).Unresolved := by
  apply UpperCrossing.Inspection.unresolved_of_width
  rw [width]
  decide +kernel

/-- The complete request reuses the actual original signed crossing and pays the independently realized Euler count. -/
example (request : Purelib.Approximation.Gaussian.Observation.Request) :
    let saved := Euclidean.requestReading request
    saved.reading.angles.crossing ≤ -(1 / 4 : Rational) ∧
      (saved.reading.normalized - (triangulation.eulerCharacteristic : Rational)) ^ 2 < request.targetSq := by
  let saved := Euclidean.requestReading request
  exact ⟨saved.reading.crossing_read.symm ▸ (readCorner_bounds (Euclidean.requestDepth request)).2,
    saved.euler_paid⟩

/-- Keep curvature, smooth boundary turn and all five corners in the reading's full-turn units. -/
private def signedParts {depth : Nat} (reading : Euclidean.Reading depth) : Rational × Rational × Rational :=
  let angles := reading.angles
  let period := 4 * angles.quarter
  (reading.area.total / period, (reading.straight + angles.parabola) / period,
    (angles.bottomLeft + angles.bottomRight + angles.topRight + angles.crossing + angles.topLeft) / period)

/-- Both original bracket readings retain distinct smooth terms and opposite corner changes at the same Euler count. -/
private def compareSignedParts : Bool :=
  let first := Euclidean.Reading.atDepth 0
  let last := Euclidean.Reading.atDepth 1
  let (firstArea, firstSmooth, firstCorners) := signedParts first
  let (lastArea, lastSmooth, lastCorners) := signedParts last
  decide (first.angles.marker = 29 / 40 ∧ last.angles.marker = 57 / 80 ∧
    firstArea = 0 ∧ lastArea = 0 ∧ firstSmooth < 0 ∧ lastSmooth < 0 ∧ firstSmooth ≠ lastSmooth ∧
    first.angles.crossing < 0 ∧ last.angles.crossing < 0 ∧
    (firstSmooth - lastSmooth) + (firstCorners - lastCorners) = 0 ∧
    firstArea + firstSmooth + firstCorners = first.normalized ∧
    lastArea + lastSmooth + lastCorners = last.normalized ∧
    triangulation.eulerCharacteristic = 1 ∧ first.normalized = 1 ∧ last.normalized = 1)

#guard compareSignedParts

/-- A too-coarse requested reading retains its unresolved actual angular enclosure. -/
example : (Euclidean.attempt ⟨1 / 1000, by decide +kernel⟩ 0).Unresolved :=
  Euclidean.attempt_unresolved (by decide +kernel)

namespace DecreasingLine

open Purelib.Examples.Geometry.GraphStrip

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Geometry.Rational (Box)

/-- The decreasing line and increasing parabola admit no exact rational cut at their join. -/
example (x : Rational) : ordinate LineParabola.parabola x ≠ ordinate LineParabola.line x :=
  LineParabola.noRationalJoin x

/-- The actual Gaussian density varies in the original conformal metric. -/
example : LineParabola.density ⟨0, 0⟩ = 1 ∧ LineParabola.density ⟨1, 0⟩ = 1 / 4 := by
  have first : Box.unit.Contains ⟨0, 0⟩ := by decide +kernel
  have last : Box.unit.Contains ⟨1, 0⟩ := by decide +kernel
  rw [LineParabola.density_read _ first, LineParabola.density_read _ last]
  decide +kernel

/-- Each independent retained mask is the actual selected pair of original regular chart restrictions. -/
example (depth : Nat) (point : Canonical) :
    let cut := LineParabola.cut depth
    (LineParabola.leftStrip cut).Regular ∧ (LineParabola.rightStrip cut).Regular ∧
      (cut.Contains Box.unit point ↔
        (LineParabola.leftStrip cut).Contains ⟨point.re, point.im⟩ ∨
          cut.marker < point.re ∧ (LineParabola.rightStrip cut).Contains ⟨point.re, point.im⟩) := by
  let cut := LineParabola.cut depth
  exact ⟨(LineParabola.strips_regular cut).1, (LineParabola.strips_regular cut).2,
    LineParabola.cut_contains_strips cut point⟩

/-- The actual varying-metric corner remains negative at both independently selected brackets. -/
example (depth : Nat) (time : Rational) :
    let cut := LineParabola.cut depth
    LineParabola.metricCorner ⟨cut.marker, ordinate LineParabola.parabola cut.marker⟩ cut.marker time < 0 := by
  let cut := LineParabola.cut depth
  have positive : 0 < 1 + cut.marker :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) cut.marker_inside.1
  exact (LineParabola.metricCorner_read ⟨cut.marker, ordinate LineParabola.parabola cut.marker⟩
    cut.marker time positive).trans_lt (LineParabola.transverse.negative cut.depth cut.inside time)

/-- The actual varying-metric data from two independent brackets pay the retained joint positive request. -/
example (request : Request) :
    let saved := LineParabola.requestedReadings request
    Fraction.abs (saved.area.first.total - saved.area.last.total) + saved.boundary.residual ≤ saved.allowance ∧
      saved.allowance ^ 2 < request.targetSq :=
  ⟨(LineParabola.requestedReadings request).paid, LineParabola.requestedReadings_paid request⟩

/-- The fixed unresolved attempt retains the original three observations and unpaid allowance. -/
example :
    (LineParabola.tryRead ⟨1 / 1000, by decide +kernel⟩ 0 0 (extra := 1 / 16)
      (by decide +kernel)).Unresolved := by
  let request : Request := ⟨1 / 1000, by decide +kernel⟩
  have extra : (0 : Rational) < 1 / 16 := by decide +kernel
  apply LineParabola.tryRead_unresolved request 0 0 extra
  have lower := (LineParabola.Readings.read 0 0 extra).allowance_boundary_le
  rw [LineParabola.bracket_width] at lower
  have normalized : (9 / 40 : Rational) ≤ (LineParabola.Readings.read 0 0 extra).allowance :=
    (by decide +kernel : (9 / 40 : Rational) = 9 * ((1 / 2 : Rational) ^ 0 * (1 / 40))).trans_le lower
  exact (by decide +kernel : (1 / 1000 : Rational) ≤ (9 / 40 : Rational) ^ 2).trans
    (Arithmetic.pow_le_pow_direct (by decide +kernel) normalized 2)

end DecreasingLine

end TestPurelib.Geometry.GraphStripUpperEnvelope

namespace TestPurelib.Geometry.GraphStripUpperEnvelope

open Purelib.Examples.Geometry.GraphStrip

/-- The exact quadratic-extension crossing leaves one positive Euclidean exterior turn. -/
example := QuadraticCrossings.upperEnvelope_winding

/-- The line–parabola crossing has the same exact Euclidean exterior winding. -/
example := QuadraticCrossings.lineParabola_winding

/-- The crossing heights, corner spread/cross values, and spread-plus-cross identities hold. -/
example := QuadraticCrossings.upperEnvelope_height
example := QuadraticCrossings.upperEnvelope_corner
example := QuadraticCrossings.lineParabola_height
example := QuadraticCrossings.lineParabola_corner
example := QuadraticCrossings.crossing_spread_add_cross

end TestPurelib.Geometry.GraphStripUpperEnvelope
