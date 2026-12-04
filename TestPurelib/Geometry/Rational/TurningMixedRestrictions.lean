module

import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Mixed.Restrictions
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Data.Gaussian.Basic

/-!
# Original mixed restrictions

The original cut-crossing segment is followed forward, backward, and forward
again, with actual retained comparisons and adjacent normalized directions.
-/

namespace TestPurelib.Geometry.Rational.TurningMixedRestrictions

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Dense.Rational.CauchyIndex.Events
open Purelib.Geometry.Rational.Plane.Turn
open Path.Branch.Mixed
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Integration.Partition renaming Interval → EndpointInterval

/-- The whole original parameter interval. -/
private def bounds : Interval.Bounds := ⟨0, 1, by decide⟩

/-- A segment crossing the positive-real cut. -/
private def edge : PolynomialEdge := Gaussian.Path.Segment.segment
  Gaussian.Monomial.Coordinate.coordinatePolynomial (⟨1, -1⟩ : Canonical) (⟨1, 1⟩ : Canonical)

/-- The actual certified whole comparison. -/
private def whole : Path.Winding.Comparison edge (2 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) rfl rfl
    (.cell ((Prepare.cauchyEventResolution? edge.realPart edge.imagPart bounds).get (by decide)))

/-- Forward and descending original endpoint pairs. -/
private def intervals : Bool → EndpointInterval
  | true => ⟨0, 1⟩
  | false => ⟨1, 0⟩

/-- Both entries retain the original comparison and its reversal. -/
private def entries : ∀ item, Entry (edge.restrict (intervals item).start (intervals item).finish) (2 : Rational)
  | true => .forward whole
  | false => .descending (Path.Winding.Reversal.ofComparison whole)

/-- These occurrences form an original parameter chain. -/
private theorem chain : EndpointInterval.Chain edge.start edge.stop ([true, false, true].map intervals) :=
  .cons (.cons (.cons (.nil _)))

/-- The source lift carries seven whole turns. -/
private def initial : Lifted (2 : Rational) := ⟨by decide, (entries true).initial, 7⟩

/-- The cached normalized endpoints actually meet. -/
private theorem meetings : PathEndpoints (fun item => (entries item).initial)
    (fun item => (entries item).terminal) [true, false, true] initial.direction (entries true).terminal :=
  .cons (.cons (.cons (.nil _)))

/-- Prepare the ordered branches from their actual meetings. -/
private def branches := Sequential.prepare entries [true, false, true] initial meetings

/-- A repeated forward crossing, with the intervening actual reversal, agrees with the original whole scan. -/
theorem repeated_count :
    ([true, false, true].map (fun item => (entries item).crossings)).foldl Int.add 0 =
      whole.traversal.crossings := restrictions_crossings whole intervals entries _ chain

/-- The saved branch winding uses the independently computed original whole crossing count. -/
theorem repeated_winding : branches.final.winding = 7 + whole.traversal.crossings :=
  branches.final_winding_restrictions whole intervals entries chain

/-- The exact original raw index retains both endpoint phases and the ordered signed crossings. -/
theorem raw_readback : edge.doubledWinding =
    Path.Winding.quarterPhase edge edge.stop - Path.Winding.quarterPhase edge edge.start +
      4 * ([true, false, true].map (fun item => (entries item).crossings)).foldl Int.add 0 := by
  have result := restrictions_raw edge intervals entries [true, false, true] edge.start edge.stop chain
  exact result

/-- The empty original restriction chain retains zero signed crossings. -/
theorem empty_raw : (edge.restrict 0 0).doubledWinding =
    Path.Winding.quarterPhase edge 0 - Path.Winding.quarterPhase edge 0 +
      4 * ([].map (fun item => (entries item).crossings)).foldl Int.add 0 :=
  restrictions_raw edge intervals entries [] 0 0 (.nil _)

/-- The actual zero-width original restriction. -/
private def stationaryEdge : PolynomialEdge := edge.restrict 0 0

/-- The zero-width restriction has its own retained resolution. -/
private def stationary : Path.Winding.Comparison stationaryEdge (2 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) rfl rfl
    (.cell ((Prepare.cauchyEventResolution? stationaryEdge.realPart stationaryEdge.imagPart
      (⟨0, 0, by decide⟩ : Interval.Bounds)).get (by decide)))

/-- The actual stationary restriction contributes no signed crossing. -/
theorem stationary_crossings : (Entry.forward stationary).crossings = 0 := by decide

/-- A certified zero-width occurrence participates in the same original restriction telescope. -/
theorem stationary_raw : (edge.restrict 0 0).doubledWinding =
    Path.Winding.quarterPhase edge 0 - Path.Winding.quarterPhase edge 0 +
      4 * ([()].map (fun _ => (Entry.forward stationary).crossings)).foldl Int.add 0 :=
  restrictions_raw edge (fun _ : Unit => ⟨0, 0⟩) (fun _ => .forward stationary) [()] 0 0
    (.cons (.nil _))

end TestPurelib.Geometry.Rational.TurningMixedRestrictions
