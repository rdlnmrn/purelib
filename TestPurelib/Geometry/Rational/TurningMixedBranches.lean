module

import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Mixed
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Data.Gaussian.Basic

/-!
# Mixed original path branches

The original cut-crossing segment and its retained reversal form a word
with cancellation, a repeated crossing, and an empty continuation.
-/

namespace TestPurelib.Geometry.Rational.TurningMixedBranches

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

/-- The original parameter interval. -/
private def interval : Interval.Bounds := ⟨0, 1, by decide⟩

/-- The original segment crosses the positive-real cut. -/
private def edge : PolynomialEdge := Gaussian.Path.Segment.segment
  Gaussian.Monomial.Coordinate.coordinatePolynomial (⟨1, -1⟩ : Canonical) (⟨1, 1⟩ : Canonical)

/-- The whole forward comparison retains the checked event resolution. -/
private def comparison : Path.Winding.Comparison edge (2 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) rfl rfl
    (.cell ((Prepare.cauchyEventResolution? edge.realPart edge.imagPart interval).get (by decide)))

/-- Each Boolean occurrence selects the original edge or its descending reversal. -/
private def edges : Bool → PolynomialEdge
  | true => edge
  | false => edge.reverse

/-- Both orientations retain the same original comparison. -/
private def entries : ∀ item, Entry (edges item) (2 : Rational)
  | true => .forward comparison
  | false => .descending (Path.Winding.Reversal.ofComparison comparison)

/-- The supplied branch starts with seven whole turns on the original source ray. -/
private def initial : Lifted (2 : Rational) := ⟨by decide, (entries true).initial, 7⟩

/-- The original forward and descending paths meet at their retained normalized endpoints. -/
private theorem meetings : PathEndpoints (fun item => (entries item).initial)
    (fun item => (entries item).terminal) [true, false, true] initial.direction (entries true).terminal := by
  apply PathEndpoints.cons
  apply PathEndpoints.cons
  apply PathEndpoints.cons
  exact PathEndpoints.nil _

/-- Prepare the ordered original paths with their actual shared lifts. -/
private def branches := Sequential.prepare entries [true, false, true] initial meetings

/-- The retained forward crossing is one and the descending crossing is minus one. -/
theorem crossings : (entries true).crossings = 1 ∧ (entries false).crossings = -1 := by decide

/-- The repeated forward occurrence contributes once again after the reversal. -/
theorem repeated_winding : branches.final.winding = 8 := by
  have reading := branches.final_winding
  change branches.final.winding = 7 + (entries true).crossings + (entries false).crossings +
    (entries true).crossings at reading
  rewrite [crossings.1, crossings.2] at reading
  exact reading

/-- The first two original occurrences meet and return to the source direction. -/
private theorem returnMeetings : PathEndpoints (fun item => (entries item).initial)
    (fun item => (entries item).terminal) [true, false] initial.direction initial.direction := by
  apply PathEndpoints.cons
  apply PathEndpoints.cons
  exact PathEndpoints.nil _

/-- Construct the retained forward and descending branches. -/
private def returned := Sequential.prepare entries [true, false] initial returnMeetings

/-- The actual returned lift retains the initial winding after cancellation. -/
theorem return_winding : returned.final.winding = 7 := by
  have reading := returned.final_winding
  change returned.final.winding = 7 + (entries true).crossings + (entries false).crossings at reading
  rewrite [crossings.1, crossings.2] at reading
  exact reading

/-- The returned lift meets the same original forward source. -/
private theorem nextMeeting : PathEndpoints (fun item => (entries item).initial)
    (fun item => (entries item).terminal) [true] returned.final.direction (entries true).terminal := by
  exact (PathEndpoints.cons (PathEndpoints.nil _)).castStart (returned.terminal_eq returnMeetings).symm

/-- The next original branch starts at the actual saved return lift. -/
private def next := Sequential.prepare entries [true] returned.final nextMeeting

/-- Concatenation retains the actual right-hand final lift. -/
theorem concatenated_final : (returned.append next).final = next.final := returned.append_final next

/-- The concatenated original occurrences carry the repeated signed crossing. -/
theorem concatenated_winding : (returned.append next).final.winding = 8 := by
  have reading := (returned.append next).final_winding
  change (returned.append next).final.winding = 7 + (entries true).crossings + (entries false).crossings +
    (entries true).crossings at reading
  rewrite [crossings.1, crossings.2] at reading
  exact reading

/-- The stationary original polynomial edge has equal parameter endpoints. -/
private def stationaryEdge : PolynomialEdge := ⟨⟨[1]⟩, ⟨[]⟩, 0, 0⟩

/-- The stationary whole interval is the actual singleton parameter interval. -/
private def stationaryInterval : Interval.Bounds := ⟨0, 0, by decide⟩

/-- The scanner retains a whole-path certificate for the stationary edge. -/
private def stationaryComparison : Path.Winding.Comparison stationaryEdge (2 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) rfl rfl
    (.cell ((Prepare.cauchyEventResolution? stationaryEdge.realPart stationaryEdge.imagPart
      stationaryInterval).get (by decide)))

/-- The stationary path retains its own forward entry. -/
private def stationaryEntry : Entry stationaryEdge (2 : Rational) := .forward stationaryComparison

/-- The stationary edge has zero actual signed crossings. -/
theorem stationary_crossings : stationaryEntry.crossings = 0 := by decide

/-- The singleton source lift retains its supplied winding. -/
private def stationaryInitial : Lifted (2 : Rational) := ⟨by decide, stationaryEntry.initial, 3⟩

/-- Construct an actual branch over the stationary original edge. -/
private def stationaryBranch := Sequential.prepare (fun _ : Unit => stationaryEntry) [()] stationaryInitial
  (PathEndpoints.cons (PathEndpoints.nil _))

/-- The stationary branch preserves the supplied whole-turn winding. -/
theorem stationary_winding : stationaryBranch.final.winding = 3 := by
  have reading := stationaryBranch.final_winding
  change stationaryBranch.final.winding = 3 + stationaryEntry.crossings at reading
  rewrite [stationary_crossings] at reading
  exact reading

/-- The empty chain keeps the exact supplied lift. -/
theorem empty_final : (Sequential.nil initial : Sequential entries [] initial).final = initial := rfl

/-- A forward occurrence followed by its original descending occurrence has zero net crossings. -/
theorem cancelled_crossings : (entries true).crossings + (entries false).crossings = 0 := by
  rewrite [crossings.1, crossings.2]
  rfl

end TestPurelib.Geometry.Rational.TurningMixedBranches
