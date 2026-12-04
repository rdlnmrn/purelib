module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period
public import Purelib.Geometry.Rational.Polygon.Vertical.Period.Admission
import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary.Clock.Geometry
-- Read the exact original loop and directed edge's component index.
import Purelib.Integration.Partition.Interval.Coverage
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Metric admission on the original directed edges from the accepted physical squares -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodSources)
open Purelib.Integration.Partition renaming Interval → Cell
open Triangles.Surface (SquareSide)

variable {metric : Field} {metricDepth : Nat}

/-- The union of the three actual closed directed-edge traces of the original triangle. -/
@[expose] public def boundaryDomain (triangle : Triangle) (point : Point Rational) : Prop :=
  ∃ position : Fin 3, ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧ triangle.edge position time = point

/-- The actual original edge clock belongs to its triangle's boundary domain. -/
public theorem edge_mem_boundaryDomain (triangle : Triangle) (position : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : triangle.boundaryDomain (triangle.edge position time) :=
  ⟨position, time, lower, upper, rfl⟩

/-- Each original directed-edge trace stays in its own closed triangle. -/
public theorem boundaryDomain_contains (triangle : Triangle) (point : Point Rational)
    (inside : triangle.boundaryDomain point) : triangle.Contains point := by
  obtain ⟨position, time, lower, upper, original⟩ := inside
  exact original ▸ triangle.edge_contains position time lower upper

/-- Each unit fraction is reached by one of the two exact native half-side clocks. -/
private theorem halfClock_covers (fraction : Rational) (lower : 0 ≤ fraction) (upper : fraction ≤ 1) :
    ∃ last : Bool, ∃ native : Rational, 0 ≤ native ∧ native ≤ 1 ∧ halfClock last native = fraction := by
  by_cases first : fraction ≤ (1 / 2 : Rational)
  · let width := 1 - fraction
    have widthPos : 0 < width := Arithmetic.sub_pos_direct (first.trans_lt (by decide +kernel))
    let native := fraction / width
    have start : 0 ≤ native := Field.div_nonneg_direct lower widthPos.le
    have twice := (Arithmetic.add_le_add_direct first first).trans_eq
      (show ((1 / 2 : Rational) + 1 / 2) = 1 by decide +kernel)
    have part : fraction ≤ width := by
      have shifted := Arithmetic.sub_le_sub_right_direct twice fraction
      have same : fraction + fraction - fraction = fraction := by ring1
      exact same ▸ shifted
    have finish : native ≤ 1 := (Field.div_le_iff_pos widthPos).mpr
      (part.trans_eq (Fraction.Field.one_mul _).symm)
    have restored : native * width = fraction := Fraction.Field.div_mul_cancel_of_ne _ _ widthPos.ne'
    have identity : fraction * (1 + native) = native := by
      calc
        _ = fraction + native * fraction := by ring1
        _ = native * width + native * fraction := congrArg (fun value => value + native * fraction) restored.symm
        _ = native := by dsimp only [width]; ring1
    have denominator : 0 < 1 + native :=
      (show (0 : Rational) < 1 by decide +kernel).trans_le (halfClockDenominator_ge_one false start finish)
    refine ⟨false, native, start, finish, ?_⟩
    change native / (1 + native) = fraction
    calc
      _ = (fraction * (1 + native)) / (1 + native) := congrArg (fun numerator =>
        numerator / (1 + native)) identity.symm
      _ = fraction := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_assoc,
          Fraction.Field.mul_inv_cancel _ denominator.ne', Fraction.Field.mul_one_direct]
  · have second : (1 / 2 : Rational) ≤ fraction := (Basic.le_total fraction _).resolve_left first
    have positive : 0 < fraction := (by decide +kernel : (0 : Rational) < 1 / 2).trans_le second
    let inverse := 1 / fraction
    let native := 2 - inverse
    have atMostTwo : inverse ≤ 2 := (Field.div_le_iff_pos positive).mpr (by
      calc
        (1 : Rational) = 2 * (1 / 2) := by decide +kernel
        _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct second (by decide +kernel))
    have atLeastOne : 1 ≤ inverse := (Field.le_div_iff_pos positive).mpr ((Fraction.Field.one_mul _).trans_le upper)
    have start : 0 ≤ native := Arithmetic.sub_nonneg_direct atMostTwo
    have finish : native ≤ 1 := (Arithmetic.sub_le_sub_left_direct atLeastOne 2).trans_eq
      (show (2 - 1 : Rational) = 1 by decide +kernel)
    have denominator : 0 < 2 - native :=
      (show (0 : Rational) < 1 by decide +kernel).trans_le (halfClockDenominator_ge_one true start finish)
    have restored : fraction * (2 - native) = 1 := by
      calc
        _ = fraction * inverse := by dsimp only [native]; ring1
        _ = inverse * fraction := Fraction.Field.mul_comm _ _
        _ = 1 := Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
    refine ⟨true, native, start, finish, ?_⟩
    change 1 / (2 - native) = fraction
    calc
      _ = (fraction * (2 - native)) / (2 - native) := congrArg (fun numerator =>
        numerator / (2 - native)) restored.symm
      _ = fraction := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_assoc,
          Fraction.Field.mul_inv_cancel _ denominator.ne', Fraction.Field.mul_one_direct]

/-- Each original proper source clock segment is covered by its actual two native half clocks. -/
private theorem halfParameter_covers (segment : SourceSegment) (time : Rational)
    (lower : segment.clock.lower ≤ time) (upper : time ≤ segment.clock.upper) :
    ∃ last : Bool, ∃ native : Rational, 0 ≤ native ∧ native ≤ 1 ∧ segment.halfParameter last native = time := by
  let width := segment.clock.upper - segment.clock.lower
  let fraction := (time - segment.clock.lower) / width
  have bounds := Field.fraction_inside segment.clock.ordered ⟨lower, upper⟩
  obtain ⟨last, native, start, finish, original⟩ := halfClock_covers fraction bounds.1 bounds.2
  have positive : 0 < width := Arithmetic.sub_pos_direct segment.clock.ordered
  have restored : fraction * width = time - segment.clock.lower :=
    Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
  refine ⟨last, native, start, finish, ?_⟩
  unfold SourceSegment.halfParameter
  rw [original]
  change segment.clock.lower + width * fraction = time
  rw [Fraction.Field.mul_comm width fraction, restored]
  ring1

/-- The original input edge occurs in the accepted polygon's complete source edge list. -/
private theorem boundaryEdge_mem (triangle : Triangle) (region : Region triangle.boundaryLoop) (position : Fin 3) :
    triangle.boundaryEdge position ∈ region.sweep.edges := by
  rw [region.sweep.edges_eq, triangle.boundaryLoop_edges]
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))

/-- Every clock piece of a directed triangle edge occurs in the original matched source-transition list. -/
private theorem sourceSegment_incoming (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (position : Fin 3) (segment : SourceSegment)
    (member : segment ∈ (triangle.boundaryEdge position).segments region.sweep.axis.coordinates
      region.triangles.events) :
    ∃ index : Fin region.triangles.sourceTransitions.length,
      (region.triangles.sourceTransitions.get index).1 = segment := by
  have source : segment ∈ region.triangles.sourceTransitions.map Prod.fst := by
    rw [region.triangles.sourceTransitions_single (show triangle.boundaryLoop.length = 1 from rfl)]
    apply Flatten.mem_flatMap.mpr
    have original := triangle.boundaryEdge_mem region position
    have component : (triangle.boundaryEdge position).component = 0 := rfl
    exact ⟨triangle.boundaryEdge position, Filter.mem_filter.mpr ⟨original, decide_eq_true component⟩, member⟩
  obtain ⟨pair, found, piece⟩ := Map.mem_map.mp source
  obtain ⟨index, bounded, value⟩ := Membership.getElem_of_mem found
  exact ⟨⟨index, bounded⟩, (congrArg Prod.fst value).trans piece⟩

/-- Every time on an actual whole triangle edge lies on one of the original accepted physical squares.

The directed input clock selects a retained source segment. Its exact
projective half clock and original exterior matching give a native point in
the actual original square, including at inserted cuts and endpoints.
-/
public theorem edge_squareImage (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (sources : PeriodSources region metric metricDepth) (position : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ∃ cell, region.surface.squareImage cell (triangle.edge position time) := by
  let edge := triangle.boundaryEdge position
  let cuts := region.sweep.axis.coordinates
  let events := region.triangles.events
  let pieces := edge.segments cuts events
  have nonempty : 0 < pieces.length := by
    cases original : pieces with
    | nil => exact False.elim (edge.segments_nonempty cuts events original)
    | cons head tail => exact Nat.zero_lt_succ _
  let located := Cell.Chain.locate SourceSegment.sourceInterval time pieces 0 1
    (edge.segments_chain cuts events) nonempty lower upper
  let piece := located.entry
  have member : piece ∈ pieces := List.getElem_mem located.index.isLt
  have sameEdge := edge.segments_edge cuts events piece member
  obtain ⟨last, native, start, finish, parameter⟩ := halfParameter_covers piece time located.lower located.upper
  obtain ⟨index, matched⟩ := triangle.sourceSegment_incoming region position piece member
  let actual := (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
  let corner := region.surface.exteriorCorner actual
  have point := sources.sourceHalfPoint index last native start finish
  dsimp only at point
  rw [matched, sameEdge, parameter, triangle.boundaryEdge_point] at point
  cases last
  · let side := SquareSide.firstHalf corner
    exact ⟨side.1, side.nativePoint native, side.nativePoint_mem native start finish,
      (side.physicalPoint_eq region.surface native start finish).symm.trans
        (((sources.jets.first.get actual).point native start finish).symm.trans point)⟩
  · let side := SquareSide.lastHalf corner
    exact ⟨side.1, side.nativePoint native, side.nativePoint_mem native start finish,
      (side.physicalPoint_eq region.surface native start finish).symm.trans
        (((sources.jets.last.get actual).point native start finish).symm.trans point)⟩

/-- All three full directed edges inherit one set of original accepted square metric floors.

The returned admission covers the actual original edge traces from the same
retained polygon checks, including their exact original denominator floors.
-/
public def boundaryAdmission (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (sources : PeriodSources region metric metricDepth) : metric.Admission triangle.boundaryDomain :=
  sources.admissionOfSquareCover triangle.boundaryDomain fun point inside => by
    obtain ⟨position, time, lower, upper, original⟩ := inside
    exact original ▸ triangle.edge_squareImage region sources position time lower upper

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
