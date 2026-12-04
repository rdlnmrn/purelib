module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Variation
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Enclosure
-- The split uses the actual original negative-clock extension, without moving any tag.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Reading
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Reading
import Purelib.Integration.Partition.Interval.Reading.Split
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Compare original height arcs with independent endpoint, clock and period refinement -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing (OmittedArc)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)

/-- Each actual finite arc extent belongs to the same original negative horizontal clock. -/
private theorem arcSpan_refines : saved.arcSpan.Refines Arc.extent :=
  ⟨Arithmetic.neg_le_neg_direct (saved.lower.interval.valid.trans saved.refines.1.2), le_rfl⟩

/-- The same original finite arc tags compare their two independently observed auxiliary periods. -/
public theorem readArc_period_sub_le (first last : Quadrature) (clockDepth : Nat) :
    Fraction.abs (saved.readArc first clockDepth - saved.readArc last clockDepth) ≤
      saved.arcSpan.width * (Arc.periodSlope *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)) := by
  let span := saved.arcSpan
  have paid := (Clock.dyadic_chain span clockDepth).weightedReading_sub_le
    (Clock.dyadic_ordered span clockDepth) (fun cell => Arc.coefficient first cell.start)
    (fun cell => Arc.coefficient last cell.start) (fun cell member => by
      have inside := (Clock.dyadic_contained span clockDepth member).1
      have global : Arc.extent.Contains cell.start :=
        ⟨saved.arcSpan_refines.1.trans inside.1, inside.2.trans saved.arcSpan_refines.2⟩
      exact Arc.coefficient_period_sub_le first last global)
  exact paid

/-- The earlier directed arc and its genuine later extension compare their independent spatial clocks.

The original root bracket pays the added left portion of the negative
clock. The unchanged portions use the actual overlap of both independent
dyadic schedules and the same signed arc coefficient.
-/
public theorem readArc_clock_sub_le {later : Nat} (next : Slab unit later) (nested : depth ≤ later)
    (grid : Quadrature) (firstDepth lastDepth endpointDepth : Nat) :
    Fraction.abs (saved.readArc grid firstDepth - next.readArc grid lastDepth) ≤
      next.arcSpan.width * (Arc.clockSlope * (next.arcSpan.width * ((1 / 2 : Rational) ^ lastDepth +
        max ((1 / 2 : Rational) ^ endpointDepth) ((1 / 2 : Rational) ^ firstDepth)))) +
        144 * saved.lower.interval.width := by
  let span := next.arcSpan
  let read := Arc.coefficient grid
  let tailSpan := saved.arcExtension next nested
  let tail := (saved.omittedArc grid tailSpan (saved.arcExtension_refines next nested) endpointDepth).total
  let earlier := saved.readArc grid firstDepth
  let wider := next.readArc grid lastDepth
  have cut : span.Contains saved.arcSpan.lower :=
    ⟨Arithmetic.neg_le_neg_direct (saved.bottomBracket_refines next nested).1, saved.arcSpan.valid⟩
  have actual := Clock.taggedReading_split_error span cut lastDepth endpointDepth firstDepth read
    Arc.clockSlope Arc.clockSlope_nonnegative (fun _ _ first last =>
      Arc.coefficient_clock_sub_le grid
        ⟨next.arcSpan_refines.1.trans first.1, first.2.trans next.arcSpan_refines.2⟩
        ⟨next.arcSpan_refines.1.trans last.1, last.2.trans next.arcSpan_refines.2⟩)
  change Fraction.abs (tail + earlier - wider) ≤ _ at actual
  have payment := saved.omittedArc_paid grid tailSpan (saved.arcExtension_refines next nested) endpointDepth
  have split : earlier - wider = (tail + earlier - wider) + (-tail) := by ring1
  change Fraction.abs (earlier - wider) ≤ _
  rw [split]
  refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct actual ?_)
  rw [abs_neg_direct]
  exact payment

/-- Compare the same actual oriented arc across independent original shapes of all three clocks. -/
public theorem readArc_sub_le {later : Nat} (next : Slab unit later) (nested : depth ≤ later)
    (first last : Quadrature) (firstDepth lastDepth endpointDepth : Nat) :
    Fraction.abs (saved.readArc first firstDepth - next.readArc last lastDepth) ≤
      (next.arcSpan.width * (Arc.clockSlope * (next.arcSpan.width * ((1 / 2 : Rational) ^ lastDepth +
        max ((1 / 2 : Rational) ^ endpointDepth) ((1 / 2 : Rational) ^ firstDepth)))) +
        144 * saved.lower.interval.width) +
      next.arcSpan.width * (Arc.periodSlope *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)) := by
  let earlier := saved.readArc first firstDepth
  let shared := next.readArc first lastDepth
  let wider := next.readArc last lastDepth
  change Fraction.abs (earlier - wider) ≤ _
  rw [show earlier - wider = (earlier - shared) + (shared - wider) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (saved.readArc_clock_sub_le next nested first firstDepth lastDepth endpointDepth)
    (next.readArc_period_sub_le first last lastDepth))

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
