module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Exhaustion
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Comparison
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Comparison
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.MaskedComparison
-- Reflexive endpoint caps use the original collapsed smooth extensions.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Period
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The same original height-trim reading across independently refined grids -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The exact rational rate times the sum of two independent dyadic mesh fractions. -/
private def meshSum (first last : Nat) : Rational := (1 / 2 : Rational) ^ first + (1 / 2 : Rational) ^ last

variable {early late : Nat} (saved : Slab unit early) (next : Slab unit late)

/-- Both original area, smooth, and corner clocks contribute to this joint original-readback allowance.

The first two terms use the independent masked area meshes. The smooth
terms use the actual retained widths of their particular directed sides.
The bottom and arc tails and the named bottom corner use the original
root bracket; all corner and period rates are independent of grid choice.
-/
public def refinementAllowance (firstGrid lastGrid firstCorner lastCorner : Quadrature)
    (firstVertical lastVertical firstClock lastClock : Nat) (firstExtra lastExtra : Rational) : Rational :=
  let clock := meshSum firstClock lastClock
  let period := meshSum firstGrid.depth lastGrid.depth
  let corners := meshSum firstCorner.depth lastCorner.depth
  let bottom := next.bottomSpan.width
  let arc := next.arcSpan.width
  let top := topSpan.width
  maskedRetagAllowance early firstVertical firstExtra + maskedRetagAllowance late lastVertical lastExtra +
    curvaturePeriodRate * period +
    (bottom * (horizontalReadingSlope 0 * (bottom * clock)) + saved.lower.interval.width +
      bottom * (horizontalReadingPeriodSlope 0 * period)) +
    (arc * (Arc.clockSlope * (arc * clock)) + 144 * saved.lower.interval.width +
      arc * (Arc.periodSlope * period)) +
    (top * (horizontalReadingSlope 1 * (top * clock)) + top * (horizontalReadingPeriodSlope 1 * period)) +
    (rationalCornerClockRate * corners + rationalCornerPeriodRate * period) +
    (saved.bottomCornerError + (cornerClockRate * corners) * (1 / 4) + cornerPeriodRate * period)

/-- At its own marker, the full original observation has precisely the six original summands. -/
private theorem gaussBonnetReading_at_marker {depth : Nat} (stage : Slab unit depth)
    (grid corners : Quadrature) (vertical clock endpoints : Nat) (extra : Rational) :
    stage.gaussBonnetReading stage (Nat.le_refl _) grid corners vertical clock endpoints extra =
      (stage.maskedAreaObservation grid vertical extra).total +
      readHorizontal grid 1 0 stage.bottomSpan clock + stage.readArc grid clock +
      readHorizontal grid (-1) 1 topSpan clock + rationalCorners grid corners + stage.bottomCorner grid corners := by
  unfold gaussBonnetReading gaussBonnetTerms
  rw [stage.readBottomExtension_self, stage.extendedArcReading_self]
  ring1

/-- Two actual original trim readings at their own markers may use all sampling grids independently.

The original masked region and each directed side and corner retain both
of their independently sampled observations. Both stages may choose their
spatial mesh, period grid, corner clock, vertical cover and positive mesh
margin independently. The prior root bracket pays the change of marker.
-/
public theorem gaussBonnetReading_at_markers_sub_le (nested : early ≤ late)
    (firstGrid lastGrid firstCorner lastCorner : Quadrature) (firstVertical lastVertical firstClock lastClock : Nat)
    (firstEndpoints lastEndpoints : Nat) {firstExtra lastExtra : Rational}
    (firstPositive : 0 < firstExtra) (lastPositive : 0 < lastExtra) :
    Fraction.abs (saved.gaussBonnetReading saved (Nat.le_refl _) firstGrid firstCorner
        firstVertical firstClock firstEndpoints firstExtra -
      next.gaussBonnetReading next (Nat.le_refl _) lastGrid lastCorner
        lastVertical lastClock lastEndpoints lastExtra) ≤
      saved.refinementAllowance next firstGrid lastGrid firstCorner lastCorner
        firstVertical lastVertical firstClock lastClock firstExtra lastExtra := by
  let firstArea := (saved.maskedAreaObservation firstGrid firstVertical firstExtra).total
  let lastArea := (next.maskedAreaObservation lastGrid lastVertical lastExtra).total
  let firstBottom := readHorizontal firstGrid 1 0 saved.bottomSpan firstClock
  let lastBottom := readHorizontal lastGrid 1 0 next.bottomSpan lastClock
  let firstArc := saved.readArc firstGrid firstClock
  let lastArc := next.readArc lastGrid lastClock
  let firstTop := readHorizontal firstGrid (-1) 1 topSpan firstClock
  let lastTop := readHorizontal lastGrid (-1) 1 topSpan lastClock
  let firstTurns := rationalCorners firstGrid firstCorner
  let lastTurns := rationalCorners lastGrid lastCorner
  let firstMeet := saved.bottomCorner firstGrid firstCorner
  let lastMeet := next.bottomCorner lastGrid lastCorner
  have area := saved.maskedArea_sub_le next firstGrid lastGrid firstVertical lastVertical firstPositive lastPositive
  have bottom := saved.readBottom_sub_le next nested firstGrid lastGrid firstClock lastClock firstClock
  have arc := saved.readArc_sub_le next nested firstGrid lastGrid firstClock lastClock firstClock
  have top := readTop_sub_le firstGrid lastGrid firstClock lastClock
  have fixed := rationalCorners_refinement firstGrid lastGrid firstCorner lastCorner
  have added := saved.bottomCorner_refinement next nested firstGrid lastGrid firstCorner lastCorner
  rw [Basic.max_eq_left le_rfl] at bottom arc
  rw [gaussBonnetReading_at_marker, gaussBonnetReading_at_marker]
  change Fraction.abs ((firstArea + firstBottom + firstArc + firstTop + firstTurns + firstMeet) -
    (lastArea + lastBottom + lastArc + lastTop + lastTurns + lastMeet)) ≤ _
  rw [show (firstArea + firstBottom + firstArc + firstTop + firstTurns + firstMeet) -
      (lastArea + lastBottom + lastArc + lastTop + lastTurns + lastMeet) =
    ((firstArea - lastArea) + (firstBottom - lastBottom) + (firstArc - lastArc) + (firstTop - lastTop) +
      (firstTurns - lastTurns)) + (firstMeet - lastMeet) by ring1]
  have areaAndBottom := (abs_add_le_direct (firstArea - lastArea) (firstBottom - lastBottom)).trans
    (Arithmetic.add_le_add_direct area bottom)
  have throughArc := (abs_add_le_direct (firstArea - lastArea + (firstBottom - lastBottom)) (firstArc - lastArc)).trans
    (Arithmetic.add_le_add_direct areaAndBottom arc)
  have throughTop := (abs_add_le_direct (firstArea - lastArea + (firstBottom - lastBottom) + (firstArc - lastArc))
    (firstTop - lastTop)).trans (Arithmetic.add_le_add_direct throughArc top)
  have throughTurns := (abs_add_le_direct
    (firstArea - lastArea + (firstBottom - lastBottom) + (firstArc - lastArc) + (firstTop - lastTop))
    (firstTurns - lastTurns)).trans (Arithmetic.add_le_add_direct throughTop fixed)
  refine (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct throughTurns added).trans_eq ?_)
  unfold refinementAllowance meshSum
  ring1

/-- Any later endpoint choices extend the two independent observing stages with their respective bracket allowances.

Each reading keeps its own exact original area mesh, period, directed
clocks, and independently chosen original inside-marker extension.
Endpoint depths and the extension clock depths are independent.
-/
public theorem gaussBonnetReading_refinement {firstEnd lastEnd : Nat}
    (nested : early ≤ late) (first : Slab unit firstEnd) (last : Slab unit lastEnd)
    (firstNested : early ≤ firstEnd) (lastNested : late ≤ lastEnd)
    (firstGrid lastGrid firstCorner lastCorner : Quadrature) (firstVertical lastVertical firstClock lastClock : Nat)
    (firstEndpoints lastEndpoints : Nat) {firstExtra lastExtra : Rational}
    (firstPositive : 0 < firstExtra) (lastPositive : 0 < lastExtra) :
    Fraction.abs (saved.gaussBonnetReading first firstNested firstGrid firstCorner
        firstVertical firstClock firstEndpoints firstExtra -
      next.gaussBonnetReading last lastNested lastGrid lastCorner lastVertical lastClock lastEndpoints lastExtra) ≤
      saved.originalEndpointAllowance +
        saved.refinementAllowance next firstGrid lastGrid firstCorner lastCorner
          firstVertical lastVertical firstClock lastClock firstExtra lastExtra + next.originalEndpointAllowance := by
  let a := saved.gaussBonnetReading first firstNested firstGrid firstCorner
    firstVertical firstClock firstEndpoints firstExtra
  let b := saved.gaussBonnetReading saved (Nat.le_refl _) firstGrid firstCorner
    firstVertical firstClock firstEndpoints firstExtra
  let c := next.gaussBonnetReading next (Nat.le_refl _) lastGrid lastCorner
    lastVertical lastClock lastEndpoints lastExtra
  let d := next.gaussBonnetReading last lastNested lastGrid lastCorner lastVertical lastClock lastEndpoints lastExtra
  have firstTail := saved.gaussBonnetReading_sub_self_le first firstNested firstGrid firstCorner
    firstVertical firstClock firstEndpoints firstExtra
  have checked := saved.gaussBonnetReading_at_markers_sub_le next nested firstGrid lastGrid firstCorner lastCorner
    firstVertical lastVertical firstClock lastClock firstEndpoints lastEndpoints firstPositive lastPositive
  have lastTail := (abs_sub_comm_direct c d).trans_le
    (next.gaussBonnetReading_sub_self_le last lastNested lastGrid lastCorner
      lastVertical lastClock lastEndpoints lastExtra)
  change Fraction.abs (a - d) ≤ _
  rw [show a - d = ((a - b) + (b - c)) + (c - d) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstTail checked)) lastTail)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
