module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Enclosure
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Enclosure
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Corner
-- The retained candidate read reduces the original bottom corner at its original marker.
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.MaskedArea
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Plane.Metric.Turning.ProjectiveClock.Bounds
import Purelib.Tactic.Ring

/-! # Signed enclosures of the original height-trim Gauss–Bonnet readings -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Interval.Arithmetic (add add_contains constant)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric.Gram.CornerClock
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialMetric polynomialMetric_admitted)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The ordered original rational corners retain their parameter points and both directed rays. -/
@[expose] public def rationalCornerSum
    (read : (point first last : Point Rational) → positionDeterminant first last ≠ 0 → Rational) : Rational :=
  read ⟨0, 0⟩ ⟨0, -1⟩ bottomRay (by decide +kernel) +
    read ⟨1 / 2, 1⟩ (levelRay ⟨1 / 2, 1⟩) ⟨-1, 0⟩ (by decide +kernel) +
    read ⟨0, 1⟩ ⟨-1, 0⟩ ⟨0, -1⟩ (by decide +kernel)

/-- The three rational corners read their actual incident, directed induced-metric rays. -/
@[expose] public def rationalCorners (grid clock : Quadrature) : Rational :=
  rationalCornerSum fun point first last _ =>
    ((polynomialMetric height).formAt point).affineCornerReading grid clock first last

/-- The original rational corner rays each pay their own combined-clock change. -/
public def rationalCornerClockRate : Rational :=
  rationalCornerSum fun point first last noncollinear =>
    refinementClockSlope ((polynomialMetric height).formAt point) first last noncollinear

/-- Every original rational corner has a separate rate for refining its full-turn period. -/
public def rationalCornerPeriodRate : Rational :=
  rationalCornerSum fun point first last noncollinear =>
    refinementPeriodSlope ((polynomialMetric height).formAt point) first last noncollinear

/-- The three original rational corners compare their two independently observed clock pairs. -/
public theorem rationalCorners_refinement (firstGrid lastGrid firstClock lastClock : Quadrature) :
    Fraction.abs (rationalCorners firstGrid firstClock - rationalCorners lastGrid lastClock) ≤
      rationalCornerClockRate * ((1 / 2 : Rational) ^ firstClock.depth + (1 / 2 : Rational) ^ lastClock.depth) +
      rationalCornerPeriodRate * ((1 / 2 : Rational) ^ firstGrid.depth + (1 / 2 : Rational) ^ lastGrid.depth) := by
  let first (point incoming outgoing : Point Rational) :=
    ((polynomialMetric height).formAt point).affineCornerReading firstGrid firstClock incoming outgoing
  let last (point incoming outgoing : Point Rational) :=
    ((polynomialMetric height).formAt point).affineCornerReading lastGrid lastClock incoming outgoing
  let delta (point incoming outgoing : Point Rational) := first point incoming outgoing - last point incoming outgoing
  have localPay (point incoming outgoing : Point Rational) (noncollinear : positionDeterminant incoming outgoing ≠ 0) :=
    affineCornerReading_refinement ((polynomialMetric height).formAt point) firstGrid lastGrid firstClock lastClock
      incoming outgoing (polynomialMetric_admitted height point).2 noncollinear
  let firstDelta := delta ⟨0, 0⟩ ⟨0, -1⟩ bottomRay
  let middleDelta := delta ⟨1 / 2, 1⟩ (levelRay ⟨1 / 2, 1⟩) ⟨-1, 0⟩
  let lastDelta := delta ⟨0, 1⟩ ⟨-1, 0⟩ ⟨0, -1⟩
  have regroup : rationalCorners firstGrid firstClock - rationalCorners lastGrid lastClock =
      (firstDelta + middleDelta) + lastDelta := by
    unfold rationalCorners rationalCornerSum
    dsimp only [firstDelta, middleDelta, lastDelta, delta, first, last]
    ring1
  rw [regroup]
  refine (abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct
      ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
        (localPay ⟨0, 0⟩ ⟨0, -1⟩ bottomRay (by decide +kernel))
        (localPay ⟨1 / 2, 1⟩ (levelRay ⟨1 / 2, 1⟩) ⟨-1, 0⟩ (by decide +kernel))))
      (localPay ⟨0, 1⟩ ⟨-1, 0⟩ ⟨0, -1⟩ (by decide +kernel))).trans_eq ?_)
  unfold rationalCornerClockRate rationalCornerPeriodRate rationalCornerSum
  ring1

namespace Slab

variable {depth later : Nat} (saved : Slab unit depth) (next : Slab unit later)
variable (nested : depth ≤ later)

/-- Combine the original unchanged directed side and rational-corner readings with a signed area and bottom turn. -/
@[expose] public def gaussBonnetTerms (grid cornerClock : Quadrature) (clockDepth endpointDepth : Nat)
    (area bottom : Rational) : Rational :=
  area +
    (readHorizontal grid 1 0 saved.bottomSpan clockDepth + saved.readBottomExtension next nested grid endpointDepth) +
    saved.extendedArcReading next nested grid clockDepth endpointDepth +
    readHorizontal grid (-1) 1 topSpan clockDepth +
    rationalCorners grid cornerClock + bottom

/-- Changing only the area and bottom turn changes exactly those two signed terms. -/
public theorem gaussBonnetTerms_sub (grid cornerClock : Quadrature) (clockDepth endpointDepth : Nat)
    (firstArea firstTurn lastArea lastTurn : Rational) :
    saved.gaussBonnetTerms next nested grid cornerClock clockDepth endpointDepth lastArea lastTurn -
      saved.gaussBonnetTerms next nested grid cornerClock clockDepth endpointDepth firstArea firstTurn =
      (lastArea - firstArea) + (lastTurn - firstTurn) := by
  unfold gaussBonnetTerms
  ring1

/-- Read the original masked area, original directed sides, and original signed corners together.

The two bottom end-spans share the same later inside marker in their own
directed clocks. The left side contributes zero by `leftSideCoefficient_eq_zero`.
The three rational corners and the bracketed fourth corner use the same
original corner clock.
-/
@[expose] public def gaussBonnetReading (grid cornerClock : Quadrature)
    (verticalDepth clockDepth endpointDepth : Nat) (extra : Rational) : Rational :=
  saved.gaussBonnetTerms next nested grid cornerClock clockDepth endpointDepth
    (saved.maskedAreaObservation grid verticalDepth extra).total (next.bottomCorner grid cornerClock)

/-- The full trimmed reading keeps the same actual area and named-bottom corner as its shared side sum. -/
public theorem gaussBonnetReading_terms (grid cornerClock : Quadrature)
    (verticalDepth clockDepth endpointDepth : Nat) (extra : Rational) :
    saved.gaussBonnetReading next nested grid cornerClock verticalDepth clockDepth endpointDepth extra =
      saved.gaussBonnetTerms next nested grid cornerClock clockDepth endpointDepth
        (saved.maskedAreaObservation grid verticalDepth extra).total (next.bottomCorner grid cornerClock) := by
  unfold gaussBonnetReading
  rfl

/-- Combine the signed intervals of the actual original area, sides, and corners.

The omitted area, two missing smooth ends and the nonrational corner
use their corresponding, separate original estimates. The original
horizontal and curved side clock bounds are independent of subsequent
clock refinement. The area and corner parts use the selected exact
finite observations at the requested current period and corner depths.
-/
public def gaussBonnetEnclosure (cornerClock : Quadrature)
    (verticalDepth clockDepth periodDepth periodExtra : Nat) {extra : Rational} (positive : 0 < extra) : Bounds :=
  let grid := Quadrature.build (periodDepth + periodExtra)
  let area := saved.maskedAreaEnclosure grid verticalDepth positive
  let bottom := add (horizontalEnclosure 1 0 saved.bottomSpan clockDepth periodDepth)
    (saved.bottomEndpointEnclosure periodDepth)
  let arc := add saved.arcEndpointEnclosure (saved.arcReadingEnclosure clockDepth periodDepth)
  let top := horizontalEnclosure (-1) 1 topSpan clockDepth periodDepth
  let corners := constant (rationalCorners grid cornerClock)
  let uncertainCorner := saved.bottomCornerBounds grid cornerClock
  add (add (add (add (add area bottom) arc) top) corners) uncertainCorner

/-- Pay the complete finite signed reading as one interval, with the original contributions retained.

For any later inside bracket marker, and with arbitrarily many additional
dyadic side-clock splits, the combined enclosure contains the reading of
the original oriented trim at the selected finite area and corner tags.
-/
public theorem gaussBonnetEnclosure_contains (cornerClock : Quadrature)
    (verticalDepth clockDepth periodDepth clockExtra periodExtra endpointDepth : Nat)
    {extra : Rational} (positive : 0 < extra) :
    (saved.gaussBonnetEnclosure cornerClock verticalDepth clockDepth periodDepth periodExtra positive).Contains
      (saved.gaussBonnetReading next nested (Quadrature.build (periodDepth + periodExtra))
        cornerClock verticalDepth (clockDepth + clockExtra) endpointDepth extra) := by
  let grid := Quadrature.build (periodDepth + periodExtra)
  have area := saved.maskedAreaEnclosure_contains grid verticalDepth positive
  have bottom := horizontalEnclosure_contains 1 0 saved.bottomSpan clockDepth periodDepth clockExtra periodExtra
  have bottomMissing := saved.bottomEndpointEnclosure_contains next nested periodDepth periodExtra endpointDepth
  have arc := saved.extendedArcReading_enclosed next nested clockDepth periodDepth clockExtra periodExtra
    endpointDepth
  have top := horizontalEnclosure_contains (-1) 1 topSpan clockDepth periodDepth clockExtra periodExtra
  have exactCorners : (constant (rationalCorners grid cornerClock)).Contains (rationalCorners grid cornerClock) :=
    ⟨le_rfl, le_rfl⟩
  have endpoint := saved.bottomBracket_refines next nested
  have uncertain := saved.bottomCornerBounds_contains grid cornerClock
    (candidate := next.lower.interval.lower) ⟨endpoint.1, next.lower.interval.valid.trans endpoint.2⟩
  change (saved.bottomCornerBounds grid cornerClock).Contains (next.bottomCorner grid cornerClock) at uncertain
  exact add_contains _ _ (add_contains _ _ (add_contains _ _
    (add_contains _ _ (add_contains _ _ area (add_contains _ _ bottom bottomMissing)) arc) top)
    exactCorners) uncertain

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
