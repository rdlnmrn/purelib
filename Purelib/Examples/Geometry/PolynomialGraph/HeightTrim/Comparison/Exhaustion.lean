module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Period
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Tail
-- These two extensions reduce to their original retained side clocks on this stage.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Enclosure
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Corner
-- The clock allowance reduces on the same retained corner grid.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Payment
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Exhaustive endpoint payment for the original nonrational height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval.Bisection (Bracket)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth later : Nat} (saved : Slab unit depth) (next : Slab unit later)

/-- The shared bracket pays both omitted smooth end readings and the displacement of the named bottom corner. -/
public def originalEndpointAllowance : Rational :=
  (145 + cornerRate) * saved.lower.interval.width

/-- The same upper and lower original bracket endpoints bound the finite bisection width. -/
private theorem originalBracket_width :
    saved.lower.interval.width = (1 / 2 : Rational) ^ depth * (1 / 2) := by
  have retained := congrArg (fun bracket : Bracket (fiber unit.lower) (1 / 2) => bracket.interval.width)
    saved.lower_eq
  exact retained.trans (bracket_width unit.lower ⟨le_rfl, unit.valid⟩ depth)

/-- Every later original endpoint reading pays the same bracket allowance.

The area mesh and fixed smooth-side clocks are shared. Only the two
original added tails and the actual named bottom corner move. The
end-tail depth can be chosen independently at each later stage.
-/
public theorem gaussBonnetReading_sub_self_le (nested : depth ≤ later) (grid cornerClock : Quadrature)
    (verticalDepth clockDepth endpointDepth : Nat) (extra : Rational) :
    Fraction.abs (saved.gaussBonnetReading next nested grid cornerClock verticalDepth clockDepth endpointDepth extra -
      saved.gaussBonnetReading saved (Nat.le_refl _) grid cornerClock verticalDepth clockDepth endpointDepth extra) ≤
        saved.originalEndpointAllowance := by
  let arc := (saved.omittedArc grid (saved.arcExtension next nested)
    (saved.arcExtension_refines next nested) endpointDepth).total
  let bottom := saved.readBottomExtension next nested grid endpointDepth
  let first := saved.bottomCorner grid cornerClock
  let last := next.bottomCorner grid cornerClock
  have lower := saved.readBottomExtension_abs_le next nested grid endpointDepth
  have level := saved.omittedArc_paid grid (saved.arcExtension next nested)
    (saved.arcExtension_refines next nested) endpointDepth
  have corner := bottomCorner_later_le grid cornerClock saved next nested
  have tail : Fraction.abs (bottom + arc) ≤ saved.lower.interval.width + 144 * saved.lower.interval.width :=
    (abs_add_le_direct bottom arc).trans (Arithmetic.add_le_add_direct lower level)
  unfold gaussBonnetReading gaussBonnetTerms
  rw [saved.readBottomExtension_self, saved.extendedArcReading_self]
  unfold extendedArcReading
  have regroup (area lower curve top fixed : Rational) :
      (area + (lower + bottom) + (arc + curve) + top + fixed + last) -
        (area + (lower + 0) + curve + top + fixed + first) = (bottom + arc) + (last - first) := by ring1
  rw [regroup]
  refine (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct tail corner).trans_eq ?_)
  unfold originalEndpointAllowance bottomCornerError
  ring1

/-- The coefficient of the finite cap bisection in the full original endpoint allowance. -/
public def capDepthRate : Rational := 2 + Cap.upperRate + (145 + cornerRate) * (1 / 2)

/-- Its computed rate is nonnegative. -/
public theorem capDepthRate_nonnegative : 0 ≤ capDepthRate := by
  have corner := Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 145) cornerRate_nonnegative
  have product := Arithmetic.mul_nonneg_direct ((show (0 : Rational) = 0 + 0 by decide +kernel).trans_le corner)
    (by decide +kernel : (0 : Rational) ≤ 1 / 2)
  have first := Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 2) Cap.upperRate_nonnegative
  exact (show (0 : Rational) = 0 + 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct first product)

/-- The original cap-versus-bottom clock contribution when the three original corner clocks share a depth. -/
public def cornerDepthRate : Rational := cornerClockRate * (1 / 2)

/-- Its computed original corner clock rate is nonnegative. -/
public theorem cornerDepthRate_nonnegative : 0 ≤ cornerDepthRate :=
  Arithmetic.mul_nonneg_direct cornerClockRate_nonnegative (by decide +kernel)

/-- The original cap exhaustion allowance separates the advancing cap, vertical cover, extra mesh and corner clocks. -/
@[expose] public def capExhaustionAllowance (depth verticalDepth cornerDepth : Nat) (extra : Rational) : Rational :=
  capDepthRate * (1 / 2 : Rational) ^ depth + 2 * (1 / 2 : Rational) ^ verticalDepth +
    2 * extra + cornerDepthRate * (1 / 2 : Rational) ^ cornerDepth

/-- The original exact capped reading pays every later marker of the original nonrational trim.

The capped reading uses its actual two cap corners. The later full
reading uses the original single bracketed corner and both omitted side
extensions. The common period grid may be any retained grid.
-/
public theorem cappedGaussBonnetReading_sub_later_le (nested : depth ≤ later) (grid cornerClock : Quadrature)
    (verticalDepth clockDepth endpointDepth : Nat) {extra : Rational} (positive : 0 < extra) :
    Fraction.abs (saved.cappedGaussBonnetReading grid cornerClock cornerClock cornerClock
        verticalDepth clockDepth endpointDepth extra -
      saved.gaussBonnetReading next nested grid cornerClock verticalDepth clockDepth endpointDepth extra) ≤
        capExhaustionAllowance depth verticalDepth cornerClock.depth extra := by
  let capped := saved.cappedGaussBonnetReading grid cornerClock cornerClock cornerClock
    verticalDepth clockDepth endpointDepth extra
  let anchor := saved.gaussBonnetReading saved (Nat.le_refl _) grid cornerClock verticalDepth clockDepth
    endpointDepth extra
  let full := saved.gaussBonnetReading next nested grid cornerClock verticalDepth clockDepth endpointDepth extra
  let area := saved.truncationAreaReading grid verticalDepth extra -
    (saved.maskedAreaObservation grid verticalDepth extra).total
  let capTurn := saved.capCorners grid cornerClock cornerClock - saved.bottomCorner grid cornerClock
  have supported := saved.truncationArea_sub_uniform grid verticalDepth positive
  dsimp only at supported
  have areaPaid : Fraction.abs area ≤ ((1 / 2 : Rational) ^ depth + (1 / 2 : Rational) ^ verticalDepth + extra) * 2 :=
    Basic.max_le supported.2 ((Arithmetic.neg_le_neg_direct supported.1).trans_eq (neg_neg _))
  have cornerPaid := saved.capCorners_sub_le grid cornerClock cornerClock cornerClock
  have equal : capped - anchor = area + capTurn := by
    unfold capped anchor cappedGaussBonnetReading
    rw [gaussBonnetReading_terms, gaussBonnetTerms_sub]
  have capPaid := (le_of_eq (congrArg Fraction.abs equal)).trans
    ((abs_add_le_direct area capTurn).trans (Arithmetic.add_le_add_direct areaPaid cornerPaid))
  have futurePaid := saved.gaussBonnetReading_sub_self_le next nested grid cornerClock verticalDepth clockDepth
    endpointDepth extra
  have tail := (abs_sub_comm_direct anchor full).trans_le futurePaid
  change Fraction.abs (capped - full) ≤ _
  rw [show capped - full = (capped - anchor) + (anchor - full) by ring1]
  refine (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct capPaid tail).trans_eq ?_)
  unfold capExhaustionAllowance capDepthRate cornerDepthRate originalEndpointAllowance capClockAllowance
  rw [saved.capHeightAllowance_eq, saved.originalBracket_width, Basic.max_eq_left le_rfl]
  have normalize (rate time : Rational) :
      (rate * (time + time)) * (1 / 4) = (rate * (1 / 2)) * time := by
    calc
      _ = (rate * time) * (2 * (1 / 4)) := by ring1
      _ = _ := by rw [show (2 * (1 / 4) : Rational) = 1 / 2 by decide +kernel]; ring1
  rw [normalize]
  ring1

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
