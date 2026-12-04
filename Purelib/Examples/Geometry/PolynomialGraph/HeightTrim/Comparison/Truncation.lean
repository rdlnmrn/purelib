module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Payment
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.Truncation
import Purelib.Data.Rat.Interval.Arithmetic
-- The bound only reduces the original area budget's nonnegative rate law.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.MaskedArea
import Purelib.Tactic.Ring

/-! # Common signed enclosure for the original height trim and its finite disk stage -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (add add_contains)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)

/-- Read the true finite disk stage on the same terms as the original trim.

The area uses the exact disk truncation's own mask. The temporary
cap's original positive turns replace the original bottom turn.
The cap has no smooth curvature by `truncationCap_geodesic_zero`.
For the initial marker at one half, the collapsed arc has zero length
and its two endpoint turns remain separate in the retained trace.
-/
@[expose] public def cappedGaussBonnetReading (grid cornerClock lowerClock upperClock : Quadrature)
    (verticalDepth clockDepth endpointDepth : Nat) (extra : Rational) : Rational :=
  saved.gaussBonnetTerms saved (Nat.le_refl _) grid cornerClock clockDepth endpointDepth
    (saved.truncationAreaReading grid verticalDepth extra) (saved.capCorners grid lowerClock upperClock)

/-- The actual disk-stage discrepancy uses the separate area and cap payments. -/
public def cappedGaussBonnetAllowance (grid cornerClock lowerClock upperClock : Quadrature)
    (verticalDepth : Nat) (extra : Rational) : Rational :=
  maskedAreaAllowance depth grid verticalDepth extra +
    (saved.capHeightAllowance + capClockAllowance cornerClock lowerClock upperClock)

/-- The elementary signed budget is nonnegative at the original positive mesh request. -/
private theorem cappedGaussBonnetAllowance_nonnegative (grid cornerClock lowerClock upperClock : Quadrature)
    (verticalDepth : Nat) {extra : Rational} (positive : 0 < extra) :
    0 ≤ saved.cappedGaussBonnetAllowance grid cornerClock lowerClock upperClock verticalDepth extra := by
  have geometric : 0 ≤ saved.capHeightAllowance := by
    rw [saved.capHeightAllowance_eq]
    exact Arithmetic.mul_nonneg_direct Cap.upperRate_nonnegative
      (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
  have clock := capClockAllowance_nonnegative cornerClock lowerClock upperClock
  have area := maskedAreaAllowance_nonnegative depth grid verticalDepth positive
  exact (show (0 : Rational) = 0 + (0 + 0) by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct area (Arithmetic.add_le_add_direct geometric clock))

/-- The two genuinely different signed observations obey the same original discrepancy interval. -/
public theorem cappedGaussBonnet_sub_bounds (grid cornerClock lowerClock upperClock : Quadrature)
    (verticalDepth clockDepth endpointDepth : Nat) {extra : Rational} (positive : 0 < extra) :
    let difference := saved.cappedGaussBonnetReading grid cornerClock lowerClock upperClock
      verticalDepth clockDepth endpointDepth extra -
      saved.gaussBonnetReading saved (Nat.le_refl _) grid cornerClock verticalDepth clockDepth endpointDepth extra;
    let allowance := saved.cappedGaussBonnetAllowance grid cornerClock lowerClock upperClock verticalDepth extra;
    -allowance ≤ difference ∧ difference ≤ allowance := by
  have area := saved.truncationArea_sub_bounds grid verticalDepth positive
  have cap := saved.capCorners_sub_le grid cornerClock lowerClock upperClock
  let value := saved.capCorners grid lowerClock upperClock - saved.bottomCorner grid cornerClock
  let budget := saved.capHeightAllowance + capClockAllowance cornerClock lowerClock upperClock
  have above : value ≤ budget := (Basic.le_max_left _ _).trans cap
  have below : -budget ≤ value :=
    (Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans cap)).trans_eq (neg_neg _)
  dsimp only
  unfold cappedGaussBonnetReading cappedGaussBonnetAllowance
  rw [gaussBonnetReading_terms, gaussBonnetTerms_sub]
  exact ⟨(show _ = -maskedAreaAllowance depth grid verticalDepth extra + -budget by ring1).trans_le
    (Arithmetic.add_le_add_direct area.1 below), Arithmetic.add_le_add_direct area.2 above⟩

/-- The signed difference payment as one interval with the same precomputed allowances. -/
private def cappedDifferenceRange (grid cornerClock lowerClock upperClock : Quadrature)
    (verticalDepth : Nat) {extra : Rational} (positive : 0 < extra) : Bounds :=
  let allowance := saved.cappedGaussBonnetAllowance grid cornerClock lowerClock upperClock verticalDepth extra
  have nonnegative := saved.cappedGaussBonnetAllowance_nonnegative grid cornerClock lowerClock upperClock
    verticalDepth positive
  ⟨-allowance, allowance, ((Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by decide +kernel)).trans
    nonnegative⟩

/-- Extend the existing original full-trim enclosure by the actual finite disk discrepancy. -/
public def cappedGaussBonnetEnclosure (cornerClock lowerClock upperClock : Quadrature)
    (verticalDepth clockDepth periodDepth periodExtra : Nat) {extra : Rational} (positive : 0 < extra) : Bounds :=
  let grid := Quadrature.build (periodDepth + periodExtra)
  add (saved.gaussBonnetEnclosure cornerClock verticalDepth clockDepth periodDepth periodExtra positive)
    (saved.cappedDifferenceRange grid cornerClock lowerClock upperClock verticalDepth positive)

/-- The same original enclosure and the shrinking disk discrepancy pay the actual summed disk observation. -/
public theorem cappedGaussBonnetEnclosure_contains (cornerClock lowerClock upperClock : Quadrature)
    (verticalDepth clockDepth periodDepth clockExtra periodExtra endpointDepth : Nat)
    {extra : Rational} (positive : 0 < extra) :
    (saved.cappedGaussBonnetEnclosure cornerClock lowerClock upperClock
      verticalDepth clockDepth periodDepth periodExtra positive).Contains
      (saved.cappedGaussBonnetReading (Quadrature.build (periodDepth + periodExtra)) cornerClock lowerClock upperClock
        verticalDepth (clockDepth + clockExtra) endpointDepth extra) := by
  let grid := Quadrature.build (periodDepth + periodExtra)
  let stage := saved.cappedGaussBonnetReading grid cornerClock lowerClock upperClock verticalDepth
    (clockDepth + clockExtra) endpointDepth extra
  let full := saved.gaussBonnetReading saved (Nat.le_refl _) grid cornerClock verticalDepth
    (clockDepth + clockExtra) endpointDepth extra
  have enclosed := saved.gaussBonnetEnclosure_contains saved (Nat.le_refl _) cornerClock verticalDepth
    clockDepth periodDepth clockExtra periodExtra endpointDepth positive
  have difference : (saved.cappedDifferenceRange grid cornerClock lowerClock upperClock verticalDepth
      positive).Contains (stage - full) :=
    saved.cappedGaussBonnet_sub_bounds grid cornerClock lowerClock upperClock verticalDepth
      (clockDepth + clockExtra) endpointDepth positive
  have paid := add_contains _ _ enclosed difference
  change (saved.cappedGaussBonnetEnclosure cornerClock lowerClock upperClock
    verticalDepth clockDepth periodDepth periodExtra positive).Contains (full + (stage - full)) at paid
  have identity (a b : Rational) : a + (b - a) = b := by ring1
  rw [identity full stage] at paid
  exact paid

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
