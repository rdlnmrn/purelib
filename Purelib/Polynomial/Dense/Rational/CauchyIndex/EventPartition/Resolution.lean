module
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Proper
import Purelib.Data.Rat.Interval.Radius
import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Polynomial.Clearance.Pair.Bezout
import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Subdivision
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Resolution
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Resolution.Basic
import Purelib.Polynomial.Dense.Rational.Pair.Reduction
public import Purelib.Polynomial.Dense.Rational.SignedRemainder.Signs.Radius
import Purelib.Data.Rat.Interval.Width
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Dense.Basic

open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Resolution

open Purelib
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational

/-- Construct interval clearance for the gcd-reduced polynomial pair.

The reduced pair's explicit Bézout certificate supplies a quantitative bound on the original requested root interval. -/
@[expose] public def reducedClearance
    (numerator denominator : CoordinatePolynomial) (root : Interval.Proper.Cell) :
    Clearance.Pair.Basic.Certificate
      (Pair.Reduction.reducedDenominator numerator denominator)
      (Pair.Reduction.reducedNumerator numerator denominator) root.interval :=
  Clearance.Pair.Bezout.certificateOfCoprime
    (Pair.Reduction.reducedPairCoprime numerator denominator) root.interval

/-- Compute the signed-chain resolution threshold for the gcd-reduced pair.

The bound uses the interval clearance of the same reduced denominator and numerator. -/
@[expose] public def resolutionRadiusSq
    (numerator denominator : CoordinatePolynomial) (root : Interval.Proper.Cell) :
      Fraction.Rational :=
  SignedRemainder.Signs.Radius.signedChainResolutionRadiusSq
    (Pair.Reduction.reducedDenominator numerator denominator)
    (Pair.Reduction.reducedNumerator numerator denominator)
    (reducedClearance numerator denominator root)

/-- The gcd-reduced signed-chain resolution threshold is strictly positive.

The reduced denominator and numerator have the retained explicit
interval clearance. Positivity of their same finite signed-chain radius
gives positivity of the displayed coefficient-computed threshold. -/
public theorem resolutionRadiusSq_pos
    (numerator denominator : CoordinatePolynomial) (root : Interval.Proper.Cell) :
    0 < resolutionRadiusSq numerator denominator root :=
  SignedRemainder.Signs.Radius.signedChainResolutionRadiusSq_pos
    (Pair.Reduction.reducedDenominator numerator denominator)
    (Pair.Reduction.reducedNumerator numerator denominator)
    (reducedClearance numerator denominator root)

/-- Width threshold that turns an unsquared interval estimate into the
squared-radius estimate consumed by the finite event scanner.

The original coefficient-count squared radius is retained together with
the constant one. Their minimum permits the same interval width to
control its squared lower-endpoint displacement. -/
@[expose] public def eventLeafWidth
    (numerator denominator : CoordinatePolynomial) (root : Interval.Proper.Cell) :
      Fraction.Rational :=
  min 1 (resolutionRadiusSq numerator denominator root)

/-- The event-resolution leaf width is strictly positive.

Both the constant one and original signed-chain squared radius are
strictly positive. Their retained rational minimum is therefore positive. -/
public theorem eventLeafWidth_pos
    (numerator denominator : CoordinatePolynomial) (root : Interval.Proper.Cell) :
    0 < eventLeafWidth numerator denominator root :=
  Fraction.Order.Basic.lt_min (by decide) (resolutionRadiusSq_pos numerator denominator root)

/-- Resolve the actual reduced pair on a refined cell below its event width. -/
@[expose] public def resolveLeaf
    {numerator denominator : CoordinatePolynomial} {root leaf : Interval.Proper.Cell}
    (refines : leaf.interval.Refines root.interval)
    (width : Bounds.width leaf.interval < eventLeafWidth numerator denominator root) :
    Events.Resolution.Basic.CauchyEventResolution (Pair.Reduction.reducedNumerator numerator denominator)
      (Pair.Reduction.reducedDenominator numerator denominator) leaf.interval :=
  Events.Resolution.cauchyEventResolutionOfRefinedRadiusSq (reducedClearance numerator denominator root)
    refines (Interval.Radius.EventPartition.sampleRadiusSq_lt_of_width_lt leaf.proper width)

/-- Compute enough central-third subdivision rounds to fall below half the event leaf width.

The natural depth is obtained from the original interval width and the coefficient-derived positive threshold. -/
@[expose] public def eventDepth
    (numerator denominator : CoordinatePolynomial) (root : Interval.Proper.Cell) : Nat :=
  Data.Rat.Geometric.Depth.geometricDepth (Bounds.width root.interval)
    (eventLeafWidth numerator denominator root / 2)

/-- Build the finite safe subdivision at the computed event-resolution depth.

The supplied nonzero denominator supports each safe cut; the root cell and all resulting cut certificates are retained.
-/
@[expose] public def eventSubdivision
    (numerator denominator : CoordinatePolynomial)
    (denominatorNonzero : denominator.isZero = false)
    (root : Interval.Proper.Cell) : Subdivision numerator denominator :=
  Subdivision.build numerator denominator denominatorNonzero
    (eventDepth numerator denominator root) root

/-- Every cell in the computed event subdivision refines the original root interval.

The subdivision is the original safe-cut builder at the retained
coefficient-computed event depth. Its exact leaf occurrence gives the
same recursively certified interval refinement. -/
public theorem eventSubdivision_leaf_refines
    (numerator denominator : CoordinatePolynomial)
    (denominatorNonzero : denominator.isZero = false)
    (root leaf : Interval.Proper.Cell)
    (member : leaf ∈
      (eventSubdivision numerator denominator denominatorNonzero root).leaves) :
    leaf.interval.Refines root.interval := by
  exact Subdivision.build_leaf_refines numerator denominator
    denominatorNonzero (eventDepth numerator denominator root) root member

/-- At every depth meeting the geometric bound, all original leaves are narrower than the target. -/
public theorem build_leaf_width_lt_of_depth_le
    (guardNumerator guardDenominator : CoordinatePolynomial)
    (guardNonzero : guardDenominator.isZero = false)
    (root : Interval.Proper.Cell) {leaf : Interval.Proper.Cell}
    {targetWidth : Fraction.Rational} (targetPositive : 0 < targetWidth) {depth : Nat}
    (later : Geometric.Depth.geometricDepth (Bounds.width root.interval) (targetWidth / 2) ≤ depth)
    (member : leaf ∈ (Subdivision.build guardNumerator guardDenominator guardNonzero depth root).leaves) :
    Bounds.width leaf.interval < targetWidth := by
  have widthNonnegative := Bounds.width_nonneg root.interval
  have geometric := Geometric.Depth.geometricDepth_sufficient widthNonnegative
    (Fraction.Order.Field.div_pos_direct targetPositive (by decide : (0 : Fraction.Rational) < 2))
  have tail := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Geometric.Depth.power_antitone (by decide : (0 : Fraction.Rational) ≤ 2 / 3)
      (by decide : (2 / 3 : Fraction.Rational) ≤ 1) later) widthNonnegative
  exact (Subdivision.build_leaf_width_le _ _ guardNonzero depth root member).trans_lt
    ((tail.trans geometric).trans_lt (Fraction.Order.Field.half_lt_self targetPositive))

/-- The coefficient-computed depth for a positive width bounds each leaf of
any guarded subdivision of the original root cell. -/
public theorem build_leaf_width_lt
    (guardNumerator guardDenominator : CoordinatePolynomial)
    (guardNonzero : guardDenominator.isZero = false)
    (root : Interval.Proper.Cell) {leaf : Interval.Proper.Cell}
    {targetWidth : Fraction.Rational} (targetPositive : 0 < targetWidth)
    (member : leaf ∈ (Subdivision.build guardNumerator guardDenominator guardNonzero
      (Geometric.Depth.geometricDepth (Bounds.width root.interval) (targetWidth / 2)) root).leaves) :
    Bounds.width leaf.interval < targetWidth :=
  build_leaf_width_lt_of_depth_le _ _ guardNonzero root targetPositive (Nat.le_refl _) member

/-- Every computed event leaf is strictly narrower than the coefficient-derived event-resolution threshold. -/
public theorem eventSubdivision_leaf_width_lt
    (numerator denominator : CoordinatePolynomial)
    (denominatorNonzero : denominator.isZero = false)
    (root leaf : Interval.Proper.Cell)
    (member : leaf ∈
      (eventSubdivision numerator denominator denominatorNonzero root).leaves) :
    Bounds.width leaf.interval < eventLeafWidth numerator denominator root :=
  build_leaf_width_lt numerator denominator denominatorNonzero root (eventLeafWidth_pos numerator denominator root)
    member

end Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Resolution
