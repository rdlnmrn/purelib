module

public import Purelib.Polynomial.Clearance.Pair.Cover.Retained
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Interval.Radius
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Tactic.Ring

/-! # Sufficient finite depth for a uniformly separated polynomial pair

A positive quadrance floor on the original interval pays the same
leaf sample tests throughout dyadic refinement. The retained slope scale
and a quarter-radius selection determine the depth before constructing
the original cover.
-/

public section

namespace Purelib.Polynomial.Clearance.Pair.Cover.Prepare

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz

variable {real imaginary : CoordinatePolynomial}

/-- The whole-interval squared Lipschitz coefficient for the given original coordinates. -/
private def pairSlope (real imaginary : CoordinatePolynomial) (root : Interval.Bounds) : Rational :=
  denseEvalSqLipschitzBound real root + denseEvalSqLipschitzBound imaginary root

/-- Every refined local pair coefficient is bounded by the original whole-interval coefficient. -/
private theorem slope_le {root span : Interval.Bounds} (inRoot : span.Refines root) :
    pairSlope real imaginary span ≤ pairSlope real imaginary root :=
  add_le_add_direct (denseEvalSqLipschitzBound_le_of_refines _ inRoot)
    (denseEvalSqLipschitzBound_le_of_refines _ inRoot)

/-- Every original sample certificate is positive once the actual interval is sufficiently short. -/
private theorem sample_positive {root span : Interval.Bounds} (inRoot : span.Refines root)
    {floor : Rational} (uniform : ∀ point, root.Contains point → floor ≤ real.eval point ^ 2 + imaginary.eval point ^ 2)
    (paid : pairSlope real imaginary root * span.width ^ 2 < floor / 2)
    (sample : Sample.Certificate real imaginary span) : 0 < sample.normFloor := by
  have anchor : root.Contains span.lower := ⟨inRoot.1, span.valid.trans inRoot.2⟩
  have sampleEnough : floor ≤ Data.Gaussian.Norm.Basic.normSq sample.sample := by
    rw [sample.sample_eq]
    exact uniform _ anchor
  have movement : sample.slopeBound * sample.radiusSq < floor / 2 := by
    rw [sample.slopeBound_eq, sample.radiusSq_eq, Interval.Radius.sampleRadiusSq_lower_eq_widthSq]
    exact (mul_le_mul_of_nonneg_right_direct (slope_le (real := real) (imaginary := imaginary) inRoot)
      (sq_nonneg_direct _)).trans_lt paid
  have halfEnough : floor / 2 ≤ Data.Gaussian.Norm.Basic.normSq sample.sample / 2 := by
    rw [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
    exact mul_le_mul_of_nonneg_right_direct sampleEnough (by decide +kernel)
  rw [sample.normFloor_eq]
  exact sub_pos_direct (movement.trans_le halfEnough)

/-- A uniformly separated pair on a sufficiently short subinterval gives a positive original leaf. -/
private theorem leaf_positive (source : Leaf.Source real imaginary)
    {root span : Interval.Bounds} (inRoot : span.Refines root) {floor : Rational}
    (uniform : ∀ point, root.Contains point → floor ≤ real.eval point ^ 2 + imaginary.eval point ^ 2)
    (paid : pairSlope real imaginary root * span.width ^ 2 < floor / 2)
    (given : Enclosure.Components real imaginary span) (cached : Option (Sample.Certificate real imaginary span)) :
    0 < (Leaf.ofEnclosures source given cached).normFloor := by
  unfold Leaf.ofEnclosures
  dsimp only
  split
  · rename_i positive
    exact positive.trans_le (Order.Basic.le_max_left _ _)
  · cases cached with
    | none =>
      exact (sample_positive inRoot uniform paid (Sample.prepare real imaginary span)).trans_le
        (Order.Basic.le_max_right _ _)
    | some retained =>
      exact (sample_positive inRoot uniform paid retained).trans_le (Order.Basic.le_max_right _ _)

/-- One bisection spends exactly one quarter-radius factor from the original width scale. -/
private theorem half_scale (slope width : Rational) (depth : Nat) :
    quarterRadius (slope * (width / 2) ^ 2) depth = quarterRadius (slope * width ^ 2) (depth + 1) := by
  rw [Nat.add_comm depth 1, quarterRadius_add]
  congr 1
  rw [quarterRadius_eq_mul_pow, pow_one]
  have inverseSquare : ((2 : Rational)⁻¹) ^ 2 = 1 / 4 := by decide +kernel
  calc
    _ = slope * width ^ 2 * ((2 : Rational)⁻¹) ^ 2 := by
      rw [Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rw [inverseSquare]

/-- Every actual leaf of the original refinement pays the prescribed uniform separation. -/
private theorem refine_allPositive (source : Leaf.Source real imaginary)
    {root span : Interval.Bounds} (inRoot : span.Refines root) {floor : Rational}
    (uniform : ∀ point, root.Contains point → floor ≤ real.eval point ^ 2 + imaginary.eval point ^ 2)
    (depth : Nat) (paid : quarterRadius (pairSlope real imaginary root * span.width ^ 2) depth < floor / 2)
    (given : Enclosure.Components real imaginary span) (cached : Option (Sample.Certificate real imaginary span)) :
    (refine (Leaf.ofEnclosures source given cached) depth).cover.AllPositive := by
  induction depth generalizing span with
  | zero =>
    apply leaf_positive source inRoot uniform
    rw [quarterRadius_eq_mul_pow, pow_zero, Field.mul_one_direct] at paid
    exact paid
  | succ depth prior =>
    let leaf := Leaf.ofEnclosures source given cached
    let left := refine (Leaf.prepare source (Interval.Bisection.leftHalf span)) depth
    let right := refine (Leaf.prepare source (Interval.Bisection.rightHalf span)) depth
    have step : refine leaf (depth + 1) = if 0 < leaf.normFloor then Prepared.ofLeaf leaf
        else ⟨max leaf.normFloor (min left.normFloor right.normFloor),
          max leaf.coordinateFloor (min left.coordinateFloor right.coordinateFloor),
          .split leaf left.cover right.cover⟩ := rfl
    change (refine leaf (depth + 1)).cover.AllPositive
    rw [step]
    by_cases positive : 0 < leaf.normFloor
    · rw [ite_eq_left positive]
      exact positive
    · rw [ite_eq_right positive]
      have halfPaid : quarterRadius (pairSlope real imaginary root * (span.width / 2) ^ 2) depth < floor / 2 :=
        (half_scale _ _ _).trans_lt paid
      have leftInRoot : (Interval.Bisection.leftHalf span).Refines root :=
        ⟨inRoot.1, (Interval.Bisection.midpoint_le_upper span).trans inRoot.2⟩
      have rightInRoot : (Interval.Bisection.rightHalf span).Refines root :=
        ⟨inRoot.1.trans (Interval.Bisection.lower_le_midpoint span), inRoot.2⟩
      exact ⟨prior leftInRoot ((congrArg (fun width => quarterRadius
        (pairSlope real imaginary root * width ^ 2) depth) (Interval.Bisection.leftHalf_width span)).trans_lt halfPaid)
        (Enclosure.Components.prepare real imaginary _) none,
        prior rightInRoot ((congrArg (fun width => quarterRadius
        (pairSlope real imaginary root * width ^ 2) depth) (Interval.Bisection.rightHalf_width span)).trans_lt halfPaid)
        (Enclosure.Components.prepare real imaginary _) none⟩

/-- Choose a sufficient depth and build the original clearance cover from a uniform positive floor.

The selected depth uses the original width and coefficient-computed slope.
The initial leaf uses the supplied enclosure and sampled cache. The result
keeps the original cover and its construction, and all its leaves are positive.
-/
def fromUniformFloor {root : Interval.Bounds} (enclosure : Enclosure.Components real imaginary root)
    (cached : Option (Sample.Certificate real imaginary root)) (floor : Rational) (positive : 0 < floor)
    (uniform : ∀ point, root.Contains point → floor ≤ real.eval point ^ 2 + imaginary.eval point ^ 2) :
    (selected : Selection ((denseEvalSqLipschitzBound real root + denseEvalSqLipschitzBound imaginary root) *
        root.width ^ 2) 0 (floor / 2)) ×
      {retained : Retained real imaginary root //
        retained.budget = selected.stage ∧ retained.result.cover.AllPositive} :=
  let scale := pairSlope real imaginary root * root.width ^ 2
  have scaleNonnegative : 0 ≤ scale := mul_nonneg_direct
    (show 0 ≤ pairSlope real imaginary root from add_nonneg
      (denseHornerSqBounds_nonneg _ _).2 (denseHornerSqBounds_nonneg _ _).2) (sq_nonneg_direct _)
  let selected := Selection.build scale scaleNonnegative 0 (floor / 2)
    (Order.Field.div_pos_direct positive (by decide +kernel))
  let retained := Retained.fromEnclosures enclosure cached selected.stage
  have all := refine_allPositive (Leaf.Source.prepare real imaginary)
    (span := root) ⟨Order.Basic.le_refl _, Order.Basic.le_refl _⟩ uniform selected.stage
    (selected.allowance_eq.symm.trans_lt selected.accurate) enclosure cached
  ⟨selected, ⟨retained, rfl, all⟩⟩

end Purelib.Polynomial.Clearance.Pair.Cover.Prepare

end
