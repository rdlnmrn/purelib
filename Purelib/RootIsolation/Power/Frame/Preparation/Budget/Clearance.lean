module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Bounds
import Purelib.RootIsolation.Power.Frame.Preparation
import Purelib.Polynomial.Power.Gaussian.Linear
import Purelib.RootIsolation.Newton.Restart.Separated.Radius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-! The scalar preparation budget pays a uniform positive root-coordinate
quadrance throughout every three-radius root neighbourhood. The same
retained restart anchor, derivative margin, Taylor coefficient and radius
supply the bound independently of a polynomial or reciprocal path.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Power.Gaussian (anchorNewtonCenter_eq_of_degree_one)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational.Box.Square.Centered.Affine (centeredSquare)

variable {lowerBound ceiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}

/-- The same cached preparation radius supplies a positive root-coordinate quadrance floor. -/
@[expose] def rootQuadranceFloor (budget : Budget lowerBound ceiling degree) : Fraction.Rational :=
  32 * budget.radius

/-- The root-coordinate quadrance floor of the same retained scalar budget is positive. -/
theorem rootQuadranceFloor_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.rootQuadranceFloor :=
  Order.Arithmetic.mul_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)) budget.radius_positive

namespace FibreAt

variable {budget : Budget lowerBound ceiling degree} {parameter : Gaussian.Basic.Canonical}
  {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}

/-- The cached centre stays within the original radius of its same retained restart anchor. -/
private theorem center_near_anchor (fibre : Preparation.Budget.FibreAt budget parameter lower)
    (index : Fin degree.value) :
    Gaussian.Norm.Basic.normSq
      (fibre.center index - (fibre.prepared.prepared.owner index).input.source.anchor) ≤ budget.radius ^ 2 := by
  have near := fibre.prepared.roots.center_near_source index
  rewrite [← fibre.center_eq index, ← (fibre.prepared.prepared.owner index).anchor_eq] at near
  exact near.trans_eq (congrArg (fun radius : Fraction.Rational => radius ^ 2) fibre.prepared.radius_eq)

/-- Every point within three retained radii of an actual root centre has a uniform positive coordinate quadrance.

The original restart anchor has a positive derivative margin. The two
directed Taylor bounds separate that anchor from the critical point zero;
the original radius payment preserves half this separation throughout
the displayed neighbourhood. The same bound applies to every root label.
-/
private theorem near_center_normSq_lower_of_two (fibre : Preparation.Budget.FibreAt budget parameter lower)
    (atLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value) {point : Gaussian.Basic.Canonical}
    (inside : (centeredSquare (fibre.center index) (3 * budget.radius)
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).Contains point) :
    budget.rootQuadranceFloor ≤ Gaussian.Norm.Basic.normSq point := by
  let p := Power.Gaussian.rootPolynomial parameter degree
  let owner := fibre.prepared.prepared.owner index
  let anchor := owner.input.source.anchor
  let coefficient := budget.taylor
  let bound := Preparation.margin budget.lower
  have anchorInside : budget.ambient.Contains anchor :=
    owner.input.sourceRefines.contains owner.input.source.contains_anchor
  have ambientRadius : 0 ≤ Preparation.rootRadius degree budget.upper + 1 := by
    have nonnegative := Order.Arithmetic.add_le_add_direct
      (Preparation.rootRadius_positive degree budget.upper_positive).le (show (0 : Fraction.Rational) ≤ 1 by decide)
    rewrite [Fraction.Field.zero_add] at nonnegative
    exact nonnegative
  have zeroInside : budget.ambient.Contains (0 : Gaussian.Basic.Canonical) := by
    have negative : -(Preparation.rootRadius degree budget.upper + 1) ≤ 0 := by
      exact (Order.Arithmetic.neg_le_neg_direct ambientRadius).trans_eq (by rfl)
    exact ⟨negative, ambientRadius, negative, ambientRadius⟩
  have derivativeZero : (Dense.Gaussian.GCD.derivative p).eval 0 = 0 := by
    rewrite [Power.Gaussian.derivative_eval, zero_pow (by omega0 : degree.value - 1 ≠ 0), Gaussian.Basic.mul_zero]
    rfl
  have derivativeBound := Dense.Gaussian.Bounds.Box.Taylor.normSq_derivative_sub_le_four_mul_taylor
    p anchorInside zeroInside
  rewrite [derivativeZero, Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero,
    ← budget.taylorAt parameter] at derivativeBound
  have anchorLower : bound ≤ 4 * coefficient * Gaussian.Norm.Basic.normSq anchor :=
    owner.input.newton.derivativeLower.trans derivativeBound
  have pointNear : Gaussian.Norm.Basic.normSq (point - fibre.center index) ≤ 2 * (3 * budget.radius) ^ 2 :=
    Box.Square.Centered.centeredSquare_normSq_sub_center_le (fibre.center index)
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le) inside
  have distance : Gaussian.Norm.Basic.normSq (point - anchor) ≤ 38 * budget.radius ^ 2 := by
    exact (Gaussian.Norm.Bounds.normSq_sub_le_via point (fibre.center index) anchor).trans
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct pointNear
          (FibreAt.center_near_anchor fibre index)) (by decide)).trans_eq
          (show 2 * (2 * (3 * budget.radius) ^ 2 + budget.radius ^ 2) = 38 * budget.radius ^ 2 by ring1))
  have anchorIdentity : anchor = point - (point - anchor) := by ring1
  have anchorUpper : Gaussian.Norm.Basic.normSq anchor ≤
      2 * (Gaussian.Norm.Basic.normSq point + 38 * budget.radius ^ 2) := by
    exact (congrArg Gaussian.Norm.Basic.normSq anchorIdentity).trans_le
      ((Gaussian.Norm.Bounds.normSq_sub_le_two point (point - anchor)).trans
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) distance) (by decide)))
  have coefficientPositive : 0 < coefficient := budget.taylor_positive
  have paid := budget.radiusExpandedSmallAt parameter lower
  change 8 * (32 * budget.radius) ^ 2 < bound / (8 * _) at paid
  rewrite [← budget.taylorAt parameter] at paid
  have fullPaid := (Fraction.Order.Field.lt_div_iff_pos
    (Order.Arithmetic.mul_pos_direct (by decide) coefficientPositive)).mp paid
  have halfPaid : 304 * coefficient * budget.radius ^ 2 ≤ bound / 2 := by
    apply (Fraction.Order.Field.le_div_iff_pos (by decide : (0 : Fraction.Rational) < 2)).mpr
    calc
      (304 * coefficient * budget.radius ^ 2) * 2 = 608 * (coefficient * budget.radius ^ 2) := by ring1
      _ ≤ 65536 * (coefficient * budget.radius ^ 2) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Fraction.Cast.Order.natCast_le_direct (m := 608) (n := 65536) (by decide))
          (Order.Arithmetic.mul_nonneg_direct coefficientPositive.le
            (Order.Arithmetic.sq_nonneg_direct _))
      _ = (8 * (32 * budget.radius) ^ 2) * (8 * coefficient) := by ring1
      _ ≤ bound := fullPaid.le
  have expanded : bound ≤ (8 * coefficient) * Gaussian.Norm.Basic.normSq point + bound / 2 := by
    calc
      bound ≤ 4 * coefficient * Gaussian.Norm.Basic.normSq anchor := anchorLower
      _ ≤ 4 * coefficient * (2 * (Gaussian.Norm.Basic.normSq point + 38 * budget.radius ^ 2)) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct anchorUpper
          (Order.Arithmetic.mul_nonneg_direct (by decide) coefficientPositive.le)
      _ = (8 * coefficient) * Gaussian.Norm.Basic.normSq point + 304 * coefficient * budget.radius ^ 2 := by ring1
      _ ≤ (8 * coefficient) * Gaussian.Norm.Basic.normSq point + bound / 2 :=
        Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) halfPaid
  have doubled : (bound / 2) * 2 = bound := Fraction.Field.div_mul_cancel_of_ne bound 2 (by decide)
  have halfSum : bound / 2 + bound / 2 = bound :=
    (show bound / 2 + bound / 2 = (bound / 2) * 2 by ring1).trans doubled
  have halfLower : bound / 2 ≤ (8 * coefficient) * Gaussian.Norm.Basic.normSq point :=
    Order.Arithmetic.le_of_add_le_add_right_direct (halfSum.trans_le expanded)
  have quantitative : bound / (16 * coefficient) ≤ Gaussian.Norm.Basic.normSq point := by
    apply (Fraction.Order.Field.div_le_iff_pos
      (Order.Arithmetic.mul_pos_direct (by decide) coefficientPositive)).mpr
    exact doubled.symm.trans_le
      ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct halfLower (by decide)).trans_eq
        (show ((8 * coefficient) * Gaussian.Norm.Basic.normSq point) * 2 =
          Gaussian.Norm.Basic.normSq point * (16 * coefficient) by ring1))
  have radiusLinear : budget.radius ≤ (bound / (8 * coefficient)) / 64 := by
    rewrite [budget.radius_eq]
    exact Fraction.Order.Basic.min_le_right _ _
  have radiusPaid := (Fraction.Order.Field.le_div_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))).mp radiusLinear
  have radiusPaid := (Fraction.Order.Field.le_div_iff_pos
    (Order.Arithmetic.mul_pos_direct (by decide) coefficientPositive)).mp radiusPaid
  have cachedFloor : budget.rootQuadranceFloor ≤ bound / (16 * coefficient) := by
    apply (Fraction.Order.Field.le_div_iff_pos
      (Order.Arithmetic.mul_pos_direct (by decide) coefficientPositive)).mpr
    exact (show (32 * budget.radius) * (16 * coefficient) =
      (budget.radius * 64) * (8 * coefficient) by ring1).trans_le radiusPaid
  exact cachedFloor.trans quantitative

/-- Every actual degree-one prepared root centre is the same admitted radicand.

The retained frame/row and original Newton-center readbacks expose only
the scalar coordinate. The actual root track and its program are kept,
without replacing them with an exact geometric or named output.
-/
private theorem center_eq_parameter_of_degree_one (fibre : Preparation.Budget.FibreAt budget parameter lower)
    (one : degree.value = 1) (index : Fin degree.value) : fibre.center index = parameter :=
  (fibre.center_eq index).trans ((fibre.prepared.roots.center_eq_newton index).trans
    (anchorNewtonCenter_eq_of_degree_one parameter degree one
      (fibre.prepared.prepared.owner index).input.source))

/-- The same original coordinate quadrance floor holds throughout a degree-one fibre's three-radius box.

The original admitted q-floor pays the actual cached radius. The exact
Newton centre q and the original centered-box distance bound control this
same point's quadrance. No singleton-label argument or sample-clock
identification is used, and the original root/image programs are unchanged.
-/
private theorem near_center_normSq_lower_of_degree_one (fibre : Preparation.Budget.FibreAt budget parameter lower)
    (one : degree.value = 1) (index : Fin degree.value) {point : Canonical}
    (inside : (centeredSquare (fibre.center index) (3 * budget.radius)
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.1)).Contains point) :
    budget.rootQuadranceFloor ≤ normSq point := by
  let radius := budget.radius
  have positive : 0 < radius := budget.radius_positive
  have twoPositive : (0 : Fraction.Rational) < 2 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)
  have eighteenNonnegative : (0 : Fraction.Rational) ≤ 18 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 18) (by decide)
  have radiusOne : radius ≤ 1 :=
    ((budget.radius_eq.trans_le (RootIsolation.Newton.Restart.Separated.Radius.le_eighth _ _))).trans (by decide)
  have squareLeRadius : radius ^ 2 ≤ radius :=
    (show radius ^ 2 = radius * radius by ring1).trans_le
      ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct radiusOne positive.1).trans_eq
        (Fraction.Field.one_mul radius))
  have qPaid : 2048 * radius ≤ normSq parameter :=
    Fraction.Order.Basic.le_trans _ _ _ budget.radius_mul_2048_le_lower (budget.lower_eq.trans_le lower)
  have hundredPaid : 100 * radius ≤ normSq parameter :=
    Fraction.Order.Basic.le_trans _ _ _
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Fraction.Cast.Order.natCast_le_direct (m := 100) (n := 2048) (by decide)) positive.1) qPaid
  have pointNear : normSq (point - fibre.center index) ≤ 18 * radius ^ 2 :=
    (Box.Square.Centered.centeredSquare_normSq_sub_center_le (fibre.center index)
      (Order.Arithmetic.mul_nonneg_direct (by decide) positive.1) inside).trans_eq
        (show 2 * (3 * radius) ^ 2 = 18 * radius ^ 2 by ring1)
  have displacementRead := congrArg (fun center : Canonical => normSq (point - center))
    (center_eq_parameter_of_degree_one fibre one index)
  have distance : normSq (point - parameter) ≤ 18 * radius ^ 2 :=
    Eq.mp (congrArg (fun reading : Fraction.Rational => reading ≤ 18 * radius ^ 2) displacementRead) pointNear
  have pointDistance : normSq (point - parameter) ≤ 18 * radius :=
    Fraction.Order.Basic.le_trans _ _ _ distance
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squareLeRadius eighteenNonnegative)
  have qIdentity : parameter = point - (point - parameter) := by ring1
  have qUpper : normSq parameter ≤ 2 * normSq point + 36 * radius :=
    (congrArg normSq qIdentity).trans_le
      (Fraction.Order.Basic.le_trans _ _ _ (Gaussian.Norm.Bounds.normSq_sub_le_two point (point - parameter))
        ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) pointDistance)
          twoPositive.1).trans_eq (show 2 * (normSq point + 18 * radius) =
            2 * normSq point + 36 * radius by ring1)))
  have paid : 100 * radius ≤ normSq point * 2 + 36 * radius :=
    Fraction.Order.Basic.le_trans _ _ _ hundredPaid
      (qUpper.trans_eq (show 2 * normSq point + 36 * radius = normSq point * 2 + 36 * radius by ring1))
  have doubled : (32 * radius) * 2 ≤ normSq point * 2 :=
    Order.Arithmetic.le_of_add_le_add_right_direct
      ((show (32 * radius) * 2 + 36 * radius = 100 * radius by ring1).trans_le paid)
  exact Order.Arithmetic.le_of_mul_le_mul_right_direct doubled twoPositive

/-- Every point within three retained radii of an actual root centre has the same positive coordinate floor.

The degree-two-or-larger branch uses the retained restart anchor and its
original derivative margin. In degree one the actual Newton centre is the
admitted radicand, whose paid lower bound controls the same radius and box.
Both branches retain the original prepared fibre and root programs.
-/
theorem near_center_normSq_lower (fibre : Preparation.Budget.FibreAt budget parameter lower)
    (index : Fin degree.value) {point : Gaussian.Basic.Canonical}
    (inside : (centeredSquare (fibre.center index) (3 * budget.radius)
      (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).Contains point) :
    budget.rootQuadranceFloor ≤ Gaussian.Norm.Basic.normSq point := by
  if atLeastTwo : 2 ≤ degree.value then
    exact near_center_normSq_lower_of_two fibre atLeastTwo index inside
  else
    have one : degree.value = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge atLeastTwo)) degree.positive
    exact near_center_normSq_lower_of_degree_one fibre one index inside

end FibreAt

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
