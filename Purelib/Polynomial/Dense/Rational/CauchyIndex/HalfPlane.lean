module
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Rat.Geometric.Depth
public import Purelib.Data.Rat.Grid.CentralThird
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Radius
import Purelib.Data.Rat.Sign.CauchyIndex.HalfPlane
import Purelib.Data.Rat.Sign.Jump
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Sign.CauchyIndex.HalfPlane
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Resolution
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Signs
public import Purelib.Polynomial.Dense.Rational.SignedRemainder.Signs.Radius
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Variation
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Clearance.Pair.Operations
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring

open Purelib.Polynomial.Dense.Rational.SignedRemainder.Signs
open Purelib.Data.Rat.Fraction.Order

open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Data.Rat.Grid

open Purelib.Data.Rat

open Purelib

open Purelib.Polynomial

public section

/-!
# Choice-free half-plane winding on constructive intervals

A positive real coordinate prevents a path from leaving the open right half
plane.  The proof below never selects a zero or invokes an intermediate-value
principle.  Instead, the finite Cauchy-event scanner resolves a fixed-depth
central-third partition, and a three-sign table turns every local event into
an endpoint jump.  Those endpoint jumps telescope exactly.
-/

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane

/-- The Cauchy index is the difference of the retained endpoint jumps.

The displayed rational coordinate polynomials and endpoints determine the exact
index and both signed products. This proposition retains those same inputs. -/
@[expose] def Formula (R S : CoordinatePolynomial) (a b : Fraction.Rational) : Prop :=
  Basic.Sturm.cauchyIndex2 R S a b =
    (Sign.Jump.signJump 1 (R.eval a * S.eval a) : Int) -
      Sign.Jump.signJump 1 (R.eval b * S.eval b)

/-- Compose endpoint-jump formulas meeting at the same retained endpoint.

The common jump cancels using scalar index additivity. Both coordinate
polynomials and the three supplied rational endpoints remain fixed. -/
theorem Formula.add {R S : CoordinatePolynomial} {a b c : Fraction.Rational}
    (left : Formula R S a b) (right : Formula R S b c) :
    Formula R S a c := by
  unfold Formula at left right ⊢
  rw [Basic.cauchyIndex2_add R S a b c, left, right]
  ring1

/-- Reverse the two endpoints of an endpoint-jump formula.

Scalar reversal of the same Cauchy index exchanges the two retained endpoint
jumps without changing the coordinate polynomials. -/
theorem Formula.reverse {R S : CoordinatePolynomial} {a b : Fraction.Rational}
    (formula : Formula R S a b) : Formula R S b a := by
  unfold Formula at formula ⊢
  rw [Basic.cauchyIndex2_reverse, formula]
  ring1

/-- A resolved event with positive real coordinate has the endpoint-jump formula.

Positivity holds throughout the retained interval. The same resolved event is
recentered with its positive real sign and original denominator sign. -/
theorem formula_of_event
    {R S : CoordinatePolynomial} {interval : Interval.Bounds}
    (event : Events.Signs.CauchyEventSigns R S interval)
    (realPositive : ∀ x : Fraction.Rational, interval.Contains x → 0 < R.eval x) :
    Formula R S interval.lower interval.upper := by
  have lowerPositive := realPositive interval.lower
    ⟨le_rfl, interval.valid⟩
  have upperPositive := realPositive interval.upper
    ⟨interval.valid, le_rfl⟩
  let centered := event.recenter .positive event.denominator
    (Or.inl (by decide))
    (Or.inr (Data.Sign.ofCoordinate_of_pos lowerPositive).symm)
    event.denominatorLowerStable
    (Or.inr (Data.Sign.ofCoordinate_of_pos upperPositive).symm)
    event.denominatorUpperStable
  have index := centered.index
  unfold Formula
  rw [index]
  dsimp only [centered, Events.Signs.CauchyEventSigns.recenter]
  rw [Data.Sign.ofCoordinate_of_pos lowerPositive,
    Data.Sign.ofCoordinate_of_pos upperPositive]
  rw [Data.Sign.CauchyIndex.HalfPlane.sign_eventIndex2_positive _ _ _
      event.denominatorLowerStable event.denominatorUpperStable,
    Sign.CauchyIndex.HalfPlane.jump_positive_eq_signJump_mul lowerPositive,
    Sign.CauchyIndex.HalfPlane.jump_positive_eq_signJump_mul upperPositive]

/-- A sufficiently narrow retained subinterval has the right-half-plane formula.

The subinterval refines the original clearance interval, has positive width and
stays below the retained resolution threshold. Its real coordinate is positive. -/
theorem formula_of_refined_width
    {R S : CoordinatePolynomial} {root interval : Interval.Bounds}
    (clearance : Certificate R S root)
    (refines : interval.Refines root)
    (proper : interval.lower < interval.upper)
    (widthSmall : interval.upper - interval.lower <
      min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap))
    (realPositive : ∀ x : Fraction.Rational, root.Contains x → 0 < R.eval x) :
    Formula R S interval.lower interval.upper := by
  have radius : Interval.Radius.sampleRadiusSq interval interval.lower <
      Radius.signedChainResolutionRadiusSq S R clearance.swap :=
    Interval.Radius.Partition.radius_lt_of_width_lt
      proper widthSmall
  let event := Events.Resolution.cauchyEventSignsOfRefinedRadiusSq clearance.swap refines
    radius
  apply formula_of_event event
  intro x inside
  exact realPositive x
    ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩

/-- Sufficient fixed-depth central-third subdivision proves the half-plane formula.

The retained clearance and positive real coordinate apply on the original root
interval. A displayed depth bound makes every recursively retained leaf narrow
enough for its finite event certificate, and their endpoint jumps telescope. -/
theorem formulaAtDepth
    {R S : CoordinatePolynomial} {root : Interval.Bounds}
    (clearance : Certificate R S root)
    (realPositive : ∀ x : Fraction.Rational, root.Contains x → 0 < R.eval x)
    (fuel : Nat) (interval : Interval.Bounds)
    (refines : interval.Refines root)
    (proper : interval.lower < interval.upper)
    (sufficient : (2 / 3 : Fraction.Rational) ^ fuel *
      (interval.upper - interval.lower) <
        min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap)) :
    Formula R S interval.lower interval.upper := open Purelib.Algebra.Field in by
  induction fuel generalizing interval with
  | zero =>
      apply formula_of_refined_width clearance refines proper
      · simpa only [pow_zero, one_mul] using sufficient
      · exact realPositive
  | succ fuel inductionHypothesis =>
      let cut := Data.Rat.Grid.CentralThird.centralLower interval.lower interval.upper
      have bounds := Data.Rat.Grid.CentralThird.centralBounds proper
      have cutLower : interval.lower < cut := by
        simpa only [cut] using bounds.1
      have cutUpper : cut < interval.upper := by
        exact (by simpa only [cut] using bounds.2.1.trans bounds.2.2)
      let leftInterval : Interval.Bounds :=
        { lower := interval.lower
          upper := cut
          valid := cutLower.le }
      let rightInterval : Interval.Bounds :=
        { lower := cut
          upper := interval.upper
          valid := cutUpper.le }
      have leftRefines : leftInterval.Refines root :=
        ⟨refines.1, cutUpper.le.trans refines.2⟩
      have rightRefines : rightInterval.Refines root :=
        ⟨refines.1.trans cutLower.le, refines.2⟩
      have widthPositive : 0 < interval.upper - interval.lower :=
        Arithmetic.sub_pos_direct proper
      have leftContraction :
          leftInterval.upper - leftInterval.lower ≤
            (2 / 3 : Fraction.Rational) *
              (interval.upper - interval.lower) := by
        dsimp only [leftInterval, cut]
        simp only [Data.Rat.Grid.CentralThird.centralLower,
          Fraction.Arithmetic.normalizedAdd_eq,
          Fraction.Arithmetic.normalizedDiv_eq,
          Fraction.Arithmetic.normalizedSub_eq]
        have scaled :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct
            (show (1 / 3 : Fraction.Rational) ≤ 2 / 3 by decide)
            widthPositive.le
        calc
          interval.lower + (interval.upper - interval.lower) / 3 -
                interval.lower =
              (1 / 3 : Fraction.Rational) *
                (interval.upper - interval.lower) := by
            rw [show interval.lower + (interval.upper - interval.lower) / 3 -
                interval.lower = (interval.upper - interval.lower) / 3 by ring1]
            rw [ExplicitField.div_eq_mul_inv,
              ExplicitField.div_eq_mul_inv]
            ring1
          _ ≤ (2 / 3 : Fraction.Rational) *
                (interval.upper - interval.lower) := scaled
      have rightContraction :
          rightInterval.upper - rightInterval.lower =
            (2 / 3 : Fraction.Rational) *
              (interval.upper - interval.lower) := by
        dsimp only [rightInterval, cut]
        simp only [Data.Rat.Grid.CentralThird.centralLower,
          Fraction.Arithmetic.normalizedAdd_eq,
          Fraction.Arithmetic.normalizedDiv_eq,
          Fraction.Arithmetic.normalizedSub_eq]
        have scaled : (3 : Fraction.Rational) *
            ((interval.upper - interval.lower) / 3) =
              interval.upper - interval.lower := by
          rw [Fraction.Field.mul_comm]
          exact Fraction.Field.div_mul_cancel_of_ne
            (interval.upper - interval.lower) 3 (by decide)
        rw [Data.Rat.Grid.CentralThird.sub_add_eq_twice_of_three_mul interval.lower interval.upper
          ((interval.upper - interval.lower) / 3) scaled]
        rw [ExplicitField.div_eq_mul_inv,
          ExplicitField.div_eq_mul_inv]
        ring1
      have powerNonnegative : 0 ≤ (2 / 3 : Fraction.Rational) ^ fuel :=
        Arithmetic.pow_nonneg_direct (by decide) fuel
      have leftSufficient : (2 / 3 : Fraction.Rational) ^ fuel *
          (leftInterval.upper - leftInterval.lower) <
            min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap) := by
        calc
          (2 / 3 : Fraction.Rational) ^ fuel *
              (leftInterval.upper - leftInterval.lower) ≤
              (2 / 3 : Fraction.Rational) ^ fuel *
                ((2 / 3 : Fraction.Rational) *
                  (interval.upper - interval.lower)) :=
            Arithmetic.mul_le_mul_of_nonneg_left_direct
              leftContraction powerNonnegative
          _ = (2 / 3 : Fraction.Rational) ^ Nat.succ fuel *
              (interval.upper - interval.lower) := by
            rw [pow_succ]
            ring1
          _ < min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap) :=
            sufficient
      have rightSufficient : (2 / 3 : Fraction.Rational) ^ fuel *
          (rightInterval.upper - rightInterval.lower) <
            min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap) := by
        rw [rightContraction]
        calc
          (2 / 3 : Fraction.Rational) ^ fuel *
              ((2 / 3 : Fraction.Rational) *
                (interval.upper - interval.lower)) =
              (2 / 3 : Fraction.Rational) ^ Nat.succ fuel *
                (interval.upper - interval.lower) := by
            rw [pow_succ]
            ring1
          _ < min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap) :=
            sufficient
      exact (inductionHypothesis leftInterval leftRefines cutLower
        leftSufficient).add
        (inductionHypothesis rightInterval rightRefines cutUpper
          rightSufficient)

/-- A positive real coordinate and retained clearance give the half-plane formula.

The original proper rational interval has a positive real coordinate everywhere.
Its exact resolution radius supplies a finite sufficient subdivision depth. -/
theorem formula_of_positive_real
    {R S : CoordinatePolynomial} {root : Interval.Bounds}
    (clearance : Certificate R S root)
    (proper : root.lower < root.upper)
    (realPositive : ∀ x : Fraction.Rational, root.Contains x → 0 < R.eval x) :
    Formula R S root.lower root.upper := open Purelib.Algebra.Field in by
  let leafWidth := min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap)
  have leafWidthPositive : 0 < leafWidth :=
    Basic.lt_min (by decide)
      (Radius.signedChainResolutionRadiusSq_pos S R clearance.swap)
  let depth := Data.Rat.Geometric.Depth.geometricDepth (root.upper - root.lower) (leafWidth / 2)
  have geometric : (2 / 3 : Fraction.Rational) ^ depth *
      (root.upper - root.lower) ≤ leafWidth / 2 := by
    simpa only [depth] using Data.Rat.Geometric.Depth.geometricDepth_sufficient
      (width := root.upper - root.lower) (epsilon := leafWidth / 2)
      (Arithmetic.sub_pos_direct proper).le
      (Field.div_pos_direct leafWidthPositive (by decide))
  have halfBelow : leafWidth / 2 < leafWidth := by
    have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct
      (show (1 / 2 : Fraction.Rational) < 1 by decide) leafWidthPositive
    rw [ExplicitField.div_eq_mul_inv]
    have halfInverse : (2 : Fraction.Rational)⁻¹ = 1 / 2 := by
      rw [ExplicitField.div_eq_mul_inv]
      exact (_root_.one_mul _).symm
    rw [halfInverse]
    simpa only [Fraction.Field.mul_comm, one_mul] using scaled
  apply formulaAtDepth clearance realPositive depth root
    ⟨le_rfl, le_rfl⟩ proper
  simpa only [leafWidth] using geometric.trans_lt halfBelow

/-- Negating both polynomials preserves the doubled Cauchy index. -/
theorem cauchyIndex2_neg_both (R S : CoordinatePolynomial) (a b : Fraction.Rational) :
    Basic.Sturm.cauchyIndex2 (-R) (-S) a b = Basic.Sturm.cauchyIndex2 R S a b := by
  unfold Basic.Sturm.cauchyIndex2
  rw [SignedRemainder.Variation.endpointVariation2_signedRemainderChain_neg S R a,
    SignedRemainder.Variation.endpointVariation2_signedRemainderChain_neg S R b]

/-- A negative real coordinate and retained clearance give the same half-plane endpoint-jump formula. -/
theorem formula_of_negative_real
    {R S : CoordinatePolynomial} {root : Interval.Bounds}
    (clearance : Certificate R S root)
    (proper : root.lower < root.upper)
    (realNegative : ∀ x : Fraction.Rational, root.Contains x → R.eval x < 0) :
    Formula R S root.lower root.upper := by
  let negClearance : Certificate (-R) (-S) root :=
    { bound := clearance.bound
      positive := clearance.positive
      lower := fun x hx => by
        rw [DensePolynomial.eval_neg, DensePolynomial.eval_neg]
        have hEq : (-R.eval x) ^ 2 + (-S.eval x) ^ 2 = R.eval x ^ 2 + S.eval x ^ 2 := by ring1
        rw [hEq]
        exact clearance.lower x hx }
  have negPos : ∀ x : Fraction.Rational, root.Contains x → 0 < (-R).eval x := fun x hx => by
    rw [DensePolynomial.eval_neg]
    have h := Arithmetic.neg_lt_neg_direct (realNegative x hx)
    have e : -(0 : Fraction.Rational) = 0 := by decide
    rwa [e] at h
  have f := formula_of_positive_real negClearance proper negPos
  unfold Formula at f ⊢
  rw [cauchyIndex2_neg_both, DensePolynomial.eval_neg, DensePolynomial.eval_neg,
    DensePolynomial.eval_neg, DensePolynomial.eval_neg] at f
  have eA : -R.eval root.lower * -S.eval root.lower = R.eval root.lower * S.eval root.lower := by ring1
  have eB : -R.eval root.upper * -S.eval root.upper = R.eval root.upper * S.eval root.upper := by ring1
  rwa [eA, eB] at f

/-- A resolved event with positive imaginary coordinate has zero doubled Cauchy index. -/
private theorem zero_of_event_positive_imag
    {R S : CoordinatePolynomial} {interval : Interval.Bounds}
    (event : Events.Signs.CauchyEventSigns R S interval)
    (imagPositive : ∀ x : Fraction.Rational, interval.Contains x → 0 < S.eval x) :
    Basic.Sturm.cauchyIndex2 R S interval.lower interval.upper = 0 := by
  have lowerPositive := imagPositive interval.lower ⟨le_rfl, interval.valid⟩
  have upperPositive := imagPositive interval.upper ⟨interval.valid, le_rfl⟩
  let centered := event.recenter .zero .positive
    (Or.inr (by decide))
    (Or.inl rfl)
    (Or.inr (Data.Sign.ofCoordinate_of_pos lowerPositive).symm)
    (Or.inl rfl)
    (Or.inr (Data.Sign.ofCoordinate_of_pos upperPositive).symm)
  have index := centered.index
  dsimp only [centered, Events.Signs.CauchyEventSigns.recenter] at index
  rw [Data.Sign.ofCoordinate_of_pos lowerPositive, Data.Sign.ofCoordinate_of_pos upperPositive] at index
  rw [index]
  cases Data.Sign.ofCoordinate (R.eval interval.lower) <;>
    cases Data.Sign.ofCoordinate (R.eval interval.upper) <;> decide

/-- A sufficiently narrow subinterval with positive imaginary coordinate has zero doubled Cauchy index. -/
private theorem zero_of_refined_width_positive_imag
    {R S : CoordinatePolynomial} {root interval : Interval.Bounds}
    (clearance : Certificate R S root)
    (refines : interval.Refines root)
    (proper : interval.lower < interval.upper)
    (widthSmall : interval.upper - interval.lower <
      min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap))
    (imagPositive : ∀ x : Fraction.Rational, root.Contains x → 0 < S.eval x) :
    Basic.Sturm.cauchyIndex2 R S interval.lower interval.upper = 0 := by
  have radius : Interval.Radius.sampleRadiusSq interval interval.lower <
      Radius.signedChainResolutionRadiusSq S R clearance.swap :=
    Interval.Radius.Partition.radius_lt_of_width_lt proper widthSmall
  let event := Events.Resolution.cauchyEventSignsOfRefinedRadiusSq clearance.swap refines radius
  exact zero_of_event_positive_imag event (fun x inside =>
    imagPositive x ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩)

/-- Fixed-depth central-third subdivision proves vanishing doubled Cauchy index when `S > 0`. -/
private theorem zeroAtDepth_positive_imag
    {R S : CoordinatePolynomial} {root : Interval.Bounds}
    (clearance : Certificate R S root)
    (imagPositive : ∀ x : Fraction.Rational, root.Contains x → 0 < S.eval x)
    (fuel : Nat) (interval : Interval.Bounds)
    (refines : interval.Refines root)
    (proper : interval.lower < interval.upper)
    (sufficient : (2 / 3 : Fraction.Rational) ^ fuel *
      (interval.upper - interval.lower) <
        min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap)) :
    Basic.Sturm.cauchyIndex2 R S interval.lower interval.upper = 0 := open Purelib.Algebra.Field in by
  induction fuel generalizing interval with
  | zero =>
      apply zero_of_refined_width_positive_imag clearance refines proper
      · simpa only [pow_zero, one_mul] using sufficient
      · exact imagPositive
  | succ fuel inductionHypothesis =>
      let cut := CentralThird.centralLower interval.lower interval.upper
      have bounds := CentralThird.centralBounds proper
      have cutLower : interval.lower < cut := by simpa only [cut] using bounds.1
      have cutUpper : cut < interval.upper := by simpa only [cut] using bounds.2.1.trans bounds.2.2
      let leftInterval : Interval.Bounds := ⟨interval.lower, cut, cutLower.le⟩
      let rightInterval : Interval.Bounds := ⟨cut, interval.upper, cutUpper.le⟩
      have leftRefines : leftInterval.Refines root := ⟨refines.1, cutUpper.le.trans refines.2⟩
      have rightRefines : rightInterval.Refines root := ⟨refines.1.trans cutLower.le, refines.2⟩
      have widthPositive : 0 < interval.upper - interval.lower := Arithmetic.sub_pos_direct proper
      have leftContraction : leftInterval.upper - leftInterval.lower ≤
          (2 / 3 : Fraction.Rational) * (interval.upper - interval.lower) := by
        dsimp only [leftInterval, cut]
        simp only [CentralThird.centralLower,
          Fraction.Arithmetic.normalizedAdd_eq, Fraction.Arithmetic.normalizedDiv_eq,
          Fraction.Arithmetic.normalizedSub_eq]
        have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
          (show (1 / 3 : Fraction.Rational) ≤ 2 / 3 by decide) widthPositive.le
        calc interval.lower + (interval.upper - interval.lower) / 3 - interval.lower =
            (1 / 3 : Fraction.Rational) * (interval.upper - interval.lower) := by
              rw [show interval.lower + (interval.upper - interval.lower) / 3 - interval.lower =
                  (interval.upper - interval.lower) / 3 by ring1]
              rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
              ring1
          _ ≤ (2 / 3 : Fraction.Rational) * (interval.upper - interval.lower) := scaled
      have rightContraction : rightInterval.upper - rightInterval.lower =
          (2 / 3 : Fraction.Rational) * (interval.upper - interval.lower) := by
        dsimp only [rightInterval, cut]
        simp only [CentralThird.centralLower,
          Fraction.Arithmetic.normalizedAdd_eq, Fraction.Arithmetic.normalizedDiv_eq,
          Fraction.Arithmetic.normalizedSub_eq]
        have scaled : (3 : Fraction.Rational) * ((interval.upper - interval.lower) / 3) =
            interval.upper - interval.lower := by
          rw [Fraction.Field.mul_comm]
          exact Fraction.Field.div_mul_cancel_of_ne (interval.upper - interval.lower) 3 (by decide)
        rw [CentralThird.sub_add_eq_twice_of_three_mul interval.lower interval.upper
          ((interval.upper - interval.lower) / 3) scaled]
        rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
        ring1
      have powerNonnegative : 0 ≤ (2 / 3 : Fraction.Rational) ^ fuel := Arithmetic.pow_nonneg_direct (by decide) fuel
      have leftSufficient : (2 / 3 : Fraction.Rational) ^ fuel * (leftInterval.upper - leftInterval.lower) <
          min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap) := by
        calc (2 / 3 : Fraction.Rational) ^ fuel * (leftInterval.upper - leftInterval.lower) ≤
            (2 / 3 : Fraction.Rational) ^ fuel * ((2 / 3 : Fraction.Rational) * (interval.upper - interval.lower)) :=
              Arithmetic.mul_le_mul_of_nonneg_left_direct leftContraction powerNonnegative
          _ = (2 / 3 : Fraction.Rational) ^ Nat.succ fuel * (interval.upper - interval.lower) := by
              rw [pow_succ]; ring1
          _ < _ := sufficient
      have rightSufficient : (2 / 3 : Fraction.Rational) ^ fuel * (rightInterval.upper - rightInterval.lower) <
          min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap) := by
        rw [rightContraction]
        calc (2 / 3 : Fraction.Rational) ^ fuel * ((2 / 3 : Fraction.Rational) * (interval.upper - interval.lower)) =
            (2 / 3 : Fraction.Rational) ^ Nat.succ fuel * (interval.upper - interval.lower) := by
              rw [pow_succ]; ring1
          _ < _ := sufficient
      have hL := inductionHypothesis leftInterval leftRefines cutLower leftSufficient
      have hR := inductionHypothesis rightInterval rightRefines cutUpper rightSufficient
      rw [Basic.cauchyIndex2_add R S interval.lower cut interval.upper, hL, hR]
      rfl

/-- A positive imaginary coordinate throughout a proper interval forces zero doubled Cauchy index. -/
theorem zero_of_positive_imag
    {R S : CoordinatePolynomial} {root : Interval.Bounds}
    (clearance : Certificate R S root)
    (proper : root.lower < root.upper)
    (imagPositive : ∀ x : Fraction.Rational, root.Contains x → 0 < S.eval x) :
    Basic.Sturm.cauchyIndex2 R S root.lower root.upper = 0 := open Purelib.Algebra.Field in by
  let leafWidth := min 1 (Radius.signedChainResolutionRadiusSq S R clearance.swap)
  have leafWidthPositive : 0 < leafWidth :=
    Basic.lt_min (by decide) (Radius.signedChainResolutionRadiusSq_pos S R clearance.swap)
  let depth := Data.Rat.Geometric.Depth.geometricDepth (root.upper - root.lower) (leafWidth / 2)
  have geometric : (2 / 3 : Fraction.Rational) ^ depth * (root.upper - root.lower) ≤ leafWidth / 2 := by
    simpa only [depth] using Data.Rat.Geometric.Depth.geometricDepth_sufficient
      (width := root.upper - root.lower) (epsilon := leafWidth / 2)
      (Arithmetic.sub_pos_direct proper).le (Field.div_pos_direct leafWidthPositive (by decide))
  have halfBelow : leafWidth / 2 < leafWidth := by
    have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct
      (show (1 / 2 : Fraction.Rational) < 1 by decide) leafWidthPositive
    rw [ExplicitField.div_eq_mul_inv]
    have halfInverse : (2 : Fraction.Rational)⁻¹ = 1 / 2 := by
      rw [ExplicitField.div_eq_mul_inv]; exact (_root_.one_mul _).symm
    rw [halfInverse]
    simpa only [Fraction.Field.mul_comm, one_mul] using scaled
  exact zeroAtDepth_positive_imag clearance imagPositive depth root ⟨le_rfl, le_rfl⟩ proper
    (by simpa only [leafWidth] using geometric.trans_lt halfBelow)

/-- A negative imaginary coordinate throughout a proper interval forces zero doubled Cauchy index. -/
theorem zero_of_negative_imag
    {R S : CoordinatePolynomial} {root : Interval.Bounds}
    (clearance : Certificate R S root)
    (proper : root.lower < root.upper)
    (imagNegative : ∀ x : Fraction.Rational, root.Contains x → S.eval x < 0) :
    Basic.Sturm.cauchyIndex2 R S root.lower root.upper = 0 := by
  let negClearance : Certificate R (-S) root :=
    { bound := clearance.bound
      positive := clearance.positive
      lower := fun x hx => by
        rw [DensePolynomial.eval_neg]
        have hEq : R.eval x ^ 2 + (-S.eval x) ^ 2 = R.eval x ^ 2 + S.eval x ^ 2 := by ring1
        rw [hEq]
        exact clearance.lower x hx }
  have negPos : ∀ x : Fraction.Rational, root.Contains x → 0 < (-S).eval x := fun x hx => by
    rw [DensePolynomial.eval_neg]
    have h := Arithmetic.neg_lt_neg_direct (imagNegative x hx)
    have e : -(0 : Fraction.Rational) = 0 := by decide
    rwa [e] at h
  have z := zero_of_positive_imag negClearance proper negPos
  have hA : R.eval root.lower ≠ 0 ∨ S.eval root.lower ≠ 0 :=
    Or.inr (ne_of_lt (imagNegative root.lower ⟨le_rfl, root.valid⟩))
  have hB : R.eval root.upper ≠ 0 ∨ S.eval root.upper ≠ 0 :=
    Or.inr (ne_of_lt (imagNegative root.upper ⟨root.valid, le_rfl⟩))
  rw [Basic.cauchyIndex2_neg_denominator hA hB] at z
  have h0 : Basic.Sturm.cauchyIndex2 R S root.lower root.upper =
      -(-Basic.Sturm.cauchyIndex2 R S root.lower root.upper) :=
    (Int.neg_neg _).symm
  rw [h0, z]
  rfl

end Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane
