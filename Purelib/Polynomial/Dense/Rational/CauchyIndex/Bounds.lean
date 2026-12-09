module

public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Basic
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Variation
import Purelib.Data.Rat.Sign.Variation.Bounds
import Purelib.Data.List.Map
import Purelib.Polynomial.Dense.Division.Constant
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.Bool.Decide
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Polynomial.Dense.Rational.SignedRemainder

/-!
# Degree-count envelopes for finite Cauchy indices

The existing signed-remainder length bound controls every endpoint
variation. Their integer difference is bounded by the same envelope,
retaining the original polynomial order and endpoint readings.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.Bounds

open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.Bool

/-- An endpoint variation is bounded by twice the original chain's second coefficient count.

The original signed-remainder program has at most that count plus one
entries. Mapping its actual evaluations preserves its length; adjacent
sign distances then supply the finite envelope.
-/
theorem endpointVariation2_le_twice_count (first second : CoordinatePolynomial) (point : Fraction.Rational) :
    Variation.Sturm.endpointVariation2
      (Basic.Sturm.signedRemainderChain first second) point ≤ 2 * second.degreeCount := by
  let chain := Basic.Sturm.signedRemainderChain first second
  have count : chain.length ≤ second.degreeCount + 1 :=
    SignedRemainder.Basic.signedRemainderChain_length_le first second
  have variation := Purelib.Data.Rat.Sign.Variation.variation2_le_twice_edges
    (chain.map fun polynomial => polynomial.eval point)
  rewrite [Purelib.Data.List.Map.length_map] at variation
  have edges : chain.length - 1 ≤ second.degreeCount := by omega0
  rewrite [Variation.Sturm.endpointVariation2_readback]
  exact variation.trans (Nat.mul_le_mul_left 2 edges)

/-- The raw doubled Cauchy index lies between the two signed real-coordinate degree-count envelopes.

The actual program starts its signed chain with the second input followed
by the first. Both endpoint variations therefore lie between zero and twice
the first input's coefficient count. This is a coefficient-count bound,
including its constant slot; it is not a sharper denominator-degree claim.
-/
theorem cauchyIndex2_bounds (first second : CoordinatePolynomial) (left right : Fraction.Rational) :
    -((2 * first.degreeCount : Nat) : Int) ≤ Basic.Sturm.cauchyIndex2 first second left right ∧
      Basic.Sturm.cauchyIndex2 first second left right ≤ ((2 * first.degreeCount : Nat) : Int) := by
  have firstBound := endpointVariation2_le_twice_count second first left
  have lastBound := endpointVariation2_le_twice_count second first right
  constructor
  · change -((2 * first.degreeCount : Nat) : Int) ≤
      (Variation.Sturm.endpointVariation2
        (Basic.Sturm.signedRemainderChain second first) left : Int) -
      (Variation.Sturm.endpointVariation2
        (Basic.Sturm.signedRemainderChain second first) right : Int)
    omega0
  · change (Variation.Sturm.endpointVariation2
      (Basic.Sturm.signedRemainderChain second first) left : Int) -
      (Variation.Sturm.endpointVariation2
        (Basic.Sturm.signedRemainderChain second first) right : Int) ≤
      ((2 * first.degreeCount : Nat) : Int)
    omega0

/-- Two original natural endpoint readings in the same shifted finite interval have its signed width bound. -/
private theorem difference_bounds {first last lower width : Nat}
    (firstBounds : lower ≤ first ∧ first ≤ lower + width)
    (lastBounds : lower ≤ last ∧ last ≤ lower + width) :
    -((width : Nat) : Int) ≤ (first : Int) - (last : Int) ∧
      (first : Int) - (last : Int) ≤ ((width : Nat) : Int) := by
  rcases firstBounds with ⟨firstLower, firstUpper⟩
  rcases lastBounds with ⟨lastLower, lastUpper⟩
  constructor
  · omega0
  · omega0

/-- Original signed-chain endpoint ranges give the same raw Cauchy-index width envelope. -/
private theorem index_bounds_of_ranges (real imag : CoordinatePolynomial) (left right : Fraction.Rational)
    (lower width : Nat)
    (firstBounds : lower ≤ Variation.Sturm.endpointVariation2
        (Basic.Sturm.signedRemainderChain imag real) left ∧
      Variation.Sturm.endpointVariation2
        (Basic.Sturm.signedRemainderChain imag real) left ≤ lower + width)
    (lastBounds : lower ≤ Variation.Sturm.endpointVariation2
        (Basic.Sturm.signedRemainderChain imag real) right ∧
      Variation.Sturm.endpointVariation2
        (Basic.Sturm.signedRemainderChain imag real) right ≤ lower + width) :
    -((width : Nat) : Int) ≤ Basic.Sturm.cauchyIndex2 real imag left right ∧
      Basic.Sturm.cauchyIndex2 real imag left right ≤ ((width : Nat) : Int) :=
  difference_bounds firstBounds lastBounds

/-- Two polynomial coordinates of degree at most the displayed bound have doubled index at most twice that bound.

Both original endpoint pairs must be nonzero. If the real-coordinate
coefficient count already fits the degree bound, its ordinary chain-length
envelope suffices. Otherwise the first retained division has constant
quotient: its first two jumps occupy one fixed interval of width two, and
only the actual shorter suffix contributes further variation. Zero
remainders retain the original constant-ratio endpoint jumps.
-/
theorem cauchyIndex2_bounds_of_counts (real imag : CoordinatePolynomial)
    (left right : Fraction.Rational) (bound : Nat)
    (realCount : real.degreeCount ≤ bound + 1) (imagCount : imag.degreeCount ≤ bound + 1)
    (leftPair : real.eval left ≠ 0 ∨ imag.eval left ≠ 0)
    (rightPair : real.eval right ≠ 0 ∨ imag.eval right ≠ 0) :
    -((2 * bound : Nat) : Int) ≤ Basic.Sturm.cauchyIndex2 real imag left right ∧
      Basic.Sturm.cauchyIndex2 real imag left right ≤ ((2 * bound : Nat) : Int) := by
  by_cases shorter : real.degreeCount ≤ bound
  · apply index_bounds_of_ranges real imag left right 0 (2 * bound)
    · refine ⟨Nat.zero_le _, ?_⟩
      exact ((endpointVariation2_le_twice_count imag real left).trans
        (Nat.mul_le_mul_left 2 shorter)).trans_eq (Nat.zero_add _).symm
    · refine ⟨Nat.zero_le _, ?_⟩
      exact ((endpointVariation2_le_twice_count imag real right).trans
        (Nat.mul_le_mul_left 2 shorter)).trans_eq (Nat.zero_add _).symm
  · have realExact : real.degreeCount = bound + 1 := by omega0
    have counts : imag.degreeCount ≤ real.degreeCount := imagCount.trans_eq realExact.symm
    have realFalse : real.isZero = false := by
      by_cases zero : real.isZero = true
      · have empty := DensePolynomial.degreeCount_eq_zero_of_isZero zero
        omega0
      · exact Decide.bool_eq_false_of_not_eq_true real.isZero zero
    let next := -(DensePolynomial.divMod imag real).remainder
    let coefficient := (DensePolynomial.divMod imag real).quotient.eval 0
    have step (point : Fraction.Rational) : imag.eval point + next.eval point = coefficient * real.eval point :=
      DensePolynomial.divMod_constant_step_eval imag real counts point
    have firstStep : Basic.Sturm.signedRemainderChain imag real =
        imag :: Basic.Sturm.signedRemainderChain real next :=
      SignedRemainder.Basic.signedRemainderChain_step_of_second_nonzero imag real realFalse
    by_cases nextZero : next.isZero = true
    · have terminalChain : Basic.Sturm.signedRemainderChain real next = [real] := by
        change Basic.Sturm.signedRemainderChainWF real next = [real]
        rewrite [Basic.Sturm.signedRemainderChainWF_eq, ite_eq_left nextZero]
        rfl
      have chainRead : Basic.Sturm.signedRemainderChain imag real = [imag, real] :=
        firstStep.trans (congrArg (List.cons imag) terminalChain)
      have endpointRead (point : Fraction.Rational) (pair : real.eval point ≠ 0 ∨ imag.eval point ≠ 0) :
          Variation.Sturm.endpointVariation2
            (Basic.Sturm.signedRemainderChain imag real) point =
              Sign.Jump.signJump coefficient 1 := by
        have nextRead : next.eval point = 0 := DensePolynomial.eval_eq_zero_of_isZero nextZero point
        have numerator : imag.eval point = coefficient * real.eval point :=
          (show imag.eval point = imag.eval point + next.eval point by rewrite [nextRead]; ring1).trans (step point)
        have denominator : real.eval point ≠ 0 := by
          intro zero
          have imagZero : imag.eval point = 0 :=
            numerator.trans (show coefficient * real.eval point = 0 by rewrite [zero]; ring1)
          exact pair.elim (fun nonzero => nonzero zero) (fun nonzero => nonzero imagZero)
        rewrite [Variation.Sturm.endpointVariation2_readback, chainRead]
        change Sign.Jump.signJump (imag.eval point) (real.eval point) + 0 = _
        rewrite [Nat.add_zero, numerator]
        exact Sign.Jump.signJump_mul_right_of_ne_zero coefficient denominator
      apply index_bounds_of_ranges real imag left right
        (Sign.Jump.signJump coefficient 1) (2 * bound)
      · rewrite [endpointRead left leftPair]
        exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
      · rewrite [endpointRead right rightPair]
        exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
    · have nextFalse := Decide.bool_eq_false_of_not_eq_true next.isZero nextZero
      let afterNext := -(DensePolynomial.divMod real next).remainder
      have secondStep : Basic.Sturm.signedRemainderChain real next =
          real :: Basic.Sturm.signedRemainderChain next afterNext :=
        SignedRemainder.Basic.signedRemainderChain_step_of_second_nonzero real next nextFalse
      obtain ⟨remaining, remainingRead⟩ := SignedRemainder.Basic.signedRemainderChain_eq_cons next afterNext
      have suffixRead : Basic.Sturm.signedRemainderChain real next = real :: next :: remaining :=
        secondStep.trans (congrArg (List.cons real) remainingRead)
      have chainRead : Basic.Sturm.signedRemainderChain imag real =
          imag :: real :: next :: remaining := firstStep.trans (congrArg (List.cons imag) suffixRead)
      have chainCount := SignedRemainder.Basic.signedRemainderChain_length_le real next
      have lengthRead := congrArg List.length suffixRead
      change (Basic.Sturm.signedRemainderChain real next).length =
        remaining.length + 1 + 1 at lengthRead
      rewrite [lengthRead] at chainCount
      have nextCount : next.degreeCount < real.degreeCount :=
        (DensePolynomial.degreeCount_neg (DensePolynomial.divMod imag real).remainder).trans_lt
          (DensePolynomial.divMod_remainder_degreeCount_lt imag real realFalse)
      have suffixCount : remaining.length + 1 ≤ bound := by omega0
      let lower : Nat := if coefficient < 0 then 2 else 0
      have ranges (point : Fraction.Rational) (pair : real.eval point ≠ 0 ∨ imag.eval point ≠ 0) :
          lower ≤ Variation.Sturm.endpointVariation2
            (Basic.Sturm.signedRemainderChain imag real) point ∧
          Variation.Sturm.endpointVariation2
            (Basic.Sturm.signedRemainderChain imag real) point ≤ lower + 2 * bound := by
        have scalar := Sign.Variation.variation2_step_bounds
          (remaining.map fun polynomial => polynomial.eval point) (step point) pair.symm
        rewrite [Purelib.Data.List.Map.length_map] at scalar
        have endpointRead : Variation.Sturm.endpointVariation2
            (Basic.Sturm.signedRemainderChain imag real) point =
              Sign.Variation.variation2
                (imag.eval point :: real.eval point :: next.eval point ::
                  remaining.map fun polynomial => polynomial.eval point) := by
          rewrite [Variation.Sturm.endpointVariation2_readback, chainRead]
          rfl
        rewrite [endpointRead]
        exact ⟨scalar.1, scalar.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 suffixCount) lower)⟩
      exact index_bounds_of_ranges real imag left right lower (2 * bound)
        (ranges left leftPair) (ranges right rightPair)

end Purelib.Polynomial.Dense.Rational.CauchyIndex.Bounds

namespace Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge

/-- The actual polynomial edge uses the real part's same coefficient-count envelope in its original orientation. -/
theorem doubledWinding_bounds (edge : PolynomialEdge) :
    -((2 * edge.realPart.degreeCount : Nat) : Int) ≤ edge.doubledWinding ∧
      edge.doubledWinding ≤ ((2 * edge.realPart.degreeCount : Nat) : Int) :=
  Purelib.Polynomial.Dense.Rational.CauchyIndex.Bounds.cauchyIndex2_bounds
    edge.realPart edge.imagPart edge.start edge.stop

end Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge

end
