module

public import Purelib.Polynomial.Winding.Polygon.Power.Bounds
import Purelib.Polynomial.Winding.Polygon.Product.Constant
import Purelib.Polynomial.Winding.Polygon.Phase
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Order
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Endpoint chords of bounded positive-power words

The original nonvanishing word closes along the reverse of its actual
endpoint chord. Its finite phase gives an integral multiple of four for
the coordinate-index difference. Open power and constant-product formulas
retain, then cancel, their identical endpoint corrections. The actual
powered-chain and powered-chord bounds force the resulting turn count to zero.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Power

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Gaussian.Constants (gaussianConstant)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate (coordinatePositivePower)

/-- The original word and reverse endpoint chord have coordinate difference four times their finite phase turns.

Both clearances come from their supplied positive coordinate floors. The
closed word retains every original occurrence and adds exactly the actual
reverse chord, without assuming a phase or winding certificate.
-/
private theorem coordinate_difference_four_times (base : Canonical) (vertices : List Canonical)
    (wordFloor : Fraction.Rational) (wordPositive : 0 < wordFloor)
    (wordLower : ∀ edge, List.Mem edge (Polygon.Chain.edges base vertices) →
      ∀ time, 0 ≤ time ∧ time ≤ 1 →
        wordFloor ≤ normSq (Affine.line edge.1 (edge.2 - edge.1) time))
    (chordFloor : Fraction.Rational) (chordPositive : 0 < chordFloor)
    (chordLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      chordFloor ≤ normSq (Affine.line base (Polygon.Chain.terminal base vertices - base) time)) :
    ∃ turns : Int,
      Basic.chainRaw coordinatePolynomial base vertices -
          (Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding =
        4 * turns := by
  let original : Phase.ChainPhaseFormula coordinatePolynomial base vertices :=
    Phase.ChainPhaseFormula.ofEdges coordinatePolynomial base vertices
      (fun edge member => edgePowerClearance wordFloor wordPositive edge (wordLower edge member) 0)
  have reverseLower (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      chordFloor ≤ normSq
        (Affine.line (Polygon.Chain.terminal base vertices) (base - Polygon.Chain.terminal base vertices) time) := by
    have reverseInside : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
      ⟨Fraction.Order.Arithmetic.sub_nonneg_direct inside.2,
        (Fraction.Order.Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)⟩
    exact (chordLower (1 - time) reverseInside).trans_eq
      (congrArg normSq (Affine.Segment.line_reverse (Polygon.Chain.terminal base vertices) base time))
  let closing : Phase.ChainPhaseFormula coordinatePolynomial (Polygon.Chain.terminal base vertices) [base] :=
    Phase.ChainPhaseFormula.consOfClearance
      (edgePowerClearance chordFloor chordPositive (Polygon.Chain.terminal base vertices, base) reverseLower 0)
      (Phase.ChainPhaseFormula.nil coordinatePolynomial base)
  let closed := original.append closing
  have closedRead := closed.raw_eq
  rewrite [Polygon.Chain.terminal_append_singleton, Basic.chainRaw_append] at closedRead
  change Basic.chainRaw coordinatePolynomial base vertices +
      ((Segment.segment coordinatePolynomial (Polygon.Chain.terminal base vertices) base).doubledWinding + 0) =
    Phase.vertexQuarterPhase coordinatePolynomial base - Phase.vertexQuarterPhase coordinatePolynomial base +
      4 * closed.turns at closedRead
  rewrite [Basic.segmentRaw_reverse] at closedRead
  refine ⟨closed.turns, ?_⟩
  calc
    Basic.chainRaw coordinatePolynomial base vertices -
        (Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding =
      Basic.chainRaw coordinatePolynomial base vertices +
        (-(Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding + 0) :=
          by ring1
    _ = Phase.vertexQuarterPhase coordinatePolynomial base - Phase.vertexQuarterPhase coordinatePolynomial base +
        4 * closed.turns := closedRead
    _ = 4 * closed.turns := by ring1

/-- The actual left constant-power word and chord differ by the same power times their coordinate difference.

The original open power formulas and actual left constant-product formulas
are applied separately to the two retained words. Their start and terminal
power corrections and right-factor product corrections are identical and cancel.
-/
private theorem constant_power_difference (factor : Canonical) (factorNonzero : factor ≠ 0)
    (base : Canonical) (vertices : List Canonical)
    (wordFloor : Fraction.Rational) (wordPositive : 0 < wordFloor)
    (wordLower : ∀ edge, List.Mem edge (Polygon.Chain.edges base vertices) →
      ∀ time, 0 ≤ time ∧ time ≤ 1 →
        wordFloor ≤ normSq (Affine.line edge.1 (edge.2 - edge.1) time))
    (chordFloor : Fraction.Rational) (chordPositive : 0 < chordFloor)
    (chordLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      chordFloor ≤ normSq (Affine.line base (Polygon.Chain.terminal base vertices - base) time))
    (exponent : Nat) :
    Basic.chainRaw (gaussianConstant factor * coordinatePositivePower exponent) base vertices -
        (Segment.segment (gaussianConstant factor * coordinatePositivePower exponent)
          base (Polygon.Chain.terminal base vertices)).doubledWinding =
      ((exponent + 1 : Nat) : Int) *
        (Basic.chainRaw coordinatePolynomial base vertices -
          (Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding) := by
  have chordEdges (edge : Canonical × Canonical)
      (member : List.Mem edge (Polygon.Chain.edges base [Polygon.Chain.terminal base vertices])) :
      ∀ time, 0 ≤ time ∧ time ≤ 1 → chordFloor ≤ normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
    change List.Mem edge [(base, Polygon.Chain.terminal base vertices)] at member
    have same := Membership.mem_singleton.mp member
    cases same
    exact chordLower
  have wordProduct := Product.chainRaw_constant_mul (coordinatePositivePower exponent) factor factorNonzero
    base vertices (fun edge member => edgePowerClearance wordFloor wordPositive edge (wordLower edge member) exponent)
  have chordProduct := Product.chainRaw_constant_mul (coordinatePositivePower exponent) factor factorNonzero
    base [Polygon.Chain.terminal base vertices]
      (fun edge member => edgePowerClearance chordFloor chordPositive edge (chordEdges edge member) exponent)
  have wordPower := chainRaw_coordinatePositivePower base vertices wordFloor wordPositive wordLower exponent
  have chordPower := chainRaw_coordinatePositivePower base [Polygon.Chain.terminal base vertices]
    chordFloor chordPositive chordEdges exponent
  simp only [-eq_self, -iff_self, Basic.chainRaw, Polygon.Chain.terminal, Int.add_zero]
    at chordProduct chordPower
  rewrite [wordProduct, chordProduct, wordPower, chordPower]
  ring1

/-- Signed two and two-degree bounds exclude every nonzero integral multiple of four-degree.

The positive-degree factor preserves the bounds for turns at least one.
The turns at most minus one use the same owned integer multiplication law;
each case contradicts the strict scalar gap at degree at least two.
-/
private theorem turns_eq_zero_of_scaled_bounds (degree word chord turns : Int)
    (degreeTwo : 2 ≤ degree) (wordLower : -2 ≤ word) (wordUpper : word ≤ 2)
    (chordLower : -(2 * degree) ≤ chord) (chordUpper : chord ≤ 2 * degree)
    (difference : word - chord = (4 * degree) * turns) : turns = 0 := by
  have nonnegative : 0 ≤ 4 * degree := by omega0
  by_cases zero : turns = 0
  · exact zero
  · by_cases positive : 1 ≤ turns
    · have scaled := Int.Order.mul_le_mul_of_nonneg_left positive nonnegative
      have lower : 4 * degree ≤ word - chord :=
        (show 4 * degree = (4 * degree) * 1 by ring1).trans_le (scaled.trans_eq difference.symm)
      omega0
    · have negative : turns ≤ -1 := by omega0
      have scaled := Int.Order.mul_le_mul_of_nonneg_left negative nonnegative
      have upper : word - chord ≤ -(4 * degree) :=
        difference.trans_le (scaled.trans_eq (by ring1))
      omega0

/-- A degree-at-least-two word with bounded actual scaled power index agrees with its actual coordinate endpoint chord.

The original word and its original endpoint chord have their own positive
coordinate floors. A nonzero left constant times the actual positive-power
polynomial has word index between minus two and two. Finite phase and the
sharp powered-chord bound force coordinate endpoint-chord agreement, with
no supplied phase, winding, closure or homotopy certificate.
-/
theorem chainRaw_eq_endpoint_chord_of_constant_power_bounds
    (power : Nat) (powerTwo : 2 ≤ power) (factor : Canonical) (factorNonzero : factor ≠ 0)
    (base : Canonical) (vertices : List Canonical)
    (wordFloor : Fraction.Rational) (wordPositive : 0 < wordFloor)
    (wordLower : ∀ edge, List.Mem edge (Polygon.Chain.edges base vertices) →
      ∀ time, 0 ≤ time ∧ time ≤ 1 →
        wordFloor ≤ normSq (Affine.line edge.1 (edge.2 - edge.1) time))
    (chordFloor : Fraction.Rational) (chordPositive : 0 < chordFloor)
    (chordLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      chordFloor ≤ normSq (Affine.line base (Polygon.Chain.terminal base vertices - base) time))
    (bounded : (-2 : Int) ≤
        Basic.chainRaw (gaussianConstant factor * coordinatePositivePower (power - 1)) base vertices ∧
      Basic.chainRaw (gaussianConstant factor * coordinatePositivePower (power - 1)) base vertices ≤ 2) :
    Basic.chainRaw coordinatePolynomial base vertices =
      (Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding := by
  have powerPositive : 0 < power := Nat.lt_of_lt_of_le (by decide : 0 < 2) powerTwo
  have degreeRead : power - 1 + 1 = power := Nat.Subtraction.sub_add_cancel powerPositive
  obtain ⟨turns, coordinateRead⟩ := coordinate_difference_four_times base vertices
    wordFloor wordPositive wordLower chordFloor chordPositive chordLower
  have poweredRead := constant_power_difference factor factorNonzero base vertices
    wordFloor wordPositive wordLower chordFloor chordPositive chordLower (power - 1)
  rewrite [degreeRead] at poweredRead
  have scaledTurns :
      Basic.chainRaw (gaussianConstant factor * coordinatePositivePower (power - 1)) base vertices -
          (Segment.segment (gaussianConstant factor * coordinatePositivePower (power - 1))
            base (Polygon.Chain.terminal base vertices)).doubledWinding =
        (4 * (power : Int)) * turns :=
    poweredRead.trans ((congrArg (fun value : Int => (power : Int) * value) coordinateRead).trans (by ring1))
  have chordBounds := segment_constant_power_doubledWinding_bounds factor factorNonzero power powerPositive
    base (Polygon.Chain.terminal base vertices) chordFloor chordPositive chordLower
  have doubleRead : ((2 * power : Nat) : Int) = 2 * (power : Int) := Int.natCast_mul 2 power
  have chordLowerIndex := Eq.mp (congrArg (fun bound : Int => -bound ≤
    (Segment.segment (gaussianConstant factor * coordinatePositivePower (power - 1))
      base (Polygon.Chain.terminal base vertices)).doubledWinding) doubleRead) chordBounds.1
  have chordUpperIndex := Eq.mp (congrArg (fun bound : Int =>
    (Segment.segment (gaussianConstant factor * coordinatePositivePower (power - 1))
      base (Polygon.Chain.terminal base vertices)).doubledWinding ≤ bound) doubleRead) chordBounds.2
  have zero := turns_eq_zero_of_scaled_bounds (power : Int) _ _ turns
    (Int.Order.natCast_le_iff.mpr powerTwo) bounded.1 bounded.2 chordLowerIndex chordUpperIndex scaledTurns
  have zeroDifference : Basic.chainRaw coordinatePolynomial base vertices -
      (Segment.segment coordinatePolynomial base (Polygon.Chain.terminal base vertices)).doubledWinding = 0 :=
    coordinateRead.trans ((congrArg (fun value : Int => 4 * value) zero).trans (by rfl))
  exact Int.sub_eq_zero.mp zeroDifference

end Purelib.Polynomial.Winding.Polygon.Power

end
