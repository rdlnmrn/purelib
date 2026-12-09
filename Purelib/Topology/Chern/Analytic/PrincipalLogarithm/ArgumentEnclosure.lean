module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Argument
public import Purelib.Approximation.Gaussian.Equivalence.Observation.Imaginary
import Purelib.Data.Nat.Order
public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Product
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reading
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.SlopeBounds
import Purelib.Approximation.Gaussian.Pi.Polygon
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.NumberTheory.Dirichlet.ComplexLog.Positive
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Certified imaginary intervals and geometric/inverse-stage product bounds for finite principal arguments. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Equivalence.Observation (Imaginary)
open Name.Coherent (CoherentNamed)
open Logarithm.Chart.Anchored (AnchoredChart)
open Logarithm.Real.Progressive.Positive.Coherent renaming exact -> realLog
open Purelib.Data.Gaussian
open Basic (Canonical)
open Constants (imaginaryUnit half)
open RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Geometric.QuarterRadius
open Enclosure (Ball)

private abbrev allowance (n : Nat) : Rational := (1 / 2 : Rational) ^ n

private theorem allowance_nonneg (n : Nat) : 0 ≤ allowance n := Arithmetic.pow_nonneg_direct (by decide) n

private def slopeInterval (t : Rational) (bounded : t ^ 2 ≤ 1) (n : Nat) :
    Imaginary (unitSlope t bounded) (Logarithm.Chart.Slope.sample t n).im (6 * allowance n) := by
  let ball := AnchoredChart.slopeBall t n (Ball.point 0)
  let saved := AnchoredChart.atSlopeReading (by decide : (1 : Canonical) ≠ 0) (CoherentNamed.Coherence.exact 0)
    Exponential.Progressive.Range.Exact.automaticExp_zero t bounded n (Ball.point 0) () (by
      intro x hx
      change x = 0 at hx
      exact hx ▸ Ball.contains_point 0)
  apply Imaginary.ofState _ saved.val
  intro p hp
  have center := Logarithm.Chart.Slope.sample_eq_center t n
  have inside : Norm.Basic.normSq (p - ball.center) ≤ ball.radiusSq := saved.property hp
  have radius : ball.radiusSq ≤ (6 * allowance n) ^ 2 := by
    change 2 * (5 * (1 / 4 : Rational) ^ n + 2 * (5 * (1 / 4 : Rational) ^ n + 0)) ≤ _
    rw [← Dyadic.half_pow_sq]
    exact (show 2 * (5 * allowance n ^ 2 + 2 * (5 * allowance n ^ 2 + 0)) = 30 * allowance n ^ 2 by
      ring1).trans_le ((Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (30 : Rational) ≤ 36)
        (Arithmetic.sq_nonneg_direct (allowance n))).trans_eq (by ring1))
  rw [← center]
  exact Arithmetic.le_of_sq_le_sq_direct (Arithmetic.mul_nonneg_direct (by decide) (allowance_nonneg n))
    ((Bounds.Abs.abs_sq_direct _).trans_le ((Norm.Coordinates.im_sub_sq_le_basic_normSq p ball.center).trans
      (inside.trans radius)))

private theorem polygon_close {n k : Nat} (later : Nat.max 3 n ≤ k) :
    Fraction.abs ((Pi.Polygon.sample k).re - polygonPi n) ≤ 2 * allowance n := by
  let stage := Nat.max 3 n
  have close := Pi.Polygon.approximation.later_close later
  have smaller := quarterRadius_antitone (by decide : (0 : Rational) ≤ 4) (Purelib.Data.Nat.Order.le_max_right 3 n)
  have square : quarterRadius 4 n = (2 * allowance n) ^ 2 := by
    rw [quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq]
    ring1
  exact Arithmetic.le_of_sq_le_sq_direct (Arithmetic.mul_nonneg_direct (by decide) (allowance_nonneg n))
    ((Bounds.Abs.abs_sq_direct _).trans_le ((Norm.Coordinates.re_sub_sq_le_basic_normSq
      (Pi.Polygon.sample k) (Pi.Polygon.sample stage)).trans (close.trans (smaller.trans_eq square))))

private def halfInterval (n : Nat) : Imaginary AxisAngle.half.phase (polygonPi n) (2 * allowance n) := by
  apply Imaginary.ofState _ ((), Nat.max 3 n)
  rintro _ ⟨i, p, hi, ⟨k, later, sample⟩, rfl⟩
  change i = imaginaryUnit at hi
  change p = Pi.Polygon.sample k at sample
  rw [hi, sample]
  have coord (v : Canonical) : (imaginaryUnit * v).im = v.re := by change 0 * v.im + 1 * v.re = _; ring1
  rw [coord]
  exact polygon_close later

private def quarterInterval (n : Nat) : Imaginary AxisAngle.quarter.phase (polygonPi n / 2) (allowance n) := by
  apply Imaginary.ofState _ ((), (), Nat.max 3 n)
  rintro _ ⟨i, _, hi, ⟨f, p, hf, ⟨k, later, sample⟩, rfl⟩, rfl⟩
  change i = imaginaryUnit at hi
  change f = half at hf
  change p = Pi.Polygon.sample k at sample
  rw [hi, hf, sample]
  have coord (v : Canonical) : (imaginaryUnit * (half * v)).im = v.re / 2 := by
    change 0 * ((1 / 2) * v.im + 0 * v.re) + 1 * ((1 / 2) * v.re - 0 * v.im) = v.re / 2
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [coord]
  have gap (x y : Rational) : x / 2 - y / 2 = (x - y) * (1 / 2) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [gap, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative (by decide : (0 : Rational) ≤ 1 / 2)]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (polygon_close later)
    (by decide : (0 : Rational) ≤ 1 / 2)).trans_eq (by
      calc (2 * allowance n) * (1 / 2) = (2 * (1 / 2 : Rational)) * allowance n := by ring1
        _ = 1 * allowance n := by rw [show (2 : Rational) * (1 / 2) = 1 by decide]
        _ = allowance n := by ring1)

private theorem diagonal_error (n : Nat) :
    Fraction.abs ((Logarithm.Chart.Slope.sample 1 n).im - polygonPi n / 4) ≤ (13 / 2) * allowance n := by
  let s := (Logarithm.Chart.Slope.sample 1 n).im
  have cmp := ((quarterInterval n).add (slopeInterval (-1) (by decide) n)).compare
    (slopeInterval 1 (by decide) n) diagonalSlope
  rw [Logarithm.Chart.Slope.sample_neg] at cmp
  change Fraction.abs (polygonPi n / 2 + -s - s) ≤ _ at cmp
  have factor (p x : Rational) : p / 2 + -x - x = -((x - p / 4) * 2) := by
    have half : p / 2 = p / 4 + p / 4 := by
      rw [show p / 4 = (p / 2) / 2 by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        rw [show (4 : Rational)⁻¹ = (2 : Rational)⁻¹ * (2 : Rational)⁻¹ by decide]
        ring1]
      exact (Fraction.Field.two_halves _).symm
    rw [half]
    ring1
  rw [factor, Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (by decide : (0 : Rational) ≤ 2)] at cmp
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) _ (by decide)
  exact cmp.trans_eq (by
    calc allowance n + 6 * allowance n + 6 * allowance n = 13 * allowance n := by ring1
      _ = ((13 / 2 : Rational) * 2) * allowance n := by rw [show (13 / 2 : Rational) * 2 = 13 by decide]
      _ = (13 / 2) * allowance n * 2 := by ring1)

private def octantInterval (t : Rational) (bounded : t ^ 2 ≤ 1) (n : Nat) :
    Imaginary (unitSlope t bounded) (slopeAngle t n) ((25 / 2) * allowance n) := by
  let original := slopeInterval t bounded n
  have gap : Fraction.abs ((Logarithm.Chart.Slope.sample t n).im - slopeAngle t n) ≤ (13 / 2) * allowance n := by
    by_cases pos : t = 1
    · rw [pos, slopeAngle, ite_eq_left rfl]
      exact diagonal_error n
    by_cases neg : t = -1
    · rw [neg, slopeAngle_neg, Logarithm.Chart.Slope.sample_neg, slopeAngle, ite_eq_left rfl]
      change Fraction.abs (-(Logarithm.Chart.Slope.sample 1 n).im - -(polygonPi n / 4)) ≤ _
      rw [show -(Logarithm.Chart.Slope.sample 1 n).im - -(polygonPi n / 4) =
        -((Logarithm.Chart.Slope.sample 1 n).im - polygonPi n / 4) by ring1, Bounds.Abs.abs_neg_direct]
      exact diagonal_error n
    rw [slopeAngle, ite_eq_right pos, ite_eq_right neg,
      show (Logarithm.Chart.Slope.sample t n).im - (Logarithm.Chart.Slope.sample t n).im = 0 by ring1]
    exact (show Fraction.abs 0 = 0 by decide).trans_le (Arithmetic.mul_nonneg_direct (by decide) (allowance_nonneg n))
  have h25 : (25 / 2 : Rational) * allowance n = 6 * allowance n + (13 / 2) * allowance n := by
    rw [show (25 / 2 : Rational) = 6 + 13 / 2 by decide +kernel]; ring1
  rw [h25]
  exact original.recenter gap

private def phaseInterval (axis : AxisAngle) (n : Nat) :
    Imaginary axis.phase (axis.phaseSample n) (2 * allowance n) := by
  have widen {x : CoherentNamed} {a : Rational} (h : Imaginary x a (allowance n)) :
      Imaginary x a (2 * allowance n) :=
    ⟨h.model, h.equivalent, h.state, fun hp =>
      (h.inside hp).trans ((show allowance n = 1 * allowance n by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 2) (allowance_nonneg n)))⟩
  cases axis with
  | half => exact halfInterval n
  | quarter => exact widen (quarterInterval n)
  | negHalf => exact (halfInterval n).neg
  | negQuarter => exact widen (quarterInterval n).neg
  | zero =>
    apply Imaginary.ofState _ ()
    intro p hp
    change p = 0 at hp
    rw [hp]
    exact (show Fraction.abs ((0 : Canonical).im - AxisAngle.zero.phaseSample n) = 0 by rfl).trans_le
      (Arithmetic.mul_nonneg_direct (by decide) (allowance_nonneg n))

/-- At every depth the native finite argument reads the principal chart within `29/2` geometric error units.

The real radial logarithm contributes zero imaginary allowance. The two local Cayley readings
and the signed polygon phase supply the remaining intervals. -/
def argumentInterval (z : Canonical) (nz : z ≠ 0) (n : Nat) :
    Imaginary (chart z nz).output (argument z n) ((29 / 2) * (1 / 2 : Rational) ^ n) := by
  let c := coordinates z nz
  let radial := realLog c.radius c.positive
  have real := Purelib.NumberTheory.Dirichlet.positiveLog_conj
    (CoherentNamed.Coherence.exact (realPoint c.radius)) (Name.PositiveReal.exact c.radius c.positive)
  let offset := (Imaginary.ofReal radial real.symm).add (phaseInterval c.axis n)
  let parts := (octantInterval c.slope c.bounded n).add offset
  have result := parts.transport c.slope_output
  have center : argument z n = slopeAngle c.slope n + (0 + c.axis.phaseSample n) := by
    rw [argument_at nz]
    ring1
  have h29 : (29 / 2 : Rational) * (1 / 2 : Rational) ^ n = (25 / 2) * allowance n + (0 + 2 * allowance n) := by
    rw [show (29 / 2 : Rational) = 25 / 2 + 2 by decide +kernel]; ring1
  rw [center, h29]
  exact result

/-- The two half-turn phases give a four-unit imaginary interval for one full polygon turn. -/
def fullTurnInterval (n : Nat) : Imaginary fullTurn (2 * polygonPi n) (4 * (1 / 2 : Rational) ^ n) := by
  rw [show 2 * polygonPi n = polygonPi n + polygonPi n by ring1,
    show 4 * (1 / 2 : Rational) ^ n = 2 * allowance n + 2 * allowance n by ring1]
  exact (halfInterval n).add (halfInterval n)

private def sheetInterval (u v : Canonical) (n : Nat) {a : Rational} {x : CoherentNamed}
    (h : Imaginary x a ((29 / 2) * allowance n)) :
    Imaginary (sheetOutput (RayCocycle.rayCocycle u v) x)
      (a + 2 * polygonPi n * ((RayCocycle.rayCocycle u v : Int) : Rational))
      ((37 / 2) * allowance n) := by
  have turn := fullTurnInterval n
  have h37 : (37 / 2 : Rational) * allowance n = (29 / 2) * allowance n + 4 * allowance n := by
    rw [show (37 / 2 : Rational) = 29 / 2 + 4 by decide +kernel]; ring1
  by_cases zero : RayCocycle.rayCocycle u v = 0
  · rw [zero, sheetOutput, ite_eq_right (by decide), ite_eq_right (by decide),
      show ((0 : Int) : Rational) = 0 by decide, show a + 2 * polygonPi n * 0 = a by ring1]
    refine ⟨h.model, h.equivalent, h.state, fun hp => (h.inside hp).trans ?_⟩
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (29 / 2 : Rational) ≤ 37 / 2)
      (allowance_nonneg n)
  by_cases plus : RayCocycle.rayCocycle u v = 1
  · rw [plus, sheetOutput, ite_eq_left rfl, show ((1 : Int) : Rational) = 1 by decide,
      Fraction.Field.mul_one_direct, h37]
    exact h.add turn
  · have minus := ((RayCocycle.rayCocycle_values u v).resolve_left zero).resolve_left plus
    rw [minus, sheetOutput, ite_eq_right (by decide), ite_eq_left rfl, show ((-1 : Int) : Rational) = -1 by decide,
      show a + 2 * polygonPi n * -1 = a + -(2 * polygonPi n) by ring1, h37]
    exact h.add turn.neg

private theorem two_mul_le_two_pow : ∀ k : Nat, 1 ≤ k → 2 * k ≤ 2 ^ k
  | 0, h => nomatch h
  | 1, _ => Nat.le_refl 2
  | k + 2, _ => by
    have ih := two_mul_le_two_pow (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have h2 : 2 ≤ 2 ^ (k + 1) := (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le k))).trans ih
    calc
      2 * (k + 2) = 2 * (k + 1) + 2 := Nat.mul_succ 2 (k + 1)
      _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_le_add ih h2
      _ = 2 ^ (k + 1) * 2 := (Nat.mul_two _).symm
      _ = 2 ^ (k + 2) := (Nat.pow_succ 2 (k + 1)).symm

private theorem natCast_two_pow : ∀ k : Nat, ((2 ^ k : Nat) : Rational) = (2 : Rational) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Fraction.Cast.natCast_mul_direct, natCast_two_pow k, pow_succ]
    rfl

/-- Sharp dyadic decay helper: `n * (1 / 2) ^ n ≤ 1 / 2` for every natural `n`. -/
theorem nat_mul_half_pow_le_half (n : Nat) : (n : Rational) * (1 / 2 : Rational) ^ n ≤ 1 / 2 := by
  cases n with
  | zero =>
    change (0 : Rational) * (1 / 2 : Rational) ^ 0 ≤ 1 / 2
    decide
  | succ m =>
    have hNat : 2 * (m + 1) ≤ 2 ^ (m + 1) := two_mul_le_two_pow (m + 1) (Nat.succ_pos m)
    have hRat : (2 : Rational) * ((m + 1 : Nat) : Rational) ≤ (2 : Rational) ^ (m + 1) := by
      have hCast := Fraction.Cast.Order.natCast_le_direct hNat
      rw [Fraction.Cast.natCast_mul_direct, natCast_two_pow] at hCast
      exact hCast
    have hPowPos : (0 : Rational) < (2 : Rational) ^ (m + 1) :=
      Arithmetic.pow_pos_direct (by decide) (m + 1)
    have hHalfPow : (1 / 2 : Rational) ^ (m + 1) * (2 : Rational) ^ (m + 1) = 1 := by
      rw [← Fraction.Field.mul_pow_direct, show (1 / 2 : Rational) * 2 = 1 by decide]
      exact one_pow (m + 1)
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := (2 : Rational) ^ (m + 1)) _ hPowPos
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := (2 : Rational)) _ (by decide)
    calc
      ((m + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ (m + 1) * (2 : Rational) ^ (m + 1) * 2
          = 2 * ((m + 1 : Nat) : Rational) * ((1 / 2 : Rational) ^ (m + 1) * (2 : Rational) ^ (m + 1)) := by ring1
      _ = 2 * ((m + 1 : Nat) : Rational) := by rw [hHalfPow]; ring1
      _ ≤ (2 : Rational) ^ (m + 1) := hRat
      _ = ((1 / 2 : Rational) * 2) * (2 : Rational) ^ (m + 1) := by
          rw [show (1 / 2 : Rational) * 2 = 1 by decide]; ring1
      _ = (1 / 2 : Rational) * (2 : Rational) ^ (m + 1) * 2 := by ring1

/-- Multiplication of arbitrary nonzero Gaussian rationals has a uniform geometric finite-angle error
of `(95 / 2) * (1 / 2) ^ n`.

The ray cocycle supplies the exact signed full turn. The three angles use a common finite depth. -/
theorem argument_mul_geometric {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) (n : Nat) :
    Fraction.abs (argument (u * v) n -
      (argument u n + argument v n - 2 * polygonPi n * ((RayCocycle.rayCocycle u v : Int) : Rational))) ≤
      (95 / 2) * (1 / 2 : Rational) ^ n := by
  let a := argument u n + argument v n
  let b := argument (u * v) n
  let c := 2 * polygonPi n * ((RayCocycle.rayCocycle u v : Int) : Rational)
  let left := (argumentInterval u hu n).add (argumentInterval v hv n)
  let right := sheetInterval u v n (argumentInterval (u * v) (Canonical.mul_ne_zero hu hv) n)
  have cmp := left.compare right (multiplication hu hv).equivalent
  change Fraction.abs (b - (a - c)) ≤ (95 / 2) * allowance n
  rw [show b - (a - c) = -(a - (b + c)) by ring1, Bounds.Abs.abs_neg_direct]
  exact cmp.trans_eq (by
    calc ((29 / 2 : Rational) * allowance n + (29 / 2) * allowance n) + (37 / 2) * allowance n
        = ((29 / 2 : Rational) + 29 / 2 + 37 / 2) * allowance n := by ring1
      _ = (95 / 2) * allowance n := by rw [show (29 / 2 : Rational) + 29 / 2 + 37 / 2 = 95 / 2 by decide +kernel])

/-- The geometric product estimate supplies a uniform inverse-stage rate `(95 / 4) / n` for every nonzero pair. -/
theorem argument_mul_rate {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) {n : Nat} (hn : 0 < n) :
    Fraction.abs (argument (u * v) n -
      (argument u n + argument v n - 2 * polygonPi n * ((RayCocycle.rayCocycle u v : Int) : Rational))) ≤
      (95 / 4) / (n : Rational) := by
  apply (argument_mul_geometric hu hv n).trans
  have pos := Fraction.Cast.Order.natCast_pos_direct hn
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := (n : Rational)) _ pos
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ pos.ne']
  exact (show (95 / 2 : Rational) * (1 / 2 : Rational) ^ n * (n : Rational) =
      (95 / 2) * ((n : Rational) * (1 / 2 : Rational) ^ n) by ring1).trans_le
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (nat_mul_half_pow_le_half n)
      (by decide +kernel : (0 : Rational) ≤ 95 / 2)).trans_eq (by decide +kernel))

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
