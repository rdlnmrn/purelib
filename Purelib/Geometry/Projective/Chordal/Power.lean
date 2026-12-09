module

public import Purelib.Geometry.Projective.Chordal.Basic
public import Purelib.Geometry.Projective.Line.Power
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Tactic.Ring

/-! Optimal quadratic rational squared-chordal bounds for homogeneous powers on the full projective line. -/

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Projective.Line
open Purelib.Geometry.Projective.Line.Gaussian.Proj (HasNonzeroCoordinate)
open Purelib.Geometry.Projective.Line.Hermitian.Proj (weight cross weight_nonneg weight_pos)

namespace Purelib.Geometry.Projective.Chordal

/-- Recursive geometric factor `∑_{k < m} u^k v^{m - 1 - k}` satisfying `(u - v) * geomFactor u v m = u^m - v^m`. -/
private def geomFactor (u v : Canonical) : Nat → Canonical
  | 0 => 0
  | m + 1 => u * geomFactor u v m + v ^ m

private theorem mul_geomFactor (u v : Canonical) :
    ∀ m : Nat, (u - v) * geomFactor u v m = u ^ m - v ^ m
  | 0 => by change (u - v) * 0 = 1 - 1; ring1
  | m + 1 => by
    change (u - v) * (u * geomFactor u v m + v ^ m) = u ^ (m + 1) - v ^ (m + 1)
    rw [pow_succ, pow_succ]
    calc
      (u - v) * (u * geomFactor u v m + v ^ m) =
          u * ((u - v) * geomFactor u v m) + (u - v) * v ^ m := by ring1
      _ = u * (u ^ m - v ^ m) + (u - v) * v ^ m := by rw [mul_geomFactor u v m]
      _ = u ^ m * u - v ^ m * v := by ring1

/-- Recursive homogeneous scalar sum `∑_{k < m} a^k b^{m - 1 - k}`. -/
private def geomSum (a b : Rational) : Nat → Rational
  | 0 => 0
  | m + 1 => a * geomSum a b m + b ^ m

private theorem geomSum_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ m : Nat, 0 ≤ geomSum a b m
  | 0 => le_refl 0
  | m + 1 =>
    add_nonneg (Arithmetic.mul_nonneg_direct ha (geomSum_nonneg ha hb m))
      (Arithmetic.pow_nonneg_direct hb m)

/-- One-step Gaussian Cauchy–Schwarz inequality:
if `|u|² ≤ s * t` (`0 ≤ s, t`), then `|u + a * b|² ≤ (s + |a|²) * (t + |b|²)`. -/
private theorem normSq_add_mul_le {u a b : Canonical} {s t : Rational}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : normSq u ≤ s * t) :
    normSq (u + a * b) ≤ (s + normSq a) * (t + normSq b) := by
  let w := a * b
  let d := u.re * w.re + u.im * w.im
  let r := s * normSq b + t * normSq a
  have hr : 0 ≤ r :=
    add_nonneg (Arithmetic.mul_nonneg_direct hs (normSq_nonneg b))
      (Arithmetic.mul_nonneg_direct ht (normSq_nonneg a))
  have hsq : (2 * d) ^ 2 ≤ r ^ 2 := by
    have hD : d ^ 2 ≤ normSq u * normSq w := by
      have hDiff : 0 ≤ (u.re * w.im - u.im * w.re) ^ 2 := Arithmetic.sq_nonneg_direct _
      have hId : normSq u * normSq w - d ^ 2 = (u.re * w.im - u.im * w.re) ^ 2 := by
        dsimp only [d]; rw [normSq, normSq]; ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hId.symm ▸ hDiff)
    have hProd : normSq u * normSq w ≤ (s * normSq b) * (t * normSq a) := by
      have hw : normSq w = normSq a * normSq b := normSq_mul a b
      rw [hw]
      exact (Arithmetic.mul_le_mul_of_nonneg_right_direct hu
        (Arithmetic.mul_nonneg_direct (normSq_nonneg a) (normSq_nonneg b))).trans_eq (by ring1)
    have hAmGm : 4 * ((s * normSq b) * (t * normSq a)) ≤ r ^ 2 := by
      have hDiff : 0 ≤ (s * normSq b - t * normSq a) ^ 2 := Arithmetic.sq_nonneg_direct _
      have hId : r ^ 2 - 4 * ((s * normSq b) * (t * normSq a)) = (s * normSq b - t * normSq a) ^ 2 := by
        dsimp only [r]; ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hId.symm ▸ hDiff)
    calc
      (2 * d) ^ 2 = 4 * d ^ 2 := by ring1
      _ ≤ 4 * (normSq u * normSq w) := Arithmetic.mul_le_mul_of_nonneg_left_direct hD (by decide)
      _ ≤ 4 * ((s * normSq b) * (t * normSq a)) := Arithmetic.mul_le_mul_of_nonneg_left_direct hProd (by decide)
      _ ≤ r ^ 2 := hAmGm
  have h2d : 2 * d ≤ r := Arithmetic.le_of_sq_le_sq_direct hr hsq
  have hExpand : normSq (u + w) = normSq u + normSq w + 2 * d := by
    dsimp only [d]; rw [normSq, normSq, normSq, Canonical.add_re, Canonical.add_im]; ring1
  have hRhs : (s + normSq a) * (t + normSq b) = s * t + normSq a * normSq b + r := by
    dsimp only [r]; ring1
  change normSq (u + w) ≤ _
  rw [hExpand, hRhs, show normSq w = normSq a * normSq b from normSq_mul a b]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_right_direct hu (normSq a * normSq b)) h2d

/-- Cauchy–Schwarz bound for the cross-product geometric factor. -/
private theorem normSq_geomFactor_le (x y : GaussianLine) :
    ∀ m : Nat,
      normSq (geomFactor (x.p * y.q) (y.p * x.q) m) ≤
        geomSum (normSq x.p) (normSq x.q) m * geomSum (normSq y.q) (normSq y.p) m
  | 0 => by change normSq 0 ≤ 0 * 0; rw [Data.Gaussian.Norm.Basic.normSq_zero, mul_zero]
  | m + 1 => by
    change normSq ((x.p * y.q) * geomFactor (x.p * y.q) (y.p * x.q) m + (y.p * x.q) ^ m) ≤
      (normSq x.p * geomSum (normSq x.p) (normSq x.q) m + normSq x.q ^ m) *
      (normSq y.q * geomSum (normSq y.q) (normSq y.p) m + normSq y.p ^ m)
    rw [Data.Gaussian.Power.mul_pow, show y.p ^ m * x.q ^ m = x.q ^ m * y.p ^ m by ring1,
      ← Data.Gaussian.Power.normSq_pow, ← Data.Gaussian.Power.normSq_pow]
    have hs := Arithmetic.mul_nonneg_direct (normSq_nonneg x.p)
      (geomSum_nonneg (normSq_nonneg x.p) (normSq_nonneg x.q) m)
    have ht := Arithmetic.mul_nonneg_direct (normSq_nonneg y.q)
      (geomSum_nonneg (normSq_nonneg y.q) (normSq_nonneg y.p) m)
    apply normSq_add_mul_le hs ht
    rw [normSq_mul, normSq_mul]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (normSq_geomFactor_le x y m)
      (Arithmetic.mul_nonneg_direct (normSq_nonneg x.p) (normSq_nonneg y.q))).trans_eq (by ring1)

/-- Elementary AM-GM helper: `(m + 1) * a * b^m ≤ a^(m + 1) + m * b^(m + 1)` for `a, b ≥ 0`. -/
private theorem amgm_step {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ m : Nat, ((m + 1 : Nat) : Rational) * a * b ^ m ≤ a ^ (m + 1) + (m : Rational) * b ^ (m + 1)
  | 0 => (show ((1 : Nat) : Rational) * a * b ^ 0 = a ^ 1 + (0 : Rational) * b ^ 1 by ring1).le
  | m + 1 => by
    have hDiff : 0 ≤ (a - b) * (a ^ (m + 1) - b ^ (m + 1)) := by
      rcases le_total a b with h | h
      · have h1 := Arithmetic.sub_nonneg_direct h
        have h2 := Arithmetic.sub_nonneg_direct (Arithmetic.pow_le_pow_direct ha h (m + 1))
        exact (Arithmetic.mul_nonneg_direct h1 h2).trans_eq (by ring1)
      · have h1 := Arithmetic.sub_nonneg_direct h
        have h2 := Arithmetic.sub_nonneg_direct (Arithmetic.pow_le_pow_direct hb h (m + 1))
        exact Arithmetic.mul_nonneg_direct h1 h2
    have hInd := Arithmetic.mul_nonneg_direct hb (Arithmetic.sub_nonneg_direct (amgm_step ha hb m))
    have hTot := add_nonneg hInd hDiff
    apply Arithmetic.le_of_sub_nonneg_direct
    refine hTot.trans_eq ?_
    simp only [Nat.cast_succ]
    rw [pow_succ a (m + 1), pow_succ b (m + 1), pow_succ b m]
    ring1

/-- Chebyshev/AM-GM bound: `(a + b) * ∑_{k < m} a^k b^{m - 1 - k} ≤ m * (a^m + b^m)` for `a, b ≥ 0`. -/
private theorem weight_mul_geomSum_le {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ m : Nat, (a + b) * geomSum a b m ≤ (m : Rational) * (a ^ m + b ^ m)
  | 0 => (show (a + b) * geomSum a b 0 = (0 : Rational) * (a ^ 0 + b ^ 0) by
      change (a + b) * 0 = 0 * (a ^ 0 + b ^ 0); ring1).le
  | m + 1 => by
    change (a + b) * (a * geomSum a b m + b ^ m) ≤ ((m + 1 : Nat) : Rational) * (a ^ (m + 1) + b ^ (m + 1))
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct (weight_mul_geomSum_le ha hb m) ha
    have h2 := amgm_step ha hb m
    have hSum := Arithmetic.add_le_add_direct h1 h2
    refine (show (a + b) * (a * geomSum a b m + b ^ m) =
        a * ((a + b) * geomSum a b m) + ((m + 1 : Nat) : Rational) * a * b ^ m +
        (b ^ (m + 1) - (m : Rational) * a * b ^ m) by
      rw [Nat.cast_succ, pow_succ b m]; ring1).trans_le ?_
    have hStep := Arithmetic.add_le_add_right_direct hSum (b ^ (m + 1) - (m : Rational) * a * b ^ m)
    exact hStep.trans_eq (by rw [Nat.cast_succ, pow_succ a m, pow_succ b m]; ring1)

private theorem ratio_bound {a b u v k l : Rational} (hu : 0 < u) (hv : 0 < v) (hb : 0 ≤ b)
    (hn : a ≤ l * b) (hd : l * u ≤ k * v) : a / v ≤ k * (b / u) := by
  apply (Rat.Fraction.Order.Field.div_le_iff_pos hv).2
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := u) _ hu
  calc
    a * u ≤ (l * b) * u := Arithmetic.mul_le_mul_of_nonneg_right_direct hn hu.le
    _ = b * (l * u) := by ring1
    _ ≤ b * (k * v) := Arithmetic.mul_le_mul_of_nonneg_left_direct hd hb
    _ = k * ((b / u) * u) * v := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ hu.ne']; ring1
    _ = _ := by ring1

private theorem natCast_nonneg : ∀ n : Nat, (0 : Rational) ≤ (n : Rational)
  | 0 => le_rfl
  | n + 1 => by
    rw [Nat.cast_succ]
    exact add_nonneg (natCast_nonneg n) (by decide)

/-- Optimal quadratic squared-chordal sensitivity `m²` of the homogeneous power map `z ↦ z^m`. -/
@[expose] public def powerFactor (m : Nat) : Rational := (m : Rational) ^ 2

/-- Every homogeneous power has a nonnegative squared-chordal budget. -/
public theorem powerFactor_nonnegative (m : Nat) : 0 ≤ powerFactor m :=
  Arithmetic.sq_nonneg_direct (m : Rational)

/-- Coordinate powers satisfy the optimal quadratic global squared-chordal bound `m² * chordalSq x y`,
independent of the homogeneous representatives, in both affine charts and at infinity. -/
public theorem chordalSq_power_le {x y : GaussianLine} (hx : HasNonzeroCoordinate x) (hy : HasNonzeroCoordinate y)
    (m : Nat) : Basic.chordalSq (x.power m) (y.power m) ≤ powerFactor m * Basic.chordalSq x y := by
  let lx := geomSum (normSq x.p) (normSq x.q) m
  let ly := geomSum (normSq y.q) (normSq y.p) m
  have hlx : 0 ≤ lx := geomSum_nonneg (normSq_nonneg x.p) (normSq_nonneg x.q) m
  have hly : 0 ≤ ly := geomSum_nonneg (normSq_nonneg y.q) (normSq_nonneg y.p) m
  have hcross : normSq (cross (x.power m) (y.power m)) ≤ (lx * ly) * normSq (cross x y) := by
    change normSq (x.p ^ m * y.q ^ m - y.p ^ m * x.q ^ m) ≤ (lx * ly) * normSq (x.p * y.q - y.p * x.q)
    rw [← Data.Gaussian.Power.mul_pow, ← Data.Gaussian.Power.mul_pow, ← mul_geomFactor, normSq_mul]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (normSq_geomFactor_le x y m)
      (normSq_nonneg _)).trans_eq (by ring1)
  have hwx : weight x * lx ≤ (m : Rational) * weight (x.power m) := by
    change (normSq x.p + normSq x.q) * lx ≤ (m : Rational) * (normSq (x.p ^ m) + normSq (x.q ^ m))
    rw [Data.Gaussian.Power.normSq_pow, Data.Gaussian.Power.normSq_pow]
    exact weight_mul_geomSum_le (normSq_nonneg x.p) (normSq_nonneg x.q) m
  have hwy : weight y * ly ≤ (m : Rational) * weight (y.power m) := by
    change (normSq y.p + normSq y.q) * ly ≤ (m : Rational) * (normSq (y.p ^ m) + normSq (y.q ^ m))
    rw [Data.Gaussian.Power.normSq_pow, Data.Gaussian.Power.normSq_pow,
      _root_.add_comm (normSq y.p) (normSq y.q), _root_.add_comm (normSq y.p ^ m) (normSq y.q ^ m)]
    exact weight_mul_geomSum_le (normSq_nonneg y.q) (normSq_nonneg y.p) m
  have hd : (lx * ly) * (weight x * weight y) ≤ powerFactor m * (weight (x.power m) * weight (y.power m)) := by
    have hMul := Arithmetic.mul_le_mul_direct hwx hwy
      (Arithmetic.mul_nonneg_direct (weight_nonneg y) hly)
      (Arithmetic.mul_nonneg_direct (natCast_nonneg m) (weight_nonneg _))
    refine (show (lx * ly) * (weight x * weight y) = (weight x * lx) * (weight y * ly) by ring1).trans_le ?_
    exact hMul.trans_eq (by unfold powerFactor; ring1)
  rw [Basic.chordalSq_eq_cross, Basic.chordalSq_eq_cross]
  exact ratio_bound (Arithmetic.mul_pos_direct (weight_pos hx) (weight_pos hy))
    (Arithmetic.mul_pos_direct (weight_pos (Proj.power_valid hx m)) (weight_pos (Proj.power_valid hy m)))
    (normSq_nonneg _) hcross hd

/-- The reciprocal-power chart has the same bound even if either numerator or denominator vanishes. -/
public theorem chordalSq_reciprocalPower_le {x y : GaussianLine}
    (hx : HasNonzeroCoordinate x) (hy : HasNonzeroCoordinate y) (m : Nat) :
    Basic.chordalSq (x.reciprocalPower m) (y.reciprocalPower m) ≤ powerFactor m * Basic.chordalSq x y := by
  rw [Proj.reciprocalPower_eq_invert, Proj.reciprocalPower_eq_invert, Basic.chordalSq_invert_one]
  exact chordalSq_power_le hx hy m

end Purelib.Geometry.Projective.Chordal
