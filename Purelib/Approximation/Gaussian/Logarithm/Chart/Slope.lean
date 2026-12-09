module

public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Exact
import Purelib.Data.Gaussian.Division
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! Finite logarithm samples on the two Cayley steps of a rational slope. -/

public section
namespace Purelib.Approximation.Gaussian.Logarithm.Chart.Slope

open Anchored (AnchoredChart)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

private abbrev ray (t : Rational) : Canonical := ⟨1, t⟩

private theorem ray_nonzero (t : Rational) : ray t ≠ 0 :=
  fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Basic.re h)

private theorem ratio_step (s t : Rational) :
    let p := ray s
    let q := ray t
    (p⁻¹ * q - 1) / (p⁻¹ * q + 1) = (q - p) / (q + p) := by
  intro p q
  have sum : q + p ≠ 0 := fun h => (by decide : (1 : Rational) + 1 ≠ 0) (congrArg Basic.re h)
  have plus : p⁻¹ * q + 1 = p⁻¹ * (q + p) := by rw [_root_.mul_add, Canonical.inv_mul_cancel p (ray_nonzero s)]
  have minus : p⁻¹ * q - 1 = p⁻¹ * (q - p) := by rw [_root_.mul_sub, Canonical.inv_mul_cancel p (ray_nonzero s)]
  have nz := Canonical.mul_ne_zero (Canonical.inv_ne_zero (ray_nonzero s)) sum
  rw [plus, minus]
  apply Field.mul_right_cancel_of_ne nz
  rw [Division.gaussian_div_mul_cancel _ _ nz, Basic.mul_comm p⁻¹ (q + p), ← Basic.mul_assoc,
    Division.gaussian_div_mul_cancel _ _ sum, Basic.mul_comm]

/-- Twice the Cayley increment with imaginary displacement `h` and total imaginary coordinate `v`.

Its positive denominator is the quadrance of the Gaussian rational with coordinates two and `v`. -/
@[expose] def linearStep (h v : Rational) : Canonical :=
  ⟨2 * h * v / (4 + v ^ 2), 4 * h / (4 + v ^ 2)⟩

/-- The reduced Cayley input of a slope step with imaginary displacement `h` and sum `v`. -/
@[expose] def reduced (h v : Rational) : Canonical := (⟨0, h⟩ : Canonical) / ⟨2, v⟩

private theorem ray_reduced (s t : Rational) :
    let ratio := (ray s)⁻¹ * ray t
    (ratio - 1) / (ratio + 1) = reduced (t - s) (t + s) := by
  intro ratio
  rw [ratio_step]
  have sum : ray t + ray s = (⟨2, t + s⟩ : Canonical) :=
    Basic.ext (by decide : (1 : Rational) + 1 = 2) rfl
  have sub : ray t - ray s = (⟨0, t - s⟩ : Canonical) :=
    Basic.ext (by decide : (1 : Rational) - 1 = 0) rfl
  rw [sum, sub]
  rfl

/-- Twice the reduced input gives the exact first Horner term in both rational coordinates. -/
theorem outputFactor_reduced (h v : Rational) : Local.Horner.Sample.outputFactor (reduced h v) = linearStep h v := by
  rw [Local.Horner.Sample.outputFactor_eq]
  let d := 4 + v ^ 2
  have den : (⟨2, v⟩ : Canonical).normSq = d := by
    change 2 * 2 + v * v = 4 + v ^ 2
    ring1
  apply Basic.ext
  · change 2 * (0 * (2 / _) - h * (-v / _)) - 0 * _ = 2 * h * v / d
    rw [den]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change 2 * (0 * (-v / _) + h * (2 / _)) + 0 * _ = 4 * h / d
    rw [den]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

private theorem step_center (s t : Rational) :
    (AnchoredChart.linearBall ((ray s)⁻¹ * ray t)).center = linearStep (t - s) (t + s) := by
  change Local.Horner.Sample.outputFactor _ = _
  rw [ray_reduced, outputFactor_reduced]

/-- The slope enclosure center is the sum of two rational coordinate increments with the same displacement.
The half-slope midpoint occurs in both of their positive denominators. -/
theorem linear_center (t : Rational) :
    let h := t / 2
    ((AnchoredChart.linearBall ((⟨1, h⟩ : Canonical)⁻¹ * ⟨1, t⟩)).add ((AnchoredChart.linearBall ⟨1, h⟩).add
      (Enclosure.Ball.point 0))).center = linearStep h (t + h) + linearStep h h := by
  intro h
  change (AnchoredChart.linearBall ((ray h)⁻¹ * ray t)).center +
    ((AnchoredChart.linearBall (ray h)).center + 0) = _
  have one : (ray 0)⁻¹ = 1 := by decide
  have first := step_center 0 h
  rw [one, Basic.one_mul, show h - 0 = h by ring1, show h + 0 = h by ring1] at first
  rw [step_center, first, Basic.add_zero]
  have delta : t - h = h := by
    calc
      t - h = (h + h) - h := congrArg (· - h) (Fraction.Field.two_halves t).symm
      _ = h := by ring1
  rw [delta]

/-- The two native Cayley samples at a common Horner depth, in the order of the original chart. -/
@[expose] def sample (t : Rational) (n : Nat) : Canonical :=
  let h := t / 2
  Local.Horner.Sample.sample (reduced h (t + h)) n + Local.Horner.Sample.sample (reduced h h) n

/-- The center returned by the original two-step finite enclosure is precisely the slope sample. -/
theorem sample_eq_center (t : Rational) (n : Nat) :
    (AnchoredChart.slopeBall t n (Enclosure.Ball.point 0)).center = sample t n := by
  let h := t / 2
  let point := fun ratio : Canonical => (ratio - 1) / (ratio + 1)
  change Local.Horner.Sample.sample (point ((ray h)⁻¹ * ray t)) n +
    (Local.Horner.Sample.sample (point (ray h)) n + 0) = _
  have one : (ray 0)⁻¹ = 1 := by decide
  have first := ray_reduced 0 h
  dsimp only at first
  rw [one, Basic.one_mul, show h - 0 = h by ring1, show h + 0 = h by ring1] at first
  have delta : t - h = h := by
    calc
      t - h = (h + h) - h := congrArg (· - h) (Fraction.Field.two_halves t).symm
      _ = h := by ring1
  dsimp only [point]
  rw [ray_reduced, delta, first, Basic.add_zero]
  rfl

/-- The reduced input quadrance is the square of the step divided by the original positive denominator. -/
theorem reduced_normSq (h v : Rational) : normSq (reduced h v) = h ^ 2 / (4 + v ^ 2) := by
  have nz : (⟨2, v⟩ : Canonical) ≠ 0 := fun eq => (by decide : (2 : Rational) ≠ 0) (congrArg Basic.re eq)
  rw [reduced, Field.normSq_div _ _ nz]
  change (0 ^ 2 + h ^ 2) / (2 ^ 2 + v ^ 2) = _
  rw [show (2 : Rational) ^ 2 = 4 by decide, show (0 : Rational) ^ 2 + h ^ 2 = h ^ 2 by ring1]

/-- Every slope step has quadrance at most one quarter of its squared imaginary displacement. -/
theorem reduced_le (h v : Rational) : normSq (reduced h v) ≤ h ^ 2 / 4 := by
  rw [reduced_normSq]
  have floor : (4 : Rational) ≤ 4 + v ^ 2 := le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _)
  apply (Fraction.Order.Field.div_le_iff_pos ((by decide : (0 : Rational) < 4).trans_le floor)).mpr
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct floor
    (Fraction.Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct h) (by decide : (0 : Rational) ≤ 4))
  exact (Fraction.Field.div_mul_cancel_of_ne (h ^ 2) 4 (by decide)).symm.trans_le scaled

/-- The local sample's imaginary coordinate differs from its linear term by at most `h³ / 8` for a nonnegative step. -/
theorem step_im_error {h : Rational} (pos : 0 ≤ h) (small : h ^ 2 ≤ 1 / 4) (v : Rational) (n : Nat) :
    Fraction.abs ((Local.Horner.Sample.sample (reduced h v) n).im - (linearStep h v).im) ≤ h ^ 3 / 8 := by
  let z := reduced h v
  let q := normSq z
  have sq : q ≤ h ^ 2 / 4 := reduced_le h v
  have disk : q ≤ 1 / 9 := sq.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct small
    (by decide : (0 : Rational) ≤ (4 : Rational)⁻¹)).trans (by decide))
  have cubic := (Norm.Coordinates.im_sub_sq_le_basic_normSq _ _).trans (Local.Horner.Sample.sample_linear_cubic disk n)
  have scaled := cubic.trans (Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg z) sq 3)
  have coeff : (h ^ 2 / 4) ^ 3 = (h ^ 3 / 8) ^ 2 := by
    change (h ^ 2 * (4 : Rational)⁻¹) ^ 3 = (h ^ 3 * (8 : Rational)⁻¹) ^ 2
    rw [Fraction.Field.mul_pow_direct, Fraction.Field.mul_pow_direct,
      show ((4 : Rational)⁻¹) ^ 3 = ((8 : Rational)⁻¹) ^ 2 by decide]
    ring1
  rw [← outputFactor_reduced]
  apply Arithmetic.le_of_sq_le_sq_direct (Fraction.Order.Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct pos 3)
    (by decide))
  rw [Purelib.Data.Rat.Bounds.Abs.abs_sq_direct]
  exact scaled.trans_eq coeff

private theorem linear_im_error {h : Rational} (pos : 0 ≤ h) (v : Rational) :
    Fraction.abs ((linearStep h v).im - h) ≤ h * v ^ 2 / 4 := by
  let d := 4 + v ^ 2
  have floor : 4 ≤ d := le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _)
  have dp := (show (0 : Rational) < 4 by decide).trans_le floor
  have cancel := Fraction.Field.div_mul_cancel_of_ne (4 * h) d dp.ne'
  have identity : h - 4 * h / d = h * v ^ 2 / d := by
    apply Fraction.Field.mul_right_cancel_of_ne dp.ne'
    rw [_root_.sub_mul, cancel, Fraction.Field.div_mul_cancel_of_ne _ _ dp.ne']
    dsimp only [d]
    ring1
  have nonneg := Arithmetic.mul_nonneg_direct pos (Arithmetic.sq_nonneg_direct v)
  have lower := Fraction.Order.Field.div_nonneg_direct nonneg dp.le
  have signed : 4 * h / d - h = -(h * v ^ 2 / d) :=
    (show 4 * h / d - h = -(h - 4 * h / d) by ring1).trans (congrArg Neg.neg identity)
  change Fraction.abs (4 * h / d - h) ≤ h * v ^ 2 / 4
  rw [signed, Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_of_nonnegative lower]
  exact Fraction.Order.Field.div_le_div_of_nonneg_left_direct nonneg (by decide) floor

private theorem step_im_gap {h : Rational} (pos : 0 ≤ h) (small : h ^ 2 ≤ 1 / 4) (v : Rational) (n : Nat) :
    Fraction.abs ((Local.Horner.Sample.sample (reduced h v) n).im - h) ≤ h ^ 3 / 8 + h * v ^ 2 / 4 := by
  let x := (Local.Horner.Sample.sample (reduced h v) n).im
  let y := (linearStep h v).im
  rw [show x - h = (x - y) + (y - h) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (step_im_error pos small v n) (linear_im_error pos v))

/-- On a positive unit-base slope, the imaginary reading differs from the slope by at most eleven thirty-seconds
of its cube, uniformly in the finite depth. -/
theorem sample_im_gap_nonneg {t : Rational} (nonneg : 0 ≤ t) (bounded : t ≤ 1) (n : Nat) :
    Fraction.abs ((sample t n).im - t) ≤ (11 / 32) * t ^ 3 := by
  let h := t / 2
  have pos : 0 ≤ h := Fraction.Order.Field.div_nonneg_direct nonneg (by decide)
  have upper : h ≤ 1 / 2 := (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    (bounded.trans_eq (by decide))
  have small : h ^ 2 ≤ 1 / 4 := (Arithmetic.pow_le_pow_direct pos upper 2).trans_eq (by decide)
  let final := (Local.Horner.Sample.sample (reduced h (t + h)) n).im
  let first := (Local.Horner.Sample.sample (reduced h h) n).im
  have pair : final + first - t = (final - h) + (first - h) := by
    calc
      _ = final + first - (h + h) := congrArg (final + first - ·) (Fraction.Field.two_halves t).symm
      _ = _ := by ring1
  change Fraction.abs (final + first - t) ≤ _
  rw [pair]
  have estimate := (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (step_im_gap pos small (t + h) n) (step_im_gap pos small h n))
  apply estimate.trans_eq
  have double : t = h + h := (Fraction.Field.two_halves t).symm
  have triple : t + h = 3 * h := double ▸ (show (h + h) + h = 3 * h by ring1)
  rw [triple, show t ^ 3 = (h + h) ^ 3 from congrArg (· ^ 3) double]
  calc
    _ = (2 * (8 : Rational)⁻¹ + 10 * (4 : Rational)⁻¹) * h ^ 3 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = ((11 / 32 : Rational) * 8) * h ^ 3 :=
      congrArg (· * h ^ 3) (by decide : 2 * (8 : Rational)⁻¹ + 10 * (4 : Rational)⁻¹ = (11 / 32) * 8)
    _ = (11 / 32) * (h + h) ^ 3 := by ring1

private theorem reduced_conj (h v : Rational) : (reduced h v).conj = reduced (-h) (-v) := by
  change (((⟨0, h⟩ : Canonical) * (⟨2, v⟩ : Canonical)⁻¹)).conj = _
  rw [Canonical.conj_mul, Canonical.conj_inv]
  rfl

/-- Opposite slopes have conjugate native samples at each common depth, including both diagonal ties. -/
theorem sample_neg (t : Rational) (n : Nat) : sample (-t) n = (sample t n).conj := by
  have h : -t / 2 = -(t / 2) := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
  have v : -t + -(t / 2) = -(t + t / 2) := by ring1
  dsimp only [sample]
  rw [h, v, ← reduced_conj, ← reduced_conj, Local.Horner.Sample.sample_conj, Local.Horner.Sample.sample_conj,
    Canonical.conj_add]

/-- On the entire closed unit-slope chart, the cubic error uses the magnitude of the original rational slope. -/
theorem sample_im_gap {t : Rational} (bound : Fraction.abs t ≤ 1) (n : Nat) :
    Fraction.abs ((sample t n).im - t) ≤ (11 / 32) * Fraction.abs t ^ 3 := by
  if pos : 0 ≤ t then
    rw [Bounds.Abs.abs_of_nonnegative pos] at bound ⊢
    exact sample_im_gap_nonneg pos bound n
  else
    have nonpos := le_of_not_ge pos
    have upper := (Bounds.Abs.abs_of_nonpositive nonpos).symm.trans_le bound
    have ge : 0 ≤ -t := (by decide : (0 : Rational) = -0).trans_le (Arithmetic.neg_le_neg_direct nonpos)
    have opposite := sample_im_gap_nonneg ge upper n
    rw [sample_neg] at opposite
    change Fraction.abs (-(sample t n).im - -t) ≤ _ at opposite
    rw [show -(sample t n).im - -t = -((sample t n).im - t) by ring1, Bounds.Abs.abs_neg_direct] at opposite
    rw [Bounds.Abs.abs_of_nonpositive nonpos]
    exact opposite

end Purelib.Approximation.Gaussian.Logarithm.Chart.Slope
