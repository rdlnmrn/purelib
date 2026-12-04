module

public import Purelib.LinearAlgebra.SpectralFlow.Suspension
public import Purelib.Polynomial.Laurent.Toeplitz.Product
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Geometrically compared rational-circle Laurent model built from the canonicalized
diagonal suspension factors via `Laurent.Toeplitz.Product`, proving
`boundaryIndex = -suspensionWinding = -signedFlow`. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Index

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization (ClearInverse EndpointClear)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.SpectralFlow.Suspension
open Purelib.Polynomial
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial LaurentTerm)
open Purelib.Polynomial.Laurent.Normalization (Normalized)
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Polynomial.Winding.Path

/-! ## Canonical 4-arc rational unit-circle parameterization matching `unitBox1D` -/

/-- Positive rational denominator `1 + u^2` on the rational unit circle. -/
private theorem one_add_sq_pos (u : Rational) : 0 < 1 + u ^ 2 := by
  have h := add_le_add_direct (Basic.le_refl (1 : Rational)) (sq_nonneg_direct u)
  rw [add_zero] at h
  exact (by decide : (0 : Rational) < 1).trans_le h

/-- Bottom quarter-arc of the rational unit circle (`τ ∈ [0, 1]`, `(-3/5,-4/5) → (3/5,-4/5)`). -/
@[expose] def circleArcBot (τ : Rational) : Canonical :=
  let u := (2 * τ - 1) / 3
  ⟨2 * u / (1 + u ^ 2), -(1 - u ^ 2) / (1 + u ^ 2)⟩

/-- Right quarter-arc of the rational unit circle (`σ ∈ [-1, 1]`, `(3/5,-4/5) → (3/5,4/5)`). -/
@[expose] def circleArcRight (σ : Rational) : Canonical :=
  let v := σ / 2
  ⟨(1 - v ^ 2) / (1 + v ^ 2), 2 * v / (1 + v ^ 2)⟩

/-- Top quarter-arc of the rational unit circle (`τ ∈ [0, 1]`, `(-3/5,4/5) → (3/5,4/5)`). -/
@[expose] def circleArcTop (τ : Rational) : Canonical :=
  let u := (2 * τ - 1) / 3
  ⟨2 * u / (1 + u ^ 2), (1 - u ^ 2) / (1 + u ^ 2)⟩

/-- Left quarter-arc of the rational unit circle (`σ ∈ [-1, 1]`, `(-3/5,-4/5) → (-3/5,4/5)`). -/
@[expose] def circleArcLeft (σ : Rational) : Canonical :=
  let v := σ / 2
  ⟨-(1 - v ^ 2) / (1 + v ^ 2), 2 * v / (1 + v ^ 2)⟩

/-- Rational Pythagorean identity for any signed `(±2w/(1+w²), ±(1-w²)/(1+w²))` point on `S¹`. -/
private theorem rational_circle_normSq (w s1 s2 : Rational) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    normSq (⟨s1 * (2 * w) / (1 + w ^ 2), s2 * (1 - w ^ 2) / (1 + w ^ 2)⟩ : Canonical) = 1 := by
  have dPos := one_add_sq_pos w
  have dNe : (1 + w ^ 2) ≠ 0 := dPos.ne.symm
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  change (s1 * (2 * w) / (1 + w ^ 2)) * (s1 * (2 * w) / (1 + w ^ 2)) +
      (s2 * (1 - w ^ 2) / (1 + w ^ 2)) * (s2 * (1 - w ^ 2) / (1 + w ^ 2)) = 1
  rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
  have hNum : (s1 * (2 * w)) ^ 2 + (s2 * (1 - w ^ 2)) ^ 2 = (1 + w ^ 2) ^ 2 := by
    calc
      (s1 * (2 * w)) ^ 2 + (s2 * (1 - w ^ 2)) ^ 2 =
          s1 ^ 2 * (4 * w ^ 2) + s2 ^ 2 * (1 - w ^ 2) ^ 2 := by ring1
      _ = 1 * (4 * w ^ 2) + 1 * (1 - w ^ 2) ^ 2 := by rw [hs1, hs2]
      _ = (1 + w ^ 2) ^ 2 := by ring1
  have hInv : (1 + w ^ 2) ^ 2 * ((1 + w ^ 2)⁻¹ * (1 + w ^ 2)⁻¹) = 1 := by
    calc
      (1 + w ^ 2) ^ 2 * ((1 + w ^ 2)⁻¹ * (1 + w ^ 2)⁻¹) =
          ((1 + w ^ 2) * (1 + w ^ 2)⁻¹) * ((1 + w ^ 2) * (1 + w ^ 2)⁻¹) := by ring1
      _ = 1 * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ dNe]
      _ = 1 := one_mul 1
  calc
    (s1 * (2 * w) * (1 + w ^ 2)⁻¹) * (s1 * (2 * w) * (1 + w ^ 2)⁻¹) +
        (s2 * (1 - w ^ 2) * (1 + w ^ 2)⁻¹) * (s2 * (1 - w ^ 2) * (1 + w ^ 2)⁻¹) =
      ((s1 * (2 * w)) ^ 2 + (s2 * (1 - w ^ 2)) ^ 2) * ((1 + w ^ 2)⁻¹ * (1 + w ^ 2)⁻¹) := by ring1
    _ = (1 + w ^ 2) ^ 2 * ((1 + w ^ 2)⁻¹ * (1 + w ^ 2)⁻¹) := by rw [hNum]
    _ = 1 := hInv

/-- Every point on `circleArcBot` lies on the exact rational unit circle. -/
theorem circleArcBot_unit (τ : Rational) : normSq (circleArcBot τ) = 1 := by
  unfold circleArcBot
  let u := (2 * τ - 1) / 3
  have h := rational_circle_normSq u 1 (-1) (by decide) (by decide)
  have hEq : (⟨1 * (2 * u) / (1 + u ^ 2), (-1) * (1 - u ^ 2) / (1 + u ^ 2)⟩ : Canonical) =
      ⟨2 * u / (1 + u ^ 2), -(1 - u ^ 2) / (1 + u ^ 2)⟩ := by
    apply Gaussian.Basic.ext
    · change 1 * (2 * u) / (1 + u ^ 2) = 2 * u / (1 + u ^ 2); rw [one_mul]
    · change (-1) * (1 - u ^ 2) / (1 + u ^ 2) = -(1 - u ^ 2) / (1 + u ^ 2)
      exact congrArg (· / (1 + u ^ 2)) (by ring1)
  rwa [hEq] at h

/-- Every point on `circleArcTop` lies on the exact rational unit circle. -/
theorem circleArcTop_unit (τ : Rational) : normSq (circleArcTop τ) = 1 := by
  unfold circleArcTop
  let u := (2 * τ - 1) / 3
  have h := rational_circle_normSq u 1 1 (by decide) (by decide)
  have hEq : (⟨1 * (2 * u) / (1 + u ^ 2), 1 * (1 - u ^ 2) / (1 + u ^ 2)⟩ : Canonical) =
      ⟨2 * u / (1 + u ^ 2), (1 - u ^ 2) / (1 + u ^ 2)⟩ := by
    apply Gaussian.Basic.ext
    · change 1 * (2 * u) / (1 + u ^ 2) = 2 * u / (1 + u ^ 2); rw [one_mul]
    · change 1 * (1 - u ^ 2) / (1 + u ^ 2) = (1 - u ^ 2) / (1 + u ^ 2); rw [one_mul]
  rwa [hEq] at h

/-- Every point on `circleArcRight` lies on the exact rational unit circle. -/
theorem circleArcRight_unit (σ : Rational) : normSq (circleArcRight σ) = 1 := by
  unfold circleArcRight
  let v := σ / 2
  have h := rational_circle_normSq v 1 1 (by decide) (by decide)
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at h ⊢
  change (1 - v ^ 2) / (1 + v ^ 2) * ((1 - v ^ 2) / (1 + v ^ 2)) +
      2 * v / (1 + v ^ 2) * (2 * v / (1 + v ^ 2)) = 1
  have hComm : (1 * (2 * v) / (1 + v ^ 2)) * (1 * (2 * v) / (1 + v ^ 2)) +
      (1 * (1 - v ^ 2) / (1 + v ^ 2)) * (1 * (1 - v ^ 2) / (1 + v ^ 2)) =
      (1 - v ^ 2) / (1 + v ^ 2) * ((1 - v ^ 2) / (1 + v ^ 2)) +
      2 * v / (1 + v ^ 2) * (2 * v / (1 + v ^ 2)) := by
    rw [one_mul, one_mul]; ring1
  exact hComm.symm.trans h

/-- Every point on `circleArcLeft` lies on the exact rational unit circle. -/
theorem circleArcLeft_unit (σ : Rational) : normSq (circleArcLeft σ) = 1 := by
  unfold circleArcLeft
  let v := σ / 2
  have h := rational_circle_normSq v 1 (-1) (by decide) (by decide)
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at h ⊢
  change -(1 - v ^ 2) / (1 + v ^ 2) * (-(1 - v ^ 2) / (1 + v ^ 2)) +
      2 * v / (1 + v ^ 2) * (2 * v / (1 + v ^ 2)) = 1
  have hNeg : (-1 : Rational) * (1 - v ^ 2) = -(1 - v ^ 2) := by ring1
  have hComm : (1 * (2 * v) / (1 + v ^ 2)) * (1 * (2 * v) / (1 + v ^ 2)) +
      ((-1) * (1 - v ^ 2) / (1 + v ^ 2)) * ((-1) * (1 - v ^ 2) / (1 + v ^ 2)) =
      -(1 - v ^ 2) / (1 + v ^ 2) * (-(1 - v ^ 2) / (1 + v ^ 2)) +
      2 * v / (1 + v ^ 2) * (2 * v / (1 + v ^ 2)) := by
    rw [one_mul, hNeg]; ring1
  exact hComm.symm.trans h

/-! ## Elementary Laurent factors and strict positive-dot geometric comparison -/

/-- Elementary rational-circle Laurent factor assigned to a 1D canonicalized sign transition `(a, b)`:
- `(true, false)` (`-1 → +1`, upward crossing): `z`
- `(false, true)` (`+1 → -1`, downward crossing): `-z⁻¹`
- `(false, false)` (`+1 → +1`, constant positive): `1`
- `(true, true)` (`-1 → -1`, constant negative): `-1` -/
@[expose] def factorSymbol : Bool → Bool → LaurentPolynomial
  | true, false => ⟨[⟨1, .nonnegative 1⟩]⟩
  | false, true => ⟨[⟨-1, .negative 0⟩]⟩
  | false, false => ⟨[⟨1, .nonnegative 0⟩]⟩
  | true, true => ⟨[⟨-1, .nonnegative 0⟩]⟩

/-- Evaluate `factorSymbol a b` at any rational unit-circle point `z` (`normSq z = 1`). -/
theorem factorSymbol_eval_unit (a b : Bool) (z : Canonical) (unit : normSq z = 1) :
    (factorSymbol a b).eval z =
      match a, b with
      | true, false => z
      | false, true => -conj z
      | false, false => 1
      | true, true => -1 := by
  have hUnitInv : z⁻¹ = conj z := by
    have zNe : z ≠ 0 := by
      intro h0
      rw [h0, Gaussian.Norm.Basic.normSq_zero] at unit
      exact (by decide : (0 : Rational) ≠ 1) unit
    have hMul : z * conj z = 1 := by
      apply Gaussian.Basic.ext
      · change z.re * z.re - z.im * (-z.im) = 1
        rw [Gaussian.Norm.Basic.normSq_eq_canonical] at unit
        calc
          z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im := by ring1
          _ = 1 := unit
      · change z.re * (-z.im) + z.im * z.re = 0
        ring1
    calc
      z⁻¹ = z⁻¹ * 1 := (mul_one z⁻¹).symm
      _ = z⁻¹ * (z * conj z) := by rw [hMul]
      _ = (z * z⁻¹) * conj z := by ring1
      _ = 1 * conj z := by rw [Gaussian.Basic.Canonical.mul_inv_cancel z zNe]
      _ = conj z := one_mul (conj z)
  cases a <;> cases b
  · change (1 : Canonical) * 1 + 0 = 1
    ring1
  · unfold factorSymbol Laurent.Basic.LaurentPolynomial.eval Laurent.Basic.LaurentTerm.eval
      Purelib.Algebra.Power.Gaussian.Signed.Secant.signedPower
      Gaussian.Norm.Sum.Basic.DividedDifference.sumGaussian
    change (-1 : Canonical) * (z ^ 1)⁻¹ + 0 = -conj z
    rw [pow_one, hUnitInv]
    ring1
  · unfold factorSymbol Laurent.Basic.LaurentPolynomial.eval Laurent.Basic.LaurentTerm.eval
      Purelib.Algebra.Power.Gaussian.Signed.Secant.signedPower
      Gaussian.Norm.Sum.Basic.DividedDifference.sumGaussian
    change (1 : Canonical) * (z ^ 1) + 0 = z
    ring1
  · change (-1 : Canonical) * 1 + 0 = -1
    ring1

/-- Real inner product `Re(conj w * z)` of two Gaussian rationals. -/
@[expose] def realDot (w z : Canonical) : Rational :=
  w.re * z.re + w.im * z.im

/-- Strict positive-dot geometric comparison on the bottom edge for all 4 sign transitions. -/
theorem factor_positiveDot_bot (a b : Bool) (τ : Rational) :
    (1 : Rational) ≤ realDot ((unitBoxBot a b).evalAt τ) ((factorSymbol a b).eval (circleArcBot τ)) := by
  rw [factorSymbol_eval_unit a b (circleArcBot τ) (circleArcBot_unit τ)]
  unfold realDot unitBoxBot ClearEdge.evalAt circleArcBot; dsimp only
  let u := (2 * τ - 1) / 3
  have dPos := one_add_sq_pos u
  have dNe : (1 + u ^ 2) ≠ 0 := dPos.ne.symm
  have h3u : 2 * τ - 1 = 3 * u := by
    change 2 * τ - 1 = 3 * ((2 * τ - 1) / 3)
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, ← mul_assoc, mul_comm 3 (2 * τ - 1), mul_assoc,
      Rat.Fraction.Field.mul_inv_cancel 3 (by decide), mul_one]
  cases a <;> cases b
  · change ((0 * τ + (1 - 1)) * τ + 1) * 1 + (0 * τ + -1) * 0 ≥ 1
    exact (by ring1 : ((0 * τ + (1 - 1)) * τ + 1) * 1 + (0 * τ + -1) * 0 = 1).ge
  · change ((0 * τ + (-1 - 1)) * τ + 1) * (-(2 * u / (1 + u ^ 2))) +
        (0 * τ + -1) * (-(-( -(1 - u ^ 2) / (1 + u ^ 2)))) ≥ 1
    have hL : (0 * τ + (-1 - 1)) * τ + 1 = -(3 * u) := by
      calc (0 * τ + (-1 - 1)) * τ + 1 = -(2 * τ - 1) := by ring1
      _ = -(3 * u) := congrArg Neg.neg h3u
    rw [hL, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hEq : -(3 * u) * -(2 * u * (1 + u ^ 2)⁻¹) + (0 * τ + -1) * - -(-(1 - u ^ 2) * (1 + u ^ 2)⁻¹) =
        (1 + 5 * u ^ 2) * (1 + u ^ 2)⁻¹ := by ring1
    rw [hEq]
    have hLe : 1 + u ^ 2 ≤ 1 + 5 * u ^ 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 + u ^ 2))
        (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (sq_nonneg_direct u))
      rw [add_zero] at h; exact h.trans_eq (by ring1)
    have hMul := mul_le_mul_of_nonneg_right_direct hLe (inv_pos_direct dPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ dNe] at hMul
  · change ((0 * τ + (1 - -1)) * τ + -1) * (2 * u / (1 + u ^ 2)) +
        (0 * τ + -1) * (-(1 - u ^ 2) / (1 + u ^ 2)) ≥ 1
    have hL : (0 * τ + (1 - -1)) * τ + -1 = 3 * u := by
      calc (0 * τ + (1 - -1)) * τ + -1 = 2 * τ - 1 := by ring1
      _ = 3 * u := h3u
    rw [hL, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hEq : 3 * u * (2 * u * (1 + u ^ 2)⁻¹) + (0 * τ + -1) * (-(1 - u ^ 2) * (1 + u ^ 2)⁻¹) =
        (1 + 5 * u ^ 2) * (1 + u ^ 2)⁻¹ := by ring1
    rw [hEq]
    have hLe : 1 + u ^ 2 ≤ 1 + 5 * u ^ 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 + u ^ 2))
        (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (sq_nonneg_direct u))
      rw [add_zero] at h; exact h.trans_eq (by ring1)
    have hMul := mul_le_mul_of_nonneg_right_direct hLe (inv_pos_direct dPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ dNe] at hMul
  · change ((0 * τ + (-1 - -1)) * τ + -1) * (-1) + (0 * τ + -1) * 0 ≥ 1
    exact (by ring1 : ((0 * τ + (-1 - -1)) * τ + -1) * (-1) + (0 * τ + -1) * 0 = 1).ge

/-- Strict positive-dot geometric comparison on the right edge for all 4 sign transitions. -/
theorem factor_positiveDot_right (a b : Bool) (σ : Rational) :
    (1 : Rational) ≤ realDot ((unitBoxRight b).evalAt σ) ((factorSymbol a b).eval (circleArcRight σ)) := by
  rw [factorSymbol_eval_unit a b (circleArcRight σ) (circleArcRight_unit σ)]
  unfold realDot unitBoxRight ClearEdge.evalAt circleArcRight; dsimp only
  let v := σ / 2
  have dPos := one_add_sq_pos v
  have dNe : (1 + v ^ 2) ≠ 0 := dPos.ne.symm
  have h2v : σ = 2 * v := by
    change σ = 2 * (σ / 2)
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, ← mul_assoc, mul_comm 2 σ, mul_assoc,
      Rat.Fraction.Field.mul_inv_cancel 2 (by decide), mul_one]
  cases a <;> cases b
  · change (0 * σ + 1) * 1 + ((0 * σ + 1) * σ + 0) * 0 ≥ 1
    exact (by ring1 : (0 * σ + 1) * 1 + ((0 * σ + 1) * σ + 0) * 0 = 1).ge
  · change (0 * σ + -1) * -((1 - v ^ 2) / (1 + v ^ 2)) +
        ((0 * σ + 1) * σ + 0) * -(-(2 * v / (1 + v ^ 2))) ≥ 1
    have hL : (0 * σ + 1) * σ + 0 = 2 * v := (by ring1 : (0 * σ + 1) * σ + 0 = σ).trans h2v
    rw [hL, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hEq : (0 * σ + -1) * -((1 - v ^ 2) * (1 + v ^ 2)⁻¹) + 2 * v * -(-(2 * v * (1 + v ^ 2)⁻¹)) =
        (1 + 3 * v ^ 2) * (1 + v ^ 2)⁻¹ := by ring1
    rw [hEq]
    have hLe : 1 + v ^ 2 ≤ 1 + 3 * v ^ 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 + v ^ 2))
        (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct v))
      rw [add_zero] at h; exact h.trans_eq (by ring1)
    have hMul := mul_le_mul_of_nonneg_right_direct hLe (inv_pos_direct dPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ dNe] at hMul
  · change (0 * σ + 1) * ((1 - v ^ 2) / (1 + v ^ 2)) +
        ((0 * σ + 1) * σ + 0) * (2 * v / (1 + v ^ 2)) ≥ 1
    have hL : (0 * σ + 1) * σ + 0 = 2 * v := (by ring1 : (0 * σ + 1) * σ + 0 = σ).trans h2v
    rw [hL, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hEq : (0 * σ + 1) * ((1 - v ^ 2) * (1 + v ^ 2)⁻¹) + 2 * v * (2 * v * (1 + v ^ 2)⁻¹) =
        (1 + 3 * v ^ 2) * (1 + v ^ 2)⁻¹ := by ring1
    rw [hEq]
    have hLe : 1 + v ^ 2 ≤ 1 + 3 * v ^ 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 + v ^ 2))
        (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct v))
      rw [add_zero] at h; exact h.trans_eq (by ring1)
    have hMul := mul_le_mul_of_nonneg_right_direct hLe (inv_pos_direct dPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ dNe] at hMul
  · change (0 * σ + -1) * (-1) + ((0 * σ + 1) * σ + 0) * 0 ≥ 1
    exact (by ring1 : (0 * σ + -1) * (-1) + ((0 * σ + 1) * σ + 0) * 0 = 1).ge

/-- Strict positive-dot geometric comparison on the top edge for all 4 sign transitions. -/
theorem factor_positiveDot_top (a b : Bool) (τ : Rational) :
    (1 : Rational) ≤ realDot ((unitBoxTop a b).evalAt τ) ((factorSymbol a b).eval (circleArcTop τ)) := by
  rw [factorSymbol_eval_unit a b (circleArcTop τ) (circleArcTop_unit τ)]
  unfold realDot unitBoxTop ClearEdge.evalAt circleArcTop; dsimp only
  let u := (2 * τ - 1) / 3
  have dPos := one_add_sq_pos u
  have dNe : (1 + u ^ 2) ≠ 0 := dPos.ne.symm
  have h3u : 2 * τ - 1 = 3 * u := by
    change 2 * τ - 1 = 3 * ((2 * τ - 1) / 3)
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, ← mul_assoc, mul_comm 3 (2 * τ - 1), mul_assoc,
      Rat.Fraction.Field.mul_inv_cancel 3 (by decide), mul_one]
  cases a <;> cases b
  · change ((0 * τ + (1 - 1)) * τ + 1) * 1 + (0 * τ + 1) * 0 ≥ 1
    exact (by ring1 : ((0 * τ + (1 - 1)) * τ + 1) * 1 + (0 * τ + 1) * 0 = 1).ge
  · change ((0 * τ + (-1 - 1)) * τ + 1) * -(2 * u / (1 + u ^ 2)) +
        (0 * τ + 1) * -(-((1 - u ^ 2) / (1 + u ^ 2))) ≥ 1
    have hL : (0 * τ + (-1 - 1)) * τ + 1 = -(3 * u) := by
      calc (0 * τ + (-1 - 1)) * τ + 1 = -(2 * τ - 1) := by ring1
      _ = -(3 * u) := congrArg Neg.neg h3u
    rw [hL, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hEq : -(3 * u) * -(2 * u * (1 + u ^ 2)⁻¹) + (0 * τ + 1) * -(-((1 - u ^ 2) * (1 + u ^ 2)⁻¹)) =
        (1 + 5 * u ^ 2) * (1 + u ^ 2)⁻¹ := by ring1
    rw [hEq]
    have hLe : 1 + u ^ 2 ≤ 1 + 5 * u ^ 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 + u ^ 2))
        (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (sq_nonneg_direct u))
      rw [add_zero] at h; exact h.trans_eq (by ring1)
    have hMul := mul_le_mul_of_nonneg_right_direct hLe (inv_pos_direct dPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ dNe] at hMul
  · change ((0 * τ + (1 - -1)) * τ + -1) * (2 * u / (1 + u ^ 2)) +
        (0 * τ + 1) * ((1 - u ^ 2) / (1 + u ^ 2)) ≥ 1
    have hL : (0 * τ + (1 - -1)) * τ + -1 = 3 * u := by
      calc (0 * τ + (1 - -1)) * τ + -1 = 2 * τ - 1 := by ring1
      _ = 3 * u := h3u
    rw [hL, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hEq : 3 * u * (2 * u * (1 + u ^ 2)⁻¹) + (0 * τ + 1) * ((1 - u ^ 2) * (1 + u ^ 2)⁻¹) =
        (1 + 5 * u ^ 2) * (1 + u ^ 2)⁻¹ := by ring1
    rw [hEq]
    have hLe : 1 + u ^ 2 ≤ 1 + 5 * u ^ 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 + u ^ 2))
        (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (sq_nonneg_direct u))
      rw [add_zero] at h; exact h.trans_eq (by ring1)
    have hMul := mul_le_mul_of_nonneg_right_direct hLe (inv_pos_direct dPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ dNe] at hMul
  · change ((0 * τ + (-1 - -1)) * τ + -1) * (-1) + (0 * τ + 1) * 0 ≥ 1
    exact (by ring1 : ((0 * τ + (-1 - -1)) * τ + -1) * (-1) + (0 * τ + 1) * 0 = 1).ge

/-- Strict positive-dot geometric comparison on the left edge for all 4 sign transitions. -/
theorem factor_positiveDot_left (a b : Bool) (σ : Rational) :
    (1 : Rational) ≤ realDot ((unitBoxLeft a).evalAt σ) ((factorSymbol a b).eval (circleArcLeft σ)) := by
  rw [factorSymbol_eval_unit a b (circleArcLeft σ) (circleArcLeft_unit σ)]
  unfold realDot unitBoxLeft ClearEdge.evalAt circleArcLeft; dsimp only
  let v := σ / 2
  have dPos := one_add_sq_pos v
  have dNe : (1 + v ^ 2) ≠ 0 := dPos.ne.symm
  have h2v : σ = 2 * v := by
    change σ = 2 * (σ / 2)
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, ← mul_assoc, mul_comm 2 σ, mul_assoc,
      Rat.Fraction.Field.mul_inv_cancel 2 (by decide), mul_one]
  cases a <;> cases b
  · change (0 * σ + 1) * 1 + ((0 * σ + 1) * σ + 0) * 0 ≥ 1
    exact (by ring1 : (0 * σ + 1) * 1 + ((0 * σ + 1) * σ + 0) * 0 = 1).ge
  · change (0 * σ + 1) * -(-(1 - v ^ 2) / (1 + v ^ 2)) +
        ((0 * σ + 1) * σ + 0) * -(-(2 * v / (1 + v ^ 2))) ≥ 1
    have hL : (0 * σ + 1) * σ + 0 = 2 * v := (by ring1 : (0 * σ + 1) * σ + 0 = σ).trans h2v
    rw [hL, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hEq : (0 * σ + 1) * -(-(1 - v ^ 2) * (1 + v ^ 2)⁻¹) + 2 * v * -(-(2 * v * (1 + v ^ 2)⁻¹)) =
        (1 + 3 * v ^ 2) * (1 + v ^ 2)⁻¹ := by ring1
    rw [hEq]
    have hLe : 1 + v ^ 2 ≤ 1 + 3 * v ^ 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 + v ^ 2))
        (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct v))
      rw [add_zero] at h; exact h.trans_eq (by ring1)
    have hMul := mul_le_mul_of_nonneg_right_direct hLe (inv_pos_direct dPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ dNe] at hMul
  · change (0 * σ + -1) * (-(1 - v ^ 2) / (1 + v ^ 2)) +
        ((0 * σ + 1) * σ + 0) * (2 * v / (1 + v ^ 2)) ≥ 1
    have hL : (0 * σ + 1) * σ + 0 = 2 * v := (by ring1 : (0 * σ + 1) * σ + 0 = σ).trans h2v
    rw [hL, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hEq : (0 * σ + -1) * (-(1 - v ^ 2) * (1 + v ^ 2)⁻¹) + 2 * v * (2 * v * (1 + v ^ 2)⁻¹) =
        (1 + 3 * v ^ 2) * (1 + v ^ 2)⁻¹ := by ring1
    rw [hEq]
    have hLe : 1 + v ^ 2 ≤ 1 + 3 * v ^ 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 + v ^ 2))
        (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct v))
      rw [add_zero] at h; exact h.trans_eq (by ring1)
    have hMul := mul_le_mul_of_nonneg_right_direct hLe (inv_pos_direct dPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ dNe] at hMul
  · change (0 * σ + -1) * (-1) + ((0 * σ + 1) * σ + 0) * 0 ≥ 1
    exact (by ring1 : (0 * σ + -1) * (-1) + ((0 * σ + 1) * σ + 0) * 0 = 1).ge

/-! ## Retained `Laurent.Toeplitz` comparisons for each elementary factor -/

/-- Normalized form of `factorSymbol a b`. -/
@[expose] def factorNormalized (a b : Bool) : Normalized (factorSymbol a b) :=
  match hPrep : (factorSymbol a b).prepare with
  | .normalized res => res
  | .zero obs =>
      False.elim (by
        have hBad : obs.shifted.isZero = true := obs.zero
        rw [obs.shifted_spec, obs.rawShift_spec] at hBad
        cases a <;> cases b <;> exact Bool.noConfusion hBad)

/-- Unit whole-circle margin certificate for `factorNormalized a b`. -/
@[expose] def factorMargin (a b : Bool) : Certificate (factorNormalized a b).polynomial where
  bound := 1
  positive := by decide
  lower := fun point unit => by
    cases a <;> cases b
    · have hEval : (factorNormalized false false).polynomial.eval point = 1 := by
        change (0 : Canonical) * point + 1 = 1; ring1
      rw [hEval, Gaussian.Norm.Basic.normSq_one]
    · have hEval : (factorNormalized false true).polynomial.eval point = -1 := by
        change (0 : Canonical) * point + (-1) = -1; ring1
      rw [hEval, show normSq (-1 : Canonical) = 1 by decide +kernel]
    · have hEval : (factorNormalized true false).polynomial.eval point = point := by
        change ((0 : Canonical) * point + 1) * point + 0 = point; ring1
      rw [hEval, Gaussian.Norm.Basic.normSq_eq_canonical, unit]
    · have hEval : (factorNormalized true true).polynomial.eval point = -1 := by
        change (0 : Canonical) * point + (-1) = -1; ring1
      rw [hEval, show normSq (-1 : Canonical) = 1 by decide +kernel]

/-- Cached circle boundary substitutions for `factorNormalized a b`. -/
@[expose] def factorPaths (a b : Bool) : Boundary.Substitutions (factorNormalized a b).polynomial :=
  Boundary.Substitutions.prepare (factorNormalized a b).polynomial

/-- Cached circle boundary clearance for `factorNormalized a b`. -/
@[expose] def factorClearance (a b : Bool) : Boundary.Clearance (factorPaths a b) :=
  (factorMargin a b).onBoundary (factorPaths a b)

/-- Independent Laurent circle & Toeplitz recurrence comparison for `factorSymbol a b`. -/
@[expose] def factorToeplitz (a b : Bool) :
    Laurent.Toeplitz.Comparison (factorNormalized a b) (factorPaths a b) (factorClearance a b) :=
  Laurent.Toeplitz.Comparison.prepare (factorNormalized a b) (factorPaths a b) (factorClearance a b)

/-- The Toeplitz boundary index of each elementary Laurent factor equals `-(unitBox1D a b).winding`. -/
theorem factorToeplitz_index (a b : Bool) :
    (factorToeplitz a b).index = -(unitBox1D a b).winding := by
  rw [(factorToeplitz a b).index_eq_neg_winding, unitBox1D_winding]
  apply congrArg Neg.neg
  cases a <;> cases b <;> decide +kernel

set_option genInjectivity false in
/-- Retained 1D geometric comparison between `unitBox1D a b` and its rational-circle Laurent factor. -/
structure FactorModel (a b : Bool) : Type 1 where
  /-- The retained Toeplitz recurrence and circle comparison for `factorSymbol a b`. -/
  toeplitz : Laurent.Toeplitz.Comparison (factorNormalized a b) (factorPaths a b) (factorClearance a b)
  /-- Equality to the automatic preparation. -/
  toeplitz_eq : toeplitz = factorToeplitz a b
  /-- Bottom-edge positive-dot geometric comparison on the rational unit circle. -/
  dot_bot : ∀ τ : Rational, (1 : Rational) ≤ realDot ((unitBoxBot a b).evalAt τ)
    ((factorSymbol a b).eval (circleArcBot τ))
  /-- Right-edge positive-dot geometric comparison on the rational unit circle. -/
  dot_right : ∀ σ : Rational, (1 : Rational) ≤ realDot ((unitBoxRight b).evalAt σ)
    ((factorSymbol a b).eval (circleArcRight σ))
  /-- Top-edge positive-dot geometric comparison on the rational unit circle. -/
  dot_top : ∀ τ : Rational, (1 : Rational) ≤ realDot ((unitBoxTop a b).evalAt τ)
    ((factorSymbol a b).eval (circleArcTop τ))
  /-- Left-edge positive-dot geometric comparison on the rational unit circle. -/
  dot_left : ∀ σ : Rational, (1 : Rational) ≤ realDot ((unitBoxLeft a).evalAt σ)
    ((factorSymbol a b).eval (circleArcLeft σ))

constructive_injectivity FactorModel

/-- Build the retained 1D geometric factor comparison for `(a, b)`. -/
@[expose] def FactorModel.prepare (a b : Bool) : FactorModel a b where
  toeplitz := factorToeplitz a b
  toeplitz_eq := rfl
  dot_bot := factor_positiveDot_bot a b
  dot_right := factor_positiveDot_right a b
  dot_top := factor_positiveDot_top a b
  dot_left := factor_positiveDot_left a b

/-- The boundary index of `FactorModel.prepare a b` equals `-(unitBox1D a b).winding`. -/
theorem FactorModel.index_eq_neg_boxWinding {a b : Bool} (m : FactorModel a b) :
    m.toeplitz.index = -(unitBox1D a b).winding := by
  rw [m.toeplitz_eq]
  exact factorToeplitz_index a b

/-! ## Dimension-generic geometrically compared Laurent model via `Laurent.Toeplitz.Product` -/

set_option genInjectivity false in
/-- Product of geometrically compared 1D suspension Laurent factors over `Fin n`.
Built directly from the canonicalized diagonal sign vectors `(sA, sB)` via
`Laurent.Toeplitz.Product` (never from `signedFlow`). -/
structure SuspensionLaurentModel {n : Nat} (sA sB : Fin n → Bool) : Type 1 where
  /-- Underlying displayed Laurent symbol built as the product of the 1D factors. -/
  symbol : LaurentPolynomial
  /-- Retained normalization of `symbol`. -/
  normalized : Normalized symbol
  /-- Retained rational-circle boundary substitutions of `normalized.polynomial`. -/
  paths : Boundary.Substitutions normalized.polynomial
  /-- Retained rational-circle boundary clearance of `paths`. -/
  clearance : Boundary.Clearance paths
  /-- Retained `Laurent.Toeplitz.Comparison` built via `Toeplitz.Product.Comparison`. -/
  toeplitz : Laurent.Toeplitz.Comparison normalized paths clearance
  /-- Retained geometric positive-dot comparison for every diagonal slot `j : Fin n`. -/
  factors : ∀ j : Fin n, FactorModel (sA j) (sB j)
  /-- Proved boundary-index formula obtained by summing factor indices via `Toeplitz.Product.Comparison.index_add`. -/
  index_eq : toeplitz.index = -((boolNegCount sA : Int) - (boolNegCount sB : Int))

constructive_injectivity SuspensionLaurentModel

namespace SuspensionLaurentModel

/-- Read the signed Toeplitz boundary index of the geometrically compared Laurent model. -/
@[expose] def boundaryIndex {n : Nat} {sA sB : Fin n → Bool} (m : SuspensionLaurentModel sA sB) : Int :=
  m.toeplitz.index

/-- Executable construction of `SuspensionLaurentModel` directly from `(sA, sB)` via `Toeplitz.Product`. -/
@[expose] def prepare : {n : Nat} → (sA sB : Fin n → Bool) → SuspensionLaurentModel sA sB
  | 0, sA, sB =>
      let unit := FactorModel.prepare false false
      { symbol := factorSymbol false false
        normalized := factorNormalized false false
        paths := factorPaths false false
        clearance := factorClearance false false
        toeplitz := unit.toeplitz
        factors := fun j => Fin.elim0 j
        index_eq := by
          rw [unit.index_eq_neg_boxWinding, unitBox1D_winding]
          rfl }
  | _ + 1, sA, sB =>
      let head := FactorModel.prepare (sA 0) (sB 0)
      let tail := prepare (fun i => sA i.succ) (fun i => sB i.succ)
      let product := Laurent.Arithmetic.multiply (factorSymbol (sA 0) (sB 0)) tail.symbol
      let combined := Laurent.Toeplitz.Product.Comparison.prepare product head.toeplitz tail.toeplitz
      { symbol := product.symbol
        normalized := combined.circle.normalized
        paths := combined.circle.paths
        clearance := combined.circle.clearance
        toeplitz := combined.result
        factors := fun j => _root_.Fin.cases head (fun i => tail.factors i) j
        index_eq := by
          rw [combined.index_add, head.index_eq_neg_boxWinding, unitBox1D_winding, tail.index_eq]
          have succCast (k : Nat) : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
          have hA : boolNegCount sA =
              boolNegCount (fun i => sA i.succ) + if sA 0 then 1 else 0 := rfl
          have hB : boolNegCount sB =
              boolNegCount (fun i => sB i.succ) + if sB 0 then 1 else 0 := rfl
          rw [hA, hB]
          generalize boolNegCount (fun i => sA i.succ) = cA
          generalize boolNegCount (fun i => sB i.succ) = cB
          cases sA 0 <;> cases sB 0
          · change -((0 : Int) - 0) + -((cA : Int) - (cB : Int)) =
              -(Int.ofNat (cA + 0) - Int.ofNat (cB + 0))
            rw [Nat.add_zero, Nat.add_zero]
            change -((0 : Int) - 0) + -((cA : Int) - (cB : Int)) = -((cA : Int) - (cB : Int))
            ring1
          · change -((0 : Int) - 1) + -((cA : Int) - (cB : Int)) =
              -(Int.ofNat (cA + 0) - Int.ofNat (cB + 1))
            rw [Nat.add_zero, succCast]
            change -((0 : Int) - 1) + -((cA : Int) - (cB : Int)) = -((cA : Int) - ((cB : Int) + 1))
            ring1
          · change -((1 : Int) - 0) + -((cA : Int) - (cB : Int)) =
              -(Int.ofNat (cA + 1) - Int.ofNat (cB + 0))
            rw [Nat.add_zero, succCast]
            change -((1 : Int) - 0) + -((cA : Int) - (cB : Int)) = -(((cA : Int) + 1) - (cB : Int))
            ring1
          · change -((1 : Int) - 1) + -((cA : Int) - (cB : Int)) =
              -(Int.ofNat (cA + 1) - Int.ofNat (cB + 1))
            rw [succCast, succCast]
            change -((1 : Int) - 1) + -((cA : Int) - (cB : Int)) =
              -(((cA : Int) + 1) - ((cB : Int) + 1))
            ring1 }

/-- Executable construction from a Hermitian path's endpoint diagonalizations (`diagSigns`, not `signedFlow`). -/
@[expose] def prepareOfClear {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) :
    SuspensionLaurentModel
      (diagSigns (Diagonalization.build (piece.eval piece.start)
        (piece.eval_hermitian chain.headHermitian piece.start)))
      (diagSigns (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop))) :=
  prepare _ _

/-- The boundary index of any `SuspensionLaurentModel sA sB` equals
`-(boolNegCount sA - boolNegCount sB)`. -/
theorem boundaryIndex_eq_neg_signDiff {n : Nat} {sA sB : Fin n → Bool}
    (m : SuspensionLaurentModel sA sB) :
    m.boundaryIndex = -((boolNegCount sA : Int) - (boolNegCount sB : Int)) :=
  m.index_eq

/-- Main boundary-index vs suspension-winding theorem from action gaps alone (no separate `ClearInverse`). -/
theorem boundaryIndex_eq_neg_suspensionWinding_of_gap {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (Matrix.Multiplication.matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (Matrix.Multiplication.matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) :
    (prepareOfClear chain).boundaryIndex =
      -suspensionWinding chain gA gB gAPos gBPos gapA gapB ε εPos := by
  rw [boundaryIndex_eq_neg_signDiff, boolNegCount_diagSigns, boolNegCount_diagSigns,
    suspensionWinding_eq_inertia_diff chain gA gB gAPos gBPos gapA gapB ε εPos]

/-- Main boundary-index vs suspension-winding theorem:
`boundaryIndex(comparedLaurentModel) = -winding(det(H(t) + i s I))`. -/
theorem boundaryIndex_eq_neg_suspensionWinding {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (startClear : EndpointClear (Diagonalization.build (piece.eval piece.start)
      (piece.eval_hermitian chain.headHermitian piece.start)))
    (endClear : EndpointClear (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)))
    (ε : Rational) (εPos : 0 < ε) :
    (prepareOfClear chain).boundaryIndex =
      -suspensionWindingOfClear chain startClear endClear ε εPos := by
  rw [boundaryIndex_eq_neg_signDiff, boolNegCount_diagSigns, boolNegCount_diagSigns,
    suspensionWindingOfClear_eq_inertia_diff chain startClear endClear ε εPos]

/-- Main spectral-flow index theorem:
`boundaryIndex(comparedLaurentModel) = -signedFlow(inventory)`. -/
theorem boundaryIndex_eq_neg_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) :
    (prepareOfClear chain).boundaryIndex = -inv.signedFlow := by
  rw [boundaryIndex_eq_neg_signDiff, boolNegCount_diagSigns, boolNegCount_diagSigns,
    inv.signedFlow_eq_inertia_diff]

/-- Main boundary-index vs inventory-suspension theorem requiring only `inv` and `ε > 0`. -/
theorem boundaryIndex_eq_neg_suspensionWindingOfInventory {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) (ε : Rational) (εPos : 0 < ε) :
    (prepareOfClear chain).boundaryIndex = -suspensionWindingOfInventory inv ε εPos := by
  rw [boundaryIndex_eq_neg_signedFlow inv, suspensionWindingOfInventory_eq_signedFlow inv ε εPos]

end SuspensionLaurentModel

end Purelib.LinearAlgebra.SpectralFlow.Index
