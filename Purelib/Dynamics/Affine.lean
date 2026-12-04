module

public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Impossibility of affine three-cycles over ordered fields

Over any field in which `1 + a + a² ≠ 0` — in particular any ordered field
(such as `ℚ`, any real quadratic field `ℚ(√d)`, or `ℚ[i]` with rational slope) —
no affine map `x ↦ a * x + b` admits a nontrivial three-cycle. The proof is
purely algebraic via `(1 + a + a²) * (x1 - x0) = 0`.
-/

public section

namespace Purelib.Dynamics.Affine

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)

/-- The cyclotomic three-cycle factor `1 + a + a²` is strictly positive for every rational `a`. -/
theorem cycleFactor_positive (slope : Rational) :
    0 < 1 + slope + slope * slope := by
  have positive : 0 < (slope + 1 / 2) ^ 2 + 3 / 4 :=
    Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Fraction.Order.Arithmetic.sq_nonneg_direct (slope + 1 / 2)) (by decide +kernel)
  have twiceHalf : (2 : Rational) * (1 / 2) = 1 := by decide +kernel
  have constantPart : (1 / 2 : Rational) ^ 2 + 3 / 4 = 1 := by decide +kernel
  have identity : (slope + 1 / 2) ^ 2 + 3 / 4 = 1 + slope + slope * slope := by
    calc
      (slope + 1 / 2) ^ 2 + 3 / 4 =
          slope * slope + (2 * (1 / 2)) * slope + ((1 / 2) ^ 2 + 3 / 4) := by ring1
      _ = slope * slope + 1 * slope + 1 := by
          rewrite [twiceHalf, constantPart]
          rfl
      _ = 1 + slope + slope * slope := by ring1
  exact identity ▸ positive

/-- The cyclotomic three-cycle factor `1 + a + a²` is nonzero for every rational `a`. -/
theorem cycleFactor_ne_zero (slope : Rational) :
    1 + slope + slope * slope ≠ 0 := by
  intro zero
  have pos := cycleFactor_positive slope
  rw [zero] at pos
  exact pos.2 (Fraction.Order.Basic.le_refl 0)

/-- In any commutative ring, an affine three-cycle `x0 ↦ x1 ↦ x2 ↦ x0` satisfies
`(1 + a + a²) * (x1 - x0) = 0`. -/
theorem cycleFactor_mul_diff_eq_zero {R : Type*} [CommRing R]
    (slope intercept x0 x1 x2 : R)
    (h0 : slope * x0 + intercept = x1)
    (h1 : slope * x1 + intercept = x2)
    (h2 : slope * x2 + intercept = x0) :
    (1 + slope + slope * slope) * (x1 - x0) = 0 := by
  have d1 : x2 - x1 = slope * (x1 - x0) := by
    calc
      x2 - x1 = (slope * x1 + intercept) - (slope * x0 + intercept) := by rw [h1, h0]
      _ = slope * (x1 - x0) := by ring1
  have d2 : x0 - x2 = slope * (x2 - x1) := by
    calc
      x0 - x2 = (slope * x2 + intercept) - (slope * x1 + intercept) := by rw [h2, h1]
      _ = slope * (x2 - x1) := by ring1
  calc
    (1 + slope + slope * slope) * (x1 - x0)
        = (x1 - x0) + slope * (x1 - x0) + slope * (slope * (x1 - x0)) := by ring1
    _ = (x1 - x0) + (x2 - x1) + slope * (x2 - x1) := by rw [← d1]
    _ = (x1 - x0) + (x2 - x1) + (x0 - x2) := by rw [← d2]
    _ = 0 := by ring1

/-- Over any explicit field `K` where `1 + a + a² ≠ 0`, every affine three-cycle collapses
to a fixed point (`x1 = x0` and `x2 = x0`). -/
theorem threeCycle_collapse {K : Type*} [ExplicitField K]
    (slope intercept x0 x1 x2 : K)
    (hFactor : 1 + slope + slope * slope ≠ 0)
    (h0 : slope * x0 + intercept = x1)
    (h1 : slope * x1 + intercept = x2)
    (h2 : slope * x2 + intercept = x0) :
    x1 = x0 ∧ x2 = x0 := by
  have hProd := cycleFactor_mul_diff_eq_zero slope intercept x0 x1 x2 h0 h1 h2
  have hDiff : x1 - x0 = 0 := by
    calc
      x1 - x0 = 1 * (x1 - x0) := by ring1
      _ = ((1 + slope + slope * slope) * (1 + slope + slope * slope)⁻¹) * (x1 - x0) := by
          rw [ExplicitField.mul_inv_cancel _ hFactor]
      _ = (1 + slope + slope * slope)⁻¹ * ((1 + slope + slope * slope) * (x1 - x0)) := by ring1
      _ = (1 + slope + slope * slope)⁻¹ * 0 := by rw [hProd]
      _ = 0 := by ring1
  have hx1 : x1 = x0 := by
    calc
      x1 = (x1 - x0) + x0 := by ring1
      _ = 0 + x0 := by rw [hDiff]
      _ = x0 := by ring1
  have hx2 : x2 = x0 := by
    calc
      x2 = slope * x1 + intercept := h1.symm
      _ = slope * x0 + intercept := by rw [hx1]
      _ = x1 := h0
      _ = x0 := hx1
  exact ⟨hx1, hx2⟩

/-- Over any explicit field `K` with a positive cone `Pos` (i.e., any ordered explicit field),
`1 + a + a²` is nonzero for every `a : K` because `4(1 + a + a²) = (2a + 1)² + 3 > 0`. -/
theorem cycleFactor_ne_zero_ordered {K : Type*} [ExplicitField K]
    (Pos : K → Prop)
    (hOne : Pos 1)
    (hAdd : ∀ {u v : K}, Pos u → Pos v → Pos (u + v))
    (hMul : ∀ {u v : K}, Pos u → Pos v → Pos (u * v))
    (hNotZero : ¬ Pos 0)
    (hTri : ∀ u : K, u = 0 ∨ Pos u ∨ Pos (-u))
    (slope : K) :
    1 + slope + slope * slope ≠ 0 := by
  have hTwo : Pos (1 + 1 : K) := hAdd hOne hOne
  have hThree : Pos (1 + 1 + 1 : K) := hAdd hTwo hOne
  have hSqNonneg : (2 * slope + 1) * (2 * slope + 1) = 0 ∨ Pos ((2 * slope + 1) * (2 * slope + 1)) := by
    rcases hTri (2 * slope + 1) with h0 | hPos | hNeg
    · exact Or.inl (by rw [h0]; ring1)
    · exact Or.inr (hMul hPos hPos)
    · exact Or.inr (by
        have hEq : (-(2 * slope + 1)) * (-(2 * slope + 1)) = (2 * slope + 1) * (2 * slope + 1) := by ring1
        rw [← hEq]; exact hMul hNeg hNeg)
  have hFourPos : Pos (4 * (1 + slope + slope * slope)) := by
    have hId : 4 * (1 + slope + slope * slope) = (2 * slope + 1) * (2 * slope + 1) + (1 + 1 + 1) := by ring1
    rw [hId]
    rcases hSqNonneg with h0 | hPos
    · rw [h0, zero_add]; exact hThree
    · exact hAdd hPos hThree
  intro hZero
  rw [hZero, mul_zero] at hFourPos
  exact hNotZero hFourPos

/-- Over any ordered explicit field, no affine map admits a nontrivial three-cycle. -/
theorem threeCycleImpossible_ordered {K : Type*} [ExplicitField K]
    (Pos : K → Prop)
    (hOne : Pos 1)
    (hAdd : ∀ {u v : K}, Pos u → Pos v → Pos (u + v))
    (hMul : ∀ {u v : K}, Pos u → Pos v → Pos (u * v))
    (hNotZero : ¬ Pos 0)
    (hTri : ∀ u : K, u = 0 ∨ Pos u ∨ Pos (-u))
    (slope intercept x0 x1 x2 : K)
    (h0 : slope * x0 + intercept = x1)
    (h1 : slope * x1 + intercept = x2)
    (h2 : slope * x2 + intercept = x0)
    (hNe : x1 ≠ x0) : False :=
  hNe (threeCycle_collapse slope intercept x0 x1 x2
    (cycleFactor_ne_zero_ordered Pos hOne hAdd hMul hNotZero hTri slope) h0 h1 h2).1

/-- Over `ℚ`, no affine map admits a nontrivial three-cycle. -/
theorem threeCycleImpossible_rational (slope intercept x0 x1 x2 : Rational)
    (h0 : slope * x0 + intercept = x1)
    (h1 : slope * x1 + intercept = x2)
    (h2 : slope * x2 + intercept = x0)
    (hNe : x1 ≠ x0) : False :=
  hNe (threeCycle_collapse slope intercept x0 x1 x2 (cycleFactor_ne_zero slope) h0 h1 h2).1

/-- Over `ℚ[i]` (`Canonical`), no affine map with rational slope admits a nontrivial three-cycle. -/
theorem threeCycleImpossible_gaussian (slope : Rational) (intercept x0 x1 x2 : Canonical)
    (h0 : (⟨slope, 0⟩ : Canonical) * x0 + intercept = x1)
    (h1 : (⟨slope, 0⟩ : Canonical) * x1 + intercept = x2)
    (h2 : (⟨slope, 0⟩ : Canonical) * x2 + intercept = x0)
    (hNe : x1 ≠ x0) : False := by
  let alpha : Canonical := ⟨slope, 0⟩
  have hFactor : 1 + alpha + alpha * alpha ≠ 0 := by
    intro zero
    have hRe : (1 + alpha + alpha * alpha).re = 1 + slope + slope * slope := by
      rewrite [Purelib.Data.Gaussian.Basic.add_re, Purelib.Data.Gaussian.Basic.add_re,
        Purelib.Data.Gaussian.Basic.mul_re, Purelib.Data.Gaussian.Basic.one_re]
      change 1 + slope + (slope * slope - 0 * 0) = _
      ring1
    exact cycleFactor_ne_zero slope (hRe.symm.trans (congrArg Canonical.re zero))
  exact hNe (threeCycle_collapse alpha intercept x0 x1 x2 hFactor h0 h1 h2).1

end Purelib.Dynamics.Affine
