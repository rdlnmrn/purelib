module

import Purelib.Algebra.Box
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.NumberTheory.Dirichlet.Bernoulli
import Purelib.NumberTheory.Dirichlet.Character
import Purelib.NumberTheory.Dirichlet.EulerBox
import Purelib.NumberTheory.Dirichlet.RatSeries

/-!
# Regressions for the exact rational Box-Dirichlet tier (zero `ComplexVal`/`CCL` imports)

Verifies Tier 0 (`Box`, `EulerBox`, `Character`, `Bernoulli`) and Tier 1 (`RatSeries`) strictly
without importing `ComplexVal`, `CCL`, or `Approximation.*`:
- Definitional Box-arithmetic Möbius function, Sieve of Eratosthenes, Möbius inversion, level-3
  `primeFactorBox`, and exact `finite_euler_product_eval`;
- Exact algebraic Dirichlet characters (`chi3`, `chi4`, `chi5`), parity, and orthogonality;
- Exact Bernoulli numbers, Faulhaber's formula, algebraic reflection `B_n(1 - x) = (-1)^n B_n(x)`,
  and exact rational negative-integer values `ζ(1 - n)` and `L(1 - n, χ)` with trivial zeros;
- Rational partial sums, doubling law, telescoping tails, rational `1/4` non-vanishing, Abel `k = 1`
  tail bound, Box Euler product quantitative bound, and exact rational `expRat` / `natLogArg`.
-/

namespace TestPurelib.NumberTheory.Dirichlet.RationalTier

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Dirichlet

/-- `primesUpTo 12` enumerates `[2, 3, 5, 7, 11]`. -/
theorem regression_primesUpTo_12 : primesUpTo 12 = [2, 3, 5, 7, 11] := by
  decide +kernel

/-- Definitional Box-arithmetic Möbius function values `μ(1)..μ(12)`. -/
theorem regression_mobius_samples :
    mobius 1 = 1 ∧ mobius 2 = -1 ∧ mobius 3 = -1 ∧ mobius 4 = 0 ∧
      mobius 5 = -1 ∧ mobius 6 = 1 ∧ mobius 7 = -1 ∧ mobius 8 = 0 ∧
      mobius 9 = 0 ∧ mobius 10 = 1 ∧ mobius 11 = -1 ∧ mobius 12 = 0 := by
  decide +kernel

/-- Box-arithmetic Sieve of Eratosthenes: in `mobiusBoxUpTo 5 ^ zetaTrunc 12`, `7` and `11` survive
with coefficient `1` while multiples of `2, 3, 5` vanish. -/
theorem regression_box_sieve_samples :
    (Box.caret (mobiusBoxUpTo 5) (zetaTrunc 12)).coeff (Box.ofNat 1) = 1 ∧
      (Box.caret (mobiusBoxUpTo 5) (zetaTrunc 12)).coeff (Box.ofNat 6) = 0 ∧
      (Box.caret (mobiusBoxUpTo 5) (zetaTrunc 12)).coeff (Box.ofNat 7) = 1 ∧
      (Box.caret (mobiusBoxUpTo 5) (zetaTrunc 12)).coeff (Box.ofNat 11) = 1 ∧
      (Box.caret (mobiusBoxUpTo 5) (zetaTrunc 12)).coeff (Box.ofNat 12) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_mobiusBox_caret_zetaTrunc (by decide) (by decide)]; decide +kernel
  · rw [coeff_mobiusBox_caret_zetaTrunc (by decide) (by decide)]; decide +kernel
  · rw [coeff_mobiusBox_caret_zetaTrunc (by decide) (by decide)]; decide +kernel
  · rw [coeff_mobiusBox_caret_zetaTrunc (by decide) (by decide)]; decide +kernel
  · rw [coeff_mobiusBox_caret_zetaTrunc (by decide) (by decide)]; decide +kernel

/-- Möbius inversion `(μ * 1)(n) = δ₁(n)` at `n = 0, 1, 6, 12` (unconditional for all `n`). -/
theorem regression_mobius_conv_one_samples :
    dirichletConv mobius (zetaFn (R := Int)) 0 = 0 ∧
      dirichletConv mobius (zetaFn (R := Int)) 1 = 1 ∧
      dirichletConv mobius (zetaFn (R := Int)) 6 = 0 ∧
      dirichletConv mobius (zetaFn (R := Int)) 12 = 0 :=
  ⟨mobius_conv_one 0, mobius_conv_one 1, mobius_conv_one 6, mobius_conv_one 12⟩

/-- Exact Box Euler cancellation: `mobiusBoxUpTo 5 ^ eulerBoxTrunc 5 2` has delta coefficients
for every `n < 2^(2 + 1) = 8` (including `n = 0, 1, 4, 7`). -/
theorem regression_euler_box_cancellation :
    (Box.caret (mobiusBoxUpTo 5) (eulerBoxTrunc 5 2)).coeff (Box.ofNat 0) = 0 ∧
      (Box.caret (mobiusBoxUpTo 5) (eulerBoxTrunc 5 2)).coeff (Box.ofNat 1) = 1 ∧
      (Box.caret (mobiusBoxUpTo 5) (eulerBoxTrunc 5 2)).coeff (Box.ofNat 4) = 0 ∧
      (Box.caret (mobiusBoxUpTo 5) (eulerBoxTrunc 5 2)).coeff (Box.ofNat 7) = 0 :=
  ⟨coeff_mobiusBox_caret_eulerBoxTrunc (P := 5) (K := 2) (n := 0) (by decide),
    coeff_mobiusBox_caret_eulerBoxTrunc (P := 5) (K := 2) (n := 1) (by decide),
    coeff_mobiusBox_caret_eulerBoxTrunc (P := 5) (K := 2) (n := 4) (by decide),
    coeff_mobiusBox_caret_eulerBoxTrunc (P := 5) (K := 2) (n := 7) (by decide)⟩

/-- Level-3 prime-factorization box maps multiplication to box addition and `pfWrap` to `Box.mul`. -/
theorem regression_primeFactorBox_mul :
    primeFactorBox (6 * 10) = primeFactorBox 6 + primeFactorBox 10 ∧
      pfWrap 6 * pfWrap 10 = pfWrap (6 * 10) :=
  ⟨primeFactorBox_mul (by decide) (by decide), pfWrap_mul (by decide) (by decide)⟩

/-- Exact Dirichlet character parities and vanishing period sums for `χ₃`, `χ₄`, `χ₅`. -/
theorem regression_characters_small :
    DirichletChar.chi3.IsOdd ∧ DirichletChar.chi4.IsOdd ∧ DirichletChar.chi5.IsEven ∧
      DirichletChar.chi3.periodSum = 0 ∧ DirichletChar.chi4.periodSum = 0 ∧
      DirichletChar.chi5.periodSum = 0 :=
  ⟨DirichletChar.chi3_isOdd, DirichletChar.chi4_isOdd, DirichletChar.chi5_isEven,
    DirichletChar.periodSum_small_quadratics.1,
    DirichletChar.periodSum_small_quadratics.2.1,
    DirichletChar.periodSum_small_quadratics.2.2⟩

/-- Exact Bernoulli numbers, odd vanishing, and negative-integer zeta/L values with trivial zeros. -/
theorem regression_bernoulli_and_special_values :
    bernoulli 0 = 1 ∧ bernoulli 1 = -(1 / 2) ∧ bernoulli 2 = 1 / 6 ∧
      bernoulli 3 = 0 ∧ bernoulli 5 = 0 ∧
      zetaNegInt 1 = -(1 / 2) ∧ zetaNegInt 2 = -(1 / 12) ∧
      zetaNegInt 3 = 0 ∧ zetaNegInt 5 = 0 ∧
      dirichletLNegInt 1 (DirichletChar.mapInt DirichletChar.chi4) = 1 / 2 ∧
      dirichletLNegInt 2 (DirichletChar.mapInt DirichletChar.chi5) = -(2 / 5) :=
  ⟨bernoulli_samples.1, bernoulli_samples.2.1, bernoulli_samples.2.2.1,
    bernoulli_odd_eq_zero 0, bernoulli_odd_eq_zero 1,
    zetaNegInt_samples.1, zetaNegInt_samples.2.1,
    zetaNegInt_trivial_zero 0, zetaNegInt_trivial_zero 1,
    dirichletLNegInt_samples.2.1, dirichletLNegInt_samples.2.2⟩

/-- Purely algebraic Bernoulli reflection `B_4(1 - 1/3) = B_4(1/3)`. -/
theorem regression_bernoulliPoly_reflection :
    bernoulliPoly 4 (1 - (1 / 3 : Rational)) = bernoulliPoly 4 (1 / 3) := by
  have h := bernoulliPoly_one_sub 4 (1 / 3 : Rational)
  have hOne : (-1 : Rational) ^ 4 = 1 := by decide +kernel
  rw [hOne, _root_.one_mul] at h
  exact h

/-- Faulhaber's formula at `m = 3, N = 5`: `∑_{k=0}^4 k³ = (B₄(5) - B₄(0)) / 4`. -/
theorem regression_faulhaber_cubes :
    Prefix.prefixSum 5 (fun k => ((k : Nat) : Rational) ^ 3) =
      (bernoulliPoly 4 ((5 : Nat) : Rational) - bernoulliPoly 4 0) / ((4 : Nat) : Rational) :=
  faulhaber_power_sum 3 5

/-- Rational doubling law for the alternating eta partial sum at `N = 4, k = 2`. -/
theorem regression_etaPartial_doubling :
    etaPartial (2 * 4) 2 =
      zetaPartial (2 * 4) 2 - 2 * (1 / ((2 : Nat) : Rational) ^ 2) * zetaPartial 4 2 :=
  etaPartial_doubling 4 2

/-- Rational non-vanishing lower bound `L_N(3, χ₄) ≥ 1/4` with automatic unit-interval bound. -/
theorem regression_dirichletLPartial_ge_quarter :
    (1 / 4 : Rational) ≤ dirichletLPartial (DirichletChar.mapInt DirichletChar.chi4) 10 3 :=
  dirichletLPartial_ge_quarter (DirichletChar.mapInt DirichletChar.chi4) (by decide) (by decide)

/-- Sharp rational Abel tail bound at `k = 1` for Leibniz `L(1, χ₄)` with automatic character bound:
`|L_{20}(1, χ₄) - L_{10}(1, χ₄)| ≤ 4 / 11`. -/
theorem regression_abel_tail_leibniz :
    -(((4 : Nat) : Rational) / ((10 + 1 : Nat) : Rational) ^ 1) ≤
        dirichletLPartial (DirichletChar.mapInt DirichletChar.chi4) 20 1 -
          dirichletLPartial (DirichletChar.mapInt DirichletChar.chi4) 10 1 ∧
      dirichletLPartial (DirichletChar.mapInt DirichletChar.chi4) 20 1 -
          dirichletLPartial (DirichletChar.mapInt DirichletChar.chi4) 10 1 ≤
        ((4 : Nat) : Rational) / ((10 + 1 : Nat) : Rational) ^ 1 :=
  dirichletLPartial_abel_tail_le (DirichletChar.mapInt DirichletChar.chi4)
    (by decide +kernel) (by decide) 1

/-- Quantitative Box Euler product bound at `k = 2, P = 5, K = 2, N = 10` (`5 < 2^(2 + 1) = 8`,
requiring only logarithmic depth `K = 2` instead of `K ≥ 5`). -/
theorem regression_rat_euler_product_bound :
    -(1 / (((2 - 1 : Nat) : Rational) * ((5 : Nat) : Rational) ^ (2 - 1))) ≤
        eulerProdGeom (DirichletChar.trivial (R := Rational)) 5 2 2 -
          dirichletLPartial (DirichletChar.trivial (R := Rational)) 10 2 ∧
      eulerProdGeom (DirichletChar.trivial (R := Rational)) 5 2 2 -
          dirichletLPartial (DirichletChar.trivial (R := Rational)) 10 2 ≤
        1 / (((2 - 1 : Nat) : Rational) * ((5 : Nat) : Rational) ^ (2 - 1)) :=
  eulerProdGeom_sub_dirichletLPartial_le (DirichletChar.trivial (R := Rational))
    (P := 5) (K := 2) (N := 10) (k := 2) (by decide) (by decide) (by decide) (by decide)

/-- Exact rational hyperbolic-tangent addition law for `natLogArg (2 * 3)`. -/
theorem regression_natLogArg_mul :
    natLogArg (2 * 3) = (natLogArg 2 + natLogArg 3) / (1 + natLogArg 2 * natLogArg 3) :=
  natLogArg_mul (by decide) (by decide)

end TestPurelib.NumberTheory.Dirichlet.RationalTier
