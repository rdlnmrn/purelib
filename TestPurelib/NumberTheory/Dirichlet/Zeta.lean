module

import Purelib.Calculus.Analytic.ComplexVal
import Purelib.Calculus.Analytic.ComplexVal.OperationalEquivalence
import Purelib.Calculus.Analytic.ComplexVal.Cursor
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.NumberTheory.Dirichlet.Character
import Purelib.NumberTheory.Dirichlet.ComplexExp
import Purelib.NumberTheory.Dirichlet.ComplexLog
import Purelib.NumberTheory.Dirichlet.ComplexLog.Horner
import Purelib.NumberTheory.Dirichlet.EulerProduct
import Purelib.NumberTheory.Dirichlet.EulerProduct.Division
import Purelib.Data.CCL.Name.Boxed.Apart.Division
import Purelib.NumberTheory.Dirichlet.Zeta
import Purelib.NumberTheory.Dirichlet.ZetaContinuation

/-! Sharp exponential readback, Dirichlet functional identities, Euler products and zeta continuation. -/

namespace TestPurelib.NumberTheory.Dirichlet.Zeta

open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Dirichlet

/-- Readbacks at independently chosen prefix lengths can be cancelled across the supplied sharp comparison. -/
example (source : Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed) (x y : ComplexVal)
    (i j : Nat) (same : Eqv x y) :
    Eqv (ComplexVal.sub (ComplexVal.add x (ofChannel source i)) (ofChannel source j)) y := by
  fail_if_success ccl_equiv
  ccl_equiv [same]

private def chi4G : DirichletChar 4 Canonical := DirichletChar.mapInt DirichletChar.chi4

private theorem chi4G_periodSum_zero : chi4G.periodSum = 0 := by
  decide +kernel

/-- Complex exponential satisfies `exp(0) ≈ 1` and `exp(z) * exp(-z) ≈ 1`. -/
theorem regression_expVal_basic :
    Eqv (expVal ComplexVal.zero) ComplexVal.one ∧
      Eqv (ComplexVal.mul (expVal (ofGaussian ⟨1, 2⟩)) (expVal (ComplexVal.neg (ofGaussian ⟨1, 2⟩))))
        ComplexVal.one :=
  ⟨expVal_zero, expVal_neg_mul (ofGaussian ⟨1, 2⟩)⟩

/-- The public evaluator reads the native CCL output for the original input and the exact request. -/
theorem regression_expVal_native_read (z : ComplexVal) (e : Rational) (he : 0 < e) :
    (expVal z).approx e he =
      (cursorReading (Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent.exp z.toChannel.name)
        e he 0).val :=
  expVal_approx z e he

/-- Pure imaginary exponential has unit norm bound `|exp(3i)| ≤ 1`. -/
theorem regression_expVal_imag_unit :
    NormLe (expVal (ofGaussian ⟨0, 3⟩)) 1 :=
  expVal_imag_normLe 3

/-- The reduced native logarithm at the boundary `1/3` exponentiates back to two at every bit count. -/
theorem regression_logTwo_native_inverse (bits : Nat) :
    let point := Purelib.Data.Gaussian.RationalEmbedding.realPoint (1 / 3)
    let source := Purelib.Approximation.Gaussian.Logarithm.Local.Primitive.source point (by decide)
    Eqv (expVal (ofChannel (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.ofApproximation
      source.toApproximation) bits)) (ofGaussian ⟨2, 0⟩) :=
  expVal_horner_cayley (1 / 3) (by decide) bits

/-- At the reflected chart boundary the native logarithm exponentiates to one half at every bit count. -/
theorem regression_logHalf_native_inverse (bits : Nat) :
    Eqv (expVal (localLogVal (-1 / 3) (by decide) bits)) (ofGaussian ⟨1 / 2, 0⟩) :=
  expVal_horner_cayley (-1 / 3) (by decide) bits

/-- Every requested tolerance for a natural logarithm reads the original integer's automatic CCL chart. -/
theorem regression_logNat_native_reading (n : Nat) (hn : 1 ≤ n) (eps : Rational) (he : 0 < eps) :
    (logNat n hn).approx eps he =
      (cursorReading (Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent.exact
        (n : Rational) (Purelib.Data.Rat.Fraction.Cast.Order.natCast_pos_direct hn)) eps he 0).val :=
  logNat_approx n hn eps he

/-- Exact logarithm identities `exp(log 6) ≈ 6` and `log(2 * 3) ≈ log 2 + log 3`. -/
theorem regression_logNat_identities :
    Eqv (expVal (logNat 6 (by decide))) (ofGaussian ⟨((6 : Nat) : Rational), 0⟩) ∧
      Eqv (logNat (2 * 3) (by decide))
        (ComplexVal.add (logNat 2 (by decide)) (logNat 3 (by decide))) :=
  ⟨expVal_logNat 6 (by decide), logNat_mul (by decide) (by decide)⟩

/-- Complex power laws `(2 * 3)^{-s} ≈ 2^{-s} * 3^{-s}` and exact integer specialization `3^{-2} ≈ 1/9`. -/
theorem regression_natPow_identities :
    Eqv (natPow (2 * 3) (by decide) (ofGaussian ⟨1 / 2, 14⟩))
      (ComplexVal.mul (natPow 2 (by decide) (ofGaussian ⟨1 / 2, 14⟩))
        (natPow 3 (by decide) (ofGaussian ⟨1 / 2, 14⟩))) ∧
      Eqv (natPow 3 (by decide) (ofGaussian ⟨((2 : Nat) : Rational), 0⟩))
        (ofGaussian ⟨1 / ((3 : Nat) : Rational) ^ 2, 0⟩) :=
  ⟨natPow_mul (by decide) (by decide) (ofGaussian ⟨1 / 2, 14⟩),
    natPow_ofNat 3 (by decide) 2⟩

/-- Tightened quadratic Taylor bound at `r = 1`: `|exp(1) - 2| ≤ 1^2`. -/
theorem regression_expVal_taylor_unit :
    NormLe (ComplexVal.sub (expVal ComplexVal.one) (ComplexVal.add ComplexVal.one ComplexVal.one))
      ((1 : Rational) ^ 2) :=
  expVal_taylor_quad (by decide +kernel) (by decide +kernel) normLe_one

/-- `riemannZeta` agrees with `dirichletL` of the trivial character at `s = 2 + 3i`. -/
theorem regression_riemannZeta_eqv_trivial :
    Eqv (riemannZeta ⟨2, 3⟩ (by decide +kernel))
      (dirichletL (DirichletChar.trivial (R := Canonical)) ⟨2, 3⟩ (by decide +kernel)) :=
  riemannZeta_eqv_dirichletL_trivial ⟨2, 3⟩ (by decide +kernel)

/-- Non-principal `dirichletLNonPrincipal` for `χ₄` is well-defined at `s = 1` (Leibniz `L(1, χ₄)`)
and agrees with `dirichletL` at `s = 2` (with zero manual character-norm proofs). -/
theorem regression_dirichletLNonPrincipal_chi4 :
    Eqv (dirichletLNonPrincipal chi4G chi4G_periodSum_zero ⟨2, 0⟩ (by decide +kernel))
      (dirichletL chi4G ⟨2, 0⟩ (by decide +kernel)) ∧
      Eqv (dirichletLNonPrincipal chi4G chi4G_periodSum_zero ⟨1, 0⟩ (by decide +kernel))
        (dirichletLNonPrincipal chi4G chi4G_periodSum_zero ⟨1, 0⟩ (by decide +kernel)) :=
  ⟨dirichletLNonPrincipal_eqv_dirichletL chi4G chi4G_periodSum_zero ⟨2, 0⟩ (by decide +kernel),
    eqv_refl _⟩

/-- Eta-zeta identity `η(2 + i) ≈ (1 - 2 · 2^{-(2 + i)}) · ζ(2 + i)`. -/
theorem regression_dirichletEta_eqv_zeta :
    Eqv (dirichletEta ⟨2, 1⟩ (by decide +kernel))
      (ComplexVal.mul
        (ComplexVal.sub ComplexVal.one
          (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by decide) (ofGaussian ⟨2, 1⟩))))
        (riemannZeta ⟨2, 1⟩ (by decide +kernel))) :=
  dirichletEta_eqv_riemannZeta_mul ⟨2, 1⟩ (by decide +kernel)

/-- Box-sieve Euler product quantitative certificate for `ζ(2)`. -/
theorem regression_euler_product_zeta2 :
    let P := (condBase (2 : Rational)) ^ 2
    NormLe
      (ComplexVal.sub
        (ComplexVal.mul (eulerProdAntiVal (DirichletChar.trivial (R := Canonical)) P ⟨2, 0⟩)
          (dirichletL (DirichletChar.trivial (R := Canonical)) ⟨2, 0⟩ (by decide +kernel)))
        ComplexVal.one)
      (2 * ((condBase (2 : Rational) : Nat) : Rational) / ((2 ^ 2 : Nat) : Rational)) :=
  euler_product_dirichletL (DirichletChar.trivial (R := Canonical))
    ⟨2, 0⟩ (by decide +kernel) 2 ((condBase (2 : Rational)) ^ 2) (Nat.le_refl _)

/-- Constructive non-vanishing of `ζ(s)` and `L(s, χ₄)` on `Re(s) > 1`. -/
theorem regression_nonvanishing_re_gt_one :
    (∃ δ : Rational, 0 < δ ∧ NormGe (riemannZeta ⟨3 / 2, 10⟩ (by decide +kernel)) δ) ∧
      (∃ δ : Rational, 0 < δ ∧
        NormGe (dirichletL chi4G ⟨2, 0⟩ (by decide +kernel)) δ) :=
  ⟨riemannZeta_nonvanishing_re_gt_one ⟨3 / 2, 10⟩ (by decide +kernel),
    dirichletL_nonvanishing_re_gt_one chi4G ⟨2, 0⟩ (by decide +kernel)⟩

open Purelib.Data.CCL.Name in
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent) in
/-- The Euler-product floor separates every later enclosing ball of the supplied boxed L-value. -/
example {q : Nat} (χ : DirichletChar q Canonical) (s : Canonical) (right : 1 < s.re)
    (name : Boxed.Process.ProgressiveName)
    (agrees : NamedEquivalent (Boxed.Approximation.ProgressiveName.toNamed name)
      (dirichletL χ s right).toChannel.name) :
    Σ state : name.State, Boxed.Apart (name.fromState state) :=
  Boxed.Apart.ofDivisionPrepared name (dirichletLPrepared χ s right) agrees

/-- Unconditional critical-strip `riemannZetaStrip` on the critical line `Re(s) = 1/2` satisfies
the defining identity `(1 - 2 · 2^{-s}) · ζ(s) ≈ η(s)` at `s = 1/2 + 14i`. -/
theorem regression_riemannZetaStrip_critical_line :
    let s : Canonical := ⟨1 / 2, 14⟩
    Eqv
      (ComplexVal.mul
        (ComplexVal.sub ComplexVal.one
          (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by decide) (ofGaussian s))))
        (riemannZetaStrip s (by decide +kernel) (by decide +kernel)))
      (dirichletEta s (by decide +kernel)) :=
  riemannZetaStrip_mul_factor ⟨1 / 2, 14⟩ (by decide +kernel) (by decide +kernel)

/-- Global simple-pole / integral-test bound holds for all `σ > 1`, verified both near the pole
(`σ = 11 / 10`) and beyond `2` (`σ = 3`). -/
theorem regression_simple_pole_residue :
    NormLe
        (ComplexVal.sub
          (ComplexVal.mul (ofGaussian ⟨(11 / 10 : Rational) - 1, 0⟩)
            (riemannZeta ⟨11 / 10, 0⟩ (by decide +kernel)))
          ComplexVal.one)
        ((11 / 10 : Rational) - 1) ∧
      NormLe
        (ComplexVal.sub
          (ComplexVal.mul (ofGaussian ⟨(3 : Rational) - 1, 0⟩)
            (riemannZeta ⟨3, 0⟩ (by decide +kernel)))
          ComplexVal.one)
        ((3 : Rational) - 1) :=
  ⟨riemannZeta_simple_pole_residue (by decide +kernel),
    riemannZeta_simple_pole_residue (by decide +kernel)⟩

end TestPurelib.NumberTheory.Dirichlet.Zeta
