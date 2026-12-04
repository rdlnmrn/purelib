module

public import Purelib.Examples.Dynamics.Interval.LogisticThreeCycle
public import Purelib.Dynamics.Interval
public import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.RootIsolation.Real.Bank
import Purelib.Approximation.Gaussian.Geometric.SignBracket
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Interval
import Purelib.Approximation.Gaussian.Name.RealInterval
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Polynomial.Approximation.Gaussian.Residual.Localization
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Dense.Rational.RootCandidates
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Validated period-three input for the nonrational logistic three-cycle

Constructs `logisticInput` on demand from the three real roots of the monic
cubic `x³ - (7/4)*x² + (7/8)*x - 7/64` (`cycleFactor / 64`) isolated via
`Purelib.RootIsolation.Real.tryIsolate` on `[3/16, 19/100]`, `[3/5, 5/8]`, and
`[15/16, 1]`. Operational cycle identities `P(x_i) ≃ x_{i+1}` are certified
directly on the isolated complex boxes using `image_identity` and the uniform
secant lower bound of `monicCycleFactor`, avoiding any `FTA` localization or
resultant elimination at runtime, while retaining certified nonrationality of
the starting channel and `logisticOrbit n` for every positive `n`.
-/

public section
namespace Purelib.Examples.Dynamics.Interval.LogisticThreeCycle

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Interval.SignBracket (Bracket)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation.CoherentRoot (CertifiedName)
open Purelib.Dynamics.Interval

/-- The monic cubic `x³ - (7/4)*x² + (7/8)*x - 7/64`, equal to `cycleFactor / 64`. -/
private abbrev monicCycleFactor : Ascending.Rational.Basic.CoefficientPolynomial :=
  ⟨[-(7 / 64), 7 / 8, -(7 / 4), 1]⟩

/-- The dense rational representation of `monicCycleFactor`. -/
private abbrev monicCubicDense : Basic.CoordinatePolynomial := Ascending.ofAscending monicCycleFactor

/-- The Gaussian polynomial representation of `monicCycleFactor`. -/
private abbrev monicCubicPoly : CoefficientPolynomial := Map.Gaussian.gaussianPolynomial monicCubicDense

/-- The Gaussian polynomial representation of the logistic map `4*x*(1-x)`. -/
private abbrev mapPoly : CoefficientPolynomial :=
  Map.Gaussian.gaussianPolynomial (Ascending.ofAscending logistic)

/-- The Gaussian polynomial representation of `imageCofactor`. -/
private abbrev imageCofactorPoly : CoefficientPolynomial :=
  Map.Gaussian.gaussianPolynomial (Ascending.ofAscending imageCofactor)

/-- The Gaussian polynomial representation of `returnCofactor`. -/
private abbrev returnCofactorPoly : CoefficientPolynomial :=
  Map.Gaussian.gaussianPolynomial (Ascending.ofAscending returnCofactor)

/-- Monotone first bracket `[3/16, 19/100]` for `monicCycleFactor`. -/
private abbrev firstSpan : Interval.Bounds := ⟨3 / 16, 19 / 100, by decide +kernel⟩

/-- Monotone second bracket `[3/5, 5/8]` for `monicCycleFactor`. -/
private abbrev secondSpan : Interval.Bounds := ⟨3 / 5, 5 / 8, by decide⟩

/-- Monotone third bracket `[15/16, 31/32]` strictly inside `(0, 1)` for `monicCycleFactor`. -/
private abbrev thirdSpan : Interval.Bounds := ⟨15 / 16, 31 / 32, by decide +kernel⟩

/-- Complex secant quotient `(f(z) - f(w)) / (z - w) = (z² + zw + w²) - (7/4)(z + w) + 7/8`. -/
private def monicSecant (z w : Canonical) : Canonical :=
  (z * z + z * w + w * w) - (Cast.CoordinateTaylor.ofCoordinate (7 / 4)) * (z + w) +
    Cast.CoordinateTaylor.ofCoordinate (7 / 8)

/-- Explicit Gaussian evaluation of `monicCubicPoly`. -/
private theorem eval_monicCubicPoly (z : Canonical) :
    monicCubicPoly.eval z =
      ((z * z * z) - Cast.CoordinateTaylor.ofCoordinate (7 / 4) * (z * z) +
        Cast.CoordinateTaylor.ofCoordinate (7 / 8) * z) - Cast.CoordinateTaylor.ofCoordinate (7 / 64) := by
  change ((((0 * z + Cast.CoordinateTaylor.ofCoordinate 1) * z +
    Cast.CoordinateTaylor.ofCoordinate (-(7 / 4))) * z +
    Cast.CoordinateTaylor.ofCoordinate (7 / 8)) * z +
    Cast.CoordinateTaylor.ofCoordinate (-(7 / 64))) = _
  apply ext <;>
    (simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
      Canonical.mul_re, Canonical.mul_im, Canonical.zero_re, Canonical.zero_im,
      Cast.CoordinateTaylor.ofCoordinate]; ring1)

/-- Explicit Gaussian evaluation of `mapPoly`. -/
private theorem eval_mapPoly (z : Canonical) :
    mapPoly.eval z =
      ⟨4 * z.re * (1 - z.re) + 4 * z.im ^ 2, 4 * (1 - 2 * z.re) * z.im⟩ := by
  change (((0 * z + Cast.CoordinateTaylor.ofCoordinate (-4)) * z +
    Cast.CoordinateTaylor.ofCoordinate 4) * z +
    Cast.CoordinateTaylor.ofCoordinate 0) = _
  apply ext <;>
    (simp only [Canonical.add_re, Canonical.add_im,
      Canonical.mul_re, Canonical.mul_im, Canonical.zero_re, Canonical.zero_im,
      Cast.CoordinateTaylor.ofCoordinate]; ring1)

/-- Complex difference factorization `f(z) - f(w) = (z - w) * monicSecant z w`. -/
private theorem monicCubicPoly_sub_eq (z w : Canonical) :
    monicCubicPoly.eval z - monicCubicPoly.eval w = (z - w) * monicSecant z w := by
  rw [eval_monicCubicPoly, eval_monicCubicPoly]
  unfold monicSecant
  apply ext <;>
    (simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
      Canonical.mul_re, Canonical.mul_im, Cast.CoordinateTaylor.ofCoordinate]; ring1)

/-- Shared integer-cast helpers for `cycleFactor` coefficients. -/
private theorem cast_56 : (56 : Rational) = Fraction.Cast.fromInt 56 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 56

private theorem cast_64 : (64 : Rational) = Fraction.Cast.fromInt 64 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 64

private theorem cast_112 : (112 : Rational) = Fraction.Cast.fromInt 112 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 112

/-- Scalar identity linking `cycleFactor` and `monicCycleFactor`. -/
private theorem cycleFactor_eq_sixtyFour_mul_monic (x : Rational) :
    scalarEval x cycleFactor = 64 * scalarEval x monicCycleFactor := by
  have h0 : (64 : Rational) * -(7 / 64) = -7 := by rw [cast_64]; decide
  have h1 : (64 : Rational) * (7 / 8) = 56 := by rw [cast_64, cast_56]; decide
  have h2 : (64 : Rational) * -(7 / 4) = -112 := by rw [cast_64, cast_112]; decide
  change -7 + x * (56 + x * (-112 + x * (64 + x * 0))) =
    64 * (-(7 / 64) + x * (7 / 8 + x * (-(7 / 4) + x * (1 + x * 0))))
  calc -7 + x * (56 + x * (-112 + x * (64 + x * 0)))
      = (64 * -(7 / 64)) + x * ((64 * (7 / 8)) + x * ((64 * -(7 / 4)) + x * (64 + x * 0))) := by
          rw [h0, h1, h2]
    _ = 64 * (-(7 / 64) + x * (7 / 8 + x * (-(7 / 4) + x * (1 + x * 0)))) := by ring1

/-- Complex integer-coefficient identity `64 * monicCubicPoly(z) = 64z³ - 112z² + 56z - 7`. -/
private theorem sixtyFour_mul_monicCubicPoly (z : Canonical) :
    (64 : Canonical) * monicCubicPoly.eval z =
      64 * (z * z * z) - 112 * (z * z) + 56 * z - 7 := by
  have h0 : (64 : Rational) * (7 / 64) = 7 := by rw [cast_64]; decide
  have h1 : (64 : Rational) * (7 / 8) = 56 := by rw [cast_64, cast_56]; decide
  have h2 : (64 : Rational) * (7 / 4) = 112 := by rw [cast_64, cast_112]; decide
  have h64C : (64 : Canonical) = Cast.CoordinateTaylor.ofCoordinate 64 := by decide +kernel
  have h112C : (112 : Canonical) = Cast.CoordinateTaylor.ofCoordinate 112 := by decide +kernel
  have h56C : (56 : Canonical) = Cast.CoordinateTaylor.ofCoordinate 56 := by decide +kernel
  have h7C : (7 : Canonical) = Cast.CoordinateTaylor.ofCoordinate 7 := by decide
  rw [eval_monicCubicPoly, h64C, h112C, h56C, h7C]
  apply ext
  · simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
      Canonical.mul_re, Canonical.mul_im, Cast.CoordinateTaylor.ofCoordinate]
    calc 64 * (((z.re * z.re - z.im * z.im) * z.re - (z.re * z.im + z.im * z.re) * z.im -
          (7 / 4 * (z.re * z.re - z.im * z.im) - 0 * (z.re * z.im + z.im * z.re)) +
          (7 / 8 * z.re - 0 * z.im)) - 7 / 64) -
        0 * (((z.re * z.re - z.im * z.im) * z.im + (z.re * z.im + z.im * z.re) * z.re -
          (7 / 4 * (z.re * z.im + z.im * z.re) + 0 * (z.re * z.re - z.im * z.im)) +
          (7 / 8 * z.im + 0 * z.re)) - 0)
        = 64 * (z.re ^ 3 - 3 * z.re * z.im ^ 2) - (64 * (7 / 4)) * (z.re ^ 2 - z.im ^ 2) +
          (64 * (7 / 8)) * z.re - (64 * (7 / 64)) := by ring1
      _ = 64 * (z.re ^ 3 - 3 * z.re * z.im ^ 2) - 112 * (z.re ^ 2 - z.im ^ 2) + 56 * z.re - 7 := by
          rw [h0, h1, h2]
      _ = _ := by ring1
  · simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
      Canonical.mul_re, Canonical.mul_im, Cast.CoordinateTaylor.ofCoordinate]
    calc 64 * (((z.re * z.re - z.im * z.im) * z.im + (z.re * z.im + z.im * z.re) * z.re -
          (7 / 4 * (z.re * z.im + z.im * z.re) + 0 * (z.re * z.re - z.im * z.im)) +
          (7 / 8 * z.im + 0 * z.re)) - 0) +
        0 * (((z.re * z.re - z.im * z.im) * z.re - (z.re * z.im + z.im * z.re) * z.im -
          (7 / 4 * (z.re * z.re - z.im * z.im) - 0 * (z.re * z.im + z.im * z.re)) +
          (7 / 8 * z.re - 0 * z.im)) - 7 / 64)
        = 64 * (3 * z.re ^ 2 * z.im - z.im ^ 3) - (64 * (7 / 4)) * (2 * z.re * z.im) +
          (64 * (7 / 8)) * z.im := by ring1
      _ = 64 * (3 * z.re ^ 2 * z.im - z.im ^ 3) - 112 * (2 * z.re * z.im) + 56 * z.im := by
          rw [h1, h2]
      _ = _ := by ring1

/-- Complex logistic image identity on the scaled integer cubic. -/
private theorem scaled_image_identity (z : Canonical) :
    (64 : Canonical) * monicCubicPoly.eval (mapPoly.eval z) =
      ((64 : Canonical) * monicCubicPoly.eval z) * imageCofactorPoly.eval z := by
  rw [sixtyFour_mul_monicCubicPoly, sixtyFour_mul_monicCubicPoly]
  have cofEq : imageCofactorPoly.eval z = 1 - 24 * z + 80 * (z * z) - 64 * (z * z * z) := by
    have h1 : Cast.CoordinateTaylor.ofCoordinate 1 = (1 : Canonical) := by decide
    have h24 : Cast.CoordinateTaylor.ofCoordinate (-24) = (-24 : Canonical) := by decide +kernel
    have h80 : Cast.CoordinateTaylor.ofCoordinate 80 = (80 : Canonical) := by decide +kernel
    have h64 : Cast.CoordinateTaylor.ofCoordinate (-64) = (-64 : Canonical) := by decide +kernel
    have hUnfold : imageCofactorPoly.eval z =
        ((((0 * z + Cast.CoordinateTaylor.ofCoordinate (-64)) * z +
          Cast.CoordinateTaylor.ofCoordinate 80) * z +
          Cast.CoordinateTaylor.ofCoordinate (-24)) * z +
          Cast.CoordinateTaylor.ofCoordinate 1) := by
      have hNorm : ({ coeffs := [-64, 80, -24, 1] } : Basic.CoordinatePolynomial).normalize.coeffs =
          [-64, 80, -24, 1] := by decide +kernel
      simp only [imageCofactor, Ascending.ofAscending, Map.Gaussian.gaussianPolynomial,
        Dense.Basic.DensePolynomial.eval, Dense.Basic.DensePolynomial.evalCoeffs,
        List.reverse, List.reverseAux]
      rw [hNorm]
      rfl
    rw [hUnfold, h1, h24, h80, h64]
    ring1
  have mapEq : mapPoly.eval z = 4 * z * (1 - z) := by
    rw [eval_mapPoly]
    have h4 : (4 : Canonical) = Cast.CoordinateTaylor.ofCoordinate 4 := by decide
    have h1 : (1 : Canonical) = Cast.CoordinateTaylor.ofCoordinate 1 := by decide
    rw [h4, h1]
    apply ext <;>
      (simp only [Canonical.sub_re, Canonical.sub_im, Canonical.mul_re, Canonical.mul_im,
        Cast.CoordinateTaylor.ofCoordinate]; ring1)
  rw [cofEq, mapEq]
  ring1

/-- Complex logistic image identity `monicCubicPoly(mapPoly(z)) = monicCubicPoly(z) * imageCofactorPoly(z)`. -/
private theorem monicCubicPoly_image_identity (z : Canonical) :
    monicCubicPoly.eval (mapPoly.eval z) = monicCubicPoly.eval z * imageCofactorPoly.eval z := by
  have h := scaled_image_identity z
  have h64C : (64 : Canonical) = Cast.CoordinateTaylor.ofCoordinate 64 := by decide +kernel
  have hInv : (64 : Rational)⁻¹ * 64 = 1 := by rw [cast_64]; decide
  have hInvC : Cast.CoordinateTaylor.ofCoordinate (64 : Rational)⁻¹ * (64 : Canonical) = 1 := by
    rw [h64C]
    apply ext
    · change (64 : Rational)⁻¹ * 64 - 0 * 0 = 1; rw [hInv]; ring1
    · change (64 : Rational)⁻¹ * 0 + 0 * 64 = 0; ring1
  have scaled := congrArg (fun v : Canonical => Cast.CoordinateTaylor.ofCoordinate (64 : Rational)⁻¹ * v) h
  calc monicCubicPoly.eval (mapPoly.eval z)
      = 1 * monicCubicPoly.eval (mapPoly.eval z) := by ring1
    _ = (Cast.CoordinateTaylor.ofCoordinate (64 : Rational)⁻¹ * (64 : Canonical)) *
          monicCubicPoly.eval (mapPoly.eval z) := by rw [hInvC]
    _ = Cast.CoordinateTaylor.ofCoordinate (64 : Rational)⁻¹ *
          ((64 : Canonical) * monicCubicPoly.eval (mapPoly.eval z)) := by ring1
    _ = Cast.CoordinateTaylor.ofCoordinate (64 : Rational)⁻¹ *
          (((64 : Canonical) * monicCubicPoly.eval z) * imageCofactorPoly.eval z) := scaled
    _ = (Cast.CoordinateTaylor.ofCoordinate (64 : Rational)⁻¹ * (64 : Canonical)) *
          (monicCubicPoly.eval z * imageCofactorPoly.eval z) := by ring1
    _ = 1 * (monicCubicPoly.eval z * imageCofactorPoly.eval z) := by rw [hInvC]
    _ = monicCubicPoly.eval z * imageCofactorPoly.eval z := by ring1

/-- Symmetric absolute-value square bound `t² ≤ m²` from `-m ≤ t ≤ m`. -/
private theorem sq_le_sq_of_abs_le {t m : Rational} (hL : -m ≤ t) (hU : t ≤ m) : t ^ 2 ≤ m ^ 2 := by
  have hPos : 0 ≤ t + m := by
    have s := add_le_add_right_direct hL m
    have e : -m + m = 0 := by ring1
    rwa [e] at s
  have h1 := mul_nonneg_direct (sub_nonneg_direct hU) hPos
  have e : (m - t) * (t + m) = m ^ 2 - t ^ 2 := by ring1
  rw [e] at h1
  exact le_of_sub_nonneg_direct h1

/-- Squared-norm lower bound from a lower bound on `z.re` (or `-z.re`). -/
private theorem normSq_ge_sq_of_re {c : Rational} (cNonneg : 0 ≤ c) {z : Canonical} (h : c ^ 2 ≤ z.re ^ 2) :
    c ^ 2 ≤ normSq z := by
  have _ := cNonneg
  have hAdd := add_le_add_direct h (sq_nonneg_direct z.im)
  have e : c ^ 2 + 0 = c ^ 2 := by ring1
  rwa [e] at hAdd

/-- Elementary squared-norm bound `normSq (u - v) ≤ 2 * (normSq u + normSq v)`. -/
private theorem normSq_sub_le_two_sum (u v : Canonical) :
    normSq (u - v) ≤ 2 * (normSq u + normSq v) := by
  have hRe : (u.re - v.re) ^ 2 ≤ 2 * (u.re ^ 2 + v.re ^ 2) := by
    have nn := sq_nonneg_direct (u.re + v.re)
    have h := add_le_add_direct (le_refl ((u.re - v.re) ^ 2)) nn
    have eL : (u.re - v.re) ^ 2 + 0 = (u.re - v.re) ^ 2 := by ring1
    have eR : (u.re - v.re) ^ 2 + (u.re + v.re) ^ 2 = 2 * (u.re ^ 2 + v.re ^ 2) := by ring1
    rwa [eL, eR] at h
  have hIm : (u.im - v.im) ^ 2 ≤ 2 * (u.im ^ 2 + v.im ^ 2) := by
    have nn := sq_nonneg_direct (u.im + v.im)
    have h := add_le_add_direct (le_refl ((u.im - v.im) ^ 2)) nn
    have eL : (u.im - v.im) ^ 2 + 0 = (u.im - v.im) ^ 2 := by ring1
    have eR : (u.im - v.im) ^ 2 + (u.im + v.im) ^ 2 = 2 * (u.im ^ 2 + v.im ^ 2) := by ring1
    rwa [eL, eR] at h
  have sum := add_le_add_direct hRe hIm
  change (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 ≤ 2 * ((u.re ^ 2 + u.im ^ 2) + (v.re ^ 2 + v.im ^ 2))
  have eR : 2 * (u.re ^ 2 + v.re ^ 2) + 2 * (u.im ^ 2 + v.im ^ 2) =
      2 * ((u.re ^ 2 + u.im ^ 2) + (v.re ^ 2 + v.im ^ 2)) := by ring1
  rwa [eR] at sum

/-- Real part of `monicSecant z w` in centered coordinates `u = x - 7/12`. -/
private theorem monicSecant_re_centered (z w : Canonical) :
    (monicSecant z w).re =
      ((z.re - 7 / 12) ^ 2 + (z.re - 7 / 12) * (w.re - 7 / 12) + (w.re - 7 / 12) ^ 2 - 7 / 48) -
      (z.im ^ 2 + z.im * w.im + w.im ^ 2) := by
  unfold monicSecant
  simp only [Canonical.add_re, Canonical.sub_re, Canonical.mul_re, Cast.CoordinateTaylor.ofCoordinate]
  have h1 : (7 / 4 : Rational) = 3 * (7 / 12) := by decide
  have h2 : (7 / 8 : Rational) = 3 * (7 / 12) ^ 2 - 7 / 48 := by decide +kernel
  rw [h1, h2]
  ring1

/-- The quadratic form `a² + a*b + b²` is always nonnegative. -/
private theorem quad_form_nonneg (a b : Rational) : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
  have h1 : 0 ≤ (a + b / 2) ^ 2 := sq_nonneg_direct _
  have h2 : 0 ≤ (3 / 4 : Rational) * b ^ 2 := mul_nonneg_direct (by decide) (sq_nonneg_direct _)
  have sum := add_le_add_direct h1 h2
  have eL : (0 : Rational) + 0 = 0 := by decide
  have eR : (a + b / 2) ^ 2 + (3 / 4 : Rational) * b ^ 2 = a ^ 2 + a * b + b ^ 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h4 : (2 : Rational)⁻¹ ^ 2 + 3 / 4 = 1 := by decide
    have h2' : 2 * (2 : Rational)⁻¹ = 1 := by decide
    calc (a + b * (2 : Rational)⁻¹) ^ 2 + 3 / 4 * b ^ 2
        = a ^ 2 + (2 * (2 : Rational)⁻¹) * (a * b) + ((2 : Rational)⁻¹ ^ 2 + 3 / 4) * b ^ 2 := by ring1
      _ = a ^ 2 + 1 * (a * b) + 1 * b ^ 2 := by rw [h2', h4]
      _ = a ^ 2 + a * b + b ^ 2 := by ring1
  rwa [eL, eR] at sum

/-- Upper bound `a² + a*b + b² ≤ 3 * m²` whenever `-m ≤ a, b ≤ m`. -/
private theorem quad_form_le_three_sq {a b m : Rational} (_mNonneg : 0 ≤ m)
    (haL : -m ≤ a) (haU : a ≤ m) (hbL : -m ≤ b) (hbU : b ≤ m) :
    a ^ 2 + a * b + b ^ 2 ≤ 3 * m ^ 2 := by
  have haSq := sq_le_sq_of_abs_le haL haU
  have hbSq := sq_le_sq_of_abs_le hbL hbU
  have hab : a * b ≤ m ^ 2 := by
    have h1 : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
      have nn := sq_nonneg_direct (a - b)
      have e : (a - b) ^ 2 = (a ^ 2 + b ^ 2) - 2 * (a * b) := by ring1
      rw [e] at nn
      exact le_of_sub_nonneg_direct nn
    have h2 : 2 * (a * b) ≤ 2 * m ^ 2 := by
      have s := add_le_add_direct haSq hbSq
      have e : m ^ 2 + m ^ 2 = 2 * m ^ 2 := by ring1
      rw [e] at s
      exact h1.trans s
    have s := mul_le_mul_of_nonneg_left_direct h2 (by decide : (0 : Rational) ≤ (2 : Rational)⁻¹)
    have h2inv : (2 : Rational)⁻¹ * 2 = 1 := by decide
    have eL : (2 : Rational)⁻¹ * (2 * (a * b)) = a * b := by
      calc (2 : Rational)⁻¹ * (2 * (a * b)) = ((2 : Rational)⁻¹ * 2) * (a * b) := by ring1
        _ = 1 * (a * b) := by rw [h2inv]
        _ = a * b := by ring1
    have eR : (2 : Rational)⁻¹ * (2 * m ^ 2) = m ^ 2 := by
      calc (2 : Rational)⁻¹ * (2 * m ^ 2) = ((2 : Rational)⁻¹ * 2) * m ^ 2 := by ring1
        _ = 1 * m ^ 2 := by rw [h2inv]
        _ = m ^ 2 := by ring1
    rwa [eL, eR] at s
  have s := add_le_add_direct (add_le_add_direct haSq hab) hbSq
  have e : m ^ 2 + m ^ 2 + m ^ 2 = 3 * m ^ 2 := by ring1
  rwa [e] at s

/-- Lower bound `3 * m² ≤ a² + a*b + b²` when both `a, b ≥ m ≥ 0`. -/
private theorem quad_form_ge_three_sq_pos {a b m : Rational} (mNonneg : 0 ≤ m)
    (ha : m ≤ a) (hb : m ≤ b) : 3 * m ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by
  have haSq : m ^ 2 ≤ a ^ 2 := pow_le_pow_direct mNonneg ha 2
  have hbSq : m ^ 2 ≤ b ^ 2 := pow_le_pow_direct mNonneg hb 2
  have hab : m ^ 2 ≤ a * b := by
    have h := mul_le_mul_direct ha hb mNonneg (mNonneg.trans ha)
    have e : m * m = m ^ 2 := by ring1
    rwa [e] at h
  have s := add_le_add_direct (add_le_add_direct haSq hab) hbSq
  have e : m ^ 2 + m ^ 2 + m ^ 2 = 3 * m ^ 2 := by ring1
  rwa [e] at s

/-- Uniform secant lower bound on `I2 = [1/2, 2/3]` (holds for ALL imaginary parts). -/
private theorem monicSecant_normSq_I2 {z w : Canonical}
    (hz : 1 / 2 ≤ z.re ∧ z.re ≤ 2 / 3) (hw : 1 / 2 ≤ w.re ∧ w.re ≤ 2 / 3) :
    (1 / 8 : Rational) ^ 2 ≤ normSq (monicSecant z w) := by
  have uBound (x : Rational) (hx : 1 / 2 ≤ x ∧ x ≤ 2 / 3) : -(1 / 12 : Rational) ≤ x - 7 / 12 ∧
      x - 7 / 12 ≤ 1 / 12 := by
    constructor
    · have h := sub_le_sub_right_direct hx.1 (7 / 12)
      exact (show -(1 / 12 : Rational) ≤ 1 / 2 - 7 / 12 by decide).trans h
    · have h := sub_le_sub_right_direct hx.2 (7 / 12)
      exact h.trans (show 2 / 3 - 7 / 12 ≤ (1 / 12 : Rational) by decide)
  have uz := uBound z.re hz
  have uw := uBound w.re hw
  have hX := quad_form_le_three_sq (by decide : (0 : Rational) ≤ 1 / 12) uz.1 uz.2 uw.1 uw.2
  have hY := quad_form_nonneg z.im w.im
  have hRe : (monicSecant z w).re ≤ -(1 / 8 : Rational) := by
    rw [monicSecant_re_centered]
    have h1 := sub_le_sub_direct (sub_le_sub_right_direct hX (7 / 48)) hY
    exact h1.trans (by decide +kernel)
  have hNeg : (1 / 8 : Rational) ≤ -(monicSecant z w).re := by
    have h := neg_le_neg_direct hRe
    have e : -(-(1 / 8 : Rational)) = 1 / 8 := by decide
    rwa [e] at h
  have hSq : (1 / 8 : Rational) ^ 2 ≤ (monicSecant z w).re ^ 2 := by
    have h := pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 8) hNeg 2
    have e : (-(monicSecant z w).re) ^ 2 = (monicSecant z w).re ^ 2 := by ring1
    rwa [e] at h
  exact normSq_ge_sq_of_re (by decide) hSq

/-- Uniform secant lower bound on `I3 = [9/10, 1]` with `|y| ≤ 1/8`. -/
private theorem monicSecant_normSq_I3 {z w : Canonical}
    (hz : 9 / 10 ≤ z.re ∧ -(1 / 8) ≤ z.im ∧ z.im ≤ 1 / 8)
    (hw : 9 / 10 ≤ w.re ∧ -(1 / 8) ≤ w.im ∧ w.im ≤ 1 / 8) :
    (1 / 16 : Rational) ^ 2 ≤ normSq (monicSecant z w) := by
  have uGe (x : Rational) (hx : 9 / 10 ≤ x) : (3 / 10 : Rational) ≤ x - 7 / 12 := by
    have h := sub_le_sub_right_direct hx (7 / 12)
    exact (show (3 / 10 : Rational) ≤ 9 / 10 - 7 / 12 by decide +kernel).trans h
  have hX := quad_form_ge_three_sq_pos (by decide : (0 : Rational) ≤ 3 / 10) (uGe z.re hz.1) (uGe w.re hw.1)
  have hY := quad_form_le_three_sq (by decide : (0 : Rational) ≤ 1 / 8) hz.2.1 hz.2.2 hw.2.1 hw.2.2
  have hRe : (1 / 16 : Rational) ≤ (monicSecant z w).re := by
    rw [monicSecant_re_centered]
    have h1 := sub_le_sub_direct (sub_le_sub_right_direct hX (7 / 48)) hY
    exact (show (1 / 16 : Rational) ≤ (3 * (3 / 10) ^ 2 - 7 / 48) - 3 * (1 / 8) ^ 2 by decide +kernel).trans h1
  exact normSq_ge_sq_of_re (by decide) (pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 16) hRe 2)

/-- Uniform secant lower bound on `I1 = [0, 1/4]` with `|y| ≤ 1/8`. -/
private theorem monicSecant_normSq_I1 {z w : Canonical}
    (hz : z.re ≤ 1 / 4 ∧ -(1 / 8) ≤ z.im ∧ z.im ≤ 1 / 8)
    (hw : w.re ≤ 1 / 4 ∧ -(1 / 8) ≤ w.im ∧ w.im ≤ 1 / 8) :
    (1 / 8 : Rational) ^ 2 ≤ normSq (monicSecant z w) := by
  have uNegGe (x : Rational) (hx : x ≤ 1 / 4) : (1 / 3 : Rational) ≤ -(x - 7 / 12) := by
    have h := neg_le_neg_direct (sub_le_sub_right_direct hx (7 / 12))
    exact (show (1 / 3 : Rational) ≤ -(1 / 4 - 7 / 12) by decide).trans h
  have hX : 3 * (1 / 3 : Rational) ^ 2 ≤
      (z.re - 7 / 12) ^ 2 + (z.re - 7 / 12) * (w.re - 7 / 12) + (w.re - 7 / 12) ^ 2 := by
    have h := quad_form_ge_three_sq_pos (by decide : (0 : Rational) ≤ 1 / 3) (uNegGe z.re hz.1) (uNegGe w.re hw.1)
    have e : (-(z.re - 7 / 12)) ^ 2 + -(z.re - 7 / 12) * -(w.re - 7 / 12) + (-(w.re - 7 / 12)) ^ 2 =
        (z.re - 7 / 12) ^ 2 + (z.re - 7 / 12) * (w.re - 7 / 12) + (w.re - 7 / 12) ^ 2 := by ring1
    rwa [e] at h
  have hY := quad_form_le_three_sq (by decide : (0 : Rational) ≤ 1 / 8) hz.2.1 hz.2.2 hw.2.1 hw.2.2
  have hRe : (1 / 8 : Rational) ≤ (monicSecant z w).re := by
    rw [monicSecant_re_centered]
    have h1 := sub_le_sub_direct (sub_le_sub_right_direct hX (7 / 48)) hY
    exact (show (1 / 8 : Rational) ≤ (3 * (1 / 3) ^ 2 - 7 / 48) - 3 * (1 / 8) ^ 2 by decide +kernel).trans h1
  exact normSq_ge_sq_of_re (by decide) (pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 8) hRe 2)

/-- Operational equivalence `Horner.polynomialEval mapP ch1 ≃ ch2` from two isolated roots of `monicCubicPoly`
whose image and target samples stay in a region where `normSq (monicSecant z w) ≥ cSq > 0`. -/
private def monicStepEq
    (mapP : CoefficientPolynomial) (hMap : mapP = mapPoly)
    {ch1 ch2 : CoherentNamed} (view1 : CertifiedName.View ch1) (view2 : CertifiedName.View ch2)
    (hPoly1 : view1.polynomial = monicCubicPoly) (hPoly2 : view2.polynomial = monicCubicPoly)
    (cSq : Rational) (cSqPos : 0 < cSq)
    (secBound : ∀ k, cSq ≤ normSq (monicSecant
      (mapPoly.eval (view1.root.geometric.sample k)) (view2.root.geometric.sample k))) :
    NamedEquivalent (Horner.polynomialEval mapP ch1).name ch2.name := by
  let src1 := view1.root.geometric
  let src2 := view2.root.geometric
  let imgSrc := Evaluation.evaluate mapP src1
  let eq1 : NamedEquivalent ch1.name src1.toApproximation.toNamed :=
    view1.equivalent.trans view1.root.geometric_agrees
  let eq2 : NamedEquivalent ch2.name src2.toApproximation.toNamed :=
    view2.equivalent.trans view2.root.geometric_agrees
  let imgAgrees := CoherentEvaluation.evaluate_agrees mapP ch1 src1 eq1
  let neg2Agrees := CoherentEvaluation.neg_agrees ch2 src2 eq2
  let diffAgrees := CoherentEvaluation.add_agrees (Horner.polynomialEval mapP ch1) ch2.neg
    imgSrc src2.neg imgAgrees neg2Agrees
  let cofBound := Dense.Gaussian.Bounds.Box.denseEvalNormBound imageCofactorPoly view1.ambient
  have cofNonneg : 0 ≤ cofBound :=
    (Dense.Gaussian.Bounds.Box.denseHornerNormBounds_nonneg imageCofactorPoly view1.ambient).1
  let s1 := Purelib.Riemann.RootContinuation.CoherentRoot.residualScale
    view1.polynomial view1.ambient view1.track
  have s1Nonneg : 0 ≤ s1 := Purelib.Riemann.RootContinuation.CoherentRoot.residualScale_nonneg _ _ _
  let s2 := Purelib.Riemann.RootContinuation.CoherentRoot.residualScale
    view2.polynomial view2.ambient view2.track
  have s2Nonneg : 0 ≤ s2 := Purelib.Riemann.RootContinuation.CoherentRoot.residualScale_nonneg _ _ _
  let totalScale := (2 * (s1 * cofBound + s2)) / cSq
  have sumNn : 0 ≤ s1 * cofBound + s2 := by
    have h := add_le_add_direct (mul_nonneg_direct s1Nonneg cofNonneg) s2Nonneg
    have e : (0 : Rational) + 0 = 0 := by decide
    rwa [e] at h
  have totalNonneg : 0 ≤ totalScale :=
    Fraction.Order.Field.div_nonneg_direct (mul_nonneg_direct (by decide) sumNn) cSqPos.le
  have diffBound : ∀ k, normSq ((imgSrc.add src2.neg).toApproximation.sample k - 0) ≤
      quarterRadius totalScale k := by
    intro k
    change normSq ((imgSrc.add src2.neg).sample k - 0) ≤ quarterRadius totalScale k
    rw [Geometric.GeometricApproximation.add_sample, Geometric.GeometricApproximation.neg_sample,
      Evaluation.evaluate_sample, hMap]
    let z := mapPoly.eval (src1.sample k)
    let w := src2.sample k
    have sub0 : z + -w - 0 = z - w := by
      apply ext <;>
        (simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
          Canonical.neg_re, Canonical.neg_im, Canonical.zero_re, Canonical.zero_im]; ring1)
    rw [sub0]
    have hRes1 : normSq (monicCubicPoly.eval (src1.sample k)) ≤ quarterRadius s1 k := by
      have h : normSq (view1.polynomial.eval (src1.sample k)) ≤ quarterRadius s1 k :=
        view1.root.residualCertificate.bound k
      rwa [hPoly1] at h
    have hRes2 : normSq (monicCubicPoly.eval w) ≤ quarterRadius s2 k := by
      have h : normSq (view2.polynomial.eval w) ≤ quarterRadius s2 k :=
        view2.root.residualCertificate.bound k
      rwa [hPoly2] at h
    have hCof : normSq (imageCofactorPoly.eval (src1.sample k)) ≤ cofBound :=
      Dense.Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound imageCofactorPoly (view1.root.sample_inside k)
    have hResZ : normSq (monicCubicPoly.eval z) ≤ quarterRadius (s1 * cofBound) k := by
      dsimp only [z]
      rw [monicCubicPoly_image_identity, Data.Gaussian.Norm.Basic.normSq_mul]
      have h := mul_le_mul_direct hRes1 hCof (Data.Gaussian.Norm.Basic.normSq_nonneg _)
        (quarterRadius_nonneg s1Nonneg k)
      calc normSq (monicCubicPoly.eval (src1.sample k)) * normSq (imageCofactorPoly.eval (src1.sample k))
          ≤ quarterRadius s1 k * cofBound := h
        _ = quarterRadius (s1 * cofBound) k := by
            rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1
    have hDiffNorm : normSq (z - w) * cSq ≤ quarterRadius (2 * (s1 * cofBound + s2)) k := by
      have hMul : normSq (z - w) * cSq ≤ normSq (z - w) * normSq (monicSecant z w) :=
        mul_le_mul_of_nonneg_left_direct (secBound k) (Data.Gaussian.Norm.Basic.normSq_nonneg _)
      have hFact : normSq (z - w) * normSq (monicSecant z w) =
          normSq (monicCubicPoly.eval z - monicCubicPoly.eval w) := by
        rw [← Data.Gaussian.Norm.Basic.normSq_mul, ← monicCubicPoly_sub_eq]
      have hTwo := normSq_sub_le_two_sum (monicCubicPoly.eval z) (monicCubicPoly.eval w)
      have hSum := mul_le_mul_of_nonneg_left_direct (add_le_add_direct hResZ hRes2) (by decide : (0 : Rational) ≤ 2)
      calc normSq (z - w) * cSq
          ≤ normSq (monicCubicPoly.eval z - monicCubicPoly.eval w) := by rw [← hFact]; exact hMul
        _ ≤ 2 * (normSq (monicCubicPoly.eval z) + normSq (monicCubicPoly.eval w)) := hTwo
        _ ≤ 2 * (quarterRadius (s1 * cofBound) k + quarterRadius s2 k) := hSum
        _ = quarterRadius (2 * (s1 * cofBound + s2)) k := by
            rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1
    have cInvPos : 0 < cSq⁻¹ := by
      have h := Fraction.Order.Field.div_pos_direct (by decide : (0 : Rational) < 1) cSqPos
      rw [Fraction.Field.div_eq_mul_inv_direct] at h
      have e : (1 : Rational) * cSq⁻¹ = cSq⁻¹ := by ring1
      rwa [e] at h
    have hDiv := mul_le_mul_of_nonneg_right_direct hDiffNorm cInvPos.le
    have eL : normSq (z - w) * cSq * cSq⁻¹ = normSq (z - w) := by
      calc normSq (z - w) * cSq * cSq⁻¹ = normSq (z - w) * (cSq * cSq⁻¹) := by ring1
        _ = normSq (z - w) * 1 := by rw [Fraction.Field.mul_inv_cancel cSq cSqPos.ne']
        _ = normSq (z - w) := by ring1
    have eR : quarterRadius (2 * (s1 * cofBound + s2)) k * cSq⁻¹ = quarterRadius totalScale k := by
      dsimp only [totalScale]
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      rw [Fraction.Field.div_eq_mul_inv_direct (2 * (s1 * cofBound + s2)) cSq]
      ring1
    rwa [eL, eR] at hDiv
  let zero := Sequence.Equivalence.equivalent_constant (imgSrc.add src2.neg).toApproximation 0
    totalScale totalNonneg diffBound
  let diffZero := diffAgrees.trans (zero.toNamed.trans (Sequence.Name.Exact.exact_toConstantNamed 0).symm)
  exact Coherent.Additive.equivalent_of_sub_zero (Horner.polynomialEval mapP ch1) ch2 diffZero

/-- Bound `|4 * (1 - 2 * x) * y| ≤ 1/8` whenever `1/2 ≤ x`, `-c ≤ 4*(1-2*x)`, and `-m ≤ y ≤ m` with `c * m ≤ 1/8`. -/
private theorem logistic_im_bound {x y c m : Rational}
    (hHalf : 1 / 2 ≤ x) (hLower : -c ≤ 4 * (1 - 2 * x))
    (hmNonneg : 0 ≤ m) (hProd : c * m ≤ 1 / 8) (hyL : -m ≤ y) (hyU : y ≤ m) :
    -(1 / 8) ≤ 4 * (1 - 2 * x) * y ∧ 4 * (1 - 2 * x) * y ≤ 1 / 8 := by
  have cNonpos : 4 * (1 - 2 * x) ≤ 0 := by
    have h := sub_le_sub_left_direct (mul_le_mul_of_nonneg_left_direct hHalf (by decide : (0 : Rational) ≤ 2)) 1
    have h4 := mul_le_mul_of_nonneg_left_direct h (by decide : (0 : Rational) ≤ 4)
    exact h4.trans (by decide)
  have hNegNonneg : 0 ≤ -(4 * (1 - 2 * x)) := by
    have h := neg_le_neg_direct cNonpos
    rw [show -(0 : Rational) = 0 by decide] at h
    exact h
  have hNegLeC : -(4 * (1 - 2 * x)) ≤ c := by
    have h := neg_le_neg_direct hLower
    have e : -(-c) = c := by ring1
    rwa [e] at h
  constructor
  · have h1 := mul_le_mul_of_nonneg_left_direct hyU hNegNonneg
    have h2 := mul_le_mul_of_nonneg_right_direct hNegLeC hmNonneg
    have h3 : -(4 * (1 - 2 * x) * y) ≤ 1 / 8 := by
      have e : -(4 * (1 - 2 * x) * y) = -(4 * (1 - 2 * x)) * y := by ring1
      rw [e]; exact (h1.trans h2).trans hProd
    have h4 := neg_le_neg_direct h3
    have e : -(-(4 * (1 - 2 * x) * y)) = 4 * (1 - 2 * x) * y := by ring1
    rwa [e] at h4
  · have hNegY : -y ≤ m := by
      have h := neg_le_neg_direct hyL
      have e : -(-m) = m := by ring1
      rwa [e] at h
    have h1 := mul_le_mul_of_nonneg_left_direct hNegY hNegNonneg
    have h2 := mul_le_mul_of_nonneg_right_direct hNegLeC hmNonneg
    have e : -(4 * (1 - 2 * x)) * -y = 4 * (1 - 2 * x) * y := by ring1
    rw [e] at h1
    exact (h1.trans h2).trans hProd

/-- Map bounds for `mapPoly` on box 1 (`[3/16, 19/100] × [-1/100, 1/100]`) into `I2 = [1/2, 2/3]`. -/
private theorem box1_map_in_I2 {z : Canonical}
    (hxL : 3 / 16 ≤ z.re) (hxU : z.re ≤ 19 / 100) (hyL : -(1 / 100) ≤ z.im) (hyU : z.im ≤ 1 / 100) :
    1 / 2 ≤ (mapPoly.eval z).re ∧ (mapPoly.eval z).re ≤ 2 / 3 := by
  rw [eval_mapPoly]
  change 1 / 2 ≤ 4 * z.re * (1 - z.re) + 4 * z.im ^ 2 ∧ 4 * z.re * (1 - z.re) + 4 * z.im ^ 2 ≤ 2 / 3
  have ySq := sq_le_sq_of_abs_le hyL hyU
  have bnd := logistic_interval_bounds (3 / 16) (19 / 100) z.re (by decide) (by decide +kernel) hxL hxU
  rw [logistic_identity] at bnd
  constructor
  · have h1 := add_le_add_direct bnd.1 (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (sq_nonneg_direct z.im))
    exact (show (1 / 2 : Rational) ≤ 4 * (3 / 16) * (1 - 19 / 100) + 0 by decide +kernel).trans h1
  · have h2 := add_le_add_direct bnd.2 (mul_le_mul_of_nonneg_left_direct ySq (by decide : (0 : Rational) ≤ 4))
    exact h2.trans (show 4 * (19 / 100) * (1 - 3 / 16) + 4 * (1 / 100) ^ 2 ≤ 2 / 3 by decide +kernel)

/-- Map bounds for `mapPoly` on box 2 (`[3/5, 5/8] × [-1/64, 1/64]`) into `I3 × [-1/8, 1/8]`. -/
private theorem box2_map_in_I3 {z : Canonical}
    (hxL : 3 / 5 ≤ z.re) (hxU : z.re ≤ 5 / 8) (hyL : -(1 / 64) ≤ z.im) (hyU : z.im ≤ 1 / 64) :
    9 / 10 ≤ (mapPoly.eval z).re ∧ -(1 / 8) ≤ (mapPoly.eval z).im ∧ (mapPoly.eval z).im ≤ 1 / 8 := by
  rw [eval_mapPoly]
  change 9 / 10 ≤ 4 * z.re * (1 - z.re) + 4 * z.im ^ 2 ∧
    -(1 / 8) ≤ 4 * (1 - 2 * z.re) * z.im ∧ 4 * (1 - 2 * z.re) * z.im ≤ 1 / 8
  have bnd := logistic_interval_bounds (3 / 5) (5 / 8) z.re (by decide) (by decide) hxL hxU
  rw [logistic_identity] at bnd
  have hRe : 9 / 10 ≤ 4 * z.re * (1 - z.re) + 4 * z.im ^ 2 := by
    have h1 := add_le_add_direct bnd.1 (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (sq_nonneg_direct z.im))
    exact (show (9 / 10 : Rational) ≤ 4 * (3 / 5) * (1 - 5 / 8) + 0 by decide).trans h1
  have cLower : -(1 : Rational) ≤ 4 * (1 - 2 * z.re) := by
    have h := sub_le_sub_left_direct (mul_le_mul_of_nonneg_left_direct hxU (by decide : (0 : Rational) ≤ 2)) 1
    exact (by decide : -(1 : Rational) ≤ 4 * (1 - 2 * (5 / 8))).trans
      (mul_le_mul_of_nonneg_left_direct h (by decide : (0 : Rational) ≤ 4))
  exact ⟨hRe, logistic_im_bound ((by decide : (1 / 2 : Rational) ≤ 3 / 5).trans hxL) cLower
    (by decide +kernel) (by decide +kernel) hyL hyU⟩

/-- Map bounds for `mapPoly` on box 3 (`[15/16, 1] × [-1/32, 1/32]`) into `I1 × [-1/8, 1/8]`. -/
private theorem box3_map_in_I1 {z : Canonical}
    (hxL : 15 / 16 ≤ z.re) (hxU : z.re ≤ 1) (hyL : -(1 / 32) ≤ z.im) (hyU : z.im ≤ 1 / 32) :
    (mapPoly.eval z).re ≤ 1 / 4 ∧ -(1 / 8) ≤ (mapPoly.eval z).im ∧ (mapPoly.eval z).im ≤ 1 / 8 := by
  rw [eval_mapPoly]
  change 4 * z.re * (1 - z.re) + 4 * z.im ^ 2 ≤ 1 / 4 ∧
    -(1 / 8) ≤ 4 * (1 - 2 * z.re) * z.im ∧ 4 * (1 - 2 * z.re) * z.im ≤ 1 / 8
  have ySq := sq_le_sq_of_abs_le hyL hyU
  have hLogUpper : 4 * z.re * (1 - z.re) ≤ 15 / 64 := by
    have tLo : 2 * (15 / 16 : Rational) - 1 ≤ 2 * z.re - 1 :=
      sub_le_sub_right_direct (mul_le_mul_of_nonneg_left_direct hxL (by decide : (0 : Rational) ≤ 2)) 1
    have sqLo : (2 * (15 / 16 : Rational) - 1) ^ 2 ≤ (2 * z.re - 1) ^ 2 :=
      pow_le_pow_direct (by decide) tLo 2
    have hSub := sub_le_sub_left_direct sqLo 1
    have e : 1 - (2 * z.re - 1) ^ 2 = 4 * z.re * (1 - z.re) := by ring1
    rw [e] at hSub
    exact hSub.trans (by decide +kernel)
  have hRe : 4 * z.re * (1 - z.re) + 4 * z.im ^ 2 ≤ 1 / 4 := by
    have h1 := add_le_add_direct hLogUpper (mul_le_mul_of_nonneg_left_direct ySq (by decide : (0 : Rational) ≤ 4))
    exact h1.trans (by decide +kernel)
  have cLower : -(4 : Rational) ≤ 4 * (1 - 2 * z.re) := by
    have h := sub_le_sub_left_direct (mul_le_mul_of_nonneg_left_direct hxU (by decide : (0 : Rational) ≤ 2)) 1
    exact (by decide : -(4 : Rational) ≤ 4 * (1 - 2 * 1)).trans
      (mul_le_mul_of_nonneg_left_direct h (by decide : (0 : Rational) ≤ 4))
  exact ⟨hRe, logistic_im_bound ((by decide : (1 / 2 : Rational) ≤ 15 / 16).trans hxL) cLower
    (by decide +kernel) (by decide +kernel) hyL hyU⟩

/-- Derive operational distinctness from a strict real-coordinate order. -/
private theorem distinctOfOrder {first second : CoherentNamed} (order : Strict first second) :
    ¬ Nonempty (NamedEquivalent first.name second.name) := by
  intro equivalent
  cases equivalent with
  | intro same => exact ((order.replaceFirst same).2.val).false_of_self

/-- Try building the complete fast `logisticInput` directly from the three 1D-isolated `RealSite`s. -/
private def tryFastLogisticInput (_ : Unit) :
    Option ((inp : Input) × PLift (Nonempty (NamedEquivalent
      (Horner.polynomialEval monicCubicPoly inp.first).name (Coherence.exact 0).name))) :=
  match Purelib.RootIsolation.Real.tryIsolate monicCubicPoly firstSpan,
        Purelib.RootIsolation.Real.tryIsolate monicCubicPoly secondSpan,
        Purelib.RootIsolation.Real.tryIsolate monicCubicPoly thirdSpan with
  | some b1, some b2, some b3 =>
    match b1.sites, b2.sites, b3.sites with
    | [s1], [s2], [s3] =>
      match s1.view?, s2.view?, s3.view? with
      | some v1, some v2, some v3 =>
        if hP1 : v1.polynomial = monicCubicPoly then
          if hP2 : v2.polynomial = monicCubicPoly then
            if hP3 : v3.polynomial = monicCubicPoly then
              let bx1 := v1.ambient
              let bx2 := v2.ambient
              let bx3 := v3.ambient
              if hB1 : 3 / 16 ≤ bx1.xLower ∧ bx1.xUpper ≤ 19 / 100 ∧
                  -(1 / 100) ≤ bx1.yLower ∧ bx1.yUpper ≤ 1 / 100 then
                if hB2 : 3 / 5 ≤ bx2.xLower ∧ bx2.xUpper ≤ 5 / 8 ∧
                    -(1 / 64) ≤ bx2.yLower ∧ bx2.yUpper ≤ 1 / 64 then
                  if hB3 : 15 / 16 ≤ bx3.xLower ∧ bx3.xUpper ≤ 1 ∧
                      -(1 / 32) ≤ bx3.yLower ∧ bx3.yUpper ≤ 1 / 32 then
                    let c12 := Sidecar.compareOrder s1.owner s2.owner s1.real s2.real
                    match c12.order with
                    | .inr (.inl o12) =>
                      let step1 := monicStepEq mapPoly rfl v1 v2 hP1 hP2 ((1 / 8 : Rational) ^ 2) (by decide)
                        (fun k => by
                          have in1 := v1.root.sample_inside k
                          have in2 := v2.root.sample_inside k
                          have imgIn := box1_map_in_I2 (hB1.1.trans in1.1) (in1.2.1.trans hB1.2.1)
                            (hB1.2.2.1.trans in1.2.2.1) (in1.2.2.2.trans hB1.2.2.2)
                          have tIn : 1 / 2 ≤ (v2.root.geometric.sample k).re ∧
                              (v2.root.geometric.sample k).re ≤ 2 / 3 :=
                            ⟨(by decide : (1 / 2 : Rational) ≤ 3 / 5).trans (hB2.1.trans in2.1),
                              (in2.2.1.trans hB2.2.1).trans (by decide : (5 / 8 : Rational) ≤ 2 / 3)⟩
                          exact monicSecant_normSq_I2 imgIn tIn)
                      let step2 := monicStepEq mapPoly rfl v2 v3 hP2 hP3 ((1 / 16 : Rational) ^ 2) (by decide +kernel)
                        (fun k => by
                          have in2 := v2.root.sample_inside k
                          have in3 := v3.root.sample_inside k
                          have imgIn := box2_map_in_I3 (hB2.1.trans in2.1) (in2.2.1.trans hB2.2.1)
                            (hB2.2.2.1.trans in2.2.2.1) (in2.2.2.2.trans hB2.2.2.2)
                          have tIn : 9 / 10 ≤ (v3.root.geometric.sample k).re ∧
                              -(1 / 8) ≤ (v3.root.geometric.sample k).im ∧
                              (v3.root.geometric.sample k).im ≤ 1 / 8 :=
                            ⟨(by decide +kernel : (9 / 10 : Rational) ≤ 15 / 16).trans (hB3.1.trans in3.1),
                              (by decide +kernel : -(1 / 8 : Rational) ≤ -(1 / 32)).trans (hB3.2.2.1.trans in3.2.2.1),
                              (in3.2.2.2.trans hB3.2.2.2).trans (by decide +kernel : (1 / 32 : Rational) ≤ 1 / 8)⟩
                          exact monicSecant_normSq_I3 imgIn tIn)
                      let step3 := monicStepEq mapPoly rfl v3 v1 hP3 hP1 ((1 / 8 : Rational) ^ 2) (by decide)
                        (fun k => by
                          have in3 := v3.root.sample_inside k
                          have in1 := v1.root.sample_inside k
                          have imgIn := box3_map_in_I1 (hB3.1.trans in3.1) (in3.2.1.trans hB3.2.1)
                            (hB3.2.2.1.trans in3.2.2.1) (in3.2.2.2.trans hB3.2.2.2)
                          have h19 : (19 / 100 : Rational) ≤ 1 / 4 := by decide +kernel
                          have hNeg100 : -(1 / 8 : Rational) ≤ -(1 / 100) := by decide +kernel
                          have hPos100 : (1 / 100 : Rational) ≤ 1 / 8 := by decide +kernel
                          have tIn : (v1.root.geometric.sample k).re ≤ 1 / 4 ∧
                              -(1 / 8) ≤ (v1.root.geometric.sample k).im ∧
                              (v1.root.geometric.sample k).im ≤ 1 / 8 :=
                            ⟨(in1.2.1.trans hB1.2.1).trans h19,
                              hNeg100.trans (hB1.2.2.1.trans in1.2.2.1),
                              (in1.2.2.2.trans hB1.2.2.2).trans hPos100⟩
                          exact monicSecant_normSq_I1 imgIn tIn)
                      let inp : Input :=
                        { polynomial := logistic
                          first := s1.channel
                          second := s2.channel
                          third := s3.channel
                          firstOwner := s1.owner
                          secondOwner := s2.owner
                          thirdOwner := s3.owner
                          firstReal := s1.real
                          firstStep := step1
                          secondStep := step2
                          thirdStep := step3
                          firstSecondDistinct := distinctOfOrder o12 }
                      some ⟨inp, ⟨⟨s1.equation⟩⟩⟩
                    | _ => none
                  else none
                else none
              else none
            else none
          else none
        else none
      | _, _, _ => none
    | _, _, _ => none
  | _, _, _ => none

/-- Independent-operand Horner hull of the logistic map on a subinterval of `[0, 1]`. -/
private def logisticHull (source : Interval.Bounds) (nonneg : 0 ≤ source.lower) (leOne : source.upper ≤ 1) :
    Interval.Bounds := by
  have reverse := Arithmetic.mul_le_mul_of_nonpositive_left source.valid (show (-4 : Rational) ≤ 0 by decide)
  have shifted := add_le_add_right_direct reverse 4
  have comp : 0 ≤ -4 * source.upper + 4 := by
    have pos := mul_nonneg_direct (show (0 : Rational) ≤ 4 by decide) (sub_nonneg_direct leOne)
    have id : 4 * (1 - source.upper) = -4 * source.upper + 4 := by ring1
    exact id ▸ pos
  have upNonneg : 0 ≤ -4 * source.lower + 4 := comp.trans shifted
  exact ⟨(-4 * source.upper + 4) * source.lower, (-4 * source.lower + 4) * source.upper,
    mul_le_mul_direct shifted source.valid nonneg upNonneg⟩

/-- Independent-operand Horner enclosure for `Horner.polynomialEval mapPoly`. -/
private theorem logistic_hull_contains (input : CoherentNamed) (source : Interval.Bounds)
    (nonneg : 0 ≤ source.lower) (leOne : source.upper ≤ 1)
    (inside : Name.RealInterval.Contains source input.name) :
    Name.RealInterval.Contains (logisticHull source nonneg leOne) (Horner.polynomialEval mapPoly input).name := by
  let zero : Interval.Bounds := ⟨0, 0, le_rfl⟩
  let negFour : Interval.Bounds := ⟨-4, -4, le_rfl⟩
  let four : Interval.Bounds := ⟨4, 4, le_rfl⟩
  have reverse := Arithmetic.mul_le_mul_of_nonpositive_left source.valid (show (-4 : Rational) ≤ 0 by decide)
  let negProd : Interval.Bounds := ⟨-4 * source.upper, -4 * source.lower, reverse⟩
  have shifted := add_le_add_right_direct reverse 4
  let shiftProd : Interval.Bounds := ⟨-4 * source.upper + 4, -4 * source.lower + 4, shifted⟩
  have comp : 0 ≤ -4 * source.upper + 4 := by
    have pos := mul_nonneg_direct (show (0 : Rational) ≤ 4 by decide) (sub_nonneg_direct leOne)
    have id : 4 * (1 - source.upper) = -4 * source.upper + 4 := by ring1
    exact id ▸ pos
  have upNonneg : 0 ≤ -4 * source.lower + 4 := comp.trans shifted
  let z := Coherence.exact (0 : Canonical)
  let minus := Coherence.exact (⟨(-4 : Rational), 0⟩ : Canonical)
  let plus := Coherence.exact (⟨(4 : Rational), 0⟩ : Canonical)
  have zIn : Name.RealInterval.Contains zero z.name := Name.RealInterval.exact zero 0 ⟨le_rfl, le_rfl⟩
  have mIn : Name.RealInterval.Contains negFour minus.name := Name.RealInterval.exact negFour (-4) ⟨le_rfl, le_rfl⟩
  have pIn : Name.RealInterval.Contains four plus.name := Name.RealInterval.exact four 4 ⟨le_rfl, le_rfl⟩
  have p1 : Name.RealInterval.Contains zero (z.mul input).name :=
    Name.RealInterval.mul zero source zero zIn inside (fun x _ hx _ => by
      have e : x = 0 := le_antisymm hx.2 hx.1; rw [e, Fraction.Field.zero_mul_direct]; exact ⟨le_rfl, le_rfl⟩)
  have s1 : Name.RealInterval.Contains negFour ((z.mul input).add minus).name :=
    Name.RealInterval.add zero negFour negFour p1 mIn (fun x y hx hy => by
      have ex : x = 0 := le_antisymm hx.2 hx.1; have ey : y = -4 := le_antisymm hy.2 hy.1
      rw [ex, ey]; constructor <;> decide)
  have p2 : Name.RealInterval.Contains negProd (((z.mul input).add minus).mul input).name :=
    Name.RealInterval.mul negFour source negProd s1 inside (fun x _ hx hy => by
      have ex : x = -4 := le_antisymm hx.2 hx.1; rw [ex]
      exact ⟨Arithmetic.mul_le_mul_of_nonpositive_left hy.2 (by decide),
        Arithmetic.mul_le_mul_of_nonpositive_left hy.1 (by decide)⟩)
  have s2 : Name.RealInterval.Contains shiftProd ((((z.mul input).add minus).mul input).add plus).name :=
    Name.RealInterval.add negProd four shiftProd p2 pIn (fun _ y hx hy => by
      have ey : y = 4 := le_antisymm hy.2 hy.1; rw [ey]
      exact ⟨add_le_add_right_direct hx.1 4, add_le_add_right_direct hx.2 4⟩)
  have p3 : Name.RealInterval.Contains (logisticHull source nonneg leOne)
      (((((z.mul input).add minus).mul input).add plus).mul input).name :=
    Name.RealInterval.mul shiftProd source (logisticHull source nonneg leOne) s2 inside (fun x _ hx hy => by
      have xNonneg : 0 ≤ x := comp.trans hx.1
      exact ⟨mul_le_mul_direct hx.1 hy.1 nonneg xNonneg,
        mul_le_mul_direct hx.2 hy.2 (nonneg.trans hy.1) upNonneg⟩)
  have s3 : Name.RealInterval.Contains (logisticHull source nonneg leOne)
      ((((((z.mul input).add minus).mul input).add plus).mul input).add z).name :=
    Name.RealInterval.add (logisticHull source nonneg leOne) zero (logisticHull source nonneg leOne)
      p3 zIn (fun x y hx hy => by
        have ey : y = 0 := le_antisymm hy.2 hy.1
        rw [ey]
        have id : x + 0 = x := by ring1
        rw [id]
        exact hx)
  change Name.RealInterval.Contains (logisticHull source nonneg leOne)
    ((((((z.mul input).add minus).mul input).add plus).mul input).add z).name
  exact s3

/-- Fallback sign bracket on `[3/16, 19/100]` (never reached at runtime). -/
private def fallbackBracket : Bracket monicCubicDense.eval := by
  refine ⟨firstSpan, ?_, ?_⟩
  · change (Ascending.ofAscending monicCycleFactor).eval (3 / 16) ≤ 0
    rw [Ascending.eval_ofAscending]; decide +kernel
  · change 0 ≤ (Ascending.ofAscending monicCycleFactor).eval (19 / 100)
    rw [Ascending.eval_ofAscending]; decide +kernel

private theorem fallbackBracket_interval : fallbackBracket.interval = firstSpan := rfl

private theorem fallback_degPos : 0 < monicCubicPoly.natDegree := by decide +kernel

/-- Fallback third-return identity parameterized over polynomials for module codegen. -/
private def fallbackReturnsOf (mapP cubicP cofP : CoefficientPolynomial)
    (hMap : mapP = mapPoly) (hCubic : cubicP = monicCubicPoly) (hCof : cofP = returnCofactorPoly)
    (cubicEq : NamedEquivalent (Horner.polynomialEval cubicP
      (Geometric.SignBracket.channel fallbackBracket)).name (Coherence.exact 0).name) :
    NamedEquivalent
      (Horner.polynomialEval mapP (Horner.polynomialEval mapP
        (Horner.polynomialEval mapP (Geometric.SignBracket.channel fallbackBracket)))).name
      (Geometric.SignBracket.channel fallbackBracket).name := by
  let ch1 := Geometric.SignBracket.channel fallbackBracket
  let ch2 := Horner.polynomialEval mapP ch1
  let ch3 := Horner.polynomialEval mapP ch2
  let ch4 := Horner.polynomialEval mapP ch3
  let source := Geometric.SignBracket.source fallbackBracket
  have srcEq : NamedEquivalent ch1.name source.toApproximation.toNamed := by
    change NamedEquivalent (Geometric.SignBracket.channel fallbackBracket).name _
    rw [Geometric.SignBracket.channel_name]
    exact NamedEquivalent.refl _
  let p1 := Evaluation.evaluate mapP source
  let p2 := Evaluation.evaluate mapP p1
  let p3 := Evaluation.evaluate mapP p2
  let cubic := Evaluation.evaluate cubicP source
  let cof := Evaluation.evaluate cofP source
  let s64 := Geometric.GeometricApproximation.exact (Cast.CoordinateTaylor.ofCoordinate 64)
  let a1 := CoherentEvaluation.evaluate_agrees mapP ch1 source srcEq
  let a2 := CoherentEvaluation.evaluate_agrees mapP ch2 p1 a1
  let a3 := CoherentEvaluation.evaluate_agrees mapP ch3 p2 a2
  let ac := CoherentEvaluation.evaluate_agrees cubicP ch1 source srcEq
  let af := CoherentEvaluation.evaluate_agrees cofP ch1 source srcEq
  let a64 : NamedEquivalent (Coherence.exact (Cast.CoordinateTaylor.ofCoordinate 64)).name
      s64.toApproximation.toNamed := NamedEquivalent.refl _
  let an := CoherentEvaluation.neg_agrees ch1 source srcEq
  let ad := CoherentEvaluation.add_agrees ch4 ch1.neg p3 source.neg a3 an
  let ap1 := CoherentEvaluation.mul_agrees (Horner.polynomialEval cubicP ch1)
    (Horner.polynomialEval cofP ch1) cubic cof ac af
  let ap2 := CoherentEvaluation.mul_agrees (Coherence.exact (Cast.CoordinateTaylor.ofCoordinate 64))
    ((Horner.polynomialEval cubicP ch1).mul (Horner.polynomialEval cofP ch1))
    s64 (cubic.mul cof) a64 ap1
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (p3.add source.neg).toApproximation (s64.mul (cubic.mul cof)).toApproximation (fun k => by
      change (p3.add source.neg).sample k = (s64.mul (cubic.mul cof)).sample k
      rw [Geometric.GeometricApproximation.add_sample, Geometric.GeometricApproximation.neg_sample,
        Geometric.GeometricApproximation.mul_sample, Geometric.GeometricApproximation.mul_sample]
      repeat rw [Evaluation.evaluate_sample]
      rw [hMap, hCubic, hCof, Geometric.SignBracket.source_sample]
      change (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending logistic)).eval
          ((Map.Gaussian.gaussianPolynomial (Ascending.ofAscending logistic)).eval
            ((Map.Gaussian.gaussianPolynomial (Ascending.ofAscending logistic)).eval
              (Cast.CoordinateTaylor.ofCoordinate (Geometric.SignBracket.sample fallbackBracket k)))) -
          Cast.CoordinateTaylor.ofCoordinate (Geometric.SignBracket.sample fallbackBracket k) =
        Cast.CoordinateTaylor.ofCoordinate 64 *
          ((Map.Gaussian.gaussianPolynomial (Ascending.ofAscending monicCycleFactor)).eval
              (Cast.CoordinateTaylor.ofCoordinate (Geometric.SignBracket.sample fallbackBracket k)) *
            (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending returnCofactor)).eval
              (Cast.CoordinateTaylor.ofCoordinate (Geometric.SignBracket.sample fallbackBracket k)))
      repeat rw [Map.Gaussian.eval_gaussianPolynomial, Ascending.eval_ofAscending]
      rw [← Cast.ofCoordinate_sub, ← Cast.ofCoordinate_mul, ← Cast.ofCoordinate_mul,
        third_return_identity, cycleFactor_eq_sixtyFour_mul_monic]
      apply congrArg Cast.CoordinateTaylor.ofCoordinate
      ring1)
  let z1 := (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    (Horner.polynomialEval cubicP ch1) (Coherence.exact 0)
    (Horner.polynomialEval cofP ch1) (Horner.polynomialEval cofP ch1)
    cubicEq (NamedEquivalent.refl _)).trans
      (Arithmetic.Mul.coherentMul_zero_left (Horner.polynomialEval cofP ch1))
  let z2 := (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    (Coherence.exact (Cast.CoordinateTaylor.ofCoordinate 64))
    (Coherence.exact (Cast.CoordinateTaylor.ofCoordinate 64))
    ((Horner.polynomialEval cubicP ch1).mul (Horner.polynomialEval cofP ch1))
    (Coherence.exact 0) (NamedEquivalent.refl _) z1).trans
      (Arithmetic.Mul.coherentMul_zero_right (Coherence.exact (Cast.CoordinateTaylor.ofCoordinate 64)))
  exact Coherent.Additive.equivalent_of_sub_zero ch4 ch1
    (ad.trans (samples.toNamed.trans (ap2.symm.trans z2)))

/-- Fallback constructor (never called at runtime since `tryFastLogisticInput` succeeds directly). -/
private def fallbackLogisticInput (_ : Unit) :
    (inp : Input) × PLift (Nonempty (NamedEquivalent
      (Horner.polynomialEval monicCubicPoly inp.first).name (Coherence.exact 0).name)) := by
  let ch1 := Geometric.SignBracket.channel fallbackBracket
  let real1 := Geometric.SignBracket.real fallbackBracket
  let source := Geometric.SignBracket.source fallbackBracket
  let slope := Bounds.Lipschitz.denseEvalSqLipschitzBound monicCubicDense firstSpan
  let scale := slope * firstSpan.width ^ 2
  have scaleNn : 0 ≤ scale := mul_nonneg_direct (Bounds.Lipschitz.denseHornerSqBounds_nonneg _ _).2 (sq_nonneg_direct _)
  have srcEq : NamedEquivalent ch1.name source.toApproximation.toNamed := by
    change NamedEquivalent (Geometric.SignBracket.channel fallbackBracket).name _
    rw [Geometric.SignBracket.channel_name]
    exact NamedEquivalent.refl _
  let res1 : Residual monicCubicPoly ch1 := Residual.ofGeometric fallback_degPos source srcEq scale scaleNn (by
    intro k
    let cur := fallbackBracket.iterate k
    have ref := fallbackBracket.iterate_refines k
    have loIn : firstSpan.Contains cur.interval.lower := ⟨ref.1, cur.interval.valid.trans ref.2⟩
    have hiIn : firstSpan.Contains cur.interval.upper := ⟨ref.1.trans cur.interval.valid, ref.2⟩
    have lip := Bounds.Lipschitz.eval_sub_sq_le monicCubicDense firstSpan loIn hiIn
    rw [Geometric.SignBracket.source_sample]
    change normSq ((Map.Gaussian.gaussianPolynomial monicCubicDense).eval
      (Cast.CoordinateTaylor.ofCoordinate (Geometric.SignBracket.sample fallbackBracket k))) ≤ _
    rw [Map.Gaussian.eval_gaussianPolynomial]
    change normSq (RationalEmbedding.realPoint (monicCubicDense.eval cur.interval.lower)) ≤ _
    rw [RationalEmbedding.normSq_realPoint]
    have hNegNn : 0 ≤ -monicCubicDense.eval cur.interval.lower := by
      have h := neg_le_neg_direct cur.left; rw [show -(0 : Rational) = 0 by decide] at h; exact h
    have hNegLe : -monicCubicDense.eval cur.interval.lower ≤
        monicCubicDense.eval cur.interval.upper - monicCubicDense.eval cur.interval.lower := by
      have h := sub_le_sub_right_direct cur.right (monicCubicDense.eval cur.interval.lower)
      calc -monicCubicDense.eval cur.interval.lower = 0 - monicCubicDense.eval cur.interval.lower := by ring1
        _ ≤ _ := h
    have h1 : monicCubicDense.eval cur.interval.lower ^ 2 ≤
        (monicCubicDense.eval cur.interval.lower - monicCubicDense.eval cur.interval.upper) ^ 2 := by
      have sq := pow_le_pow_direct hNegNn hNegLe 2
      calc monicCubicDense.eval cur.interval.lower ^ 2 = (-monicCubicDense.eval cur.interval.lower) ^ 2 := by ring1
        _ ≤ (monicCubicDense.eval cur.interval.upper - monicCubicDense.eval cur.interval.lower) ^ 2 := sq
        _ = (monicCubicDense.eval cur.interval.lower - monicCubicDense.eval cur.interval.upper) ^ 2 := by ring1
    have h3 : (cur.interval.lower - cur.interval.upper) ^ 2 = cur.interval.width ^ 2 := by
      change (cur.interval.lower - cur.interval.upper) ^ 2 = (cur.interval.upper - cur.interval.lower) ^ 2; ring1
    calc monicCubicDense.eval cur.interval.lower ^ 2
        ≤ slope * (cur.interval.lower - cur.interval.upper) ^ 2 := h1.trans lip
      _ = slope * quarterRadius (firstSpan.width ^ 2) k := by
          rw [h3, fallbackBracket.iterate_width_sq, fallbackBracket_interval]
      _ = quarterRadius scale k := by
          dsimp only [scale]; rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1)
  let prep1 := res1.prepareLocalization
  let own1 := Sidecar.ofRoot (Provenance.PolynomialRoot.Sidecar.ofSelection res1 prep1 prep1.select)
  let h1In : Name.RealInterval.Contains firstSpan ch1.name :=
    Geometric.SignBracket.channel_contains fallbackBracket
  let hull2 := logisticHull firstSpan (by decide) (by decide +kernel)
  let ch2 := Horner.polynomialEval mapPoly ch1
  let ch3 := Horner.polynomialEval mapPoly ch2
  have h2In : Name.RealInterval.Contains hull2 ch2.name :=
    logistic_hull_contains ch1 firstSpan (by decide) (by decide +kernel) h1In
  let o12 : Strict ch1 ch2 :=
    (Strict.ofIntervals firstSpan hull2 h1In h2In (by unfold hull2 logisticHull; decide +kernel)).val
  let ev1 := Horner.AlgebraicInput.evaluate own1 mapPoly
  let ev2 := Horner.AlgebraicInput.evaluate ev1.output mapPoly
  let eq1 : NamedEquivalent (Horner.polynomialEval monicCubicPoly ch1).name (Coherence.exact 0).name :=
    res1.equation
  exact ⟨{ polynomial := logistic
           first := ch1
           second := ch2
           third := ch3
           firstOwner := own1
           secondOwner := ev1.output
           thirdOwner := ev2.output
           firstReal := real1
           firstStep := NamedEquivalent.refl ch2.name
           secondStep := NamedEquivalent.refl ch3.name
           thirdStep := fallbackReturnsOf mapPoly monicCubicPoly returnCofactorPoly rfl rfl rfl eq1
           firstSecondDistinct := distinctOfOrder o12 }, ⟨⟨eq1⟩⟩⟩

/-- Build `logisticInput` together with its operational `monicCubicPoly`-zero witness on `first`. -/
private def logisticInputWithEq (_ : Unit := ()) :
    (inp : Input) × PLift (Nonempty (NamedEquivalent
      (Horner.polynomialEval monicCubicPoly inp.first).name (Coherence.exact 0).name)) :=
  match tryFastLogisticInput () with
  | some fast => fast
  | none => fallbackLogisticInput ()

/-- Validated period-three input for the logistic map `4*x*(1-x)` using the nonrational cubic three-cycle.

Constructed on demand (`Unit` parameter) so module initialization does not run
any isolation or algebraic arithmetic eagerly. Uses 1D-isolated degree-3 cubic
root owners with direct box-verified cycle identities, retaining certified
nonrationality of the starting channel.
-/
def logisticInput (_ : Unit := ()) : Input :=
  (logisticInputWithEq ()).1

/-- Operational `monicCubicPoly`-zero witness on `(logisticInput ()).first`. -/
private theorem logisticInput_first_eq_zero :
    Nonempty (NamedEquivalent
      (Horner.polynomialEval monicCubicPoly (logisticInput ()).first).name (Coherence.exact 0).name) :=
  (logisticInputWithEq ()).2.down

/-- The original cubic `cycleFactor` is nonzero. -/
private theorem cycleFactor_nonzero : (Ascending.ofAscending cycleFactor).isZero = false := by
  unfold cycleFactor
  rw [cast_56, cast_64, cast_112]
  decide

/-- The rational-root candidate list of `cycleFactor` is empty. -/
private theorem cycleFactor_candidates_empty :
    RootCandidates.candidates (Ascending.ofAscending cycleFactor) = [] := by
  unfold cycleFactor
  rw [cast_56, cast_64, cast_112]
  decide

/-- Equivalent exact channels have identical displayed Gaussian values. -/
private theorem exact_values_eq (a b : Canonical)
    (cmp : NamedEquivalent (Coherence.exact a).name (Coherence.exact b).name) : a = b :=
  Equivalent.constant_samples_eq cmp a b (Sequence.Name.Exact.exactNamedSample a)
    (Sequence.Name.Exact.exactNamedSample b)

/-- Any operationally real root of `monicCubicPoly` has no exact Gaussian-rational sidecar. -/
private theorem nonrational_of_monic_root (ch : CoherentNamed)
    (real : NamedEquivalent ch.name ch.conj.name)
    (cubicEq : NamedEquivalent (Horner.polynomialEval monicCubicPoly ch).name (Coherence.exact 0).name) :
    ¬ Nonempty (RationalSidecar ch) := by
  intro supplied
  cases supplied with
  | intro reading =>
    have conjCmp : NamedEquivalent (Coherence.exact reading.value).name
        (Coherence.exact (Canonical.conj reading.value)).name :=
      reading.equivalent.symm.trans (real.trans
        ((CoherentNamed.conj_respects reading.equivalent).trans (CoherentNamed.conj_exact reading.value)))
    have sameVal : reading.value = Canonical.conj reading.value := exact_values_eq _ _ conjCmp
    have imEq : reading.value.im = -reading.value.im := congrArg (fun v : Canonical => v.im) sameVal
    have twiceZero : (2 : Rational) * reading.value.im = 0 := by
      calc (2 : Rational) * reading.value.im = reading.value.im + reading.value.im := by ring1
        _ = -reading.value.im + reading.value.im := congrArg (fun v => v + reading.value.im) imEq
        _ = 0 := by ring1
    have imZero : reading.value.im = 0 := by
      by_cases hz : reading.value.im = 0
      · exact hz
      · exact False.elim ((Fraction.Field.mul_ne_zero_direct (by decide) hz) twiceZero)
    let exactIn := Coherence.exact reading.value
    let zero := Coherence.exact 0
    have transp := Horner.horner_respects ch exactIn zero zero reading.equivalent
      (NamedEquivalent.refl _) monicCubicPoly.coeffs
    have exactOut := Horner.polynomialEval_exact monicCubicPoly reading.value
    have rootVal : monicCubicPoly.eval reading.value = 0 :=
      exact_values_eq _ 0 (exactOut.symm.trans (transp.symm.trans cubicEq))
    have valReal : reading.value = Cast.CoordinateTaylor.ofCoordinate reading.value.re := by
      apply ext
      · rfl
      · exact imZero
    rw [valReal] at rootVal
    change (Map.Gaussian.gaussianPolynomial monicCubicDense).eval
      (Cast.CoordinateTaylor.ofCoordinate reading.value.re) = 0 at rootVal
    rw [Map.Gaussian.eval_gaussianPolynomial] at rootVal
    have coord := congrArg (fun v : Canonical => v.re) rootVal
    have reZero : monicCubicDense.eval reading.value.re = 0 := by
      change (Cast.CoordinateTaylor.ofCoordinate (monicCubicDense.eval reading.value.re)).re =
        (0 : Canonical).re at coord
      rwa [Data.Gaussian.Basic.zero_re] at coord
    have fullZero : (Ascending.ofAscending cycleFactor).eval reading.value.re = 0 := by
      rw [Ascending.eval_ofAscending, cycleFactor_eq_sixtyFour_mul_monic]
      rw [show scalarEval reading.value.re monicCycleFactor = monicCubicDense.eval reading.value.re by
        exact (Ascending.eval_ofAscending monicCycleFactor reading.value.re).symm, reZero]
      ring1
    have mem := RootCandidates.root_mem_candidates (Ascending.ofAscending cycleFactor)
      cycleFactor_nonzero reading.value.re fullZero
    rw [cycleFactor_candidates_empty] at mem
    cases mem

/-- The base cycle channel of `logisticInput` has no exact Gaussian-rational sidecar. -/
theorem logisticInput_first_nonrational :
    ¬ Nonempty (RationalSidecar (logisticInput ()).first) := by
  cases logisticInput_first_eq_zero with
  | intro cubicEq => exact nonrational_of_monic_root _ (logisticInput ()).firstReal cubicEq

/-- Construct an exactly `n`-periodic orbit for `logisticInput` at any requested positive period `n`. -/
def logisticOrbit (n : Nat) (positive : 0 < n) : PeriodicOrbit (logisticInput ()) n positive :=
  PeriodThree.construct (logisticInput ()) n positive

end Purelib.Examples.Dynamics.Interval.LogisticThreeCycle
end
