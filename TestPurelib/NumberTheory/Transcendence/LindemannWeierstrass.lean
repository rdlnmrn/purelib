module

import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.SquareRoot.Two
import Purelib.Approximation.Gaussian.Trigonometric.Name
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Examples.Transcendence
import Purelib.NumberTheory.Transcendence
import Purelib.NumberTheory.Transcendence.HermiteOrbitBound
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Ascending.Integer.Basic

/-!
# Quantitative Lindemann-Weierstrass and elementary corollary regressions

Verifies explicit positive margins and root-proximity thresholds, nonzero orbit
constant terms, the master quantitative Lindemann-Weierstrass lower bound, and
certified `Division.Prepared` witnesses for `e^α`, `cos(α)`, `sin(α)`, and
`log(α)` across exact and irrational algebraic channels through the public
`Purelib.NumberTheory.Transcendence` facade.
-/

namespace TestPurelib.NumberTheory.Transcendence.LindemannWeierstrass

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Exponential.Progressive
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (truncatedExp)
open Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Examples.Transcendence (exactInt_annihilated logTwoBranch sqrtTwo_annihilated)
open Purelib.NumberTheory.Transcendence.ElementaryCorollaries
open Purelib.NumberTheory.Transcendence.HermiteOrbitBound (blocksKtot)
open Purelib.NumberTheory.Transcendence.LindemannWeierstrass
open Purelib.NumberTheory.Transcendence.TranscendenceE (toDenseGaussian)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Ascending.Integer.Basic (eval)

example : (0 : Rational) < lwMarginSq [-2, 1] [-1, 1] :=
  lwMarginSq_pos [-2, 1] [-1, 1]

example : (0 : Rational) < lwMarginSq [-4, 1] [-2, 0, 1] :=
  lwMarginSq_pos [-4, 1] [-2, 0, 1]

example : (0 : Rational) < lwRootThreshold [-4, 1] [-2, 0, 1] :=
  lwRootThreshold_pos [-4, 1] [-2, 0, 1]

example : blocksKtot [-2, 0, 1] 2 (lwBlocks [-4, 1] 1 2) ≠ 0 :=
  blocksKtot_lwBlocks_ne_zero [-2, 0, 1] 2 rfl (by decide) (by decide) (by decide)
    [-4, 1] 1 (by decide) (by decide)

example :
    ∀ z : Canonical, normSq (eval [-2, 0, 1] z) ≤ (lwRootThreshold [-4, 1] [-2, 0, 1]) ^ 2 →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        lwMarginSq [-4, 1] [-2, 0, 1] ≤ normSq (eval [-4, 1] (truncatedExp z N)) :=
  lw_root_or_exp_lower_at [-4, 1] [-2, 0, 1] 2 ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide)

example :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-7, 0, 1])
        (Range.Coherent.exp (CoherentNamed.Coherence.exact (1 : Canonical)).name)) :=
  prepared_poly_exp_algebraic [-7, 0, 1] [-1, 1] 1
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide)
    (CoherentNamed.Coherence.exact (1 : Canonical)) (exactInt_annihilated 1)

example :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-17, 0, 1])
        (Range.Coherent.exp SquareRoot.Two.named.name)) :=
  prepared_poly_exp_algebraic [-17, 0, 1] [-2, 0, 1] 2
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide)
    SquareRoot.Two.named sqrtTwo_annihilated

example :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-1, 6])
        (Trigonometric.Name.cosine SquareRoot.Two.named)) :=
  prepared_poly_cos_algebraic [-1, 6] [-2, 0, 1] 2
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide)
    SquareRoot.Two.named sqrtTwo_annihilated

example :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-1, 0, 3])
        (Trigonometric.Name.cosine (CoherentNamed.Coherence.exact (1 : Canonical)))) :=
  prepared_poly_cos_algebraic [-1, 0, 3] [-1, 1] 1
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide)
    (CoherentNamed.Coherence.exact (1 : Canonical)) (exactInt_annihilated 1)

example :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-1, 1])
        (Trigonometric.Name.sine (CoherentNamed.Coherence.exact (1 : Canonical)))) :=
  prepared_poly_sin_algebraic [-1, 1] [-1, 1] 1
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide)
    (CoherentNamed.Coherence.exact (1 : Canonical)) (exactInt_annihilated 1)

example :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [-1, 0, 2]) logTwoBranch.output) :=
  prepared_poly_log_algebraic [-1, 0, 2] [-2, 1] 1
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide) (by decide)
    (CoherentNamed.Coherence.exact (2 : Canonical)) (exactInt_annihilated 2) logTwoBranch

example :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [0, -1, 1]) logTwoBranch.output) :=
  prepared_poly_log_algebraic [0, -1, 1] [-2, 1] 1
    ⟨1, by decide⟩ rfl (by decide) (by decide) (by decide) (by decide)
    (CoherentNamed.Coherence.exact (2 : Canonical)) (exactInt_annihilated 2) logTwoBranch

example :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian [3]) logTwoBranch.output) :=
  prepared_poly_log_algebraic [3] [-2, 1] 1
    ⟨0, by decide⟩ rfl (by decide) (by decide) (by decide) (by decide)
    (CoherentNamed.Coherence.exact (2 : Canonical)) (exactInt_annihilated 2) logTwoBranch

end TestPurelib.NumberTheory.Transcendence.LindemannWeierstrass
