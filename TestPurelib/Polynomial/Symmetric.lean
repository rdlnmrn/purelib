module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.NumberTheory.Transcendence.HermiteDivisibility
import Purelib.Polynomial.Ascending.Integer.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Symmetric.ApproximateRoots
import Purelib.Polynomial.Symmetric.Basic
import Purelib.Polynomial.Symmetric.OrbitPolynomial
import Purelib.Polynomial.Symmetric.Reduction
import Purelib.Polynomial.Symmetric.Vieta

/-!
# Symmetric polynomial, Vieta, orbit-polynomial, and FTA approximate-root regressions

Checks exact integer reductions via `symmetricToElem`, Vieta specializations via
`vietaSymInt`, orbit polynomials `orbitIntPoly` for `subsetVecs` and `boxVecs`,
and the constructive FTA approximate-root and lower-radius bridges.
-/

namespace TestPurelib.Polynomial.Symmetric

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.NumberTheory.Transcendence.HermiteDivisibility (coeff)
open Purelib.Polynomial.Ascending.Integer.Basic (eval)
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Symmetric.ApproximateRoots
open Purelib.Polynomial.Symmetric.Basic
open Purelib.Polynomial.Symmetric.OrbitPolynomial
open Purelib.Polynomial.Symmetric.Reduction
open Purelib.Polynomial.Symmetric.Vieta

-- Power sums `x₀² + x₁² = e₁² - 2 e₂` on `X² - 2` (`e₁ = 0`, `e₂ = -2`) yield `4`.
example : vietaSymInt [-2, 0, 1] 2 2 (sumEvalPoly 2 [0, 0, 1]) = 4 := by
  decide +kernel

-- On `2 X² - 3 X + 5`, `a₀² (α₁² + α₂²) = (-3)² - 2 * 2 * 5 = -11`.
example : vietaSymInt [5, -3, 2] 2 2 (sumEvalPoly 2 [0, 0, 1]) = -11 := by
  decide +kernel

-- On `X³ - 2`, `α₁³ + α₂³ + α₃³ = 6` and `α₁² + α₂² + α₃² = 0`.
example : vietaSymInt [-2, 0, 0, 1] 3 3 (sumEvalPoly 3 [0, 0, 0, 1]) = 6 := by
  decide +kernel

example : vietaSymInt [-2, 0, 0, 1] 3 2 (sumEvalPoly 3 [0, 0, 1]) = 0 := by
  decide +kernel

-- Orbit polynomial for `subsetVecs 2 = {(0,0),(0,1),(1,0),(1,1)}` on `X² - 2`
-- has roots `0, √2, -√2, 0`, i.e., `X² (X² - 2) = X⁴ - 2 X²`.
example : orbitIntPoly [-2, 0, 1] 2 (subsetVecs 2) = [0, 0, -2, 0, 1] := by
  decide +kernel

-- Leading coefficient and zero constant term of `orbitIntPoly` on `subsetVecs m`.
example : coeff (orbitIntPoly [1, -3, 2] 2 (subsetVecs 2)) (subsetVecs 2).length = Int.pow 2 4 :=
  lead_orbitIntPoly [1, -3, 2] 2 (subsetVecs 2)

example : coeff (orbitIntPoly [1, -3, 2] 2 (subsetVecs 2)) 0 = 0 :=
  coeff_zero_orbitIntPoly_of_mem_zero [1, -3, 2] 2 (subsetVecs 2) (zero_mem_subsetVecs 2)

-- `subsetVecs m` and `boxVecs d m` are transposition-closed (`OrbitClosed`).
example : OrbitClosed (subsetVecs 3) := orbitClosed_subsetVecs 3

example : OrbitClosed (boxVecs 1 2) := orbitClosed_boxVecs 1 2

-- Constructive FTA approximate-roots bridge on `X² - 2` and `X³ - 2`.
example : ∃ R : Rational, 1 ≤ R ∧ ∀ ε : Rational, 0 < ε →
    ∃ β : Fin 2 → Canonical,
      (∀ i : Fin 2, normSq (β i) ≤ R ^ 2) ∧
      (∀ k : Fin 2,
        normSq ((coeff [-2, 0, 1] 2 : Canonical) * evalCast (elemSym 2 (k.val + 1)) β -
          (vietaSign [-2, 0, 1] 2 k : Canonical)) ≤ ε ^ 2) ∧
      (∀ i : Fin 2, normSq (eval [-2, 0, 1] (β i)) ≤ ε ^ 2) :=
  exists_fta_approx_roots [-2, 0, 1] 2 rfl (by decide) (by decide)

example : ∃ (rMin ε₀ : Rational), 0 < rMin ∧ 0 < ε₀ ∧
    ∀ z : Canonical, normSq z ≤ (3 : Rational) ^ 2 → normSq (eval [-2, 0, 1] z) ≤ ε₀ ^ 2 →
      rMin ^ 2 ≤ normSq z :=
  exists_root_lower_radius_of_const_ne_zero [-2, 0, 1] (by decide) (by decide)

end TestPurelib.Polynomial.Symmetric
