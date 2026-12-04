module

import Purelib.Algebra.Galois.CyclotomicRadical
import Purelib.Algebra.Galois.ExplicitAlgebra
import Purelib.Algebra.Galois.Factorizer
import Purelib.Algebra.Galois.FactorizerLift
import Purelib.Algebra.Galois.SplittingField
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.GCD

/-!
# Regressions for constructive factorization lifting and splitting fields
-/

namespace TestPurelib.Algebra.Galois.SplittingField

open Purelib.Algebra.Galois
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.GCD (gcd)

/-- Concrete quadratic polynomial `X^2 - 2 ∈ ℚ[X]`. -/
private def polyX2Sub2 : DensePolynomial Rational := ⟨[1, 0, -2]⟩

/-- Concrete cubic polynomial `X^3 - 2 ∈ ℚ[X]`. -/
private def polyX3Sub2 : DensePolynomial Rational := ⟨[1, 0, 0, -2]⟩

private theorem polyX2Sub2_nz : polyX2Sub2.isZero = false := by decide +kernel
private theorem polyX2Sub2_sq : (gcd polyX2Sub2 (derivative polyX2Sub2)).natDegree = 0 := by decide +kernel

private theorem polyX3Sub2_nz : polyX3Sub2.isZero = false := by decide +kernel
private theorem polyX3Sub2_sq : (gcd polyX3Sub2 (derivative polyX3Sub2)).natDegree = 0 := by decide +kernel

/-- Executable rational factorization of `X^2 - 2` produces certified irreducible factors summing to degree 2. -/
private theorem test_rationalFactorizer_x2_sub_2 :
    let res := rationalFactorizer.factor polyX2Sub2 polyX2Sub2_nz
    (res.factors.map DensePolynomial.natDegree).sum = 2 ∧
    ∀ g ∈ res.factors, PolyIrreducible g :=
  let res := rationalFactorizer.factor polyX2Sub2 polyX2Sub2_nz
  ⟨res.deg_sum, res.factors_irred⟩

/-- Splitting field of `X^2 - 2` over `ℚ` is Galois with faithful root-permutation action. -/
private theorem test_splittingField_x2_sub_2 :
    let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer polyX2Sub2 polyX2Sub2_nz polyX2Sub2_sq
    S.autGroup.IsGalois ∧
    S.autGroup.order = S.dim ∧
    (∀ i j : Fin polyX2Sub2.natDegree, i ≠ j → S.roots i ≠ S.roots j) := by
  let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer polyX2Sub2 polyX2Sub2_nz polyX2Sub2_sq
  exact ⟨S.isGalois, S.order_eq,
    roots_nodup_of_squarefree charZero_rational polyX2Sub2_nz polyX2Sub2_sq S.roots S.splits⟩

/-- Splitting field of `X^3 - 2` over `ℚ` is Galois with faithful permutation representation `Gal(f) ↪ S_3`. -/
private theorem test_splittingField_x3_sub_2 :
    let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer polyX3Sub2 polyX3Sub2_nz polyX3Sub2_sq
    have hNodup := roots_nodup_of_squarefree charZero_rational polyX3Sub2_nz polyX3Sub2_sq S.roots S.splits
    S.autGroup.IsGalois ∧
    (∀ g1 g2 : Fin S.autGroup.order,
      (∀ i, (S.rootPerm polyX3Sub2_nz hNodup g1).forward i = (S.rootPerm polyX3Sub2_nz hNodup g2).forward i) →
      g1 = g2) ∧
    (∀ g1 g2 : Fin S.autGroup.order, ∀ i,
      (S.rootPerm polyX3Sub2_nz hNodup (S.autGroup.mul g1 g2)).forward i =
        (S.rootPerm polyX3Sub2_nz hNodup g1).forward ((S.rootPerm polyX3Sub2_nz hNodup g2).forward i)) := by
  let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer polyX3Sub2 polyX3Sub2_nz polyX3Sub2_sq
  have hNodup := roots_nodup_of_squarefree charZero_rational polyX3Sub2_nz polyX3Sub2_sq S.roots S.splits
  exact ⟨S.isGalois, fun _ _ h => S.rootPerm_injective polyX3Sub2_nz hNodup h,
    fun g1 g2 i => S.rootPerm_mul polyX3Sub2_nz hNodup g1 g2 i⟩

/-- Lifting `rationalFactorizer` to any `FinFieldExt Rational d` produces a complete factorizer. -/
private theorem test_liftFinFieldExt_contract {d : Nat} (E : FinFieldExt Rational d)
    (f : DensePolynomial (AlgElem E.toFinAlgebra)) (hfNz : f.isZero = false) :
    let facE := rationalFactorizer.liftFinFieldExt charZero_rational E
    let res := facE.factor f hfNz
    (res.factors.map DensePolynomial.natDegree).sum = f.natDegree ∧
    ∀ g ∈ res.factors, PolyIrreducible g := by
  let facE := rationalFactorizer.liftFinFieldExt charZero_rational E
  let res := facE.factor f hfNz
  exact ⟨res.deg_sum, res.factors_irred⟩

end TestPurelib.Algebra.Galois.SplittingField
