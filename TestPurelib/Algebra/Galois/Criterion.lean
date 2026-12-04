module

import Purelib.Algebra.Galois.BallValue
import Purelib.Algebra.Galois.Constructible
import Purelib.Algebra.Galois.Criterion
import Purelib.Algebra.Galois.CyclotomicRadical
import Purelib.Algebra.Galois.ExplicitAlgebra
import Purelib.Algebra.Galois.Factorizer
import Purelib.Algebra.Galois.RadicalNecessity
import Purelib.Algebra.Galois.SplittingField
import Purelib.Algebra.Radical.BallValue
import Purelib.Algebra.Radical.Elimination
import Purelib.Algebra.Radical.Syntax
import Purelib.Data.Fin.Bijection.Derived
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.GCD
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Regressions for the complete fixed-polynomial Galois criterion and radical-formula necessity
-/

namespace TestPurelib.Algebra.Galois.Criterion

open Purelib.Algebra.Galois
open Purelib.Algebra.Radical (RadicalFormula BallValue combineEnv)
open Purelib.Algebra.Radical.Elimination (RingEval)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.GCD (gcd)

/-- Concrete quadratic polynomial `X^2 - 2 ∈ ℚ[X]`. -/
private def polyX2Sub2 : DensePolynomial Rational := ⟨[1, 0, -2]⟩

private theorem polyX2Sub2_nz : polyX2Sub2.isZero = false := by decide +kernel
private theorem polyX2Sub2_sq : (gcd polyX2Sub2 (derivative polyX2Sub2)).natDegree = 0 := by decide +kernel

private theorem polyX2Sub2_irred : PolyIrreducible polyX2Sub2 := by
  let coeffs : Fin 3 → Int := fun k => match k.val with | 0 => -2 | 1 => 0 | _ => 1
  have hE := eisenstein_irred prime_two (by decide : 1 ≤ 2) coeffs
    rfl
    (fun k hk => match k with
      | ⟨0, _⟩ => ⟨-1, rfl⟩
      | ⟨1, _⟩ => ⟨0, rfl⟩
      | ⟨2, _⟩ => False.elim (Nat.lt_irrefl 2 hk))
    (by intro ⟨q, hq⟩; change (-2 : Int) = 4 * q at hq; omega0)
  intro u v hu hv hEq
  exact hE u v hu hv fun x => by
    have hP : (polyOfAscCoeffs (fun k : Fin 3 => (coeffs k : Rational))).eval x = polyX2Sub2.eval x := by
      change (((0 * x + 1) * x + 0) * x + (-2)) = (((0 * x + 1) * x + 0) * x + (-2))
      rfl
    rw [hP]; exact hEq x

/-- Direct height-1 `PureRadicalTower` over `ℚ` adjoining a root of `X^2 - 2` forces
`Gal(X^2 - 2)` to be solvable via `irred_radical_solvability_iff`. -/
private theorem test_x2_sub_2_solvable_via_irred_criterion :
    let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer polyX2Sub2 polyX2Sub2_nz polyX2Sub2_sq
    ∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d) := by
  let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer polyX2Sub2 polyX2Sub2_nz polyX2Sub2_sq
  have hIff := irred_radical_solvability_iff charZero_rational rationalFactorizer
    polyX2Sub2_nz (by decide : 1 ≤ polyX2Sub2.natDegree) polyX2Sub2_irred S
  apply hIff.mp
  let B := baseAlg Rational
  let A := radicalStepAlg B 2 (by decide : 1 ≤ 2) (AlgElem.scalar 2)
  let T : PureRadicalTower Rational 1 (2 * 1) A :=
    PureRadicalTower.snoc PureRadicalTower.nil 2 (by decide : 2 ≤ 2) (AlgElem.scalar 2)
  let α : AlgElem A := radicalGen B 2 (by decide : 2 ≤ 2) (AlgElem.scalar 2)
  have hRoot : evalPolyAlg polyX2Sub2 α = 0 := by
    change (((0 * α + AlgElem.scalar 1) * α + AlgElem.scalar 0) * α + AlgElem.scalar (-2)) = 0
    have hSq : α ^ 2 = AlgElem.scalar 2 := by
      have hP := radicalGen_pow_eq B 2 (by decide : 2 ≤ 2) (AlgElem.scalar 2)
      rw [(radicalBaseIncl B 2 (by decide : 1 ≤ 2) (AlgElem.scalar 2)).map_scalar] at hP
      exact hP
    have h1 : AlgElem.scalar (A := A) (1 : Rational) = 1 := AlgElem.scalar_one
    have h0 : AlgElem.scalar (A := A) (0 : Rational) = 0 := AlgElem.scalar_zero
    have hNeg2 : AlgElem.scalar (A := A) (-2 : Rational) = -(AlgElem.scalar 2) := by
      have := AlgElem.scalar_add (A := A) (2 : Rational) (-2 : Rational)
      have hZ : (2 : Rational) + (-2 : Rational) = 0 := by decide +kernel
      rw [hZ, AlgElem.scalar_zero] at this
      calc AlgElem.scalar (A := A) (-2 : Rational)
          = (AlgElem.scalar 2 + AlgElem.scalar (-2)) - AlgElem.scalar 2 := by ring1
        _ = 0 - AlgElem.scalar 2 := by rw [← this]
        _ = -(AlgElem.scalar 2) := by ring1
    rw [h1, h0, hNeg2]
    calc (((0 * α + 1) * α + 0) * α + -(AlgElem.scalar 2))
        = α ^ 2 - AlgElem.scalar 2 := by ring1
      _ = AlgElem.scalar 2 - AlgElem.scalar 2 := by rw [hSq]
      _ = 0 := by ring1
  exact ⟨1, 2 * 1, A, ⟨T, ⟨α, hRoot⟩⟩⟩

/-- Both directions of `galois_radical_solvability_iff` hold for `Gal(X^2 - 2)`:
solvability yields a `PureRadicalTower` embedding back. -/
private theorem test_galois_criterion_roundtrip :
    let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer polyX2Sub2 polyX2Sub2_nz polyX2Sub2_sq
    ∃ (h r : Nat) (A : FinAlgebra Rational r),
      Nonempty (PureRadicalTower Rational h r A × AlgEmbedding S.field.toFinAlgebra A) := by
  let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer polyX2Sub2 polyX2Sub2_nz polyX2Sub2_sq
  exact (galois_radical_solvability_iff charZero_rational rationalFactorizer S.field S.autGroup S.isGalois).mpr
    test_x2_sub_2_solvable_via_irred_criterion

/-- `X^3 - 2` (irreducible from `Constructible.lean`) is solvable by radicals over `ℚ`:
adjoining `2^(1/3)` in a height-1 `PureRadicalTower` forces `Gal(X^3 - 2)` to be solvable. -/
private theorem test_x3_sub_2_solvable_from_single_root :
    let f : DensePolynomial Rational := ⟨[1, 0, 0, -2]⟩
    have hfNz : f.isZero = false := by decide +kernel
    have hfSq : (gcd f (derivative f)).natDegree = 0 := by decide +kernel
    let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer f hfNz hfSq
    ∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d) := by
  let f : DensePolynomial Rational := ⟨[1, 0, 0, -2]⟩
  have hfNz : f.isZero = false := by decide +kernel
  have hfSq : (gcd f (derivative f)).natDegree = 0 := by decide +kernel
  let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer f hfNz hfSq
  let B := baseAlg Rational
  let A := radicalStepAlg B 3 (by decide : 1 ≤ 3) (AlgElem.scalar 2)
  let T : PureRadicalTower Rational 1 (3 * 1) A :=
    PureRadicalTower.snoc PureRadicalTower.nil 3 (by decide : 2 ≤ 3) (AlgElem.scalar 2)
  let α : AlgElem A := radicalGen B 3 (by decide : 2 ≤ 3) (AlgElem.scalar 2)
  have hRoot : evalPolyAlg f α = 0 := by
    change ((((0 * α + AlgElem.scalar 1) * α + AlgElem.scalar 0) * α + AlgElem.scalar 0) * α +
      AlgElem.scalar (-2)) = 0
    have hCube : α ^ 3 = AlgElem.scalar 2 := by
      have hP := radicalGen_pow_eq B 3 (by decide : 2 ≤ 3) (AlgElem.scalar 2)
      rw [(radicalBaseIncl B 3 (by decide : 1 ≤ 3) (AlgElem.scalar 2)).map_scalar] at hP
      exact hP
    have h1 : AlgElem.scalar (A := A) (1 : Rational) = 1 := AlgElem.scalar_one
    have h0 : AlgElem.scalar (A := A) (0 : Rational) = 0 := AlgElem.scalar_zero
    have hNeg2 : AlgElem.scalar (A := A) (-2 : Rational) = -(AlgElem.scalar 2) := by
      have := AlgElem.scalar_add (A := A) (2 : Rational) (-2 : Rational)
      have hZ : (2 : Rational) + (-2 : Rational) = 0 := by decide +kernel
      rw [hZ, AlgElem.scalar_zero] at this
      calc AlgElem.scalar (A := A) (-2 : Rational)
          = (AlgElem.scalar 2 + AlgElem.scalar (-2)) - AlgElem.scalar 2 := by ring1
        _ = 0 - AlgElem.scalar 2 := by rw [← this]
        _ = -(AlgElem.scalar 2) := by ring1
    rw [h1, h0, hNeg2]
    calc ((((0 * α + 1) * α + 0) * α + 0) * α + -(AlgElem.scalar 2))
        = α ^ 3 - AlgElem.scalar 2 := by ring1
      _ = AlgElem.scalar 2 - AlgElem.scalar 2 := by rw [hCube]
      _ = 0 := by ring1
  exact solvable_of_irred_root_in_pureRadicalTower charZero_rational rationalFactorizer
    hfNz doublingCubePoly_irred S T α hRoot

/-- Public contract check for constant `RadicalFormula 0 h` necessity in constructive `BallValue` (`ℂ`)
and exact Gaussian rationals (`Canonical`), plus the nonsolvable obstruction theorem. -/
private theorem test_constant_radicalFormula_contracts
    {f : DensePolynomial Rational} (hfNz : f.isZero = false) (hfIrred : PolyIrreducible f)
    (S : SplittingFieldData f)
    (hNonsolv : ¬ ∃ s : Nat, Action.Trivial (derivedAt S.autGroup.regularAction s))
    {h : Nat} (F : RadicalFormula 0 h) :
    (∀ (u : Fin h → BallValue),
      F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u →
      ∀ (y : BallValue),
        F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y →
        ¬ BallValue.IsZero (evalPolyInRingEval BallValue.ringEval f y)) ∧
    (∀ (u : Fin h → Canonical),
      F.tower.ValidIn RingEval.exactGaussian.toEvalStructure Fin.elim0 u →
      ∀ (y : Canonical),
        F.output.EvalIn RingEval.exactGaussian.toEvalStructure (combineEnv Fin.elim0 u) y →
        evalPolyInRingEval RingEval.exactGaussian f y ≠ 0) :=
  ⟨fun u hV y hO =>
      not_constant_radicalFormula_ballValue_of_nonsolvable hfNz hfIrred S hNonsolv F u hV y hO,
   fun u hV y hO =>
      not_constant_radicalFormula_exactGaussian_of_nonsolvable hfNz hfIrred S hNonsolv F u hV y hO⟩

end TestPurelib.Algebra.Galois.Criterion
