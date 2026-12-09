module

public import Purelib.Algebra.Galois.Criterion
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.SplittingField
public import Purelib.Algebra.Galois.UnsolvableQuintic
public import Purelib.Algebra.Radical.BallValue
public import Purelib.Algebra.Radical.Elimination
public import Purelib.Algebra.Radical.Syntax
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Analytic `BallValue` Specializations of the Galois Criterion and Quintic Obstructions

Optional analytic bridge specializing the purely algebraic `RadicalEvalDomain` theorems of
`Purelib.Algebra.Galois.Criterion` and `Purelib.Algebra.Galois.UnsolvableQuintic` to
constructive complex `BallValue` evaluations.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Radical (BallValue RadicalFormula combineEnv)
open Purelib.Algebra.Radical.Elimination (RingEval)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

private theorem bv_ringEval_add_zero {V : Type*} (R : RingEval V) (x : V) :
    R.eqv (R.add x (R.ofGaussian 0)) x :=
  R.equivalence.eqv_trans (R.arithmetic.add_comm x _) (R.arithmetic.zero_add x)

private theorem bv_ringEval_mul_zero {V : Type*} (R : RingEval V) (x : V) :
    R.eqv (R.mul x (R.ofGaussian 0)) (R.ofGaussian 0) := by
  let z := R.mul x (R.ofGaussian 0)
  have h1 := R.arithmetic.left_distrib x (R.ofGaussian 0) (R.ofGaussian 0)
  have h2 := R.equivalence.mul_congr (R.equivalence.eqv_refl x) (R.arithmetic.zero_add (R.ofGaussian 0))
  have h3 : R.eqv (R.add z z) z := R.equivalence.eqv_trans (R.equivalence.eqv_symm h1) h2
  have h4 := R.equivalence.add_congr (R.equivalence.eqv_refl (R.neg z)) h3
  have h5 := R.equivalence.eqv_trans (R.arithmetic.add_assoc (R.neg z) z z) h4
  have h6 := R.equivalence.eqv_trans
    (R.equivalence.add_congr (R.arithmetic.neg_add_cancel z) (R.equivalence.eqv_refl z)) (R.arithmetic.zero_add z)
  exact R.equivalence.eqv_trans (R.equivalence.eqv_trans (R.equivalence.eqv_symm h6) h5) (R.arithmetic.neg_add_cancel z)

/-- Constructive complex `BallValue` instance of `RadicalEvalDomain`, proved using
`BallValue.decideZeroOrGap` and the Drazin lower bound `BallValue.normSqGe_of_mul_eqv_ofGaussian`. -/
def RadicalEvalDomain.ballValue : RadicalEvalDomain BallValue where
  toRingEval := BallValue.ringEval
  coprime_mul_zero {a b s t} hMul hBez := by
    have hBoundPos : (0 : Rational) < s.bound := BallValue.bound_pos s
    have hGapPos : (0 : Rational) < normSq (1 : Canonical) / s.bound := by
      have h1 : normSq (1 : Canonical) = 1 := by decide +kernel
      rw [h1]
      exact div_pos_direct (by decide +kernel) hBoundPos
    have hSBound : BallValue.NormSqLe s s.bound := by
      intro tol hTol
      refine ⟨1, by decide +kernel, fun e he hle => ?_⟩
      have hStep := BallValue.normSq_approx_le_bound s he hle
      calc normSq (s.approx e he) ≤ s.bound := hStep
        _ = s.bound + 0 := by ring1
        _ ≤ s.bound + tol := add_le_add_direct (le_refl _) hTol.le
    have hDich : ¬ BallValue.IsZero a → BallValue.NormSqGe a (normSq (1 : Canonical) / s.bound) := by
      intro haNz
      have hb0 : BallValue.IsZero b := BallValue.zero_of_mul_zero_of_ne_zero haNz hMul
      have hTb0 : BallValue.ApproxEq (BallValue.mul t b) BallValue.zero :=
        BallValue.approxEq_trans
          (BallValue.ringEval.equivalence.mul_congr (BallValue.approxEq_refl t) hb0)
          (bv_ringEval_mul_zero BallValue.ringEval t)
      have hSaOne : BallValue.ApproxEq (BallValue.mul a s) (BallValue.ofGaussian 1) := by
        have h1 : BallValue.ApproxEq (BallValue.add (BallValue.mul s a) (BallValue.mul t b))
            (BallValue.add (BallValue.mul s a) BallValue.zero) :=
          BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl (BallValue.mul s a)) hTb0
        have h2 : BallValue.ApproxEq (BallValue.add (BallValue.mul s a) BallValue.zero)
            (BallValue.mul s a) :=
          bv_ringEval_add_zero BallValue.ringEval (BallValue.mul s a)
        have h3 := BallValue.approxEq_trans (BallValue.approxEq_symm h2)
          (BallValue.approxEq_trans (BallValue.approxEq_symm h1) hBez)
        exact BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_comm a s) h3
      exact BallValue.normSqGe_of_mul_eqv_ofGaussian hSaOne hSBound hBoundPos
    match BallValue.decideZeroOrGap hGapPos hDich with
    | PSum.inl ha0 => exact PSum.inl ha0
    | PSum.inr hGe =>
        exact PSum.inr (BallValue.zero_of_mul_zero_of_ne_zero
          (BallValue.not_isZero_of_normSqGe hGapPos hGe) hMul)

/-- Constructive coprime zero-divisor splitting on `BallValue`: if `a * b ≈ 0` and
`s * a + t * b ≈ 1`, then either `a ≈ 0` or `b ≈ 0`. -/
def ballValue_coprime_mul_zero {a b s t : BallValue}
    (hMul : BallValue.IsZero (BallValue.mul a b))
    (hBez : BallValue.ApproxEq (BallValue.add (BallValue.mul s a) (BallValue.mul t b))
      (BallValue.ofGaussian 1)) :
    PSum (BallValue.IsZero a) (BallValue.IsZero b) :=
  RadicalEvalDomain.ballValue.coprime_mul_zero hMul hBez

/-- **Constant Radical-Formula Necessity in `BallValue` (`ℂ`)**:
If a constant `RadicalFormula 0 h` has a valid constructive complex `BallValue` evaluation
producing a root of an irreducible polynomial `f ∈ ℚ[X]`, then `Gal(f)` must be solvable. -/
theorem solvable_of_constant_radicalFormula_ballValue
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → BallValue) (hValid : F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u)
    (y : BallValue) (hOut : F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y)
    {f : DensePolynomial Rational} (hfNz : f.isZero = false) (hfIrred : PolyIrreducible f)
    (S : SplittingFieldData f)
    (hRoot : BallValue.IsZero (evalPolyInRingEval BallValue.ringEval f y)) :
    ∃ s : Nat, Action.Trivial (derivedAt S.autGroup.regularAction s) :=
  solvable_of_constant_radicalFormula RadicalEvalDomain.ballValue F u hValid y hOut hfNz hfIrred S hRoot

/-- **Obstruction in Constructive `BallValue` (`ℂ`)**:
If an irreducible polynomial `f ∈ ℚ[X]` has nonsolvable Galois group `S.autGroup`, then
no constant `RadicalFormula 0 h` can validly evaluate in `BallValue` to any root of `f`. -/
theorem not_constant_radicalFormula_ballValue_of_nonsolvable
    {f : DensePolynomial Rational} (hfNz : f.isZero = false) (hfIrred : PolyIrreducible f)
    (S : SplittingFieldData f)
    (hNonsolv : ¬ ∃ s : Nat, Action.Trivial (derivedAt S.autGroup.regularAction s))
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → BallValue) (hValid : F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u)
    (y : BallValue) (hOut : F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ BallValue.IsZero (evalPolyInRingEval BallValue.ringEval f y) := fun hRoot =>
  hNonsolv (solvable_of_constant_radicalFormula_ballValue F u hValid y hOut hfNz hfIrred S hRoot)

/-- No constant `RadicalFormula 0 h` can evaluate in constructive `BallValue` (`ℂ`) to a root of
any irreducible depressed quintic `X^5 + c1 X + c0` with `a < b` and `f(a) > 0 > f(b)`. -/
theorem depressed_quintic_no_constant_radicalFormula_ballValue (c1 c0 : Rational)
    (hIrred : PolyIrreducible (depressedQuintic c1 c0))
    (a b : Rational) (hab : a < b)
    (ha : (0 : Rational) < (depressedQuintic c1 c0).eval a)
    (hb : (depressedQuintic c1 c0).eval b < (0 : Rational))
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → BallValue) (hValid : F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u)
    (y : BallValue) (hOut : F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ BallValue.IsZero (evalPolyInRingEval BallValue.ringEval (depressedQuintic c1 c0) y) :=
  depressed_quintic_no_constant_radicalFormula RadicalEvalDomain.ballValue
    c1 c0 hIrred a b hab ha hb F u hValid y hOut

/-- **Arithmetic Abel–Ruffini for `X^5 - 4X + 2` in Constructive `ℂ` (`BallValue`)**:
No constant `RadicalFormula 0 h` can validly evaluate in `BallValue` to any root of `X^5 - 4X + 2`. -/
theorem x5Sub4XAdd2_no_constant_radicalFormula_ballValue
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → BallValue) (hValid : F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u)
    (y : BallValue) (hOut : F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ BallValue.IsZero (evalPolyInRingEval BallValue.ringEval x5Sub4XAdd2 y) :=
  depressed_quintic_no_constant_radicalFormula_ballValue (-4) 2 x5Sub4XAdd2_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) F u hValid y hOut

/-- **Arithmetic Abel–Ruffini for `X^5 - 6X + 3` in Constructive `ℂ` (`BallValue`)**:
No constant `RadicalFormula 0 h` can validly evaluate in `BallValue` to any root of `X^5 - 6X + 3`. -/
theorem x5Sub6XAdd3_no_constant_radicalFormula_ballValue
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → BallValue) (hValid : F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u)
    (y : BallValue) (hOut : F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ BallValue.IsZero (evalPolyInRingEval BallValue.ringEval x5Sub6XAdd3 y) :=
  depressed_quintic_no_constant_radicalFormula_ballValue (-6) 3 x5Sub6XAdd3_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) F u hValid y hOut

/-- **Arithmetic Abel–Ruffini for `X^5 - 4X - 2` in Constructive `ℂ` (`BallValue`)**:
No constant `RadicalFormula 0 h` can validly evaluate in `BallValue` to any root of `X^5 - 4X - 2`. -/
theorem x5Sub4XSub2_no_constant_radicalFormula_ballValue
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → BallValue) (hValid : F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u)
    (y : BallValue) (hOut : F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ BallValue.IsZero (evalPolyInRingEval BallValue.ringEval x5Sub4XSub2 y) :=
  depressed_quintic_no_constant_radicalFormula_ballValue (-4) (-2) x5Sub4XSub2_irred (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) F u hValid y hOut

end Purelib.Algebra.Galois
