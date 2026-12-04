module

import Purelib.Algebra.Galois.BallValue
import Purelib.Algebra.Galois.Cauchy
import Purelib.Algebra.Galois.ComplexConjugation
import Purelib.Algebra.Galois.Constructible
import Purelib.Algebra.Galois.Criterion
import Purelib.Algebra.Galois.CyclotomicRadical
import Purelib.Algebra.Galois.ExplicitAlgebra
import Purelib.Algebra.Galois.SolvableSeries
import Purelib.Algebra.Galois.SplittingField
import Purelib.Algebra.Galois.UnsolvableQuintic
import Purelib.Algebra.Radical.BallValue
import Purelib.Algebra.Radical.Elimination
import Purelib.Algebra.Radical.Sufficiency
import Purelib.Algebra.Radical.Syntax
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Derived
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.GCD

/-!
# Regressions for Finite Cauchy's Theorem, Complex Conjugation, and Unsolvable Quintics
-/

namespace TestPurelib.Algebra.Galois.UnsolvableQuintic

open Purelib.Algebra.Galois
open Purelib.Algebra.Radical (BallValue RadicalFormula combineEnv)
open Purelib.Algebra.Radical.Elimination (RingEval)
open Purelib.Algebra.Radical.Sufficiency
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Fin.Bijection.Transposition (transposition)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.GCD (gcd)

/-- Cauchy's theorem on any `FinGroup` of order divisible by `5` exhibits a nontrivial element
of order `5`. -/
private theorem test_cauchy_order5 (G : FinGroup) (h5 : 5 ∣ G.order) :
    ∃ g : Fin G.order, g ≠ G.id ∧ G.pow g 5 = G.id :=
  finGroup_cauchy G prime_five h5

/-- Any action on `Fin 5` containing a nontrivial 5-cycle and a transposition contains every
bijection of `Fin 5`. -/
private theorem test_symmetric_of_5cycle_and_transposition
    (A : Action 5) (c : Bijection 5 5)
    (hcMem : A.contains c)
    (hcPow : Bijection.Same (iterBijection c 5) (Bijection.identity 5))
    (hcMove : ∃ a : Fin 5, c.forward a ≠ a)
    {u v : Fin 5} (huv : u ≠ v)
    (hSwap : A.contains (transposition u v)) :
    ∀ π : Bijection 5 5, A.contains π :=
  symmetric_of_prime_cycle_and_transposition prime_five A hcMem hcPow hcMove huv hSwap

/-- Constructive FTA root in `BallValue` for `X^2 + 1`. -/
private theorem test_fta_root_x2_add_1 :
    let p : DensePolynomial Rational := ⟨[1, 0, 1]⟩
    ∃ z : BallValue, BallValue.IsZero (evalPolyInRingEval BallValue.ringEval p z) :=
  fta_root_ballValue ⟨[1, 0, 1]⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Constructive complex embedding exists for any monogenic number field `ℚ[X]/(m)` without
requiring a Galois group or normality hypothesis. -/
private theorem test_monogenic_complex_embedding (m : DensePolynomial Rational)
    (hmNz : m.isZero = false) (hmDeg : 1 ≤ m.natDegree) (hmIrred : PolyIrreducible m) :
    let M := monogenicFieldExt charZero_rational m hmNz hmDeg hmIrred
    ∃ (φ : GaloisComplexEmbedding M) (z : BallValue),
      BallValue.IsZero (evalPolyInRingEval BallValue.ringEval m z) ∧
      BallValue.ApproxEq (φ.map (monogenicGen charZero_rational m hmNz hmDeg hmIrred)) z :=
  monogenic_complex_embedding m hmNz hmDeg hmIrred

/-- Every purely rational `PureRadicalTower` admits a valid complex branch in `BallValue`. -/
private theorem test_pureRadicalTower_exists_ballValue_branch {h rank : Nat}
    {A : FinAlgebra Rational rank} (T : PureRadicalTower Rational h rank A) :
    ∃ u : Fin h → BallValue,
      (PureRadicalTower.toRadicalTower T).ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u :=
  PureRadicalTower.exists_ballValue_branch T

/-- Complete two-way constructive Galois biconditional in `BallValue` (`ℂ`): an irreducible
polynomial `f ∈ ℚ[X]` of positive degree has a constant radical formula root in `ℂ` if and only if
its Galois group is solvable. -/
private theorem test_irred_constant_radicalFormula_ballValue_iff
    {f : DensePolynomial Rational}
    (hfNz : f.isZero = false) (hfDeg : 1 ≤ f.natDegree) (hIrred : PolyIrreducible f)
    (S : SplittingFieldData f) :
    (∃ (h : Nat) (F : RadicalFormula 0 h) (u : Fin h → BallValue) (y : BallValue),
      F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u ∧
      F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y ∧
      BallValue.IsZero (evalPolyInRingEval BallValue.ringEval f y)) ↔
    (∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d)) :=
  irred_constant_radicalFormula_ballValue_iff hfNz hfDeg hIrred S

/-- Constructive complex conjugation exists on any Galois extension `(L, G)` over `ℚ`. -/
private theorem test_galois_complex_conjugation {N : Nat} (L : FinFieldExt Rational N)
    (G : AutoGroup L) (hGal : G.IsGalois) :
    ∃ (φ : GaloisComplexEmbedding L) (σ_conj : Fin G.order),
      ∀ x : AlgElem L.toFinAlgebra,
        BallValue.ApproxEq (φ.map ((G.aut σ_conj).toFun x)) (ballConj (φ.map x)) :=
  galois_complex_conjugation L G hGal

/-- `X^5 - 4X + 2` has full `S_5` Galois group and admits no radical tower root or constant
radical formula in any `RadicalEvalDomain V` (including `BallValue` and `Canonical`). -/
private theorem test_x5_sub_4x_add_2_unsolvable (S : SplittingFieldData x5Sub4XAdd2) :
    (∃ ρ : Fin S.autGroup.order → Bijection 5 5,
      Bijection.Same (ρ S.autGroup.id) (Bijection.identity 5) ∧
      (∀ g1 g2 : Fin S.autGroup.order,
        Bijection.Same (ρ (S.autGroup.mul g1 g2)) (Bijection.comp (ρ g1) (ρ g2))) ∧
      (∀ g1 g2 : Fin S.autGroup.order, Bijection.Same (ρ g1) (ρ g2) → g1 = g2) ∧
      (∀ π : Bijection 5 5, ∃ g : Fin S.autGroup.order, Bijection.Same (ρ g) π)) ∧
    (¬ ∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d)) ∧
    (¬ ∃ (h r : Nat) (A : FinAlgebra Rational r),
      Nonempty (PureRadicalTower Rational h r A × { α : AlgElem A // evalPolyAlg x5Sub4XAdd2 α = 0 })) ∧
    (∀ {V : Type*} (D : RadicalEvalDomain V) {h : Nat} (F : RadicalFormula 0 h) (u : Fin h → V),
      F.tower.ValidIn D.toEvalStructure Fin.elim0 u →
      ∀ (y : V), F.output.EvalIn D.toEvalStructure (combineEnv Fin.elim0 u) y →
      ¬ D.isZero (evalPolyInRingEval D.toRingEval x5Sub4XAdd2 y)) ∧
    (∀ {h : Nat} (F : RadicalFormula 0 h) (u : Fin h → BallValue),
      F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u →
      ∀ (y : BallValue), F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y →
      ¬ BallValue.IsZero (evalPolyInRingEval BallValue.ringEval x5Sub4XAdd2 y)) ∧
    (∀ {h : Nat} (F : RadicalFormula 0 h) (u : Fin h → Canonical),
      F.tower.ValidIn RingEval.exactGaussian.toEvalStructure Fin.elim0 u →
      ∀ (y : Canonical), F.output.EvalIn RingEval.exactGaussian.toEvalStructure (combineEnv Fin.elim0 u) y →
      evalPolyInRingEval RingEval.exactGaussian x5Sub4XAdd2 y ≠ 0) :=
  ⟨x5Sub4XAdd2_galois_is_S5 S,
    x5Sub4XAdd2_galois_nonsolvable S,
    x5Sub4XAdd2_no_pureRadicalTower_root,
    fun {_} D {_} F u hV y hO => x5Sub4XAdd2_no_constant_radicalFormula D F u hV y hO,
    fun F u hV y hO => x5Sub4XAdd2_no_constant_radicalFormula_ballValue F u hV y hO,
    fun F u hV y hO => x5Sub4XAdd2_no_constant_radicalFormula_exactGaussian F u hV y hO⟩

/-- `X^5 - 6X + 3` has full `S_5` Galois group and admits no radical tower root or constant
radical formula in any `RadicalEvalDomain V` (including `BallValue` and `Canonical`). -/
private theorem test_x5_sub_6x_add_3_unsolvable (S : SplittingFieldData x5Sub6XAdd3) :
    (∃ ρ : Fin S.autGroup.order → Bijection 5 5,
      Bijection.Same (ρ S.autGroup.id) (Bijection.identity 5) ∧
      (∀ g1 g2 : Fin S.autGroup.order,
        Bijection.Same (ρ (S.autGroup.mul g1 g2)) (Bijection.comp (ρ g1) (ρ g2))) ∧
      (∀ g1 g2 : Fin S.autGroup.order, Bijection.Same (ρ g1) (ρ g2) → g1 = g2) ∧
      (∀ π : Bijection 5 5, ∃ g : Fin S.autGroup.order, Bijection.Same (ρ g) π)) ∧
    (¬ ∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d)) ∧
    (¬ ∃ (h r : Nat) (A : FinAlgebra Rational r),
      Nonempty (PureRadicalTower Rational h r A × { α : AlgElem A // evalPolyAlg x5Sub6XAdd3 α = 0 })) ∧
    (∀ {V : Type*} (D : RadicalEvalDomain V) {h : Nat} (F : RadicalFormula 0 h) (u : Fin h → V),
      F.tower.ValidIn D.toEvalStructure Fin.elim0 u →
      ∀ (y : V), F.output.EvalIn D.toEvalStructure (combineEnv Fin.elim0 u) y →
      ¬ D.isZero (evalPolyInRingEval D.toRingEval x5Sub6XAdd3 y)) ∧
    (∀ {h : Nat} (F : RadicalFormula 0 h) (u : Fin h → BallValue),
      F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u →
      ∀ (y : BallValue), F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y →
      ¬ BallValue.IsZero (evalPolyInRingEval BallValue.ringEval x5Sub6XAdd3 y)) ∧
    (∀ {h : Nat} (F : RadicalFormula 0 h) (u : Fin h → Canonical),
      F.tower.ValidIn RingEval.exactGaussian.toEvalStructure Fin.elim0 u →
      ∀ (y : Canonical), F.output.EvalIn RingEval.exactGaussian.toEvalStructure (combineEnv Fin.elim0 u) y →
      evalPolyInRingEval RingEval.exactGaussian x5Sub6XAdd3 y ≠ 0) :=
  ⟨x5Sub6XAdd3_galois_is_S5 S,
    x5Sub6XAdd3_galois_nonsolvable S,
    x5Sub6XAdd3_no_pureRadicalTower_root,
    fun {_} D {_} F u hV y hO => x5Sub6XAdd3_no_constant_radicalFormula D F u hV y hO,
    fun F u hV y hO => x5Sub6XAdd3_no_constant_radicalFormula_ballValue F u hV y hO,
    fun F u hV y hO => x5Sub6XAdd3_no_constant_radicalFormula_exactGaussian F u hV y hO⟩

/-- Negative-constant quintic `X^5 - 4X - 2` (`c0 = -2 < 0`, sign change at `a = -1 < b = 0`)
has full `S_5` Galois group and admits no radical tower root or constant radical formula in any
`RadicalEvalDomain V`. -/
private theorem test_x5_sub_4x_sub_2_unsolvable (S : SplittingFieldData x5Sub4XSub2) :
    (∃ ρ : Fin S.autGroup.order → Bijection 5 5,
      Bijection.Same (ρ S.autGroup.id) (Bijection.identity 5) ∧
      (∀ g1 g2 : Fin S.autGroup.order,
        Bijection.Same (ρ (S.autGroup.mul g1 g2)) (Bijection.comp (ρ g1) (ρ g2))) ∧
      (∀ g1 g2 : Fin S.autGroup.order, Bijection.Same (ρ g1) (ρ g2) → g1 = g2) ∧
      (∀ π : Bijection 5 5, ∃ g : Fin S.autGroup.order, Bijection.Same (ρ g) π)) ∧
    (¬ ∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d)) ∧
    (¬ ∃ (h r : Nat) (A : FinAlgebra Rational r),
      Nonempty (PureRadicalTower Rational h r A × { α : AlgElem A // evalPolyAlg x5Sub4XSub2 α = 0 })) ∧
    (∀ {V : Type*} (D : RadicalEvalDomain V) {h : Nat} (F : RadicalFormula 0 h) (u : Fin h → V),
      F.tower.ValidIn D.toEvalStructure Fin.elim0 u →
      ∀ (y : V), F.output.EvalIn D.toEvalStructure (combineEnv Fin.elim0 u) y →
      ¬ D.isZero (evalPolyInRingEval D.toRingEval x5Sub4XSub2 y)) :=
  ⟨x5Sub4XSub2_galois_is_S5 S,
    x5Sub4XSub2_galois_nonsolvable S,
    x5Sub4XSub2_no_pureRadicalTower_root,
    fun {_} D {_} F u hV y hO => x5Sub4XSub2_no_constant_radicalFormula D F u hV y hO⟩

end TestPurelib.Algebra.Galois.UnsolvableQuintic
