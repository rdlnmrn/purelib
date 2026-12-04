module

public import Purelib.Algebra.Galois.Criterion
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.SplittingField
public import Purelib.Algebra.Radical.Elimination
public import Purelib.Algebra.Radical.Syntax
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Galois.Cauchy
import Purelib.Algebra.Galois.Correspondence
import Purelib.Algebra.Galois.CyclotomicRadical
import Purelib.Algebra.Galois.Factorizer
import Purelib.Algebra.Galois.OrderedExtension
import Purelib.Algebra.Galois.SolvableSeries
import Purelib.Algebra.Modular.PrimeField
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.NumberTheory.Prime.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.GCD
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Concrete Unsolvable Quintics over `ℚ`

Proves the classical arithmetic Abel–Ruffini theorem purely algebraically and axiom-free:
1. `depressed_quintic_galois_is_S5` and `depressed_quintic_galois_nonsolvable`: any irreducible
   depressed quintic `f(X) = X^5 + c_1 X + c_0 ∈ ℚ[X]` admitting a sign-change pair `a < b` with
   `f(a) > 0 > f(b)` has Galois group `Gal(f) ≅ S_5` (acting faithfully and surjectively on the
   5 roots via finite Cauchy's theorem at `p = 5` and algebraic ordered-extension conjugation),
   hence is NOT solvable.
2. `depressed_quintic_no_pureRadicalTower_root`, `depressed_quintic_no_constant_radicalFormula`
   (for any `RadicalEvalDomain V`, specialized to `Canonical`): no such quintic admits a root in
   any `PureRadicalTower Rational`, nor any constant `RadicalFormula 0 h`.
3. Flagship concrete arithmetic corollaries for `X^5 - 4X + 2` (`p = 2`), `X^5 - 6X + 3` (`p = 3`),
   and `X^5 - 4X - 2` (`p = 2`, `c_0 < 0`).
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Radical (RadicalFormula combineEnv)
open Purelib.Algebra.Radical.Elimination (RingEval)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Fin.Bijection.Transposition (transposition)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative
  (derivative derivative_normalize eval_derivative_add derivative_natDegree_lt)
open Purelib.Polynomial.Dense.GCD
  (gcd extendedGCD leftFactor leftFactor_eval_identity gcd_isZero_false)

/-! ## Section 1: Depressed Quintic Helpers -/

/-- The monic depressed quintic `X^5 + c1 * X + c0 ∈ ℚ[X]`. -/
@[expose] def depressedQuintic (c1 c0 : Rational) : DensePolynomial Rational :=
  ⟨[1, 0, 0, 0, c1, c0]⟩

/-- Normalization leaves `depressedQuintic c1 c0` unchanged. -/
theorem depressedQuintic_normalize (c1 c0 : Rational) :
    (depressedQuintic c1 c0).normalize = depressedQuintic c1 c0 := by
  unfold DensePolynomial.normalize depressedQuintic
  dsimp only
  have h10 : decide ((1 : Rational) = 0) = false := by decide +kernel
  change (⟨match decide ((1 : Rational) = 0) with
    | true => List.dropWhile (fun x => decide (x = 0)) [0, 0, 0, c1, c0]
    | false => [1, 0, 0, 0, c1, c0]⟩ : DensePolynomial Rational) = _
  rw [h10]

/-- `depressedQuintic c1 c0` is nonzero. -/
theorem depressedQuintic_isZero (c1 c0 : Rational) :
    (depressedQuintic c1 c0).isZero = false := by
  unfold DensePolynomial.isZero
  rw [depressedQuintic_normalize]; rfl

/-- `depressedQuintic c1 c0` has degree `5`. -/
theorem depressedQuintic_natDegree (c1 c0 : Rational) :
    (depressedQuintic c1 c0).natDegree = 5 := by
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount
  rw [depressedQuintic_normalize]; rfl

/-- `depressedQuintic c1 c0` is monic (`leadingCoeff = 1`). -/
theorem depressedQuintic_leadingCoeff (c1 c0 : Rational) :
    (depressedQuintic c1 c0).leadingCoeff = 1 := by
  unfold DensePolynomial.leadingCoeff
  rw [depressedQuintic_normalize]; rfl

/-- Evaluation formula for `depressedQuintic c1 c0` over `ℚ`. -/
theorem depressedQuintic_eval (c1 c0 x : Rational) :
    (depressedQuintic c1 c0).eval x = x ^ 5 + c1 * x + c0 := by
  change (((((0 * x + 1) * x + 0) * x + 0) * x + 0) * x + c1) * x + c0 = x ^ 5 + c1 * x + c0
  ring1

/-- Evaluation formula for `depressedQuintic c1 c0` in any `ℚ`-algebra. -/
theorem depressedQuintic_evalPolyAlg {d : Nat} {A : FinAlgebra Rational d}
    (c1 c0 : Rational) (x : AlgElem A) :
    evalPolyAlg (depressedQuintic c1 c0) x =
      x ^ 5 + AlgElem.scalar c1 * x + AlgElem.scalar c0 := by
  change (((((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 0) * x + AlgElem.scalar 0) * x +
    AlgElem.scalar 0) * x + AlgElem.scalar c1) * x + AlgElem.scalar c0 = _
  rw [AlgElem.scalar_one, AlgElem.scalar_zero]
  ring1

/-- Any irreducible depressed quintic over `ℚ` is squarefree (`(gcd f f').natDegree = 0`). -/
theorem depressedQuintic_squarefree {c1 c0 : Rational}
    (hIrred : PolyIrreducible (depressedQuintic c1 c0)) :
    (gcd (depressedQuintic c1 c0) (derivative (depressedQuintic c1 c0))).natDegree = 0 := by
  let f := depressedQuintic c1 c0
  have hfNz : f.isZero = false := depressedQuintic_isZero c1 c0
  have hfDeg : f.natDegree = 5 := depressedQuintic_natDegree c1 c0
  have hDerEval : ∀ x : Rational, (derivative f).eval x = 5 * x ^ 4 + c1 := fun x => by
    have hF : ∀ t : Rational, f.eval t =
        (DensePolynomial.shift 5 (DensePolynomial.constant 1) +
          DensePolynomial.shift 1 (DensePolynomial.constant c1) +
          DensePolynomial.constant c0).eval t := fun t => by
      rw [depressedQuintic_eval, DensePolynomial.eval_add, DensePolynomial.eval_add,
        DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_constant,
        DensePolynomial.eval_constant, DensePolynomial.eval_constant, pow_one]
      ring1
    have hNormEq := charZero_normalize_eq_of_eval_eq charZero_rational hF
    have hDerNorm : (derivative f).eval x =
        (derivative (DensePolynomial.shift 5 (DensePolynomial.constant 1) +
          DensePolynomial.shift 1 (DensePolynomial.constant c1) +
          DensePolynomial.constant c0)).eval x := by
      rw [← DensePolynomial.eval_normalize (derivative f),
        ← derivative_normalize, hNormEq, derivative_normalize, DensePolynomial.eval_normalize]
    rw [hDerNorm, eval_derivative_add, eval_derivative_add]
    have hD5 : (derivative (DensePolynomial.shift 5 (DensePolynomial.constant (1 : Rational)))).eval x =
        5 * x ^ 4 := by
      change (DensePolynomial.eval (derivative ⟨[1, 0, 0, 0, 0, 0]⟩) x) = 5 * x ^ 4
      -- Direct Horner expansion of `derivative ⟨[1, 0, 0, 0, 0, 0]⟩`:
      have h5 : (derivative (⟨[1, 0, 0, 0, 0, 0]⟩ : DensePolynomial Rational)).eval x =
          ((((0 * x + 5) * x + 0) * x + 0) * x + 0) * x + 0 := by
        have hEqD : ∀ t : Rational,
            (derivative (⟨[1, 0, 0, 0, 0, 0]⟩ : DensePolynomial Rational)).eval t =
              (⟨[5, 0, 0, 0, 0]⟩ : DensePolynomial Rational).eval t := by
          have hP : derivative (⟨[1, 0, 0, 0, 0, 0]⟩ : DensePolynomial Rational) =
              ⟨[5, 0, 0, 0, 0]⟩ := by decide +kernel
          intro t; rw [hP]
        exact hEqD x
      rw [h5]; ring1
    have hD1 : (derivative (DensePolynomial.shift 1 (DensePolynomial.constant c1))).eval x = c1 := by
      by_cases hc : c1 = 0
      · subst hc
        have hZ : DensePolynomial.shift 1 (DensePolynomial.constant (0 : Rational)) = 0 := by decide +kernel
        rw [hZ]; rfl
      · have hNormC1 : (DensePolynomial.constant c1).normalize = ⟨[c1]⟩ := by
          unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
          have hD : decide (c1 = 0) = false := by
            cases h : decide (c1 = 0) with | false => rfl | true => exact False.elim (hc (of_decide_eq_true h))
          change (⟨match decide (c1 = 0) with
            | true => List.dropWhile (fun x => decide (x = 0)) []
            | false => [c1]⟩ : DensePolynomial Rational) = _
          rw [hD]
        have hSh : DensePolynomial.shift 1 (DensePolynomial.constant c1) = ⟨[c1, 0]⟩ := by
          unfold DensePolynomial.shift DensePolynomial.isZero
          rw [hNormC1]; rfl
        rw [hSh]
        change (DensePolynomial.shift 1 (DensePolynomial.shift 1 (0 : DensePolynomial Rational) + 0) +
          (DensePolynomial.shift 1 (0 : DensePolynomial Rational) + DensePolynomial.constant c1)).eval x = c1
        rw [DensePolynomial.eval_add, DensePolynomial.eval_add, DensePolynomial.shift_zero,
          DensePolynomial.eval_shift, DensePolynomial.eval_add, DensePolynomial.eval_zero,
          DensePolynomial.eval_constant]
        ring1
    have hD0 : (derivative (DensePolynomial.constant c0)).eval x = 0 := rfl
    rw [hD5, hD1, hD0]; ring1
  have hDerNz : (derivative f).isZero = false := by
    cases h : (derivative f).isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 := DensePolynomial.eval_eq_zero_of_isZero h 0
        have h1 := DensePolynomial.eval_eq_zero_of_isZero h 1
        rw [hDerEval 0] at h0
        rw [hDerEval 1] at h1
        have h5 : (5 : Rational) = 0 := by
          calc (5 : Rational) = (5 * (1 : Rational) ^ 4 + c1) - (5 * (0 : Rational) ^ 4 + c1) := by ring1
            _ = 0 - 0 := by rw [h1, h0]
            _ = 0 := by ring1
        exact (by decide +kernel : (5 : Rational) ≠ 0) h5
  let g := gcd f (derivative f)
  have hgNz : g.isZero = false := gcd_isZero_false (Or.inl hfNz)
  have hqNz : (leftFactor f (derivative f)).isZero = false := by
    cases hq : (leftFactor f (derivative f)).isZero with
    | false => rfl
    | true =>
        exfalso
        have hEv0 : ∀ x : Rational, f.eval x = 0 := fun x => by
          rw [leftFactor_eval_identity f (derivative f) x, DensePolynomial.eval_eq_zero_of_isZero hq x, mul_zero]
        have hN := charZero_normalize_eq_of_eval_eq charZero_rational (p := f) (q := 0) fun x =>
          (hEv0 x).trans (DensePolynomial.eval_zero x).symm
        unfold DensePolynomial.isZero at hfNz; rw [hN] at hfNz; exact Bool.noConfusion hfNz
  cases hIrred g (leftFactor f (derivative f)) hgNz hqNz (leftFactor_eval_identity f (derivative f)) with
  | inl hg0 => exact hg0
  | inr hq0 =>
      exfalso
      have hNormF := charZero_normalize_eq_of_eval_eq charZero_rational
        (p := f) (q := g * leftFactor f (derivative f)) fun x =>
        (leftFactor_eval_identity f (derivative f) x).trans (DensePolynomial.eval_mul _ _ x).symm
      have hgDegEq : g.natDegree = f.natDegree := by
        have hSum : g.natDegree + (leftFactor f (derivative f)).natDegree = f.natDegree := by
          rw [← charZero_natDegree_mul hgNz hqNz,
            ← DensePolynomial.natDegree_normalize (g * leftFactor f (derivative f)),
            ← hNormF, DensePolynomial.natDegree_normalize]
        omega0
      have hgLeDer : g.natDegree ≤ (derivative f).natDegree :=
        (extendedGCD f (derivative f)).degreeLeRight hDerNz
      have hDerLt : (derivative f).natDegree < f.natDegree :=
        derivative_natDegree_lt hfNz (by omega0)
      omega0

/-! ## Section 2: `Gal ≅ S_5` and Unsolvability of Irreducible Depressed Quintics (`a < b`, `f(a) > 0 > f(b)`) -/

private theorem ringProdFin_five {R : Type*} [CommRing R] (f : Fin 5 → R) :
    ringProdFin f = f 0 * (f 1 * (f 2 * (f 3 * f 4))) := by
  change f 0 * (f 1 * (f 2 * (f 3 * (f 4 * 1)))) = _
  ring1

/-- **Depressed Quintic `Gal ≅ S_5` Theorem**:
Let `f(X) = X^5 + c1 X + c0 ∈ ℚ[X]` be irreducible over `ℚ` and admit a sign-change pair
`a < b` with `f(a) > 0` and `f(b) < 0` (witnessing 3 real roots). Then for every explicit
splitting field `S : SplittingFieldData f`, the root-permutation representation
`ρ : Fin S.autGroup.order → Bijection 5 5` is a faithful surjective group homomorphism onto the
full symmetric group `S_5`. -/
theorem depressed_quintic_galois_is_S5 (c1 c0 : Rational)
    (hIrred : PolyIrreducible (depressedQuintic c1 c0))
    (a b : Rational) (hab : a < b)
    (ha : (0 : Rational) < (depressedQuintic c1 c0).eval a)
    (hb : (depressedQuintic c1 c0).eval b < (0 : Rational))
    (S : SplittingFieldData (depressedQuintic c1 c0)) :
    ∃ ρ : Fin S.autGroup.order → Bijection 5 5,
      Bijection.Same (ρ S.autGroup.id) (Bijection.identity 5) ∧
      (∀ g1 g2 : Fin S.autGroup.order,
        Bijection.Same (ρ (S.autGroup.mul g1 g2)) (Bijection.comp (ρ g1) (ρ g2))) ∧
      (∀ g1 g2 : Fin S.autGroup.order, Bijection.Same (ρ g1) (ρ g2) → g1 = g2) ∧
      (∀ π : Bijection 5 5, ∃ g : Fin S.autGroup.order, Bijection.Same (ρ g) π) := by
  let f := depressedQuintic c1 c0
  have hfNz : f.isZero = false := depressedQuintic_isZero c1 c0
  have hfDeg : f.natDegree = 5 := depressedQuintic_natDegree c1 c0
  have hfLc : f.leadingCoeff = 1 := depressedQuintic_leadingCoeff c1 c0
  have hfSq : (gcd f (derivative f)).natDegree = 0 := depressedQuintic_squarefree hIrred
  have hNodup : ∀ i j : Fin f.natDegree, i ≠ j → S.roots i ≠ S.roots j :=
    roots_nodup_of_squarefree charZero_rational hfNz hfSq S.roots S.splits
  -- Transport roots and `rootPerm` to `Fin 5`:
  let r : Fin 5 → AlgElem S.field.toFinAlgebra := fun i => S.roots (i.cast hfDeg.symm)
  have hrInj : ∀ i j : Fin 5, r i = r j → i = j := fun i j hEq => by
    by_cases hij : i = j
    · exact hij
    · exfalso
      have hCastNe : i.cast hfDeg.symm ≠ j.cast hfDeg.symm := fun h =>
        hij (Fin.ext (congrArg Fin.val h))
      exact hNodup _ _ hCastNe hEq
  let ρ (g : Fin S.autGroup.order) : Bijection 5 5 :=
    let π := S.rootPerm hfNz hNodup g
    { forward := fun i => (π.forward (i.cast hfDeg.symm)).cast hfDeg
      backward := fun i => (π.backward (i.cast hfDeg.symm)).cast hfDeg
      backward_forward := fun i => Fin.ext (congrArg Fin.val (π.leftInverse (i.cast hfDeg.symm)))
      forward_backward := fun i => Fin.ext (congrArg Fin.val (π.rightInverse (i.cast hfDeg.symm))) }
  have hρSpec : ∀ (g : Fin S.autGroup.order) (i : Fin 5),
      (S.autGroup.aut g).toFun (r i) = r ((ρ g).forward i) := fun g i => by
    have h1 := S.rootPerm_spec hfNz hNodup g (i.cast hfDeg.symm)
    have hCast : (((S.rootPerm hfNz hNodup g).forward (i.cast hfDeg.symm)).cast hfDeg).cast hfDeg.symm =
        (S.rootPerm hfNz hNodup g).forward (i.cast hfDeg.symm) := Fin.ext rfl
    change (S.autGroup.aut g).toFun (S.roots (i.cast hfDeg.symm)) = S.roots _
    rw [hCast]; exact h1
  have hρId : Bijection.Same (ρ S.autGroup.id) (Bijection.identity 5) := fun i => by
    apply hrInj
    rw [← hρSpec S.autGroup.id i, S.autGroup.aut_id]; rfl
  have hρMul : ∀ g1 g2 : Fin S.autGroup.order,
      Bijection.Same (ρ (S.autGroup.mul g1 g2)) (Bijection.comp (ρ g1) (ρ g2)) := fun g1 g2 i => by
    apply hrInj
    rw [← hρSpec (S.autGroup.mul g1 g2) i, S.autGroup.aut_mul, hρSpec g2 i, hρSpec g1]; rfl
  have hρInj : ∀ {g1 g2 : Fin S.autGroup.order},
      (∀ i : Fin 5, (ρ g1).forward i = (ρ g2).forward i) → g1 = g2 := fun hEq => by
    apply S.rootPerm_injective hfNz hNodup
    intro j
    have hj := hEq (j.cast hfDeg)
    have hV := congrArg Fin.val hj
    exact Fin.ext hV
  -- Step 1: `5 ∣ S.autGroup.order` via embedding `ℚ[X]/(f) ↪ S.field` + tower law!
  have hSplits5 : ∀ x : AlgElem S.field.toFinAlgebra,
      evalPolyAlg f x = ringProdFin (fun i : Fin 5 => x - r i) := fun x => by
    rw [S.splits x, hfLc, AlgElem.scalar_one, one_mul]
    -- `ringProdFin` over `Fin f.natDegree` equals `ringProdFin` over `Fin 5` via `hfDeg`:
    have hCastProd : ∀ {m n : Nat} (h : m = n) (a : Fin m → AlgElem S.field.toFinAlgebra),
        ringProdFin a = ringProdFin (fun i : Fin n => a (i.cast h.symm)) := by
      intro m n h; subst h; intro a; rfl
    exact hCastProd hfDeg (fun i => x - S.roots i)
  have hRoot0 : evalPolyAlg f (r 0) = 0 := by
    rw [hSplits5 (r 0), ringProdFin_five]
    have h0 : r 0 - r 0 = 0 := sub_self (r 0)
    rw [h0, zero_mul]
  let M := monogenicFieldExt charZero_rational f hfNz (by omega0) hIrred
  let homM := monogenicHom charZero_rational f hfNz (by omega0) hIrred (r 0) hRoot0
  have hHomInj : ∀ x y : AlgElem M.toFinAlgebra, homM.toFun x = homM.toFun y → x = y := fun x y hxy => by
    by_cases h : x = y
    · exact h
    · exfalso
      have hSubNz : x - y ≠ 0 := fun h0 => h (by
        calc x = (x - y) + y := by ring1
          _ = 0 + y := by rw [h0]
          _ = y := zero_add _)
      have hSub0 : homM.toFun (x - y) = 0 := by
        have hSubEq : x - y = x + (-y) := by ring1
        have hNeg : homM.toFun (-y) = -homM.toFun y := by
          have hz : homM.toFun (-y) + homM.toFun y = 0 := by
            rw [← homM.map_add, neg_add_cancel, homM.map_zero]
          calc homM.toFun (-y) = (homM.toFun (-y) + homM.toFun y) - homM.toFun y := by ring1
            _ = 0 - homM.toFun y := by rw [hz]
            _ = -homM.toFun y := by ring1
        rw [hSubEq, homM.map_add, hNeg, hxy, add_neg_cancel]
      have hInv := ExplicitField.mul_inv_cancel (x - y) hSubNz
      have h10 : (1 : AlgElem S.field.toFinAlgebra) = 0 := by
        calc (1 : AlgElem S.field.toFinAlgebra) = homM.toFun 1 := homM.map_one.symm
          _ = homM.toFun ((x - y) * (x - y)⁻¹) := by rw [hInv]
          _ = homM.toFun (x - y) * homM.toFun (x - y)⁻¹ := homM.map_mul _ _
          _ = 0 * homM.toFun (x - y)⁻¹ := by rw [hSub0]
          _ = 0 := zero_mul _
      exact S.field.one_ne_zero (congrArg AlgElem.val h10)
  let embM : AlgEmbedding M.toFinAlgebra S.field.toFinAlgebra :=
    { toAlgHom := homM, injective := fun {x y} h => hHomInj x y h }
  obtain ⟨qDim, hqDim⟩ := finFieldExt_dim_dvd M S.field embM
  have h5Dvd : 5 ∣ S.autGroup.order := ⟨qDim, by
    rw [S.order_eq, ← hqDim, hfDeg, Nat.mul_comm]⟩
  -- Step 2: Finite Cauchy's theorem gives `gCyc` of order `5` moving a root!
  obtain ⟨gCyc, hgCycNe, hgCycPow⟩ :=
    finGroup_cauchy S.autGroup.toFinGroup Purelib.Algebra.Modular.PrimeField.prime_five h5Dvd
  have hgCycMove : ∃ a : Fin 5, (ρ gCyc).forward a ≠ a := by
    by_cases h0 : (ρ gCyc).forward 0 ≠ 0
    · exact ⟨0, h0⟩
    · by_cases h1 : (ρ gCyc).forward 1 ≠ 1
      · exact ⟨1, h1⟩
      · by_cases h2 : (ρ gCyc).forward 2 ≠ 2
        · exact ⟨2, h2⟩
        · by_cases h3 : (ρ gCyc).forward 3 ≠ 3
          · exact ⟨3, h3⟩
          · by_cases h4 : (ρ gCyc).forward 4 ≠ 4
            · exact ⟨4, h4⟩
            · exfalso
              apply hgCycNe
              apply hρInj
              intro i
              rw [hρId i]
              have f0 : (ρ gCyc).forward 0 = 0 := if h : (ρ gCyc).forward 0 = 0 then h else False.elim (h0 h)
              have f1 : (ρ gCyc).forward 1 = 1 := if h : (ρ gCyc).forward 1 = 1 then h else False.elim (h1 h)
              have f2 : (ρ gCyc).forward 2 = 2 := if h : (ρ gCyc).forward 2 = 2 then h else False.elim (h2 h)
              have f3 : (ρ gCyc).forward 3 = 3 := if h : (ρ gCyc).forward 3 = 3 then h else False.elim (h3 h)
              have f4 : (ρ gCyc).forward 4 = 4 := if h : (ρ gCyc).forward 4 = 4 then h else False.elim (h4 h)
              match i with
              | ⟨0, _⟩ => exact f0
              | ⟨1, _⟩ => exact f1
              | ⟨2, _⟩ => exact f2
              | ⟨3, _⟩ => exact f3
              | ⟨4, _⟩ => exact f4
  -- Step 3: Purely algebraic ordered-extension conjugation gives a transposition `σ_conj` on `Fin 5`!
  obtain ⟨σ_conj, u, v, huv, hSwapAct⟩ :=
    depressed_quintic_algebraic_transposition c1 c0 a b hab ha hb hfSq S
  have hSwapSame : Bijection.Same (ρ σ_conj) (transposition u v) := fun i => by
    apply hrInj
    rw [← hρSpec σ_conj i]
    exact hSwapAct i
  let A := homImageAction S.autGroup.toFinGroup ρ hρId hρMul
  have hComm : ∀ m : Nat, S.autGroup.toFinGroup.mul (S.autGroup.toFinGroup.pow gCyc m) gCyc =
      S.autGroup.toFinGroup.mul gCyc (S.autGroup.toFinGroup.pow gCyc m) := by
    intro m
    induction m with
    | zero => rw [S.autGroup.toFinGroup.pow_zero, S.autGroup.toFinGroup.id_mul, S.autGroup.toFinGroup.mul_id]
    | succ m ihm => rw [S.autGroup.toFinGroup.pow_succ, ihm, S.autGroup.toFinGroup.mul_assoc, ihm]
  have hIter : ∀ (k : Nat) (x : Fin 5), (iterBijection (ρ gCyc) k).forward x =
      (ρ (S.autGroup.toFinGroup.pow gCyc k)).forward x := by
    intro k
    induction k with
    | zero => intro x; exact (hρId x).symm
    | succ k ihk =>
        intro x
        change (ρ gCyc).forward ((iterBijection (ρ gCyc) k).forward x) =
          (ρ (S.autGroup.toFinGroup.mul (S.autGroup.toFinGroup.pow gCyc k) gCyc)).forward x
        rw [ihk x, hComm k, hρMul gCyc (S.autGroup.toFinGroup.pow gCyc k) x]; rfl
  have hcPow : Bijection.Same (iterBijection (ρ gCyc) 5) (Bijection.identity 5) := fun x =>
    (hIter 5 x).trans ((congrArg (fun g => (ρ g).forward x) hgCycPow).trans (hρId x))
  have hFull : ∀ π : Bijection 5 5, A.contains π :=
    symmetric_of_prime_cycle_and_transposition Purelib.Algebra.Modular.PrimeField.prime_five A
      ⟨gCyc, fun _ => rfl⟩ hcPow hgCycMove huv ⟨σ_conj, hSwapSame⟩
  exact ⟨ρ, hρId, hρMul, fun _ _ h => hρInj h, hFull⟩

/-- **Depressed Quintic Nonsolvability Theorem**:
Let `f(X) = X^5 + c1 X + c0 ∈ ℚ[X]` be irreducible over `ℚ` and admit a sign-change pair
`a < b` with `f(a) > 0` and `f(b) < 0`. Then for every explicit splitting field
`S : SplittingFieldData f`, the Galois group `S.autGroup` is NOT solvable. -/
theorem depressed_quintic_galois_nonsolvable (c1 c0 : Rational)
    (hIrred : PolyIrreducible (depressedQuintic c1 c0))
    (a b : Rational) (hab : a < b)
    (ha : (0 : Rational) < (depressedQuintic c1 c0).eval a)
    (hb : (depressedQuintic c1 c0).eval b < (0 : Rational))
    (S : SplittingFieldData (depressedQuintic c1 c0)) :
    ¬ ∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d) := by
  obtain ⟨ρ, hId, hMul, _, hSurj⟩ := depressed_quintic_galois_is_S5 c1 c0 hIrred a b hab ha hb S
  exact nonsolvable_of_hom_to_full_action S.autGroup.toFinGroup (Nat.le_refl 5) ρ hId hMul hSurj

/-- No irreducible depressed quintic `X^5 + c1 X + c0` with a sign-change pair `a < b`
(`f(a) > 0 > f(b)`) admits a root in any `PureRadicalTower Rational`. -/
theorem depressed_quintic_no_pureRadicalTower_root (c1 c0 : Rational)
    (hIrred : PolyIrreducible (depressedQuintic c1 c0))
    (a b : Rational) (hab : a < b)
    (ha : (0 : Rational) < (depressedQuintic c1 c0).eval a)
    (hb : (depressedQuintic c1 c0).eval b < (0 : Rational)) :
    ¬ ∃ (h r : Nat) (A : FinAlgebra Rational r),
      Nonempty (PureRadicalTower Rational h r A ×
        { α : AlgElem A // evalPolyAlg (depressedQuintic c1 c0) α = 0 }) := by
  let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer
    (depressedQuintic c1 c0) (depressedQuintic_isZero c1 c0) (depressedQuintic_squarefree hIrred)
  intro hEx
  have hSolv := (irred_radical_solvability_iff charZero_rational rationalFactorizer
    (depressedQuintic_isZero c1 c0) (by rw [depressedQuintic_natDegree]; omega0) hIrred S).mp hEx
  exact depressed_quintic_galois_nonsolvable c1 c0 hIrred a b hab ha hb S hSolv

/-- No constant `RadicalFormula 0 h` can evaluate in ANY `RadicalEvalDomain V` to a root of an
irreducible depressed quintic `X^5 + c1 X + c0` with a sign-change pair `a < b` (`f(a) > 0 > f(b)`). -/
theorem depressed_quintic_no_constant_radicalFormula {V : Type*} (D : RadicalEvalDomain V)
    (c1 c0 : Rational) (hIrred : PolyIrreducible (depressedQuintic c1 c0))
    (a b : Rational) (hab : a < b)
    (ha : (0 : Rational) < (depressedQuintic c1 c0).eval a)
    (hb : (depressedQuintic c1 c0).eval b < (0 : Rational))
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → V) (hValid : F.tower.ValidIn D.toEvalStructure Fin.elim0 u)
    (y : V) (hOut : F.output.EvalIn D.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ D.isZero (evalPolyInRingEval D.toRingEval (depressedQuintic c1 c0) y) := by
  let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer
    (depressedQuintic c1 c0) (depressedQuintic_isZero c1 c0) (depressedQuintic_squarefree hIrred)
  exact not_constant_radicalFormula_of_nonsolvable D
    (depressedQuintic_isZero c1 c0) hIrred S
    (depressed_quintic_galois_nonsolvable c1 c0 hIrred a b hab ha hb S)
    F u hValid y hOut

/-- No constant `RadicalFormula 0 h` can evaluate in exact Gaussian rationals `Canonical` to a root of
any irreducible depressed quintic `X^5 + c1 X + c0` with `a < b` and `f(a) > 0 > f(b)`. -/
theorem depressed_quintic_no_constant_radicalFormula_exactGaussian (c1 c0 : Rational)
    (hIrred : PolyIrreducible (depressedQuintic c1 c0))
    (a b : Rational) (hab : a < b)
    (ha : (0 : Rational) < (depressedQuintic c1 c0).eval a)
    (hb : (depressedQuintic c1 c0).eval b < (0 : Rational))
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → Canonical) (hValid : F.tower.ValidIn RingEval.exactGaussian.toEvalStructure Fin.elim0 u)
    (y : Canonical) (hOut : F.output.EvalIn RingEval.exactGaussian.toEvalStructure (combineEnv Fin.elim0 u) y) :
    evalPolyInRingEval RingEval.exactGaussian (depressedQuintic c1 c0) y ≠ 0 := by
  let S := splittingFieldOfSquarefree charZero_rational rationalFactorizer
    (depressedQuintic c1 c0) (depressedQuintic_isZero c1 c0) (depressedQuintic_squarefree hIrred)
  exact not_constant_radicalFormula_exactGaussian_of_nonsolvable
    (depressedQuintic_isZero c1 c0) hIrred S
    (depressed_quintic_galois_nonsolvable c1 c0 hIrred a b hab ha hb S)
    F u hValid y hOut

/-! ## Section 4: Flagship Concrete Quintics (`X^5 - 4X + 2`, `X^5 - 6X + 3`, `X^5 - 4X - 2`) -/

private theorem depressedQuintic_eisenstein_irred {p : Nat} (hp : NumberTheory.Prime p)
    (c1 c0 : Int)
    (hc1 : (p : Int) ∣ c1) (hc0 : (p : Int) ∣ c0)
    (hc0Sq : ¬ ((p : Int) * (p : Int) ∣ c0)) :
    PolyIrreducible (depressedQuintic (c1 : Rational) (c0 : Rational)) := by
  let cs : Fin 6 → Int
    | ⟨0, _⟩ => c0
    | ⟨1, _⟩ => c1
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 1
  have hEis := eisenstein_irred hp (by decide : 1 ≤ 5) cs rfl
    (fun k hk => by
      match k with
      | ⟨0, _⟩ => exact hc0
      | ⟨1, _⟩ => exact hc1
      | ⟨2, _⟩ => exact ⟨0, rfl⟩
      | ⟨3, _⟩ => exact ⟨0, rfl⟩
      | ⟨4, _⟩ => exact ⟨0, rfl⟩
      | ⟨5, _⟩ => exact False.elim (Nat.lt_irrefl 5 hk))
    hc0Sq
  have hEq : polyOfAscCoeffs (fun k : Fin 6 => (cs k : Rational)) =
      depressedQuintic (c1 : Rational) (c0 : Rational) := by
    apply DensePolynomial.ext
    change List.ofFn (fun i : Fin 6 => (cs ⟨6 - 1 - i.val, by omega0⟩ : Rational)) =
      [1, 0, 0, 0, (c1 : Rational), (c0 : Rational)]
    rfl
  rw [← hEq]
  exact hEis

private theorem four_not_dvd_two : ¬ ((2 : Int) * 2 ∣ 2) := fun ⟨k, hk⟩ =>
  match k, hk with
  | Int.ofNat 0, hk => nomatch hk
  | Int.ofNat (n + 1), hk =>
    have h : 2 = 4 * n + 4 := Int.ofNat.inj hk
    nomatch Nat.succ.inj (Nat.succ.inj h)
  | Int.negSucc _, hk => nomatch hk

private theorem nine_not_dvd_three : ¬ ((3 : Int) * 3 ∣ 3) := fun ⟨k, hk⟩ =>
  match k, hk with
  | Int.ofNat 0, hk => nomatch hk
  | Int.ofNat (n + 1), hk =>
    have h : 3 = 9 * n + 9 := Int.ofNat.inj hk
    nomatch Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))
  | Int.negSucc _, hk => nomatch hk

private theorem four_not_dvd_neg_two : ¬ ((2 : Int) * 2 ∣ -2) := fun ⟨k, hk⟩ =>
  match k, hk with
  | Int.ofNat 0, hk => nomatch hk
  | Int.ofNat (_ + 1), hk => nomatch hk
  | Int.negSucc n, hk =>
    have h : 1 = 4 * n + 3 := Int.negSucc.inj hk
    nomatch Nat.succ.inj h

/-- The flagship unsolvable quintic `X^5 - 4X + 2 ∈ ℚ[X]`. -/
@[expose] def x5Sub4XAdd2 : DensePolynomial Rational :=
  depressedQuintic (-4) 2

/-- `X^5 - 4X + 2` is irreducible over `ℚ` (Eisenstein at `p = 2`). -/
theorem x5Sub4XAdd2_irred : PolyIrreducible x5Sub4XAdd2 := by
  have h := depressedQuintic_eisenstein_irred Purelib.Algebra.Modular.PrimeField.prime_two (-4) 2
    ⟨-2, rfl⟩ ⟨1, rfl⟩ four_not_dvd_two
  have hC1 : ((-4 : Int) : Rational) = (-4 : Rational) := by
    change -(4 : Rational) = (-4 : Rational); rfl
  have hC0 : ((2 : Int) : Rational) = (2 : Rational) := rfl
  have hEq : depressedQuintic ((-4 : Int) : Rational) ((2 : Int) : Rational) = x5Sub4XAdd2 := by
    unfold x5Sub4XAdd2; rw [hC1, hC0]
  rw [← hEq]; exact h

/-- `X^5 - 4X + 2` has full symmetric Galois group `Gal(X^5 - 4X + 2 / ℚ) ≅ S_5`. -/
theorem x5Sub4XAdd2_galois_is_S5 (S : SplittingFieldData x5Sub4XAdd2) :
    ∃ ρ : Fin S.autGroup.order → Bijection 5 5,
      Bijection.Same (ρ S.autGroup.id) (Bijection.identity 5) ∧
      (∀ g1 g2 : Fin S.autGroup.order,
        Bijection.Same (ρ (S.autGroup.mul g1 g2)) (Bijection.comp (ρ g1) (ρ g2))) ∧
      (∀ g1 g2 : Fin S.autGroup.order, Bijection.Same (ρ g1) (ρ g2) → g1 = g2) ∧
      (∀ π : Bijection 5 5, ∃ g : Fin S.autGroup.order, Bijection.Same (ρ g) π) :=
  depressed_quintic_galois_is_S5 (-4) 2 x5Sub4XAdd2_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) S

/-- `X^5 - 4X + 2` has nonsolvable Galois group `Gal(X^5 - 4X + 2 / ℚ) ≅ S_5`. -/
theorem x5Sub4XAdd2_galois_nonsolvable (S : SplittingFieldData x5Sub4XAdd2) :
    ¬ ∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d) :=
  depressed_quintic_galois_nonsolvable (-4) 2 x5Sub4XAdd2_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) S

/-- `X^5 - 4X + 2` has no root in any `PureRadicalTower Rational`. -/
theorem x5Sub4XAdd2_no_pureRadicalTower_root :
    ¬ ∃ (h r : Nat) (A : FinAlgebra Rational r),
      Nonempty (PureRadicalTower Rational h r A × { α : AlgElem A // evalPolyAlg x5Sub4XAdd2 α = 0 }) :=
  depressed_quintic_no_pureRadicalTower_root (-4) 2 x5Sub4XAdd2_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Arithmetic Abel–Ruffini for `X^5 - 4X + 2` in Any `RadicalEvalDomain V`**:
No constant `RadicalFormula 0 h` can validly evaluate in `D` to any root of `X^5 - 4X + 2`. -/
theorem x5Sub4XAdd2_no_constant_radicalFormula {V : Type*} (D : RadicalEvalDomain V)
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → V) (hValid : F.tower.ValidIn D.toEvalStructure Fin.elim0 u)
    (y : V) (hOut : F.output.EvalIn D.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ D.isZero (evalPolyInRingEval D.toRingEval x5Sub4XAdd2 y) :=
  depressed_quintic_no_constant_radicalFormula D (-4) 2 x5Sub4XAdd2_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) F u hValid y hOut

/-- **Arithmetic Abel–Ruffini for `X^5 - 4X + 2` in Exact Gaussian Rationals (`Canonical`)**:
No constant `RadicalFormula 0 h` can validly evaluate in `Canonical` to any root of `X^5 - 4X + 2`. -/
theorem x5Sub4XAdd2_no_constant_radicalFormula_exactGaussian
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → Canonical) (hValid : F.tower.ValidIn RingEval.exactGaussian.toEvalStructure Fin.elim0 u)
    (y : Canonical) (hOut : F.output.EvalIn RingEval.exactGaussian.toEvalStructure (combineEnv Fin.elim0 u) y) :
    evalPolyInRingEval RingEval.exactGaussian x5Sub4XAdd2 y ≠ 0 :=
  depressed_quintic_no_constant_radicalFormula_exactGaussian (-4) 2 x5Sub4XAdd2_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) F u hValid y hOut

/-- The second flagship unsolvable quintic `X^5 - 6X + 3 ∈ ℚ[X]`. -/
@[expose] def x5Sub6XAdd3 : DensePolynomial Rational :=
  depressedQuintic (-6) 3

/-- `X^5 - 6X + 3` is irreducible over `ℚ` (Eisenstein at `p = 3`). -/
theorem x5Sub6XAdd3_irred : PolyIrreducible x5Sub6XAdd3 := by
  have h := depressedQuintic_eisenstein_irred Purelib.Algebra.Modular.PrimeField.prime_three (-6) 3
    ⟨-2, rfl⟩ ⟨1, rfl⟩ nine_not_dvd_three
  have hC1 : ((-6 : Int) : Rational) = (-6 : Rational) := by
    change -(6 : Rational) = (-6 : Rational); rfl
  have hC0 : ((3 : Int) : Rational) = (3 : Rational) := rfl
  have hEq : depressedQuintic ((-6 : Int) : Rational) ((3 : Int) : Rational) = x5Sub6XAdd3 := by
    unfold x5Sub6XAdd3; rw [hC1, hC0]
  rw [← hEq]; exact h

/-- `X^5 - 6X + 3` has full symmetric Galois group `Gal(X^5 - 6X + 3 / ℚ) ≅ S_5`. -/
theorem x5Sub6XAdd3_galois_is_S5 (S : SplittingFieldData x5Sub6XAdd3) :
    ∃ ρ : Fin S.autGroup.order → Bijection 5 5,
      Bijection.Same (ρ S.autGroup.id) (Bijection.identity 5) ∧
      (∀ g1 g2 : Fin S.autGroup.order,
        Bijection.Same (ρ (S.autGroup.mul g1 g2)) (Bijection.comp (ρ g1) (ρ g2))) ∧
      (∀ g1 g2 : Fin S.autGroup.order, Bijection.Same (ρ g1) (ρ g2) → g1 = g2) ∧
      (∀ π : Bijection 5 5, ∃ g : Fin S.autGroup.order, Bijection.Same (ρ g) π) :=
  depressed_quintic_galois_is_S5 (-6) 3 x5Sub6XAdd3_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) S

/-- `X^5 - 6X + 3` has nonsolvable Galois group `Gal(X^5 - 6X + 3 / ℚ) ≅ S_5`. -/
theorem x5Sub6XAdd3_galois_nonsolvable (S : SplittingFieldData x5Sub6XAdd3) :
    ¬ ∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d) :=
  depressed_quintic_galois_nonsolvable (-6) 3 x5Sub6XAdd3_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) S

/-- `X^5 - 6X + 3` has no root in any `PureRadicalTower Rational`. -/
theorem x5Sub6XAdd3_no_pureRadicalTower_root :
    ¬ ∃ (h r : Nat) (A : FinAlgebra Rational r),
      Nonempty (PureRadicalTower Rational h r A × { α : AlgElem A // evalPolyAlg x5Sub6XAdd3 α = 0 }) :=
  depressed_quintic_no_pureRadicalTower_root (-6) 3 x5Sub6XAdd3_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Arithmetic Abel–Ruffini for `X^5 - 6X + 3` in Any `RadicalEvalDomain V`**:
No constant `RadicalFormula 0 h` can validly evaluate in `D` to any root of `X^5 - 6X + 3`. -/
theorem x5Sub6XAdd3_no_constant_radicalFormula {V : Type*} (D : RadicalEvalDomain V)
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → V) (hValid : F.tower.ValidIn D.toEvalStructure Fin.elim0 u)
    (y : V) (hOut : F.output.EvalIn D.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ D.isZero (evalPolyInRingEval D.toRingEval x5Sub6XAdd3 y) :=
  depressed_quintic_no_constant_radicalFormula D (-6) 3 x5Sub6XAdd3_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) F u hValid y hOut

/-- **Arithmetic Abel–Ruffini for `X^5 - 6X + 3` in Exact Gaussian Rationals (`Canonical`)**:
No constant `RadicalFormula 0 h` can validly evaluate in `Canonical` to any root of `X^5 - 6X + 3`. -/
theorem x5Sub6XAdd3_no_constant_radicalFormula_exactGaussian
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → Canonical) (hValid : F.tower.ValidIn RingEval.exactGaussian.toEvalStructure Fin.elim0 u)
    (y : Canonical) (hOut : F.output.EvalIn RingEval.exactGaussian.toEvalStructure (combineEnv Fin.elim0 u) y) :
    evalPolyInRingEval RingEval.exactGaussian x5Sub6XAdd3 y ≠ 0 :=
  depressed_quintic_no_constant_radicalFormula_exactGaussian (-6) 3 x5Sub6XAdd3_irred 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) F u hValid y hOut

/-- The negative-constant unsolvable quintic `X^5 - 4X - 2 ∈ ℚ[X]` (`c0 = -2 < 0`, sign change
at `a = -1, b = 0`: `f(-1) = 1 > 0`, `f(0) = -2 < 0`). -/
@[expose] def x5Sub4XSub2 : DensePolynomial Rational :=
  depressedQuintic (-4) (-2)

/-- `X^5 - 4X - 2` is irreducible over `ℚ` (Eisenstein at `p = 2`). -/
theorem x5Sub4XSub2_irred : PolyIrreducible x5Sub4XSub2 := by
  have h := depressedQuintic_eisenstein_irred Purelib.Algebra.Modular.PrimeField.prime_two (-4) (-2)
    ⟨-2, rfl⟩ ⟨-1, rfl⟩ four_not_dvd_neg_two
  have hC1 : ((-4 : Int) : Rational) = (-4 : Rational) := by
    change -(4 : Rational) = (-4 : Rational); rfl
  have hC0 : ((-2 : Int) : Rational) = (-2 : Rational) := by
    change -(2 : Rational) = (-2 : Rational); rfl
  have hEq : depressedQuintic ((-4 : Int) : Rational) ((-2 : Int) : Rational) = x5Sub4XSub2 := by
    unfold x5Sub4XSub2; rw [hC1, hC0]
  rw [← hEq]; exact h

/-- `X^5 - 4X - 2` has full symmetric Galois group `Gal(X^5 - 4X - 2 / ℚ) ≅ S_5`. -/
theorem x5Sub4XSub2_galois_is_S5 (S : SplittingFieldData x5Sub4XSub2) :
    ∃ ρ : Fin S.autGroup.order → Bijection 5 5,
      Bijection.Same (ρ S.autGroup.id) (Bijection.identity 5) ∧
      (∀ g1 g2 : Fin S.autGroup.order,
        Bijection.Same (ρ (S.autGroup.mul g1 g2)) (Bijection.comp (ρ g1) (ρ g2))) ∧
      (∀ g1 g2 : Fin S.autGroup.order, Bijection.Same (ρ g1) (ρ g2) → g1 = g2) ∧
      (∀ π : Bijection 5 5, ∃ g : Fin S.autGroup.order, Bijection.Same (ρ g) π) :=
  depressed_quintic_galois_is_S5 (-4) (-2) x5Sub4XSub2_irred (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) S

/-- `X^5 - 4X - 2` has nonsolvable Galois group `Gal(X^5 - 4X - 2 / ℚ) ≅ S_5`. -/
theorem x5Sub4XSub2_galois_nonsolvable (S : SplittingFieldData x5Sub4XSub2) :
    ¬ ∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d) :=
  depressed_quintic_galois_nonsolvable (-4) (-2) x5Sub4XSub2_irred (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) S

/-- `X^5 - 4X - 2` has no root in any `PureRadicalTower Rational`. -/
theorem x5Sub4XSub2_no_pureRadicalTower_root :
    ¬ ∃ (h r : Nat) (A : FinAlgebra Rational r),
      Nonempty (PureRadicalTower Rational h r A × { α : AlgElem A // evalPolyAlg x5Sub4XSub2 α = 0 }) :=
  depressed_quintic_no_pureRadicalTower_root (-4) (-2) x5Sub4XSub2_irred (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Arithmetic Abel–Ruffini for `X^5 - 4X - 2` in Any `RadicalEvalDomain V`**:
No constant `RadicalFormula 0 h` can validly evaluate in `D` to any root of `X^5 - 4X - 2`. -/
theorem x5Sub4XSub2_no_constant_radicalFormula {V : Type*} (D : RadicalEvalDomain V)
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → V) (hValid : F.tower.ValidIn D.toEvalStructure Fin.elim0 u)
    (y : V) (hOut : F.output.EvalIn D.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ D.isZero (evalPolyInRingEval D.toRingEval x5Sub4XSub2 y) :=
  depressed_quintic_no_constant_radicalFormula D (-4) (-2) x5Sub4XSub2_irred (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) F u hValid y hOut

/-- **Arithmetic Abel–Ruffini for `X^5 - 4X - 2` in Exact Gaussian Rationals (`Canonical`)**:
No constant `RadicalFormula 0 h` can validly evaluate in `Canonical` to any root of `X^5 - 4X - 2`. -/
theorem x5Sub4XSub2_no_constant_radicalFormula_exactGaussian
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → Canonical) (hValid : F.tower.ValidIn RingEval.exactGaussian.toEvalStructure Fin.elim0 u)
    (y : Canonical) (hOut : F.output.EvalIn RingEval.exactGaussian.toEvalStructure (combineEnv Fin.elim0 u) y) :
    evalPolyInRingEval RingEval.exactGaussian x5Sub4XSub2 y ≠ 0 :=
  depressed_quintic_no_constant_radicalFormula_exactGaussian (-4) (-2) x5Sub4XSub2_irred (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) F u hValid y hOut

end Purelib.Algebra.Galois
