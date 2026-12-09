module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.Factorizer
import Purelib.Algebra.Galois.KummerDescent
public import Purelib.Algebra.Galois.RadicalNecessity
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Algebra.Galois.SplittingField
public import Purelib.Algebra.Radical.Elimination
public import Purelib.Algebra.Radical.Syntax
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Galois.Constructible
import Purelib.Algebra.Galois.CyclotomicRadical
import Purelib.Algebra.Galois.FactorizerLift
import Purelib.Algebra.Galois.NormalBasis
import Purelib.Algebra.Galois.RadicalClosure
import Purelib.Algebra.Galois.RingDet
import Purelib.Data.Nat.Division
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.NumberTheory.Prime.Basic
import Purelib.NumberTheory.Prime.Factor
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Complete Fixed-Polynomial Galois Criterion and Constant Radical-Formula Necessity

Combines constructive Kummer descent (`KummerDescent.lean`) with arithmetic Galois
necessity (`RadicalNecessity.lean`) to establish:

1. `galois_radical_solvability_iff`: a finite Galois extension `(L, G)` over any
   `CharZeroField K` with `PolyFactorizer K` embeds into a `PureRadicalTower K`
   if and only if `G` is solvable.
2. `irred_radical_solvability_iff`: an irreducible positive-degree polynomial
   `f ∈ K[X]` has a root in some `PureRadicalTower K` if and only if its splitting
   field's Galois group `Gal(f)` is solvable.
3. `RadicalEvalDomain`, `solvable_of_constant_radicalFormula`, and
   `not_constant_radicalFormula_of_nonsolvable`: any constant `RadicalFormula 0 h`
   (even with arbitrary guarded divisions and Gaussian-rational constants) evaluating
   in any `RadicalEvalDomain` (including exact Gaussian rationals `Canonical`) to a root
   of an irreducible `f ∈ ℚ[X]` forces `Gal(f)` to be solvable.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_add sumFin_ite_eq)
open Purelib.Algebra.Radical
  (RatExpr RadicalStage RadicalTower RadicalFormula EvalStructure combineEnv combineEnv_right)
open Purelib.Algebra.Radical.Elimination (RingEval)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct mul_nonneg_direct)
open Purelib.Data.Rat.Fraction.Order.Basic (le_total)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative
  (derivative derivative_normalize eval_derivative_add eval_derivative_mul)
open Purelib.Polynomial.Dense.GCD
  (gcd leftCoefficient rightCoefficient leftFactor rightFactor
   gcd_eval_identity leftFactor_eval_identity rightFactor_eval_identity gcd_isZero_false)

/-! ## Section 1: The Complete Fixed-Polynomial Galois Criterion -/

private theorem ringProdFin_zero_of_exists_cr {R : Type*} [CommRing R] :
    {n : Nat} → (f : Fin n → R) → (i : Fin n) → f i = 0 → ringProdFin f = 0
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, f, i, hi => by
      change f 0 * ringProdFin (fun j => f j.succ) = 0
      cases i using Fin.cases with
      | zero => rw [hi, zero_mul]
      | succ j => rw [ringProdFin_zero_of_exists_cr (fun r => f r.succ) j hi, mul_zero]

/-- **Complete Fixed-Polynomial Galois Criterion**:
A finite Galois extension `(L, G)` over any characteristic-zero explicit field `K`
equipped with a `PolyFactorizer K` embeds into a denominator-free `PureRadicalTower K`
if and only if its Galois group `G` is solvable. -/
theorem galois_radical_solvability_iff {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (fac : PolyFactorizer K) {N : Nat}
    (L : FinFieldExt K N) (G : AutoGroup L) (hGal : G.IsGalois) :
    (∃ (h r : Nat) (A : FinAlgebra K r),
      Nonempty (PureRadicalTower K h r A × AlgEmbedding L.toFinAlgebra A)) ↔
    (∃ d : Nat, Action.Trivial (derivedAt G.regularAction d)) := by
  constructor
  · intro hEx
    obtain ⟨_, _, _, ⟨T, emb⟩⟩ := hEx
    exact solvable_of_pureRadicalTower hK fac G hGal T emb
  · intro hSolv
    obtain ⟨d, hd⟩ := hSolv
    let res := solvable_galois_radical_tower hK L G hGal hd
    exact ⟨res.1, res.2.1, res.2.2.1, ⟨res.2.2.2⟩⟩

/-- **Complete Single-Root Galois Criterion for Irreducible Polynomials**:
An irreducible positive-degree polynomial `f ∈ K[X]` (with splitting field `S`)
has a root in some `PureRadicalTower K` if and only if `S.autGroup` is solvable. -/
theorem irred_radical_solvability_iff {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (fac : PolyFactorizer K)
    {f : DensePolynomial K} (hfNz : f.isZero = false) (hfDeg : 1 ≤ f.natDegree)
    (hfIrred : PolyIrreducible f) (S : SplittingFieldData f) :
    (∃ (h r : Nat) (A : FinAlgebra K r),
      Nonempty (PureRadicalTower K h r A × { α : AlgElem A // evalPolyAlg f α = 0 })) ↔
    (∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d)) := by
  constructor
  · intro hEx
    obtain ⟨_, _, _, ⟨T, α, hRoot⟩⟩ := hEx
    exact solvable_of_irred_root_in_pureRadicalTower hK fac hfNz hfIrred S T α hRoot
  · intro hSolv
    obtain ⟨d, hd⟩ := hSolv
    let res := solvable_galois_radical_tower hK S.field S.autGroup S.isGalois hd
    let r0 : AlgElem S.field.toFinAlgebra := S.roots ⟨0, hfDeg⟩
    have hR0 : evalPolyAlg f r0 = 0 := by
      rw [S.splits r0, ringProdFin_zero_of_exists_cr (fun j => r0 - S.roots j) ⟨0, hfDeg⟩ (sub_self _), mul_zero]
    let emb := res.2.2.2.2
    refine ⟨res.1, res.2.1, res.2.2.1, ⟨res.2.2.2.1, ⟨emb.toFun r0, ?_⟩⟩⟩
    rw [← evalPolyAlg_hom emb.toAlgHom f r0, hR0, emb.toAlgHom.map_zero]

/-! ## Section 2: `RadicalEvalDomain` and exact `Canonical` instance -/

set_option genInjectivity false in
/-- A `RingEval V` equipped with constructive Bezout coprime-factor splitting:
whenever `a * b ≈ 0` and `s * a + t * b ≈ 1`, we constructively decide `isZero a` or `isZero b`. -/
structure RadicalEvalDomain (V : Type*) extends RingEval V where
  /-- Constructive coprime-factor splitting modulo `eqv`. -/
  coprime_mul_zero : ∀ {a b s t : V},
    isZero (mul a b) → eqv (add (mul s a) (mul t b)) (ofGaussian 1) →
    PSum (isZero a) (isZero b)

/-- Evaluate a rational dense polynomial `f ∈ ℚ[X]` inside any `RingEval V`. -/
@[expose] def evalPolyInRingEval {V : Type*} (R : RingEval V)
    (f : DensePolynomial Rational) (x : V) : V :=
  f.coeffs.foldl (fun acc c => R.add (R.mul acc x) (R.ofGaussian ⟨c, 0⟩)) (R.ofGaussian 0)

/-- Exact Gaussian-rational instance of `RadicalEvalDomain`. -/
def RadicalEvalDomain.exactGaussian : RadicalEvalDomain Canonical where
  toRingEval := RingEval.exactGaussian
  coprime_mul_zero {a _ _ _} hMul _ :=
    if ha : a = 0 then PSum.inl ha
    else PSum.inr (RingEval.exactGaussian.embedding.zero_of_mul_zero_of_ne_zero ha hMul)

private theorem ringEval_add_zero {V : Type*} (R : RingEval V) (x : V) :
    R.eqv (R.add x (R.ofGaussian 0)) x :=
  R.equivalence.eqv_trans (R.arithmetic.add_comm x _) (R.arithmetic.zero_add x)

private theorem ringEval_mul_one {V : Type*} (R : RingEval V) (x : V) :
    R.eqv (R.mul x (R.ofGaussian 1)) x :=
  R.equivalence.eqv_trans (R.arithmetic.mul_comm x _) (R.arithmetic.one_mul x)

private theorem ringEval_right_distrib {V : Type*} (R : RingEval V) (a b c : V) :
    R.eqv (R.mul (R.add a b) c) (R.add (R.mul a c) (R.mul b c)) :=
  R.equivalence.eqv_trans (R.arithmetic.mul_comm _ _)
    (R.equivalence.eqv_trans (R.arithmetic.left_distrib c a b) (R.equivalence.add_congr (R.arithmetic.mul_comm c a)
      (R.arithmetic.mul_comm c b)))

private theorem ringEval_mul_zero {V : Type*} (R : RingEval V) (x : V) :
    R.eqv (R.mul x (R.ofGaussian 0)) (R.ofGaussian 0) := by
  let z := R.mul x (R.ofGaussian 0)
  have h1 := R.arithmetic.left_distrib x (R.ofGaussian 0) (R.ofGaussian 0)
  have h2 := R.equivalence.mul_congr (R.equivalence.eqv_refl x) (R.arithmetic.zero_add (R.ofGaussian 0))
  have h3 : R.eqv (R.add z z) z := R.equivalence.eqv_trans (R.equivalence.eqv_symm h1) h2
  have h4 := R.equivalence.add_congr (R.equivalence.eqv_refl (R.neg z)) h3
  have h5 := R.equivalence.eqv_trans (R.arithmetic.add_assoc (R.neg z) z z) h4
  have h6 := R.equivalence.eqv_trans (R.equivalence.add_congr (R.arithmetic.neg_add_cancel z)
    (R.equivalence.eqv_refl z)) (R.arithmetic.zero_add z)
  exact R.equivalence.eqv_trans (R.equivalence.eqv_trans (R.equivalence.eqv_symm h6) h5) (R.arithmetic.neg_add_cancel z)

private theorem ringEval_zero_mul {V : Type*} (R : RingEval V) (x : V) :
    R.eqv (R.mul (R.ofGaussian 0) x) (R.ofGaussian 0) :=
  R.equivalence.eqv_trans (R.arithmetic.mul_comm _ _) (ringEval_mul_zero R x)

private theorem ringEval_sub_self {V : Type*} (R : RingEval V) (x : V) :
    R.eqv (R.sub x x) (R.ofGaussian 0) :=
  R.equivalence.eqv_trans (R.arithmetic.sub_eq_add_neg x x) (R.equivalence.eqv_trans (R.arithmetic.add_comm x
    (R.neg x)) (R.arithmetic.neg_add_cancel x))

/-! ## Section 3: Constant `RadicalFormula 0 h` necessity -/

section FormulaNecessity

private theorem ringEval_eqv_of_sub_isZero {V : Type*} (R : RingEval V) {x y : V}
    (h : R.isZero (R.sub x y)) : R.eqv x y := by
  have h0 : R.eqv (R.add x (R.neg y)) (R.ofGaussian 0) :=
    R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.sub_eq_add_neg x y))
      ((R.equivalence.isZero_iff _).mp h)
  have h1 : R.eqv (R.add (R.add x (R.neg y)) y) (R.add (R.ofGaussian 0) y) :=
    R.equivalence.add_congr h0 (R.equivalence.eqv_refl y)
  have h2 : R.eqv (R.add (R.add x (R.neg y)) y) x :=
    R.equivalence.eqv_trans (R.arithmetic.add_assoc x (R.neg y) y)
      (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl x) (R.arithmetic.neg_add_cancel y))
        (ringEval_add_zero R x))
  exact R.equivalence.eqv_trans (R.equivalence.eqv_symm h2) (R.equivalence.eqv_trans h1 (R.arithmetic.zero_add y))

private theorem ringEval_sub_isZero_of_eqv {V : Type*} (R : RingEval V) {x y : V}
    (h : R.eqv x y) : R.isZero (R.sub x y) :=
  (R.equivalence.isZero_iff _).mpr (R.equivalence.eqv_trans (R.equivalence.sub_congr h (R.equivalence.eqv_refl y))
    (ringEval_sub_self R y))

private theorem ringEval_mul_neg {V : Type*} (R : RingEval V) (x y : V) :
    R.eqv (R.mul x (R.neg y)) (R.neg (R.mul x y)) := by
  have hSum : R.eqv (R.add (R.mul x (R.neg y)) (R.mul x y)) (R.ofGaussian 0) :=
    R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.left_distrib x (R.neg y) y))
      (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl x) (R.arithmetic.neg_add_cancel y))
        (ringEval_mul_zero R x))
  have h1 := R.equivalence.add_congr hSum (R.equivalence.eqv_refl (R.neg (R.mul x y)))
  have h2 := R.equivalence.eqv_trans (R.arithmetic.add_assoc (R.mul x (R.neg y)) (R.mul x y) (R.neg (R.mul x y)))
    (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _)
      (R.equivalence.eqv_trans (R.arithmetic.add_comm _ _) (R.arithmetic.neg_add_cancel _))) (ringEval_add_zero R _))
  exact R.equivalence.eqv_trans (R.equivalence.eqv_symm h2) (R.equivalence.eqv_trans h1 (R.arithmetic.zero_add _))

private theorem ringEval_pow_congr {V : Type*} (R : RingEval V) {x y : V} (h : R.eqv x y) :
    (k : Nat) → R.eqv (R.pow x k) (R.pow y k)
  | 0 => R.equivalence.eqv_trans (R.arithmetic.pow_zero x) (R.equivalence.eqv_symm (R.arithmetic.pow_zero y))
  | k + 1 => R.equivalence.eqv_trans (R.arithmetic.pow_succ x k)
      (R.equivalence.eqv_trans (R.equivalence.mul_congr (ringEval_pow_congr R h k) h) (R.equivalence.eqv_symm
        (R.arithmetic.pow_succ y k)))

private theorem ringEval_pow_mul {V : Type*} (R : RingEval V) (x : V) (m : Nat) :
    (n : Nat) → R.eqv (R.pow (R.pow x m) n) (R.pow x (m * n))
  | 0 => by
      rw [Nat.mul_zero]
      exact R.equivalence.eqv_trans (R.arithmetic.pow_zero _) (R.equivalence.eqv_symm (R.arithmetic.pow_zero _))
  | n + 1 => by
      have hAdd : ∀ a b : Nat, R.eqv (R.mul (R.pow x a) (R.pow x b)) (R.pow x (a + b)) := by
        intro a b
        induction b with
        | zero =>
            rw [Nat.add_zero]
            exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _)
              (R.arithmetic.pow_zero x)) (ringEval_mul_one R _)
        | succ b ihb =>
            rw [Nat.add_succ]
            exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _)
              (R.arithmetic.pow_succ x b))
              (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _))
                (R.equivalence.eqv_trans (R.equivalence.mul_congr ihb (R.equivalence.eqv_refl x))
                  (R.equivalence.eqv_symm (R.arithmetic.pow_succ x (a + b)))))
      rw [Nat.mul_succ]
      exact R.equivalence.eqv_trans (R.arithmetic.pow_succ _ n)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (ringEval_pow_mul R x m n) (R.equivalence.eqv_refl _)) (hAdd
          (m * n) m))

private theorem ringEval_isZero_of_pow_isZero {V : Type*} (R : RingEval V) {x : V} :
    {d : Nat} → 1 ≤ d → R.isZero (R.pow x d) → R.isZero x
  | 0, hd, _ => False.elim (Nat.not_succ_le_zero 0 hd)
  | 1, _, h =>
      (R.equivalence.isZero_iff x).mpr (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.equivalence.eqv_trans
        (R.arithmetic.pow_succ x 0)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.pow_zero x) (R.equivalence.eqv_refl x))
          (R.arithmetic.one_mul x))))
        ((R.equivalence.isZero_iff _).mp h))
  | d + 2, _, h =>
      R.equivalence.isZero_of_not_not fun hNz => by
        have hPow : R.isZero (R.mul (R.pow x (d + 1)) x) :=
          (R.equivalence.isZero_iff _).mpr (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.pow_succ x
            (d + 1))) ((R.equivalence.isZero_iff _).mp h))
        have hPrev : R.isZero (R.pow x (d + 1)) :=
          R.embedding.zero_of_mul_zero_of_ne_zero hNz
            ((R.equivalence.isZero_iff _).mpr (R.equivalence.eqv_trans (R.arithmetic.mul_comm x _)
              ((R.equivalence.isZero_iff _).mp hPow)))
        exact hNz (ringEval_isZero_of_pow_isZero R (Nat.succ_le_succ (Nat.zero_le d)) hPrev)

set_option genInjectivity false in
/-- Ring-homomorphism and rational-scalar preservation laws modulo `D.eqv` for an embedded rational radical field. -/
structure EmbeddedRatFieldLaws {V : Type*} (D : RadicalEvalDomain V) {dim : Nat}
    (field : FinFieldExt Rational dim) (map : AlgElem field.toFinAlgebra → V) : Prop where
  /-- `map 0 ≈ 0`. -/
  map_zero : D.eqv (map 0) (D.ofGaussian 0)
  /-- `map 1 ≈ 1`. -/
  map_one : D.eqv (map 1) (D.ofGaussian 1)
  /-- `map (x + y) ≈ map x + map y`. -/
  map_add : ∀ x y, D.eqv (map (x + y)) (D.add (map x) (map y))
  /-- `map (-x) ≈ -map x`. -/
  map_neg : ∀ x, D.eqv (map (-x)) (D.neg (map x))
  /-- `map (x * y) ≈ map x * map y`. -/
  map_mul : ∀ x y, D.eqv (map (x * y)) (D.mul (map x) (map y))
  /-- `map (scalar q) ≈ ofGaussian ⟨q, 0⟩`. -/
  map_scalar : ∀ q : Rational, D.eqv (map (AlgElem.scalar q)) (D.ofGaussian ⟨q, 0⟩)

set_option genInjectivity false in
/-- A `FieldRadicalTower Rational` equipped with an embedding `map : F → V` into a `RadicalEvalDomain V`
preserving ring operations modulo `D.eqv`, rational scalars, and the imaginary unit `i`. -/
structure EmbeddedRatField {V : Type*} (D : RadicalEvalDomain V) where
  /-- Height of the radical field tower. -/
  height : Nat
  /-- Dimension over `ℚ`. -/
  dim : Nat
  /-- The finite field extension over `ℚ`. -/
  field : FinFieldExt Rational dim
  /-- Radical field tower witness over `ℚ`. -/
  tower : FieldRadicalTower charZero_rational height dim field
  /-- Ring homomorphism `field → V` modulo `D.eqv`. -/
  map : AlgElem field.toFinAlgebra → V
  /-- Ring-homomorphism and scalar-preservation laws modulo `D.eqv`. -/
  laws : EmbeddedRatFieldLaws D field map

namespace EmbeddedRatField

/-- `map 0 ≈ 0`. -/
theorem map_zero {V : Type*} {D : RadicalEvalDomain V} (E : EmbeddedRatField D) :
    D.eqv (E.map 0) (D.ofGaussian 0) :=
  E.laws.map_zero

/-- `map 1 ≈ 1`. -/
theorem map_one {V : Type*} {D : RadicalEvalDomain V} (E : EmbeddedRatField D) :
    D.eqv (E.map 1) (D.ofGaussian 1) :=
  E.laws.map_one

/-- `map (x + y) ≈ map x + map y`. -/
theorem map_add {V : Type*} {D : RadicalEvalDomain V} (E : EmbeddedRatField D) :
    ∀ x y, D.eqv (E.map (x + y)) (D.add (E.map x) (E.map y)) :=
  E.laws.map_add

/-- `map (-x) ≈ -map x`. -/
theorem map_neg {V : Type*} {D : RadicalEvalDomain V} (E : EmbeddedRatField D) :
    ∀ x, D.eqv (E.map (-x)) (D.neg (E.map x)) :=
  E.laws.map_neg

/-- `map (x * y) ≈ map x * map y`. -/
theorem map_mul {V : Type*} {D : RadicalEvalDomain V} (E : EmbeddedRatField D) :
    ∀ x y, D.eqv (E.map (x * y)) (D.mul (E.map x) (E.map y)) :=
  E.laws.map_mul

/-- `map (scalar q) ≈ ofGaussian ⟨q, 0⟩`. -/
theorem map_scalar {V : Type*} {D : RadicalEvalDomain V} (E : EmbeddedRatField D) :
    ∀ q : Rational, D.eqv (E.map (AlgElem.scalar q)) (D.ofGaussian ⟨q, 0⟩) :=
  E.laws.map_scalar

end EmbeddedRatField

private theorem embedded_map_sub {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (x y : AlgElem E.field.toFinAlgebra) :
    D.eqv (E.map (x - y)) (D.sub (E.map x) (E.map y)) := by
  have h1 : x - y = x + (-y) := sub_eq_add_neg x y
  rw [h1]
  exact D.equivalence.eqv_trans (E.map_add x (-y))
    (D.equivalence.eqv_trans (D.equivalence.add_congr (D.equivalence.eqv_refl _) (E.map_neg y)) (D.equivalence.eqv_symm
      (D.arithmetic.sub_eq_add_neg _ _)))

private theorem embedded_map_pow {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (x : AlgElem E.field.toFinAlgebra) :
    (k : Nat) → D.eqv (E.map (x ^ k)) (D.pow (E.map x) k)
  | 0 => by rw [pow_zero]; exact D.equivalence.eqv_trans E.map_one (D.equivalence.eqv_symm (D.arithmetic.pow_zero _))
  | k + 1 => by
      rw [pow_succ]
      exact D.equivalence.eqv_trans (E.map_mul (x ^ k) x)
        (D.equivalence.eqv_trans (D.equivalence.mul_congr (embedded_map_pow E x k) (D.equivalence.eqv_refl _))
          (D.equivalence.eqv_symm (D.arithmetic.pow_succ _ k)))

private theorem embedded_map_ne_zero {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) {x : AlgElem E.field.toFinAlgebra} (hx : x ≠ 0) :
    ¬ D.isZero (E.map x) := fun hZ => by
  have h1 : D.eqv (E.map (x * x⁻¹)) (D.ofGaussian 1) := by
    rw [ExplicitField.mul_inv_cancel x hx]; exact E.map_one
  have h2 : D.eqv (E.map (x * x⁻¹)) (D.ofGaussian 0) :=
    D.equivalence.eqv_trans (E.map_mul x x⁻¹)
      (D.equivalence.eqv_trans (D.equivalence.mul_congr ((D.equivalence.isZero_iff _).mp hZ) (D.equivalence.eqv_refl _))
        (ringEval_zero_mul D.toRingEval _))
  exact D.embedding.ofGaussian_ne_zero (by decide : (1 : Canonical) ≠ 0)
    ((D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans (D.equivalence.eqv_symm h1) h2))

private theorem embedded_eq_zero_of_map_isZero {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) {x : AlgElem E.field.toFinAlgebra} (hZ : D.isZero (E.map x)) :
    x = 0 :=
  if hx : x = 0 then hx else False.elim (embedded_map_ne_zero E hx hZ)

/-- Evaluate a polynomial `p ∈ F[X]` at `v ∈ V` through `E.map : F → V`. -/
private def evalPolyInV {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (p : DensePolynomial (AlgElem E.field.toFinAlgebra)) (v : V) : V :=
  p.coeffs.foldl (fun acc c => D.add (D.mul acc v) (E.map c)) (D.ofGaussian 0)

private theorem evalPolyInV_foldl_congr {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (v : V) :
    (cs : List (AlgElem E.field.toFinAlgebra)) → {a1 a2 : V} → D.eqv a1 a2 →
    D.eqv (cs.foldl (fun acc c => D.add (D.mul acc v) (E.map c)) a1)
          (cs.foldl (fun acc c => D.add (D.mul acc v) (E.map c)) a2)
  | [], _, _, h => h
  | _ :: rest, _, _, h =>
      evalPolyInV_foldl_congr E v rest (D.equivalence.add_congr (D.equivalence.mul_congr h (D.equivalence.eqv_refl v))
        (D.equivalence.eqv_refl _))

private theorem evalPolyInV_foldl_split {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (v : V) :
    (cs : List (AlgElem E.field.toFinAlgebra)) → (a : V) →
    D.eqv (cs.foldl (fun acc c => D.add (D.mul acc v) (E.map c)) a)
          (D.add (D.mul a (D.pow v cs.length))
            (cs.foldl (fun acc c => D.add (D.mul acc v) (E.map c)) (D.ofGaussian 0)))
  | [], a => by
      change D.eqv a (D.add (D.mul a (D.pow v 0)) (D.ofGaussian 0))
      exact D.equivalence.eqv_symm (D.equivalence.eqv_trans (ringEval_add_zero D.toRingEval _)
        (D.equivalence.eqv_trans (D.equivalence.mul_congr (D.equivalence.eqv_refl a) (D.arithmetic.pow_zero v))
          (ringEval_mul_one D.toRingEval a)))
  | c :: rest, a => by
      change D.eqv (rest.foldl _ (D.add (D.mul a v) (E.map c)))
        (D.add (D.mul a (D.pow v (rest.length + 1))) (rest.foldl _ (D.add (D.mul (D.ofGaussian 0) v) (E.map c))))
      have h1 := evalPolyInV_foldl_split E v rest (D.add (D.mul a v) (E.map c))
      have h2 := evalPolyInV_foldl_split E v rest (D.add (D.mul (D.ofGaussian 0) v) (E.map c))
      have hZeroC : D.eqv (D.add (D.mul (D.ofGaussian 0) v) (E.map c)) (E.map c) :=
        D.equivalence.eqv_trans (D.equivalence.add_congr (ringEval_zero_mul D.toRingEval v) (D.equivalence.eqv_refl _))
          (D.arithmetic.zero_add _)
      have hPow : D.eqv (D.mul (D.mul a v) (D.pow v rest.length)) (D.mul a (D.pow v (rest.length + 1))) :=
        D.equivalence.eqv_trans (D.arithmetic.mul_assoc a v (D.pow v rest.length))
          (D.equivalence.mul_congr (D.equivalence.eqv_refl a) (D.equivalence.eqv_trans (D.arithmetic.mul_comm v _)
            (D.equivalence.eqv_symm (D.arithmetic.pow_succ v rest.length))))
      have hLhs := D.equivalence.eqv_trans h1
        (D.equivalence.eqv_trans (D.equivalence.add_congr (ringEval_right_distrib D.toRingEval _ _ _)
          (D.equivalence.eqv_refl _))
          (D.equivalence.eqv_trans (D.arithmetic.add_assoc _ _ _) (D.equivalence.add_congr hPow
            (D.equivalence.eqv_refl _))))
      have hRhs := D.equivalence.eqv_trans (D.equivalence.add_congr (D.equivalence.eqv_refl (D.mul a (D.pow v
        (rest.length + 1)))) h2)
        (D.equivalence.add_congr (D.equivalence.eqv_refl (D.mul a (D.pow v (rest.length + 1))))
          (D.equivalence.add_congr (D.equivalence.mul_congr hZeroC (D.equivalence.eqv_refl (D.pow v rest.length)))
            (D.equivalence.eqv_refl _)))
      exact D.equivalence.eqv_trans hLhs (D.equivalence.eqv_symm hRhs)

private theorem evalPolyInV_normalize {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (p : DensePolynomial (AlgElem E.field.toFinAlgebra)) (v : V) :
    D.eqv (evalPolyInV E p.normalize v) (evalPolyInV E p v) := by
  have hDrop : ∀ cs : List (AlgElem E.field.toFinAlgebra),
      D.eqv ((cs.dropWhile (fun x => decide (x = 0))).foldl (fun acc c => D.add (D.mul acc v) (E.map c))
              (D.ofGaussian 0))
            (cs.foldl (fun acc c => D.add (D.mul acc v) (E.map c)) (D.ofGaussian 0)) := by
    intro cs
    induction cs with
    | nil => exact D.equivalence.eqv_refl _
    | cons a as iha =>
        change D.eqv ((match decide (a = 0) with | true => as.dropWhile _ | false => a :: as).foldl _ _)
          (as.foldl _ (D.add (D.mul (D.ofGaussian 0) v) (E.map a)))
        by_cases ha : a = 0
        · subst ha
          have hDec : decide ((0 : AlgElem E.field.toFinAlgebra) = 0) = true := by
            cases h : decide ((0 : AlgElem E.field.toFinAlgebra) = 0) with
            | true => rfl | false => exact False.elim (of_decide_eq_false h rfl)
          rw [hDec]
          have hZ : D.eqv (D.ofGaussian 0) (D.add (D.mul (D.ofGaussian 0) v) (E.map 0)) :=
            D.equivalence.eqv_symm (D.equivalence.eqv_trans (D.equivalence.add_congr
              (ringEval_zero_mul D.toRingEval v) E.map_zero) (D.arithmetic.zero_add _))
          exact D.equivalence.eqv_trans iha (evalPolyInV_foldl_congr E v as hZ)
        · have hDec : decide (a = 0) = false := by
            cases h : decide (a = 0) with
            | false => rfl | true => exact False.elim (ha (of_decide_eq_true h))
          rw [hDec]; exact D.equivalence.eqv_refl _
  exact hDrop p.coeffs

private theorem evalPolyInV_constant {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (c : AlgElem E.field.toFinAlgebra) (v : V) :
    D.eqv (evalPolyInV E (DensePolynomial.constant c) v) (E.map c) :=
  D.equivalence.eqv_trans (D.equivalence.add_congr (ringEval_zero_mul D.toRingEval v) (D.equivalence.eqv_refl _))
    (D.arithmetic.zero_add _)

private theorem evalPolyInV_scale {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (c : AlgElem E.field.toFinAlgebra)
    (p : DensePolynomial (AlgElem E.field.toFinAlgebra)) (v : V) :
    D.eqv (evalPolyInV E (DensePolynomial.scale c p) v) (D.mul (E.map c) (evalPolyInV E p v)) := by
  have hGo : ∀ (cs : List (AlgElem E.field.toFinAlgebra)) (a : V),
      D.eqv ((cs.map (fun x => c * x)).foldl (fun acc x => D.add (D.mul acc v) (E.map x)) (D.mul (E.map c) a))
            (D.mul (E.map c) (cs.foldl (fun acc x => D.add (D.mul acc v) (E.map x)) a)) := by
    intro cs
    induction cs with
    | nil => intro _; exact D.equivalence.eqv_refl _
    | cons x rest ih =>
        intro a
        rw [List.map_cons]
        change D.eqv (rest.map (fun y => c * y) |>.foldl _ (D.add (D.mul (D.mul (E.map c) a) v) (E.map (c * x))))
          (D.mul (E.map c) (rest.foldl _ (D.add (D.mul a v) (E.map x))))
        have hStep : D.eqv (D.add (D.mul (D.mul (E.map c) a) v) (E.map (c * x)))
            (D.mul (E.map c) (D.add (D.mul a v) (E.map x))) :=
          D.equivalence.eqv_trans (D.equivalence.add_congr (D.arithmetic.mul_assoc _ _ _) (E.map_mul c x))
            (D.equivalence.eqv_symm (D.arithmetic.left_distrib (E.map c) (D.mul a v) (E.map x)))
        exact D.equivalence.eqv_trans (evalPolyInV_foldl_congr E v (rest.map (fun y => c * y)) hStep) (ih _)
  have h0 := hGo p.coeffs (D.ofGaussian 0)
  have hZ := ringEval_mul_zero D.toRingEval (E.map c)
  have hRaw : D.eqv (evalPolyInV E ⟨p.coeffs.map (fun x => c * x)⟩ v) (D.mul (E.map c) (evalPolyInV E p v)) :=
    D.equivalence.eqv_trans (evalPolyInV_foldl_congr E v (p.coeffs.map (fun x => c * x)) (D.equivalence.eqv_symm hZ)) h0
  exact D.equivalence.eqv_trans (evalPolyInV_normalize E ⟨p.coeffs.map (fun x => c * x)⟩ v) hRaw

private theorem evalPolyInV_add {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (p q : DensePolynomial (AlgElem E.field.toFinAlgebra)) (v : V) :
    D.eqv (evalPolyInV E (p + q) v) (D.add (evalPolyInV E p v) (evalPolyInV E q v)) := by
  have hPad : ∀ (k : Nat) (cs : List (AlgElem E.field.toFinAlgebra)),
      D.eqv ((List.replicate k (0 : AlgElem E.field.toFinAlgebra) ++ cs).foldl
              (fun acc x => D.add (D.mul acc v) (E.map x)) (D.ofGaussian 0))
            (cs.foldl (fun acc x => D.add (D.mul acc v) (E.map x)) (D.ofGaussian 0)) := by
    intro k cs
    induction k with
    | zero => exact D.equivalence.eqv_refl _
    | succ k ihk =>
        change D.eqv ((List.replicate k 0 ++ cs).foldl _ (D.add (D.mul (D.ofGaussian 0) v) (E.map 0))) _
        have hZ : D.eqv (D.add (D.mul (D.ofGaussian 0) v) (E.map 0)) (D.ofGaussian 0) :=
          D.equivalence.eqv_trans (D.equivalence.add_congr (ringEval_zero_mul D.toRingEval v) E.map_zero)
            (D.arithmetic.zero_add _)
        exact D.equivalence.eqv_trans (evalPolyInV_foldl_congr E v _ hZ) ihk
  have hZip : ∀ (l1 l2 : List (AlgElem E.field.toFinAlgebra)), l1.length = l2.length →
      ∀ (a1 a2 : V),
        D.eqv ((List.zipWith (· + ·) l1 l2).foldl (fun acc x => D.add (D.mul acc v) (E.map x)) (D.add a1 a2))
              (D.add (l1.foldl (fun acc x => D.add (D.mul acc v) (E.map x)) a1)
                     (l2.foldl (fun acc x => D.add (D.mul acc v) (E.map x)) a2)) := by
    intro l1
    induction l1 with
    | nil =>
        intro l2 hL a1 a2
        cases l2 with | nil => exact D.equivalence.eqv_refl _ | cons _ _ => exact False.elim (Nat.noConfusion hL)
    | cons x xs ihx =>
        intro l2 hL a1 a2
        cases l2 with
        | nil => exact False.elim (Nat.noConfusion hL)
        | cons y ys =>
            have hT : xs.length = ys.length := by rw [List.length_cons, List.length_cons] at hL; omega0
            change D.eqv ((List.zipWith (· + ·) xs ys).foldl _ (D.add (D.mul (D.add a1 a2) v) (E.map (x + y)))) _
            have hStep : D.eqv (D.add (D.mul (D.add a1 a2) v) (E.map (x + y)))
                (D.add (D.add (D.mul a1 v) (E.map x)) (D.add (D.mul a2 v) (E.map y))) := by
              have h1 := D.equivalence.add_congr (ringEval_right_distrib D.toRingEval a1 a2 v) (E.map_add x y)
              -- Reassociate `(A + B) + (C + D) = (A + C) + (B + D)`:
              have hSwap : ∀ A B C D0 : V, D.eqv (D.add (D.add A B) (D.add C D0))
                  (D.add (D.add A C) (D.add B D0)) := fun A B C D0 =>
                D.equivalence.eqv_trans (D.arithmetic.add_assoc A B (D.add C D0))
                  (D.equivalence.eqv_trans (D.equivalence.add_congr (D.equivalence.eqv_refl A)
                    (D.equivalence.eqv_trans (D.equivalence.eqv_symm (D.arithmetic.add_assoc B C D0))
                      (D.equivalence.eqv_trans (D.equivalence.add_congr (D.arithmetic.add_comm B C)
                        (D.equivalence.eqv_refl D0))
                        (D.arithmetic.add_assoc C B D0))))
                    (D.equivalence.eqv_symm (D.arithmetic.add_assoc A C (D.add B D0))))
              exact D.equivalence.eqv_trans h1 (hSwap _ _ _ _)
            exact D.equivalence.eqv_trans (evalPolyInV_foldl_congr E v _ hStep) (ihx ys hT _ _)
  -- Reduce `p + q` via `DensePolynomial.add` definition!
  change D.eqv (evalPolyInV E (DensePolynomial.add p q) v) _
  have hNorm := evalPolyInV_normalize E
    ⟨List.zipWith (· + ·)
      (DensePolynomial.padLeft (max p.coeffs.length q.coeffs.length - p.coeffs.length) p.coeffs)
      (DensePolynomial.padLeft (max p.coeffs.length q.coeffs.length - q.coeffs.length) q.coeffs)⟩ v
  have hLenEq : (List.replicate (max p.coeffs.length q.coeffs.length - p.coeffs.length) 0 ++ p.coeffs).length =
      (List.replicate (max p.coeffs.length q.coeffs.length - q.coeffs.length) 0 ++ q.coeffs).length := by
    rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate, _root_.max_def]
    by_cases h : p.coeffs.length ≤ q.coeffs.length
    · rw [ite_eq_left h]; omega0
    · rw [ite_eq_right h]; omega0
  have hZ := hZip _ _ hLenEq (D.ofGaussian 0) (D.ofGaussian 0)
  have h00 := D.arithmetic.zero_add (D.ofGaussian 0)
  have hStep1 := D.equivalence.eqv_trans (evalPolyInV_foldl_congr E v _ (D.equivalence.eqv_symm h00)) hZ
  exact D.equivalence.eqv_trans hNorm (D.equivalence.eqv_trans hStep1 (D.equivalence.add_congr (hPad _ p.coeffs)
    (hPad _ q.coeffs)))

private theorem evalPolyInV_eval_congr {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) {p q : DensePolynomial (AlgElem E.field.toFinAlgebra)}
    (hEv : ∀ t : AlgElem E.field.toFinAlgebra, p.eval t = q.eval t) (v : V) :
    D.eqv (evalPolyInV E p v) (evalPolyInV E q v) := by
  have hNorm : p.normalize = q.normalize :=
    charZero_normalize_eq_of_eval_eq (charZero_finFieldExt charZero_rational E.field) hEv
  have h1 := evalPolyInV_normalize E p v
  have h2 := evalPolyInV_normalize E q v
  rw [hNorm] at h1
  exact D.equivalence.eqv_trans (D.equivalence.eqv_symm h1) h2

private theorem evalPolyInV_mul {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (p q : DensePolynomial (AlgElem E.field.toFinAlgebra)) (v : V) :
    D.eqv (evalPolyInV E (p * q) v) (D.mul (evalPolyInV E p v) (evalPolyInV E q v)) := by
  have hShift : ∀ (k : Nat) (r : DensePolynomial (AlgElem E.field.toFinAlgebra)),
      D.eqv (evalPolyInV E ⟨r.coeffs ++ List.replicate k 0⟩ v) (D.mul (evalPolyInV E r v) (D.pow v k)) := by
    intro k r
    unfold evalPolyInV
    have hApp : ∀ (a b : List (AlgElem E.field.toFinAlgebra)) (acc : V),
        (a ++ b).foldl (fun x c => D.add (D.mul x v) (E.map c)) acc =
          b.foldl (fun x c => D.add (D.mul x v) (E.map c))
            (a.foldl (fun x c => D.add (D.mul x v) (E.map c)) acc) := by
      intro a
      induction a with
      | nil => intro _ _; rfl
      | cons x xs ih => intro b acc; exact ih b _
    rw [hApp]
    have hZeros : ∀ (m : Nat) (acc : V),
        D.eqv ((List.replicate m (0 : AlgElem E.field.toFinAlgebra)).foldl
                (fun x c => D.add (D.mul x v) (E.map c)) acc)
              (D.mul acc (D.pow v m)) := by
      intro m
      induction m with
      | zero =>
          intro acc
          exact D.equivalence.eqv_symm (D.equivalence.eqv_trans (D.equivalence.mul_congr (D.equivalence.eqv_refl acc)
            (D.arithmetic.pow_zero v))
            (ringEval_mul_one D.toRingEval acc))
      | succ m ihm =>
          intro acc
          change D.eqv ((List.replicate m 0).foldl _ (D.add (D.mul acc v) (E.map 0))) (D.mul acc (D.pow v (m + 1)))
          have h1 := ihm (D.add (D.mul acc v) (E.map 0))
          have h2 : D.eqv (D.add (D.mul acc v) (E.map 0)) (D.mul acc v) :=
            D.equivalence.eqv_trans (D.equivalence.add_congr (D.equivalence.eqv_refl _) E.map_zero)
              (ringEval_add_zero D.toRingEval _)
          exact D.equivalence.eqv_trans h1
            (D.equivalence.eqv_trans (D.equivalence.mul_congr h2 (D.equivalence.eqv_refl _))
              (D.equivalence.eqv_trans (D.arithmetic.mul_assoc acc v (D.pow v m))
                (D.equivalence.mul_congr (D.equivalence.eqv_refl acc)
                  (D.equivalence.eqv_trans (D.arithmetic.mul_comm v _) (D.equivalence.eqv_symm
                    (D.arithmetic.pow_succ v m))))))
    exact hZeros k _
  have hGo : ∀ cs : List (AlgElem E.field.toFinAlgebra),
      D.eqv (evalPolyInV E (⟨cs⟩ * q) v) (D.mul (evalPolyInV E ⟨cs⟩ v) (evalPolyInV E q v)) := by
    intro cs
    induction cs with
    | nil =>
        have hEv0 : ∀ t, ((⟨[]⟩ : DensePolynomial (AlgElem E.field.toFinAlgebra)) * q).eval t =
            (⟨[]⟩ : DensePolynomial (AlgElem E.field.toFinAlgebra)).eval t := fun t => by
          rw [DensePolynomial.eval_mul]; change (0 : AlgElem E.field.toFinAlgebra) * q.eval t = 0; ring1
        exact D.equivalence.eqv_trans (evalPolyInV_eval_congr E hEv0 v)
          (D.equivalence.eqv_symm (ringEval_zero_mul D.toRingEval (evalPolyInV E q v)))
    | cons a rest ih =>
        have hEv : ∀ t, ((⟨a :: rest⟩ : DensePolynomial (AlgElem E.field.toFinAlgebra)) * q).eval t =
            (DensePolynomial.scale a ⟨q.coeffs ++ List.replicate rest.length 0⟩ + ⟨rest⟩ * q).eval t := fun t => by
          rw [DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_mul]
          have hLead : (⟨a :: rest⟩ : DensePolynomial (AlgElem E.field.toFinAlgebra)).eval t =
              a * t ^ rest.length + (⟨rest⟩ : DensePolynomial (AlgElem E.field.toFinAlgebra)).eval t := by
            have hFold : ∀ (l : List (AlgElem E.field.toFinAlgebra)) (acc : AlgElem E.field.toFinAlgebra),
                l.foldl (fun x c => x * t + c) acc = acc * t ^ l.length + l.foldl (fun x c => x * t + c) 0 := by
              intro l
              induction l with
              | nil => intro acc; change acc = acc * 1 + 0; ring1
              | cons u us ihu =>
                  intro acc
                  change us.foldl _ (acc * t + u) = acc * t ^ (us.length + 1) + us.foldl _ (0 * t + u)
                  rw [ihu (acc * t + u), ihu (0 * t + u), pow_succ]; ring1
            change rest.foldl (fun x c => x * t + c) (0 * t + a) = a * t ^ rest.length + rest.foldl _ 0
            rw [hFold rest (0 * t + a)]; ring1
          have hAppEv : (⟨q.coeffs ++ List.replicate rest.length 0⟩ : DensePolynomial _).eval t =
              q.eval t * t ^ rest.length := by
            have hApp : ∀ (l1 l2 : List (AlgElem E.field.toFinAlgebra)) (acc : AlgElem E.field.toFinAlgebra),
                (l1 ++ l2).foldl (fun x c => x * t + c) acc =
                  l2.foldl (fun x c => x * t + c) (l1.foldl (fun x c => x * t + c) acc) := by
              intro l1
              induction l1 with
              | nil => intro _ _; rfl
              | cons u us ihu => intro l2 acc; exact ihu l2 _
            have hZeros : ∀ (m : Nat) (acc : AlgElem E.field.toFinAlgebra),
                (List.replicate m (0 : AlgElem E.field.toFinAlgebra)).foldl (fun x c => x * t + c) acc =
                  acc * t ^ m := by
              intro m
              induction m with
              | zero => intro acc; rw [List.replicate_zero]; change acc = acc * t ^ 0; rw [pow_zero]; ring1
              | succ m ihm =>
                  intro acc
                  change (List.replicate m 0).foldl _ (acc * t + 0) = acc * t ^ (m + 1)
                  rw [ihm, pow_succ]; ring1
            change (q.coeffs ++ List.replicate rest.length 0).foldl _ 0 = q.eval t * t ^ rest.length
            rw [hApp, hZeros]; rfl
          rw [hLead, hAppEv]; ring1
        have hStep1 := D.equivalence.eqv_trans (evalPolyInV_eval_congr E hEv v) (evalPolyInV_add E _ _ v)
        have hLeadV : D.eqv (evalPolyInV E ⟨a :: rest⟩ v)
            (D.add (D.mul (E.map a) (D.pow v rest.length)) (evalPolyInV E ⟨rest⟩ v)) := by
          unfold evalPolyInV
          change D.eqv (rest.foldl _ (D.add (D.mul (D.ofGaussian 0) v) (E.map a))) _
          have h0 : D.eqv (D.add (D.mul (D.ofGaussian 0) v) (E.map a)) (E.map a) :=
            D.equivalence.eqv_trans (D.equivalence.add_congr (ringEval_zero_mul D.toRingEval v)
              (D.equivalence.eqv_refl _)) (D.arithmetic.zero_add _)
          exact D.equivalence.eqv_trans (evalPolyInV_foldl_congr E v rest h0) (evalPolyInV_foldl_split E v rest
            (E.map a))
        have hTerm1 : D.eqv (evalPolyInV E (DensePolynomial.scale a ⟨q.coeffs ++ List.replicate rest.length 0⟩) v)
            (D.mul (D.mul (E.map a) (D.pow v rest.length)) (evalPolyInV E q v)) := by
          have h1 := D.equivalence.eqv_trans (evalPolyInV_scale E a _ v) (D.equivalence.mul_congr
            (D.equivalence.eqv_refl _) (hShift rest.length q))
          have h2 := D.equivalence.eqv_trans h1 (D.equivalence.mul_congr (D.equivalence.eqv_refl _)
            (D.arithmetic.mul_comm (evalPolyInV E q v) (D.pow v rest.length)))
          exact D.equivalence.eqv_trans h2 (D.equivalence.eqv_symm (D.arithmetic.mul_assoc (E.map a)
            (D.pow v rest.length) (evalPolyInV E q v)))
        have hCombined := D.equivalence.eqv_trans hStep1 (D.equivalence.add_congr hTerm1 ih)
        exact D.equivalence.eqv_trans hCombined
          (D.equivalence.eqv_trans (D.equivalence.eqv_symm (ringEval_right_distrib D.toRingEval _ _ _))
            (D.equivalence.mul_congr (D.equivalence.eqv_symm hLeadV) (D.equivalence.eqv_refl _)))
  cases p with | mk cs => exact hGo cs

private theorem evalPolyInV_monicBinomial {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) {n : Nat} (hn : 1 ≤ n) (c : AlgElem E.field.toFinAlgebra) (v : V) :
    D.eqv (evalPolyInV E (monicBinomial n c) v) (D.sub (D.pow v n) (E.map c)) := by
  have hRep : ∀ (k : Nat) (acc : V),
      D.eqv ((List.replicate k (0 : AlgElem E.field.toFinAlgebra) ++ [-c]).foldl
              (fun a b => D.add (D.mul a v) (E.map b)) acc)
            (D.sub (D.mul acc (D.pow v (k + 1))) (E.map c)) := by
    intro k
    induction k with
    | zero =>
        intro acc
        change D.eqv (D.add (D.mul acc v) (E.map (-c))) (D.sub (D.mul acc (D.pow v 1)) (E.map c))
        have hPow1 : D.eqv (D.pow v 1) v :=
          D.equivalence.eqv_trans (D.arithmetic.pow_succ v 0) (D.equivalence.eqv_trans (D.equivalence.mul_congr
            (D.arithmetic.pow_zero v) (D.equivalence.eqv_refl v)) (D.arithmetic.one_mul v))
        exact D.equivalence.eqv_trans (D.equivalence.add_congr (D.equivalence.mul_congr (D.equivalence.eqv_refl acc)
          (D.equivalence.eqv_symm hPow1)) (E.map_neg c))
          (D.equivalence.eqv_symm (D.arithmetic.sub_eq_add_neg _ _))
    | succ k ih =>
        intro acc
        change D.eqv ((List.replicate k 0 ++ [-c]).foldl _ (D.add (D.mul acc v) (E.map 0))) _
        have hZ : D.eqv (D.add (D.mul acc v) (E.map 0)) (D.mul acc v) :=
          D.equivalence.eqv_trans (D.equivalence.add_congr (D.equivalence.eqv_refl _) E.map_zero)
            (ringEval_add_zero D.toRingEval _)
        have hPow : D.eqv (D.mul (D.mul acc v) (D.pow v (k + 1))) (D.mul acc (D.pow v (k + 2))) :=
          D.equivalence.eqv_trans (D.arithmetic.mul_assoc acc v _)
            (D.equivalence.mul_congr (D.equivalence.eqv_refl acc) (D.equivalence.eqv_trans (D.arithmetic.mul_comm v _)
              (D.equivalence.eqv_symm (D.arithmetic.pow_succ v (k + 1)))))
        exact D.equivalence.eqv_trans (evalPolyInV_foldl_congr E v _ hZ)
          (D.equivalence.eqv_trans (ih (D.mul acc v)) (D.equivalence.sub_congr hPow (D.equivalence.eqv_refl _)))
  unfold evalPolyInV monicBinomial
  change D.eqv ((List.replicate (n - 1) 0 ++ [-c]).foldl _ (D.add (D.mul (D.ofGaussian 0) v) (E.map 1))) _
  have hHead : D.eqv (D.add (D.mul (D.ofGaussian 0) v) (E.map 1)) (D.ofGaussian 1) :=
    D.equivalence.eqv_trans (D.equivalence.add_congr (ringEval_zero_mul D.toRingEval v) E.map_one)
      (D.arithmetic.zero_add _)
  have hSub : n - 1 + 1 = n := by omega0
  have hStep := D.equivalence.eqv_trans (evalPolyInV_foldl_congr E v _ hHead) (hRep (n - 1) (D.ofGaussian 1))
  rw [hSub] at hStep
  exact D.equivalence.eqv_trans hStep (D.equivalence.sub_congr (D.arithmetic.one_mul _) (D.equivalence.eqv_refl _))

set_option genInjectivity false in
/-- One monogenic radical extension of an `EmbeddedRatField D` along a root `v ∈ V`. -/
private structure ExtendedRatField {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D) (v : V) where
  ext : EmbeddedRatField D
  incl : AlgHom E.field.toFinAlgebra ext.field.toFinAlgebra
  gen : AlgElem ext.field.toFinAlgebra
  map_incl : ∀ x, D.eqv (ext.map (incl.toFun x)) (E.map x)
  map_gen : D.eqv (ext.map gen) v

/-- Extend an `EmbeddedRatField D` across a prime-degree monogenic radical step `m | X^p - r`
by mapping the new generator `toTowerElem (monogenicGen m)` to a root `v ∈ V` of `m` under `E.map`. -/
private def extendEmbeddedRatField {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D)
    (p : Nat) (hp : Purelib.NumberTheory.Prime p)
    (r : AlgElem E.field.toFinAlgebra) (hrNz : r ≠ 0)
    (m : DensePolynomial (AlgElem E.field.toFinAlgebra))
    (hmNz : m.isZero = false) (hmDeg : 1 ≤ m.natDegree) (hmIrred : PolyIrreducible m)
    (hDvd : ∃ q : DensePolynomial (AlgElem E.field.toFinAlgebra),
      ∀ x : AlgElem E.field.toFinAlgebra, (monicBinomial p r).eval x = m.eval x * q.eval x)
    (v : V) (hvRoot : D.isZero (evalPolyInV E m v)) :
    ExtendedRatField E v :=
  let hF := charZero_finFieldExt charZero_rational E.field
  let M := monogenicFieldExt hF m hmNz hmDeg hmIrred
  let L := towerFieldExt E.field M
  let T' : FieldRadicalTower charZero_rational (E.height + 1) (m.natDegree * E.dim) L :=
    .snoc E.tower p hp r hrNz m hmNz hmDeg hmIrred hDvd
  let map' (x : AlgElem L.toFinAlgebra) : V := evalPolyInV E (polyOfVec (fromTowerElem x).val) v
  have hMCount : m.degreeCount = m.natDegree + 1 :=
    (DensePolynomial.natDegree_add_one_eq_degreeCount hmNz).symm
  have hRem : ∀ q : DensePolynomial (AlgElem E.field.toFinAlgebra),
      D.eqv (evalPolyInV E (polyOfVec (vecOfPoly m.natDegree (DensePolynomial.divMod q m).remainder)) v)
            (evalPolyInV E q v) := fun q => by
    have hRemDeg : (DensePolynomial.divMod q m).remainder.degreeCount ≤ m.natDegree := by
      have hLt := DensePolynomial.divMod_remainder_degreeCount_lt q m hmNz
      rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
    have h1 := evalPolyInV_eval_congr E (eval_polyOfVec_vecOfPoly m.natDegree _ hRemDeg) v
    have hDivEq : ∀ t, ((DensePolynomial.divMod q m).remainder +
        m * (DensePolynomial.divMod q m).quotient).eval t = q.eval t := fun t => by
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
      exact DensePolynomial.divMod_eval_equation q m t
    have h2 : D.eqv (evalPolyInV E ((DensePolynomial.divMod q m).remainder +
          m * (DensePolynomial.divMod q m).quotient) v)
        (evalPolyInV E (DensePolynomial.divMod q m).remainder v) :=
      D.equivalence.eqv_trans (evalPolyInV_add E (DensePolynomial.divMod q m).remainder
          (m * (DensePolynomial.divMod q m).quotient) v)
        (D.equivalence.eqv_trans (D.equivalence.add_congr (D.equivalence.eqv_refl _)
          (D.equivalence.eqv_trans (evalPolyInV_mul E m (DensePolynomial.divMod q m).quotient v)
            (D.equivalence.eqv_trans (D.equivalence.mul_congr ((D.equivalence.isZero_iff _).mp hvRoot)
              (D.equivalence.eqv_refl _))
              (ringEval_zero_mul D.toRingEval _))))
          (ringEval_add_zero D.toRingEval _))
    exact D.equivalence.eqv_trans h1 (D.equivalence.eqv_trans (D.equivalence.eqv_symm h2)
      (evalPolyInV_eval_congr E hDivEq v))
  have hFromAdd : ∀ x y : AlgElem L.toFinAlgebra, fromTowerElem (x + y) = fromTowerElem x + fromTowerElem y := by
    intro x y
    rw [← toTowerElem_fromTowerElem x, ← toTowerElem_fromTowerElem y, ← toTowerElem_add,
      fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]
  have hFromMul : ∀ x y : AlgElem L.toFinAlgebra, fromTowerElem (x * y) = fromTowerElem x * fromTowerElem y := by
    intro x y
    rw [← toTowerElem_fromTowerElem x, ← toTowerElem_fromTowerElem y, ← toTowerElem_mul,
      fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]
  have hFromNeg : ∀ x : AlgElem L.toFinAlgebra, fromTowerElem (-x) = -(fromTowerElem x) := by
    intro x
    have hZ : fromTowerElem (-x) + fromTowerElem x = 0 := by
      rw [← hFromAdd, neg_add_cancel]; rw [← toTowerElem_zero, fromTowerElem_toTowerElem]
    calc fromTowerElem (-x) = (fromTowerElem (-x) + fromTowerElem x) + -(fromTowerElem x) := by ring1
      _ = 0 + -(fromTowerElem x) := by rw [hZ]
      _ = -(fromTowerElem x) := zero_add _
  have hMap0 : D.eqv (map' 0) (D.ofGaussian 0) := by
    have h0 : ∀ t, (polyOfVec (fromTowerElem (0 : AlgElem L.toFinAlgebra)).val).eval t =
        (DensePolynomial.constant (0 : AlgElem E.field.toFinAlgebra)).eval t := fun t => by
      rw [DensePolynomial.eval_constant]
      have hF0 : fromTowerElem (0 : AlgElem L.toFinAlgebra) = (0 : AlgElem M.toFinAlgebra) := by
        rw [← toTowerElem_zero, fromTowerElem_toTowerElem]
      rw [hF0]; unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      have hSum0 : ∀ n : Nat, sumFin (fun _ : Fin n => (0 : AlgElem E.field.toFinAlgebra)) = 0 := by
        intro n; induction n with | zero => rfl | succ n ihn => rw [sumFin_succ, ihn, zero_add]
      have hEach : ∀ i : Fin m.natDegree, (0 : AlgElem M.toFinAlgebra).val i * t ^ i.val = 0 := fun i => by
        rw [AlgElem.zero_val, vecZero_apply, zero_mul]
      rw [sumFin_congr hEach, hSum0]
    exact D.equivalence.eqv_trans (evalPolyInV_eval_congr E h0 v) (D.equivalence.eqv_trans
      (evalPolyInV_constant E 0 v) E.map_zero)
  have hMap1 : D.eqv (map' 1) (D.ofGaussian 1) := by
    have h1 : ∀ t, (polyOfVec (fromTowerElem (1 : AlgElem L.toFinAlgebra)).val).eval t =
        (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).eval t := fun t => by
      rw [DensePolynomial.eval_constant]
      have hF1 : fromTowerElem (1 : AlgElem L.toFinAlgebra) = (1 : AlgElem M.toFinAlgebra) := by
        rw [← toTowerElem_one, fromTowerElem_toTowerElem]
      rw [hF1]; change (polyOfVec M.one).eval t = 1
      rw [monogenicFieldExt_one]; unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      have hEach : ∀ i : Fin m.natDegree, (unitVec ⟨0, hmDeg⟩) i * t ^ i.val =
          if i = ⟨0, hmDeg⟩ then (1 : AlgElem E.field.toFinAlgebra) else 0 := fun i => by
        rw [unitVec_apply]
        by_cases hi : i = ⟨0, hmDeg⟩
        · subst hi; rw [ite_eq_left rfl]; change (1 : AlgElem E.field.toFinAlgebra) * t ^ 0 = 1
          rw [pow_zero, mul_one]
        · rw [ite_eq_right hi, zero_mul]
      rw [sumFin_congr hEach, sumFin_ite_eq ⟨0, hmDeg⟩]
    exact D.equivalence.eqv_trans (evalPolyInV_eval_congr E h1 v) (D.equivalence.eqv_trans
      (evalPolyInV_constant E 1 v) E.map_one)
  have hMapAdd : ∀ x y : AlgElem L.toFinAlgebra, D.eqv (map' (x + y)) (D.add (map' x) (map' y)) := fun x y => by
    have hAdd : ∀ t, (polyOfVec (fromTowerElem (x + y)).val).eval t =
        (polyOfVec (fromTowerElem x).val + polyOfVec (fromTowerElem y).val).eval t := fun t => by
      rw [hFromAdd x y, DensePolynomial.eval_add]
      unfold polyOfVec
      rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
      apply sumFin_congr; intro i; rw [AlgElem.add_val, vecAdd_apply]; ring1
    exact D.equivalence.eqv_trans (evalPolyInV_eval_congr E hAdd v) (evalPolyInV_add E _ _ v)
  have hMapNeg : ∀ x : AlgElem L.toFinAlgebra, D.eqv (map' (-x)) (D.neg (map' x)) := fun x => by
    have hNeg : ∀ t, (polyOfVec (fromTowerElem (-x)).val).eval t =
        (DensePolynomial.scale (-1) (polyOfVec (fromTowerElem x).val)).eval t := fun t => by
      rw [hFromNeg x, DensePolynomial.eval_scale]
      unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs]
      have hSumMul : ∀ {n : Nat} (c : AlgElem E.field.toFinAlgebra) (f : Fin n → AlgElem E.field.toFinAlgebra),
          c * sumFin f = sumFin fun i => c * f i := by
        intro n c; induction n with
        | zero => intro _; exact mul_zero c
        | succ n ihn => intro f; rw [sumFin_succ, sumFin_succ, mul_add, ihn]
      rw [hSumMul]; apply sumFin_congr; intro i
      rw [AlgElem.neg_val, vecNeg_apply]; ring1
    have hSc := D.equivalence.eqv_trans (evalPolyInV_eval_congr E hNeg v) (evalPolyInV_scale E (-1) _ v)
    have hN1 : D.eqv (E.map (-1)) (D.neg (D.ofGaussian 1)) := D.equivalence.eqv_trans (E.map_neg 1)
      (D.equivalence.neg_congr E.map_one)
    exact D.equivalence.eqv_trans hSc
      (D.equivalence.eqv_trans (D.equivalence.mul_congr hN1 (D.equivalence.eqv_refl _))
        (D.equivalence.eqv_trans (D.arithmetic.mul_comm _ _)
          (D.equivalence.eqv_trans (ringEval_mul_neg D.toRingEval _ _)
            (D.equivalence.neg_congr (ringEval_mul_one D.toRingEval _)))))
  have hMapMul : ∀ x y : AlgElem L.toFinAlgebra, D.eqv (map' (x * y)) (D.mul (map' x) (map' y)) := fun x y => by
    dsimp only [map']
    rw [hFromMul x y, AlgElem.mul_val, monogenicFieldExt_mul]
    exact D.equivalence.eqv_trans (hRem _) (evalPolyInV_mul E _ _ v)
  have hMapIncl : ∀ c : AlgElem E.field.toFinAlgebra,
      D.eqv (map' ((towerIncl E.field M).toFun c)) (E.map c) := fun c => by
    dsimp only [map']
    rw [towerIncl_apply, fromTowerElem_toTowerElem]
    have hC : ∀ t, (polyOfVec (AlgElem.scalar (A := M.toFinAlgebra) c).val).eval t =
        (DensePolynomial.constant c).eval t := fun t => by
      rw [DensePolynomial.eval_constant]
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      have hEach : ∀ i : Fin m.natDegree, (AlgElem.scalar (A := M.toFinAlgebra) c).val i * t ^ i.val =
          if i = ⟨0, hmDeg⟩ then c else 0 := fun i => by
        change (vecSmul c M.one) i * t ^ i.val = _
        rw [vecSmul_apply, monogenicFieldExt_one, unitVec_apply]
        by_cases hi : i = ⟨0, hmDeg⟩
        · subst hi; rw [ite_eq_left rfl, mul_one]; change c * t ^ 0 = c; rw [pow_zero, mul_one]
        · rw [ite_eq_right hi, mul_zero, zero_mul, ite_eq_right hi]
      rw [sumFin_congr hEach, sumFin_ite_eq ⟨0, hmDeg⟩]
    exact D.equivalence.eqv_trans (evalPolyInV_eval_congr E hC v) (evalPolyInV_constant E c v)
  have hMapScalar : ∀ q : Rational, D.eqv (map' (AlgElem.scalar q)) (D.ofGaussian ⟨q, 0⟩) := fun q => by
    have hEq : (AlgElem.scalar (A := L.toFinAlgebra) q) = (towerIncl E.field M).toFun (AlgElem.scalar q) :=
      ((towerIncl E.field M).map_scalar q).symm
    rw [hEq]
    exact D.equivalence.eqv_trans (hMapIncl (AlgElem.scalar q)) (E.map_scalar q)
  have hMapGen : D.eqv (map' (toTowerElem (monogenicGen hF m hmNz hmDeg hmIrred))) v := by
    let α := monogenicGen hF m hmNz hmDeg hmIrred
    dsimp only [map']; rw [fromTowerElem_toTowerElem]
    let pPoly := polyOfVec α.val
    let pX : DensePolynomial (AlgElem E.field.toFinAlgebra) := monicBinomial 1 (0 : AlgElem E.field.toFinAlgebra)
    have hDiffRoot : evalPolyAlg (pPoly - pX) α = 0 := by
      rw [evalPolyAlg_sub, monogenic_eq_evalPolyAlg hF m hmNz hmDeg hmIrred α,
        evalPolyAlg_monicBinomial (Nat.le_refl 1), AlgElem.scalar_zero, pow_one]
      ring1
    let rem := (DensePolynomial.divMod (pPoly - pX) m).remainder
    let q := (DensePolynomial.divMod (pPoly - pX) m).quotient
    have hRemDeg : rem.degreeCount ≤ m.natDegree := by
      have hLt := DensePolynomial.divMod_remainder_degreeCount_lt (pPoly - pX) m hmNz
      rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
    have hRem0 : ∀ t : AlgElem E.field.toFinAlgebra, rem.eval t = 0 := by
      have hRemEval : evalPolyAlg rem α = 0 := by
        have hNormEq := charZero_normalize_eq_of_eval_eq hF (p := rem + m * q) (q := pPoly - pX) fun t => by
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
          exact DensePolynomial.divMod_eval_equation (pPoly - pX) m t
        have hEq : evalPolyAlg (rem + m * q) α = evalPolyAlg (pPoly - pX) α := by
          rw [← evalPolyAlg_normalize, ← evalPolyAlg_normalize (pPoly - pX), hNormEq]
        rw [evalPolyAlg_add, evalPolyAlg_mul, evalPolyAlg_monogenicGen hF m hmNz hmDeg hmIrred,
          zero_mul, add_zero, hDiffRoot] at hEq
        exact hEq
      have hVec0 : (⟨vecOfPoly m.natDegree rem⟩ : AlgElem M.toFinAlgebra) = 0 := by
        rw [← monogenic_eq_evalPolyAlg hF m hmNz hmDeg hmIrred ⟨vecOfPoly m.natDegree rem⟩]
        have hNormCon := charZero_normalize_eq_of_eval_eq hF
          (p := polyOfVec (vecOfPoly m.natDegree rem)) (q := rem)
          (eval_polyOfVec_vecOfPoly m.natDegree rem hRemDeg)
        rw [← evalPolyAlg_normalize, hNormCon, evalPolyAlg_normalize, hRemEval]
      intro t
      rw [← eval_polyOfVec_vecOfPoly m.natDegree rem hRemDeg t]
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      have hZSum : ∀ {n : Nat} (f : Fin n → AlgElem E.field.toFinAlgebra), (∀ i, f i = 0) → sumFin f = 0 := by
        intro n
        induction n with
        | zero => intro _ _; rfl
        | succ n ihn => intro f hf; rw [sumFin_succ, hf 0, ihn (fun i => f i.succ) (fun i => hf i.succ), add_zero]
      apply hZSum; intro i
      have hi0 : (vecOfPoly m.natDegree rem) i = 0 := by
        have h := congrArg (fun z : AlgElem M.toFinAlgebra => z.val i) hVec0
        rw [AlgElem.zero_val, vecZero_apply] at h; exact h
      rw [hi0, zero_mul]
    have hPPolyEq : ∀ t : AlgElem E.field.toFinAlgebra, pPoly.eval t = (pX + m * q).eval t := fun t => by
      have hDiv := DensePolynomial.divMod_eval_equation (pPoly - pX) m t
      rw [hRem0 t, zero_add, DensePolynomial.eval_sub] at hDiv
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
      calc pPoly.eval t = (pPoly.eval t - pX.eval t) + pX.eval t := by ring1
        _ = m.eval t * q.eval t + pX.eval t := by rw [← hDiv]
        _ = pX.eval t + m.eval t * q.eval t := by ring1
    have hEvalX : D.eqv (evalPolyInV E pX v) v := by
      have h1 := evalPolyInV_monicBinomial E (Nat.le_refl 1) (0 : AlgElem E.field.toFinAlgebra) v
      have hPow1 : D.eqv (D.pow v 1) v :=
        D.equivalence.eqv_trans (D.arithmetic.pow_succ v 0) (D.equivalence.eqv_trans (D.equivalence.mul_congr
          (D.arithmetic.pow_zero v) (D.equivalence.eqv_refl v)) (D.arithmetic.one_mul v))
      have hSub0 : D.eqv (D.sub v (D.ofGaussian 0)) v :=
        D.equivalence.eqv_trans (D.arithmetic.sub_eq_add_neg v (D.ofGaussian 0))
          (D.equivalence.eqv_trans (D.equivalence.add_congr (D.equivalence.eqv_refl v) (D.equivalence.eqv_symm
            (D.embedding.ofGaussian_neg 0)))
            (ringEval_add_zero D.toRingEval v))
      exact D.equivalence.eqv_trans h1 (D.equivalence.eqv_trans (D.equivalence.sub_congr hPow1 E.map_zero) hSub0)
    have hStep := D.equivalence.eqv_trans (evalPolyInV_eval_congr E hPPolyEq v) (evalPolyInV_add E pX (m * q) v)
    have hMq0 : D.eqv (evalPolyInV E (m * q) v) (D.ofGaussian 0) :=
      D.equivalence.eqv_trans (evalPolyInV_mul E m q v)
        (D.equivalence.eqv_trans (D.equivalence.mul_congr ((D.equivalence.isZero_iff _).mp hvRoot)
          (D.equivalence.eqv_refl _))
          (ringEval_zero_mul D.toRingEval _))
    exact D.equivalence.eqv_trans hStep (D.equivalence.eqv_trans (D.equivalence.add_congr hEvalX hMq0)
      (ringEval_add_zero D.toRingEval v))
  { ext :=
      { height := E.height + 1
        dim := m.natDegree * E.dim
        field := L
        tower := T'
        map := map'
        laws :=
          { map_zero := hMap0
            map_one := hMap1
            map_add := hMapAdd
            map_neg := hMapNeg
            map_mul := hMapMul
            map_scalar := hMapScalar } }
    incl := towerIncl E.field M
    gen := toTowerElem (monogenicGen hF m hmNz hmDeg hmIrred)
    map_incl := hMapIncl
    map_gen := hMapGen }

set_option genInjectivity false in
/-- An `EmbeddedRatField D` containing an explicit element `iElem` mapping to `i`. -/
private structure EmbeddedGaussianField {V : Type*} (D : RadicalEvalDomain V) where
  base : EmbeddedRatField D
  iElem : AlgElem base.field.toFinAlgebra
  map_iElem : D.eqv (base.map iElem) (D.ofGaussian ⟨0, 1⟩)

/-- Build the base `EmbeddedGaussianField D` for `ℚ(i)`. -/
private def baseEmbeddedGaussianField {V : Type*} (D : RadicalEvalDomain V) :
    EmbeddedGaussianField D :=
  let hQ := charZero_rational
  let B := baseFieldExt Rational (one_ne_zero_of_charZero hQ)
  have hBChar : CharZeroField (AlgElem B.toFinAlgebra) := charZero_finFieldExt hQ B
  let baseEmb : EmbeddedRatField D :=
    { height := 0
      dim := 1
      field := B
      tower := .nil
      map := fun x => D.ofGaussian ⟨x.val 0, 0⟩
      laws :=
        { map_zero := by
            change D.eqv (D.ofGaussian ⟨(vecZero 1) 0, 0⟩) (D.ofGaussian 0)
            rw [vecZero_apply]; exact D.equivalence.eqv_refl _
          map_one := by
            change D.eqv (D.ofGaussian ⟨B.one 0, 0⟩) (D.ofGaussian 1)
            have h1 : B.one 0 = 1 := by
              change (vectorOfFn fun _ : Fin 1 => (1 : Rational)) 0 = 1
              exact vectorOfFn_apply _ 0
            rw [h1]; exact D.equivalence.eqv_refl _
          map_add := fun x y => by
            have hEq : (⟨(x + y).val 0, 0⟩ : Canonical) = ⟨x.val 0, 0⟩ + ⟨y.val 0, 0⟩ := by
              apply Canonical.ext
              · change (vecAdd x.val y.val) 0 = x.val 0 + y.val 0; exact vecAdd_apply _ _ 0
              · change (0 : Rational) = 0 + 0; ring1
            rw [hEq]; exact D.embedding.ofGaussian_add _ _
          map_neg := fun x => by
            have hEq : (⟨(-x).val 0, 0⟩ : Canonical) = -⟨x.val 0, 0⟩ := by
              apply Canonical.ext
              · change (vecNeg x.val) 0 = -(x.val 0); exact vecNeg_apply _ 0
              · change (0 : Rational) = -0; ring1
            rw [hEq]; exact D.embedding.ofGaussian_neg _
          map_mul := fun x y => by
            have hEq : (⟨(x * y).val 0, 0⟩ : Canonical) = ⟨x.val 0, 0⟩ * ⟨y.val 0, 0⟩ := by
              apply Canonical.ext
              · change (vectorOfFn fun _ : Fin 1 => x.val 0 * y.val 0) 0 =
                  x.val 0 * y.val 0 - 0 * 0
                rw [vectorOfFn_apply]; ring1
              · change (0 : Rational) = x.val 0 * 0 + 0 * y.val 0; ring1
            rw [hEq]; exact D.embedding.ofGaussian_mul _ _
          map_scalar := fun q => by
            have hEq : (AlgElem.scalar (A := B.toFinAlgebra) q).val 0 = q := by
              change (vecSmul q B.one) 0 = q
              rw [vecSmul_apply]
              change q * (vectorOfFn fun _ : Fin 1 => (1 : Rational)) 0 = q
              rw [vectorOfFn_apply, mul_one]
            rw [hEq]; exact D.equivalence.eqv_refl _ } }
  have hNeg1Nz : (-1 : AlgElem B.toFinAlgebra) ≠ 0 := fun h0 =>
    one_ne_zero_of_charZero hBChar (by calc (1 : AlgElem B.toFinAlgebra) = -(-1) := by ring1
      _ = -0 := by rw [h0]
      _ = 0 := by ring1)
  let mI : DensePolynomial (AlgElem B.toFinAlgebra) := monicBinomial 2 (-1 : AlgElem B.toFinAlgebra)
  have hmIP := monicBinomial_props hBChar (by decide : 1 ≤ 2) (-1 : AlgElem B.toFinAlgebra)
  have hmIIrr : PolyIrreducible mI := by
    intro u v huNz hvNz hEq
    have hDegSum : u.natDegree + v.natDegree = 2 := by
      have hNorm := charZero_normalize_eq_of_eval_eq hBChar (q := u * v) fun t =>
        (hEq t).trans (DensePolynomial.eval_mul u v t).symm
      rw [← charZero_natDegree_mul huNz hvNz, ← DensePolynomial.natDegree_normalize (u * v),
        ← hNorm, DensePolynomial.natDegree_normalize, hmIP.2.1]
    by_cases hu0 : u.natDegree = 0
    · exact Or.inl hu0
    · by_cases hv0 : v.natDegree = 0
      · exact Or.inr hv0
      · exfalso
        have hu1 : u.natDegree = 1 := by omega0
        have hLen : u.normalize.coeffs.length = 2 := by
          have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount huNz
          unfold DensePolynomial.degreeCount at h1; omega0
        cases hCs : u.normalize.coeffs with
        | nil => rw [hCs] at hLen; cases hLen
        | cons a rest =>
            cases rest with
            | nil => rw [hCs] at hLen; cases hLen
            | cons b rest2 =>
                cases rest2 with
                | cons _ _ => rw [hCs] at hLen; cases hLen
                | nil =>
                    have haNz : a ≠ 0 := by
                      have hLc := DensePolynomial.leadingCoeff_ne_zero huNz
                      have hEqA : u.leadingCoeff = a := by unfold DensePolynomial.leadingCoeff; rw [hCs]; rfl
                      rw [← hEqA]; exact hLc
                    let root : AlgElem B.toFinAlgebra := -(b * a⁻¹)
                    have huRoot : u.eval root = 0 := by
                      rw [← DensePolynomial.eval_normalize]
                      change u.normalize.coeffs.foldl (fun acc c => acc * root + c) 0 = 0
                      rw [hCs]
                      change (0 * root + a) * (-(b * a⁻¹)) + b = 0
                      calc (0 * root + a) * (-(b * a⁻¹)) + b
                          = -(b * (a * a⁻¹)) + b := by ring1
                        _ = -(b * 1) + b := by rw [ExplicitField.mul_inv_cancel a haNz]
                        _ = 0 := by ring1
                    have hSq : root ^ 2 = -1 := by
                      have h0 := hEq root
                      rw [eval_monicBinomial (by decide : 1 ≤ 2), huRoot, zero_mul] at h0
                      calc root ^ 2 = (root ^ 2 - (-1)) + (-1) := by ring1
                        _ = 0 + (-1) := by rw [h0]
                        _ = -1 := zero_add _
                    let q : Rational := root.val 0
                    have hQ2 : q * q = -1 := by
                      have hC := congrArg (fun x : AlgElem B.toFinAlgebra => x.val 0) hSq
                      have hL : (root ^ 2).val 0 = q * q := by
                        rw [pow_two, AlgElem.mul_val]
                        change (vectorOfFn fun _ : Fin 1 => root.val 0 * root.val 0) 0 = q * q
                        rw [vectorOfFn_apply]
                      have hR : (-1 : AlgElem B.toFinAlgebra).val 0 = -1 := by
                        change (vecNeg B.one) 0 = -1
                        rw [vecNeg_apply]
                        change -((vectorOfFn fun _ : Fin 1 => (1 : Rational)) 0) = -1
                        rw [vectorOfFn_apply]
                      rw [hL, hR] at hC; exact hC
                    have hNonneg : (0 : Rational) ≤ q * q := by
                      cases Purelib.Data.Rat.Fraction.Order.Basic.le_total (0 : Rational) q with
                      | inl hPos => exact mul_nonneg_direct hPos hPos
                      | inr hNeg =>
                          have hN : (0 : Rational) ≤ -q := by
                            have h1 := add_le_add_direct hNeg (le_refl (-q))
                            have h2 : q + -q = 0 := by ring1
                            have h3 : (0 : Rational) + -q = -q := by ring1
                            rw [h2, h3] at h1; exact h1
                          have hM := mul_nonneg_direct hN hN
                          have hEqM : (-q) * (-q) = q * q := by ring1
                          rw [hEqM] at hM; exact hM
                    rw [hQ2] at hNonneg
                    exact (by decide +kernel : ¬ ((0 : Rational) ≤ -1)) hNonneg
  have hPrime2 : Purelib.NumberTheory.Prime 2 := by
    have hP := Purelib.NumberTheory.Prime.Factor.compute 2 (Nat.le_refl 2)
    have h2 := Purelib.NumberTheory.Prime.two_le hP.factorPrime
    have hLe : hP.factor ≤ 2 := Purelib.Data.Nat.Divisibility.le_of_dvd (by decide) hP.factorDivides
    have hEq : hP.factor = 2 := by omega0
    exact hEq ▸ hP.factorPrime
  have hIRoot : D.isZero (evalPolyInV baseEmb mI (D.ofGaussian ⟨0, 1⟩)) := by
    have h1 := evalPolyInV_monicBinomial baseEmb (by decide : 1 ≤ 2) (-1 : AlgElem B.toFinAlgebra) (D.ofGaussian ⟨0, 1⟩)
    have hSq : D.eqv (D.pow (D.ofGaussian ⟨0, 1⟩) 2) (D.ofGaussian (-1)) := by
      have hP1 := D.arithmetic.pow_succ (D.ofGaussian ⟨0, 1⟩) 1
      have hP0 := D.arithmetic.pow_succ (D.ofGaussian ⟨0, 1⟩) 0
      have hOne := D.equivalence.eqv_trans hP0 (D.equivalence.eqv_trans (D.equivalence.mul_congr
        (D.arithmetic.pow_zero _) (D.equivalence.eqv_refl _)) (D.arithmetic.one_mul _))
      have hM := D.equivalence.eqv_trans hP1 (D.equivalence.mul_congr hOne (D.equivalence.eqv_refl _))
      have hI2 : (⟨0, 1⟩ : Canonical) * ⟨0, 1⟩ = -1 := by decide +kernel
      exact D.equivalence.eqv_trans hM (D.equivalence.eqv_symm (hI2 ▸ D.embedding.ofGaussian_mul ⟨0, 1⟩ ⟨0, 1⟩))
    have hMapNeg1 : D.eqv (baseEmb.map (-1)) (D.ofGaussian (-1)) :=
      D.equivalence.eqv_trans (baseEmb.map_neg 1) (D.equivalence.eqv_trans (D.equivalence.neg_congr baseEmb.map_one)
        (D.equivalence.eqv_symm (D.embedding.ofGaussian_neg 1)))
    exact (D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans h1
      (D.equivalence.eqv_trans (D.equivalence.sub_congr hSq hMapNeg1) (ringEval_sub_self D.toRingEval _)))
  let ext := extendEmbeddedRatField baseEmb 2 hPrime2 (-1) hNeg1Nz mI hmIP.1 (by rw [hmIP.2.1]; decide) hmIIrr
    ⟨DensePolynomial.constant 1, fun x => by rw [DensePolynomial.eval_constant, mul_one]⟩
    (D.ofGaussian ⟨0, 1⟩) hIRoot
  { base := ext.ext
    iElem := ext.gen
    map_iElem := ext.map_gen }

/-- Evaluate any `RatExpr` inside `E : EmbeddedGaussianField D` matching its guarded `EvalIn` value in `V`. -/
private theorem evalRatExprInField {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedGaussianField D) {arity : Nat}
    {envV : Fin arity → V} {envF : Fin arity → AlgElem E.base.field.toFinAlgebra}
    (hEnv : ∀ i : Fin arity, D.eqv (E.base.map (envF i)) (envV i))
    {e : RatExpr arity} {v : V} (hEval : e.EvalIn D.toEvalStructure envV v) :
    ∃ x : AlgElem E.base.field.toFinAlgebra, D.eqv (E.base.map x) v := by
  induction hEval with
  | const c val h =>
      let g : AlgElem E.base.field.toFinAlgebra := AlgElem.scalar c.re + AlgElem.scalar c.im * E.iElem
      have hSplit : c = (⟨c.re, 0⟩ : Canonical) + (⟨c.im, 0⟩ : Canonical) * (⟨0, 1⟩ : Canonical) := by
        cases c with
        | mk re im =>
            apply Canonical.ext
            · change re = re + (im * 0 - 0 * 1); ring1
            · change im = 0 + (im * 1 + 0 * 0); ring1
      have hMapG : D.eqv (E.base.map g) (D.ofGaussian c) := by
        dsimp only [g]
        have h1 := D.equivalence.eqv_trans (E.base.map_add _ _)
          (D.equivalence.add_congr (E.base.map_scalar c.re)
            (D.equivalence.eqv_trans (E.base.map_mul _ _) (D.equivalence.mul_congr
              (E.base.map_scalar c.im) E.map_iElem)))
        have h2 := D.equivalence.eqv_trans h1
          (D.equivalence.eqv_trans (D.equivalence.add_congr (D.equivalence.eqv_refl _) (D.equivalence.eqv_symm
            (D.embedding.ofGaussian_mul _ _)))
            (D.equivalence.eqv_symm (D.embedding.ofGaussian_add _ _)))
        exact D.equivalence.eqv_trans h2 (by rw [← hSplit]; exact D.equivalence.eqv_refl _)
      exact ⟨g, D.equivalence.eqv_trans hMapG (D.equivalence.eqv_symm h)⟩
  | var i val h => exact ⟨envF i, D.equivalence.eqv_trans (hEnv i) (D.equivalence.eqv_symm h)⟩
  | add _ _ h ihl ihr =>
      obtain ⟨xl, hxl⟩ := ihl
      obtain ⟨xr, hxr⟩ := ihr
      exact ⟨xl + xr, D.equivalence.eqv_trans (E.base.map_add xl xr)
        (D.equivalence.eqv_trans (D.equivalence.add_congr hxl hxr) (D.equivalence.eqv_symm h))⟩
  | neg _ h ih =>
      obtain ⟨xe, hxe⟩ := ih
      exact ⟨-xe, D.equivalence.eqv_trans (E.base.map_neg xe) (D.equivalence.eqv_trans (D.equivalence.neg_congr hxe)
        (D.equivalence.eqv_symm h))⟩
  | sub _ _ h ihl ihr =>
      obtain ⟨xl, hxl⟩ := ihl
      obtain ⟨xr, hxr⟩ := ihr
      exact ⟨xl - xr, D.equivalence.eqv_trans (embedded_map_sub E.base xl xr)
        (D.equivalence.eqv_trans (D.equivalence.sub_congr hxl hxr) (D.equivalence.eqv_symm h))⟩
  | mul _ _ h ihl ihr =>
      obtain ⟨xl, hxl⟩ := ihl
      obtain ⟨xr, hxr⟩ := ihr
      exact ⟨xl * xr, D.equivalence.eqv_trans (E.base.map_mul xl xr)
        (D.equivalence.eqv_trans (D.equivalence.mul_congr hxl hxr) (D.equivalence.eqv_symm h))⟩
  | @div _ _ vn vd v _ _ hdenNz h ihn ihd =>
      obtain ⟨xn, hxn⟩ := ihn
      obtain ⟨xd, hxd⟩ := ihd
      have hxdNz : xd ≠ 0 := fun h0 =>
        hdenNz ((D.equivalence.isZero_iff vd).mpr (D.equivalence.eqv_trans (D.equivalence.eqv_symm hxd)
          (h0 ▸ E.base.map_zero)))
      refine ⟨xn * xd⁻¹, ?_⟩
      -- Prove `D.eqv (E.base.map (xn * xd⁻¹)) v` via `D.embedding.zero_of_mul_zero_of_ne_zero` on `vd`!
      have hMulEq : D.eqv (D.mul (E.base.map (xn * xd⁻¹)) vd) (D.mul v vd) := by
        have h1 := D.equivalence.eqv_trans (D.equivalence.mul_congr (D.equivalence.eqv_refl (E.base.map (xn * xd⁻¹)))
          (D.equivalence.eqv_symm hxd))
          (D.equivalence.eqv_symm (E.base.map_mul (xn * xd⁻¹) xd))
        have hCancel : xn * xd⁻¹ * xd = xn := by
          rw [mul_assoc, mul_comm xd⁻¹ xd, ExplicitField.mul_inv_cancel xd hxdNz, mul_one]
        rw [hCancel] at h1
        exact D.equivalence.eqv_trans h1 (D.equivalence.eqv_trans hxn (D.equivalence.eqv_symm h))
      have hDiffMul : D.isZero (D.mul vd (D.sub (E.base.map (xn * xd⁻¹)) v)) := by
        have hSub : D.eqv (D.mul vd (D.sub (E.base.map (xn * xd⁻¹)) v))
            (D.sub (D.mul (E.base.map (xn * xd⁻¹)) vd) (D.mul v vd)) := by
          have h1 := D.equivalence.eqv_trans (D.equivalence.mul_congr (D.equivalence.eqv_refl vd)
            (D.arithmetic.sub_eq_add_neg (E.base.map (xn * xd⁻¹)) v))
            (D.arithmetic.left_distrib vd (E.base.map (xn * xd⁻¹)) (D.neg v))
          have h2 := D.equivalence.eqv_trans h1 (D.equivalence.add_congr (D.arithmetic.mul_comm vd (E.base.map
            (xn * xd⁻¹)))
            (D.equivalence.eqv_trans (ringEval_mul_neg D.toRingEval vd v) (D.equivalence.neg_congr
              (D.arithmetic.mul_comm vd v))))
          exact D.equivalence.eqv_trans h2 (D.equivalence.eqv_symm (D.arithmetic.sub_eq_add_neg (D.mul (E.base.map
            (xn * xd⁻¹)) vd) (D.mul v vd)))
        exact (D.equivalence.isZero_iff _).mpr
          (D.equivalence.eqv_trans hSub ((D.equivalence.isZero_iff _).mp
            (ringEval_sub_isZero_of_eqv D.toRingEval hMulEq)))
      exact ringEval_eqv_of_sub_isZero D.toRingEval (D.embedding.zero_of_mul_zero_of_ne_zero hdenNz hDiffMul)

/-- Pointwise derivative of a monic binomial `X^n - c` over a characteristic-zero explicit field. -/
private theorem eval_derivative_monicBinomial {F : Type*} [ExplicitField F] [DecidableEq F]
    (hF : CharZeroField F) {n : Nat} (hn : 1 ≤ n) (c t : F) :
    (derivative (monicBinomial n c)).eval t = (n : F) * t ^ (n - 1) := by
  have hX : ∀ s : F, (monicBinomial 1 (0 : F)).eval s = (⟨[1, 0]⟩ : DensePolynomial F).eval s := fun s => by
    rw [eval_monicBinomial (Nat.le_refl 1), pow_one]
    change s - 0 = (0 * s + 1) * s + 0; ring1
  have hD1 : ∀ s : F, (derivative (monicBinomial 1 (0 : F))).eval s = 1 := fun s => by
    have hNorm := charZero_normalize_eq_of_eval_eq hF hX
    have hDEq : (derivative (monicBinomial 1 (0 : F))).eval s =
        (derivative (⟨[1, 0]⟩ : DensePolynomial F)).eval s := by
      rw [← DensePolynomial.eval_normalize (derivative _), ← derivative_normalize, hNorm,
        derivative_normalize, DensePolynomial.eval_normalize]
    rw [hDEq]
    change (DensePolynomial.shift 1 (DensePolynomial.shift 1 (0 : DensePolynomial F) + 0) +
      (DensePolynomial.shift 1 (0 : DensePolynomial F) + DensePolynomial.constant 1)).eval s = 1
    rw [DensePolynomial.eval_add, DensePolynomial.eval_add,
      DensePolynomial.shift_zero, DensePolynomial.eval_shift,
      DensePolynomial.eval_add, DensePolynomial.eval_zero, DensePolynomial.eval_constant]
    ring1
  have hDerPow : ∀ k : Nat, ∀ s : F,
      (derivative (monicBinomial (k + 1) (0 : F))).eval s = ((k + 1 : Nat) : F) * s ^ k := by
    intro k
    induction k with
    | zero =>
        intro s
        rw [hD1 s, Nat.cast_one, pow_zero, mul_one]
    | succ k ihk =>
        intro s
        have hMulEq : ∀ u : F,
            (monicBinomial (k + 2) (0 : F)).eval u =
              (monicBinomial 1 (0 : F) * monicBinomial (k + 1) (0 : F)).eval u := fun u => by
          rw [eval_monicBinomial (by omega0), DensePolynomial.eval_mul,
            eval_monicBinomial (Nat.le_refl 1), eval_monicBinomial (by omega0),
            pow_one, pow_succ]; ring1
        have hNorm := charZero_normalize_eq_of_eval_eq hF hMulEq
        have hDerEq : (derivative (monicBinomial (k + 2) (0 : F))).eval s =
            (derivative (monicBinomial 1 (0 : F) * monicBinomial (k + 1) (0 : F))).eval s := by
          rw [← DensePolynomial.eval_normalize (derivative _), ← derivative_normalize, hNorm,
            derivative_normalize, DensePolynomial.eval_normalize]
        rw [hDerEq, eval_derivative_mul, ihk s, hD1 s,
          eval_monicBinomial (Nat.le_refl 1), eval_monicBinomial (by omega0),
          pow_one, Nat.cast_succ (k + 1), Nat.cast_succ k, pow_succ]
        ring1
  have hSubC : ∀ u : F,
      (monicBinomial n c).eval u = (monicBinomial n (0 : F) + DensePolynomial.constant (-c)).eval u := fun u => by
    rw [eval_monicBinomial hn, DensePolynomial.eval_add, eval_monicBinomial hn,
      DensePolynomial.eval_constant]; ring1
  have hNormC := charZero_normalize_eq_of_eval_eq hF hSubC
  have hDEq : (derivative (monicBinomial n c)).eval t =
      (derivative (monicBinomial n (0 : F) + DensePolynomial.constant (-c))).eval t := by
    rw [← DensePolynomial.eval_normalize (derivative _), ← derivative_normalize, hNormC,
      derivative_normalize, DensePolynomial.eval_normalize]
  rw [hDEq, eval_derivative_add]
  have hDC : (derivative (DensePolynomial.constant (-c))).eval t = 0 := rfl
  rw [hDC, add_zero]
  have hSub : n - 1 + 1 = n := by omega0
  have hDP := hDerPow (n - 1) t
  rw [hSub] at hDP; exact hDP

/-- Select an irreducible factor `m` from a squarefree factorization of `X^p - β` vanishing at `v ∈ V`
using `D.coprime_mul_zero` and Bezout identities over `E.field`. -/
private theorem selectCoprimeFactorInV {V : Type*} {D : RadicalEvalDomain V}
    (E : EmbeddedRatField D)
    {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    {β : AlgElem E.field.toFinAlgebra} (hBetaNz : β ≠ 0)
    (v : V) (hvPow : D.eqv (D.pow v p) (E.map β)) :
    ∃ (m : DensePolynomial (AlgElem E.field.toFinAlgebra)),
      m.isZero = false ∧ 1 ≤ m.natDegree ∧ PolyIrreducible m ∧
      (∃ q : DensePolynomial (AlgElem E.field.toFinAlgebra),
        ∀ x : AlgElem E.field.toFinAlgebra, (monicBinomial p β).eval x = m.eval x * q.eval x) ∧
      D.isZero (evalPolyInV E m v) := by
  have hF := charZero_finFieldExt charZero_rational E.field
  have hp2 : 2 ≤ p := Purelib.NumberTheory.Prime.two_le hp
  have hp1 : 1 ≤ p := by omega0
  let bin : DensePolynomial (AlgElem E.field.toFinAlgebra) := monicBinomial p β
  have hBinP := monicBinomial_props hF hp1 β
  -- First show `bin = X^p - β` is squarefree: `X * derivative(X^p - β) - p * (X^p - β) = p * β ≠ 0`!
  have hBinSq : (gcd bin (derivative bin)).natDegree = 0 := by
    have hDerBin : ∀ t : AlgElem E.field.toFinAlgebra,
        (derivative bin).eval t = (p : AlgElem E.field.toFinAlgebra) * t ^ (p - 1) :=
      eval_derivative_monicBinomial hF hp1 β
    -- Bezout: `(-pβ)⁻¹ * (p * bin - X * derivative bin) = 1`!
    have hpNz : (p : AlgElem E.field.toFinAlgebra) ≠ 0 := hF p (by omega0)
    have hPbNz : (p : AlgElem E.field.toFinAlgebra) * β ≠ 0 := fun h0 =>
      (if h1 : (p : AlgElem E.field.toFinAlgebra) = 0 then hpNz h1
       else hBetaNz (by
         calc β = ((p : AlgElem E.field.toFinAlgebra)⁻¹ * (p : AlgElem E.field.toFinAlgebra)) * β := by
               rw [mul_comm _ (p : AlgElem E.field.toFinAlgebra), ExplicitField.mul_inv_cancel _ h1, one_mul]
           _ = (p : AlgElem E.field.toFinAlgebra)⁻¹ * ((p : AlgElem E.field.toFinAlgebra) * β) := by ring1
           _ = 0 := by rw [h0, mul_zero]))
    let cInv := ((p : AlgElem E.field.toFinAlgebra) * β)⁻¹
    let g := gcd bin (derivative bin)
    have hOne : ∀ t : AlgElem E.field.toFinAlgebra,
        (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).eval t =
          (g * (DensePolynomial.scale (-cInv * (p : AlgElem E.field.toFinAlgebra)) (leftFactor bin (derivative bin)) +
            DensePolynomial.scale cInv (monicBinomial 1 0 * rightFactor bin (derivative bin)))).eval t := fun t => by
      have hL := leftFactor_eval_identity bin (derivative bin) t
      have hR := rightFactor_eval_identity bin (derivative bin) t
      have hPB : -((p : AlgElem E.field.toFinAlgebra) * bin.eval t) + t * (derivative bin).eval t =
          (p : AlgElem E.field.toFinAlgebra) * β := by
        rw [eval_monicBinomial hp1, hDerBin t]
        have hPow : t * t ^ (p - 1) = t ^ p := by
          have hS : (p - 1) + 1 = p := by omega0
          calc t * t ^ (p - 1) = t ^ (p - 1) * t := mul_comm _ _
            _ = t ^ ((p - 1) + 1) := (pow_succ t (p - 1)).symm
            _ = t ^ p := by rw [hS]
        calc -((p : AlgElem E.field.toFinAlgebra) * (t ^ p - β)) +
              t * ((p : AlgElem E.field.toFinAlgebra) * t ^ (p - 1))
            = -((p : AlgElem E.field.toFinAlgebra) * t ^ p) + (p : AlgElem E.field.toFinAlgebra) * β +
                (p : AlgElem E.field.toFinAlgebra) * (t * t ^ (p - 1)) := by ring1
          _ = (p : AlgElem E.field.toFinAlgebra) * β := by rw [hPow]; ring1
      rw [DensePolynomial.eval_constant, DensePolynomial.eval_mul, DensePolynomial.eval_add,
        DensePolynomial.eval_scale, DensePolynomial.eval_scale, DensePolynomial.eval_mul,
        eval_monicBinomial (Nat.le_refl 1), pow_one]
      calc (1 : AlgElem E.field.toFinAlgebra) = cInv * ((p : AlgElem E.field.toFinAlgebra) * β) :=
            ((mul_comm cInv _).trans (ExplicitField.mul_inv_cancel _ hPbNz)).symm
        _ = cInv * (-((p : AlgElem E.field.toFinAlgebra) * bin.eval t) + t * (derivative bin).eval t) := by rw [hPB]
        _ = cInv * (-((p : AlgElem E.field.toFinAlgebra) * (g.eval t * (leftFactor bin (derivative bin)).eval t)) +
              t * (g.eval t * (rightFactor bin (derivative bin)).eval t)) := by rw [← hL, ← hR]
        _ = g.eval t * (-cInv * (p : AlgElem E.field.toFinAlgebra) * (leftFactor bin (derivative bin)).eval t +
              cInv * ((t - 0) * (rightFactor bin (derivative bin)).eval t)) := by ring1
    have h1Nz : (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).isZero = false := by
      have h10 := one_ne_zero_of_charZero hF
      have hNorm : (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).normalize = ⟨[1]⟩ := by
        unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
        change (⟨match decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with | true => _ | false => _⟩ :
          DensePolynomial _) = ⟨[1]⟩
        have hDec : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) = false := by
          cases h : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with
          | false => rfl | true => exact False.elim (h10 (of_decide_eq_true h))
        rw [hDec]
      unfold DensePolynomial.isZero; rw [hNorm]; rfl
    have h1Deg : (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).natDegree = 0 := by
      have h10 := one_ne_zero_of_charZero hF
      have hNorm : (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).normalize = ⟨[1]⟩ := by
        unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
        change (⟨match decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with | true => _ | false => _⟩ :
          DensePolynomial _) = ⟨[1]⟩
        have hDec : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) = false := by
          cases h : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with
          | false => rfl | true => exact False.elim (h10 (of_decide_eq_true h))
        rw [hDec]
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]; rfl
    have hNorm1 := charZero_normalize_eq_of_eval_eq hF hOne
    have hgNz : g.isZero = false := gcd_isZero_false (Or.inl hBinP.1)
    let cof := DensePolynomial.scale (-cInv * (p : AlgElem E.field.toFinAlgebra)) (leftFactor bin (derivative bin)) +
      DensePolynomial.scale cInv (monicBinomial 1 0 * rightFactor bin (derivative bin))
    have hCofNz : cof.isZero = false := by
      cases hZ : cof.isZero with
      | false => rfl
      | true =>
          exfalso
          have hAll0 : ∀ t, (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).eval t = 0 := fun t => by
            rw [hOne t, DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hZ t, mul_zero]
          have hZ1 := charZero_isZero_of_eval_zero hF hAll0
          rw [hZ1] at h1Nz; exact Bool.noConfusion h1Nz
    have hDeg0 : (g * cof).natDegree = 0 := by
      rw [← DensePolynomial.natDegree_normalize (g * cof), ← hNorm1, DensePolynomial.natDegree_normalize, h1Deg]
    rw [charZero_natDegree_mul hgNz hCofNz] at hDeg0
    change g.natDegree = 0; omega0
  -- Factor `bin` over `E.field`!
  let facE := rationalFactorizer.liftFinFieldExt charZero_rational E.field
  let res := facE.factor bin hBinP.1
  -- Show `evalPolyInV E (factorListProd res.factors) v ≈ 0`!
  have hBinV0 : D.isZero (evalPolyInV E bin v) :=
    (D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans (evalPolyInV_monicBinomial E hp1 β v)
      ((D.equivalence.isZero_iff _).mp (ringEval_sub_isZero_of_eqv D.toRingEval hvPow)))
  have hProdV0 : D.isZero (evalPolyInV E (factorListProd res.factors) v) := by
    have hEq := evalPolyInV_eval_congr E (q := DensePolynomial.scale res.scalar (factorListProd res.factors))
      (fun t => by rw [res.eval_eq t, DensePolynomial.eval_scale]) v
    have hSc0 : D.isZero (D.mul (E.map res.scalar) (evalPolyInV E (factorListProd res.factors) v)) :=
      (D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans (D.equivalence.eqv_symm
        (evalPolyInV_scale E res.scalar _ v))
        (D.equivalence.eqv_trans (D.equivalence.eqv_symm hEq) ((D.equivalence.isZero_iff _).mp hBinV0)))
    exact D.embedding.zero_of_mul_zero_of_ne_zero (embedded_map_ne_zero E res.scalar_ne_zero) hSc0
  -- For any factorization `a * b | bin` where `bin` is squarefree, `gcd a b` has degree 0!
  have hGcdCoprime : ∀ (a b : DensePolynomial (AlgElem E.field.toFinAlgebra)),
      a.isZero = false → b.isZero = false →
      (∃ c : DensePolynomial (AlgElem E.field.toFinAlgebra),
        ∀ x, bin.eval x = a.eval x * b.eval x * c.eval x) →
      (gcd a b).natDegree = 0 := by
    intro a b haNz hbNz hDvd
    obtain ⟨c, hc⟩ := hDvd
    let d := gcd a b
    have hdNz : d.isZero = false := gcd_isZero_false (Or.inl haNz)
    -- `d^2 | bin`, so `d | bin` AND `d | derivative bin`, hence `d | gcd bin (derivative bin)` of degree `0`!
    have hDvdBin : ∀ t, bin.eval t = d.eval t * (d * leftFactor a b * rightFactor a b * c).eval t := fun t => by
      rw [hc t, leftFactor_eval_identity a b t, rightFactor_eval_identity a b t,
        DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul]; ring1
    have hDvdDer : ∀ t, (derivative bin).eval t =
        d.eval t * (DensePolynomial.scale (2 : AlgElem E.field.toFinAlgebra) (derivative d) *
          leftFactor a b * rightFactor a b * c +
          d * derivative (leftFactor a b * rightFactor a b * c)).eval t := fun t => by
      have hBinEq : ∀ s, bin.eval s = ((d * d) * (leftFactor a b * rightFactor a b * c)).eval s := fun s => by
        rw [hc s, leftFactor_eval_identity a b s, rightFactor_eval_identity a b s,
          DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
        ring1
      have hNorm := charZero_normalize_eq_of_eval_eq hF hBinEq
      have hDEq : (derivative bin).eval t =
          (derivative ((d * d) * (leftFactor a b * rightFactor a b * c))).eval t := by
        rw [← DensePolynomial.eval_normalize (derivative bin),
          ← derivative_normalize, hNorm,
          derivative_normalize, DensePolynomial.eval_normalize]
      rw [hDEq, eval_derivative_mul,
        eval_derivative_mul, DensePolynomial.eval_mul,
        DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
        DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
        DensePolynomial.eval_mul, DensePolynomial.eval_scale]
      ring1
    let gBin := gcd bin (derivative bin)
    have hgBinNz : gBin.isZero = false := gcd_isZero_false (Or.inl hBinP.1)
    have hLcBinNz : gBin.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgBinNz
    have hEvBinConst : ∀ t, gBin.eval t = gBin.leadingCoeff := by
      have hLen : gBin.normalize.coeffs.length = 1 := by
        have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hgBinNz
        have hDeg0 : gBin.natDegree = 0 := hBinSq
        unfold DensePolynomial.degreeCount at h1; omega0
      cases hCs : gBin.normalize.coeffs with
      | nil => rw [hCs] at hLen; cases hLen
      | cons a0 rest =>
          cases rest with
          | cons _ _ => rw [hCs] at hLen; cases hLen
          | nil =>
              have hLc : gBin.leadingCoeff = a0 := by unfold DensePolynomial.leadingCoeff; rw [hCs]; rfl
              intro t; rw [← DensePolynomial.eval_normalize gBin]
              change gBin.normalize.coeffs.foldl (fun acc x => acc * t + x) 0 = gBin.leadingCoeff
              rw [hCs, hLc]; change 0 * t + a0 = a0; ring1
    let cofD := DensePolynomial.scale gBin.leadingCoeff⁻¹
      (leftCoefficient bin (derivative bin) * (d * leftFactor a b * rightFactor a b * c) +
       rightCoefficient bin (derivative bin) *
         (DensePolynomial.scale (2 : AlgElem E.field.toFinAlgebra) (derivative d) *
            leftFactor a b * rightFactor a b * c +
          d * derivative (leftFactor a b * rightFactor a b * c)))
    have hOneD : ∀ t, (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).eval t =
        (d * cofD).eval t := fun t => by
      have hId := gcd_eval_identity bin (derivative bin) t
      rw [hEvBinConst t, hDvdBin t, hDvdDer t] at hId
      rw [DensePolynomial.eval_constant, DensePolynomial.eval_mul]
      dsimp only [cofD]
      rw [DensePolynomial.eval_scale, DensePolynomial.eval_add, DensePolynomial.eval_mul,
        DensePolynomial.eval_mul (rightCoefficient bin (derivative bin))]
      calc (1 : AlgElem E.field.toFinAlgebra) = gBin.leadingCoeff⁻¹ * gBin.leadingCoeff :=
            ((mul_comm gBin.leadingCoeff⁻¹ _).trans (ExplicitField.mul_inv_cancel _ hLcBinNz)).symm
        _ = gBin.leadingCoeff⁻¹ *
              ((leftCoefficient bin (derivative bin)).eval t *
                  (d.eval t * (d * leftFactor a b * rightFactor a b * c).eval t) +
                (rightCoefficient bin (derivative bin)).eval t *
                  (d.eval t *
                    (DensePolynomial.scale (2 : AlgElem E.field.toFinAlgebra) (derivative d) *
                        leftFactor a b * rightFactor a b * c +
                      d * derivative (leftFactor a b * rightFactor a b * c)).eval t)) := by rw [hId]
        _ = d.eval t * (gBin.leadingCoeff⁻¹ *
              ((leftCoefficient bin (derivative bin)).eval t *
                  (d * leftFactor a b * rightFactor a b * c).eval t +
                (rightCoefficient bin (derivative bin)).eval t *
                  (DensePolynomial.scale (2 : AlgElem E.field.toFinAlgebra) (derivative d) *
                      leftFactor a b * rightFactor a b * c +
                    d * derivative (leftFactor a b * rightFactor a b * c)).eval t)) := by ring1
    have h1Nz : (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).isZero = false := by
      have h10 := one_ne_zero_of_charZero hF
      have hNorm : (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).normalize = ⟨[1]⟩ := by
        unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
        change (⟨match decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with | true => _ | false => _⟩ :
          DensePolynomial _) = ⟨[1]⟩
        have hDec : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) = false := by
          cases h : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with
          | false => rfl | true => exact False.elim (h10 (of_decide_eq_true h))
        rw [hDec]
      unfold DensePolynomial.isZero; rw [hNorm]; rfl
    have h1Deg : (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).natDegree = 0 := by
      have h10 := one_ne_zero_of_charZero hF
      have hNorm : (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).normalize = ⟨[1]⟩ := by
        unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
        change (⟨match decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with | true => _ | false => _⟩ :
          DensePolynomial _) = ⟨[1]⟩
        have hDec : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) = false := by
          cases h : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with
          | false => rfl | true => exact False.elim (h10 (of_decide_eq_true h))
        rw [hDec]
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]; rfl
    have hNorm1 := charZero_normalize_eq_of_eval_eq hF hOneD
    have hCofNz : cofD.isZero = false := by
      cases hZ : cofD.isZero with
      | false => rfl
      | true =>
          exfalso
          have hAll0 : ∀ t, (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).eval t = 0 := fun t => by
            rw [hOneD t, DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hZ t, mul_zero]
          have hZ1 := charZero_isZero_of_eval_zero hF hAll0
          rw [hZ1] at h1Nz; exact Bool.noConfusion h1Nz
    have hDeg0 : (d * cofD).natDegree = 0 := by
      rw [← DensePolynomial.natDegree_normalize (d * cofD), ← hNorm1, DensePolynomial.natDegree_normalize, h1Deg]
    rw [charZero_natDegree_mul hdNz hCofNz] at hDeg0
    change d.natDegree = 0; omega0
  -- Induct on `ls : List (DensePolynomial F)` dividing `bin` with `evalPolyInV E (factorListProd ls) v ≈ 0`!
  have hSelect : ∀ (ls : List (DensePolynomial (AlgElem E.field.toFinAlgebra))),
      (∀ g ∈ ls, g.isZero = false ∧ 1 ≤ g.natDegree ∧ PolyIrreducible g) →
      (∃ c : DensePolynomial (AlgElem E.field.toFinAlgebra),
        ∀ x, bin.eval x = (factorListProd ls).eval x * c.eval x) →
      D.isZero (evalPolyInV E (factorListProd ls) v) →
      ∃ m ∈ ls, D.isZero (evalPolyInV E m v) := by
    intro ls
    induction ls with
    | nil =>
        intro _ _ hZ
        exfalso
        have h1 : D.eqv (evalPolyInV E (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)) v)
            (D.ofGaussian 1) :=
          D.equivalence.eqv_trans (evalPolyInV_constant E 1 v) E.map_one
        exact D.embedding.ofGaussian_ne_zero (by decide : (1 : Canonical) ≠ 0)
          ((D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans (D.equivalence.eqv_symm h1)
            ((D.equivalence.isZero_iff _).mp hZ)))
    | cons a as iha =>
        intro hAll hDvd hZ
        obtain ⟨haNz, _, _⟩ := hAll a List.mem_cons_self
        have hAsNz : (factorListProd as).isZero = false := by
          have hGo : ∀ l : List (DensePolynomial (AlgElem E.field.toFinAlgebra)),
              (∀ g ∈ l, g.isZero = false) → (factorListProd l).isZero = false := by
            intro l
            induction l with
            | nil =>
                intro _
                have h10 := one_ne_zero_of_charZero hF
                have hNorm : (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).normalize = ⟨[1]⟩ := by
                  unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
                  change (⟨match decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with | true => _ | false => _⟩ :
                    DensePolynomial _) = ⟨[1]⟩
                  have hDec : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) = false := by
                    cases h : decide ((1 : AlgElem E.field.toFinAlgebra) = 0) with
                    | false => rfl | true => exact False.elim (h10 (of_decide_eq_true h))
                  rw [hDec]
                change (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).isZero = false
                unfold DensePolynomial.isZero; rw [hNorm]; rfl
            | cons x xs ihx =>
                intro hX
                exact DensePolynomial.isZero_mul_eq_false (hX x List.mem_cons_self)
                  (ihx fun y hy => hX y (List.mem_cons_of_mem x hy))
          exact hGo as fun g hg => (hAll g (List.mem_cons_of_mem a hg)).1
        have hCop : (gcd a (factorListProd as)).natDegree = 0 :=
          hGcdCoprime a (factorListProd as) haNz hAsNz
            (Exists.elim hDvd fun c hc => ⟨c, fun x => by rw [hc x, eval_factorListProd_cons]⟩)
        let gAB := gcd a (factorListProd as)
        have hgABNz : gAB.isZero = false := gcd_isZero_false (Or.inl haNz)
        have hLcABNz : gAB.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgABNz
        have hEvABConst : ∀ t, gAB.eval t = gAB.leadingCoeff := by
          have hLen : gAB.normalize.coeffs.length = 1 := by
            have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hgABNz
            have hDeg0 : gAB.natDegree = 0 := hCop
            unfold DensePolynomial.degreeCount at h1; omega0
          cases hCs : gAB.normalize.coeffs with
          | nil => rw [hCs] at hLen; cases hLen
          | cons a0 rest =>
              cases rest with
              | cons _ _ => rw [hCs] at hLen; cases hLen
              | nil =>
                  have hLc : gAB.leadingCoeff = a0 := by unfold DensePolynomial.leadingCoeff; rw [hCs]; rfl
                  intro t; rw [← DensePolynomial.eval_normalize gAB]
                  change gAB.normalize.coeffs.foldl (fun acc x => acc * t + x) 0 = gAB.leadingCoeff
                  rw [hCs, hLc]; change 0 * t + a0 = a0; ring1
        let sP := DensePolynomial.scale gAB.leadingCoeff⁻¹ (leftCoefficient a (factorListProd as))
        let tP := DensePolynomial.scale gAB.leadingCoeff⁻¹ (rightCoefficient a (factorListProd as))
        have hBezP : ∀ t, (sP * a + tP * factorListProd as).eval t =
            (DensePolynomial.constant (1 : AlgElem E.field.toFinAlgebra)).eval t := fun t => by
          have hId := gcd_eval_identity a (factorListProd as) t
          rw [hEvABConst t] at hId
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
            DensePolynomial.eval_scale, DensePolynomial.eval_scale, DensePolynomial.eval_constant]
          calc gAB.leadingCoeff⁻¹ * (leftCoefficient a (factorListProd as)).eval t * a.eval t +
                gAB.leadingCoeff⁻¹ * (rightCoefficient a (factorListProd as)).eval t * (factorListProd as).eval t
              = gAB.leadingCoeff⁻¹ * ((leftCoefficient a (factorListProd as)).eval t * a.eval t +
                  (rightCoefficient a (factorListProd as)).eval t * (factorListProd as).eval t) := by ring1
            _ = gAB.leadingCoeff⁻¹ * gAB.leadingCoeff := by rw [← hId]
            _ = 1 := (mul_comm gAB.leadingCoeff⁻¹ _).trans (ExplicitField.mul_inv_cancel _ hLcABNz)
        have hBezV : D.eqv (D.add (D.mul (evalPolyInV E sP v) (evalPolyInV E a v))
              (D.mul (evalPolyInV E tP v) (evalPolyInV E (factorListProd as) v))) (D.ofGaussian 1) :=
          D.equivalence.eqv_trans (D.equivalence.eqv_symm (D.equivalence.add_congr (evalPolyInV_mul E sP a v)
            (evalPolyInV_mul E tP (factorListProd as) v)))
            (D.equivalence.eqv_trans (D.equivalence.eqv_symm (evalPolyInV_add E (sP * a) (tP * factorListProd as) v))
              (D.equivalence.eqv_trans (evalPolyInV_eval_congr E hBezP v)
                (D.equivalence.eqv_trans (evalPolyInV_constant E 1 v) E.map_one)))
        have hMul0 : D.isZero (D.mul (evalPolyInV E a v) (evalPolyInV E (factorListProd as) v)) :=
          (D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans (D.equivalence.eqv_symm (evalPolyInV_mul E a
            (factorListProd as) v))
            ((D.equivalence.isZero_iff _).mp hZ))
        match D.coprime_mul_zero hMul0 hBezV with
        | PSum.inl ha0 => exact ⟨a, List.mem_cons_self, ha0⟩
        | PSum.inr has0 =>
            obtain ⟨m, hmM, hm0⟩ := iha (fun g hg => hAll g (List.mem_cons_of_mem a hg))
              (Exists.elim hDvd fun c hc => ⟨a * c, fun x => by
                rw [hc x, eval_factorListProd_cons, DensePolynomial.eval_mul]; ring1⟩) has0
            exact ⟨m, List.mem_cons_of_mem a hmM, hm0⟩
  obtain ⟨m, hmMem, hm0⟩ := hSelect res.factors
    (fun g hg => ⟨res.factors_nonzero g hg, res.factors_pos_deg g hg, res.factors_irred g hg⟩)
    ⟨DensePolynomial.constant res.scalar, fun x => by
      rw [res.eval_eq x, DensePolynomial.eval_constant, mul_comm]⟩ hProdV0
  have hDvdM : ∃ q : DensePolynomial (AlgElem E.field.toFinAlgebra),
      ∀ x : AlgElem E.field.toFinAlgebra, bin.eval x = m.eval x * q.eval x := by
    have hExt : ∀ (ls : List (DensePolynomial (AlgElem E.field.toFinAlgebra))), m ∈ ls →
        ∃ q : DensePolynomial (AlgElem E.field.toFinAlgebra),
          ∀ x, (factorListProd ls).eval x = m.eval x * q.eval x := by
      intro ls
      induction ls with
      | nil => intro h; exact False.elim (List.not_mem_nil h)
      | cons a as iha =>
          intro h
          cases h with
          | head => exact ⟨factorListProd as, fun x => eval_factorListProd_cons m as x⟩
          | tail _ h' =>
              obtain ⟨q, hq⟩ := iha h'
              exact ⟨a * q, fun x => by rw [eval_factorListProd_cons, hq x, DensePolynomial.eval_mul]; ring1⟩
    obtain ⟨q, hq⟩ := hExt res.factors hmMem
    exact ⟨DensePolynomial.scale res.scalar q, fun x => by
      rw [res.eval_eq x, hq x, DensePolynomial.eval_scale]; ring1⟩
  exact ⟨m, res.factors_nonzero m hmMem, res.factors_pos_deg m hmMem, res.factors_irred m hmMem, hDvdM, hm0⟩

/-- Adjoin a `deg`-th root `v ∈ V` (`v^deg ≈ E.base.map r`) to `E : EmbeddedGaussianField D`
by strong induction on `deg ≥ 1`, extending `E` to a larger `EmbeddedGaussianField D`. -/
private theorem adjoinRadicalInV {V : Type*} {D : RadicalEvalDomain V} :
    (deg : Nat) → 1 ≤ deg →
    (E : EmbeddedGaussianField D) → (r : AlgElem E.base.field.toFinAlgebra) → (v : V) →
    D.eqv (D.pow v deg) (E.base.map r) →
    ∃ (E' : EmbeddedGaussianField D) (incl : AlgHom E.base.field.toFinAlgebra E'.base.field.toFinAlgebra)
      (vAlg : AlgElem E'.base.field.toFinAlgebra),
      (∀ x, D.eqv (E'.base.map (incl.toFun x)) (E.base.map x)) ∧
      D.eqv (E'.base.map vAlg) v := by
  intro deg
  refine Nat.strongRec (motive := fun deg => 1 ≤ deg →
      (E : EmbeddedGaussianField D) → (r : AlgElem E.base.field.toFinAlgebra) → (v : V) →
      D.eqv (D.pow v deg) (E.base.map r) →
      ∃ (E' : EmbeddedGaussianField D) (incl : AlgHom E.base.field.toFinAlgebra E'.base.field.toFinAlgebra)
        (vAlg : AlgElem E'.base.field.toFinAlgebra),
        (∀ x, D.eqv (E'.base.map (incl.toFun x)) (E.base.map x)) ∧
        D.eqv (E'.base.map vAlg) v) ?_ deg
  intro deg rec hDeg1 E r v hvPow
  by_cases hDegEq1 : deg = 1
  · subst hDegEq1
    have hPow1 : D.eqv (D.pow v 1) v :=
      D.equivalence.eqv_trans (D.arithmetic.pow_succ v 0) (D.equivalence.eqv_trans (D.equivalence.mul_congr
        (D.arithmetic.pow_zero v) (D.equivalence.eqv_refl v)) (D.arithmetic.one_mul v))
    exact ⟨E, AlgHom.id _, r, fun _ => D.equivalence.eqv_refl _, D.equivalence.eqv_trans
      (D.equivalence.eqv_symm hvPow) hPow1⟩
  · have hDeg2 : 2 ≤ deg := by omega0
    by_cases hr0 : r = 0
    · subst hr0
      have hv0 : D.isZero v :=
        ringEval_isZero_of_pow_isZero D.toRingEval hDeg1
          ((D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans hvPow E.base.map_zero))
      exact ⟨E, AlgHom.id _, 0, fun _ => D.equivalence.eqv_refl _,
        D.equivalence.eqv_trans E.base.map_zero (D.equivalence.eqv_symm ((D.equivalence.isZero_iff _).mp hv0))⟩
    · let pf := Purelib.NumberTheory.Prime.Factor.compute deg hDeg2
      let p := pf.factor
      have hp : Purelib.NumberTheory.Prime p := pf.factorPrime
      have hp2 : 2 ≤ p := Purelib.NumberTheory.Prime.two_le hp
      let q := deg / p
      have hMulEq : p * q = deg := by
        obtain ⟨k, hk⟩ := pf.factorDivides
        have hMod0 : deg % p = 0 := by rw [hk, Nat.mul_mod_right]
        have h1 := Purelib.Data.Nat.Division.mod_add_div deg p
        rw [hMod0, Nat.zero_add] at h1; exact h1
      have hqPos : 1 ≤ q := by
        cases hq0 : q with
        | zero => exfalso; rw [hq0, Nat.mul_zero] at hMulEq; omega0
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hqLt : q < deg := by
        have h1 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2; omega0
      -- First adjoin `v^p` (whose `q`-th power equals `v^(p*q) = v^deg ≈ E.base.map r`)!
      have hVpPow : D.eqv (D.pow (D.pow v p) q) (E.base.map r) :=
        D.equivalence.eqv_trans (ringEval_pow_mul D.toRingEval v p q) (hMulEq ▸ hvPow)
      obtain ⟨E1, incl1, β, hIncl1, hBetaMap⟩ := rec q hqLt hqPos E r (D.pow v p) hVpPow
      have hBetaNz : β ≠ 0 := fun h0 => by
        have hVp0 : D.isZero (D.pow v p) :=
          (D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans (D.equivalence.eqv_symm hBetaMap)
            (h0 ▸ E1.base.map_zero))
        have hv0 : D.isZero v := ringEval_isZero_of_pow_isZero D.toRingEval (by omega0) hVp0
        have hDeg0 : D.isZero (D.pow v deg) := by
          have hSub : (deg - 1) + 1 = deg := by omega0
          rw [← hSub]
          exact (D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans (D.arithmetic.pow_succ v (deg - 1))
            (D.equivalence.eqv_trans (D.equivalence.mul_congr (D.equivalence.eqv_refl _)
              ((D.equivalence.isZero_iff _).mp hv0))
              (ringEval_mul_zero D.toRingEval _)))
        exact embedded_map_ne_zero E.base hr0
          ((D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans (D.equivalence.eqv_symm hvPow)
            ((D.equivalence.isZero_iff _).mp hDeg0)))
      obtain ⟨m, hmNz, hmDeg, hmIrr, hDvd, hmRoot⟩ :=
        selectCoprimeFactorInV E1.base hp hBetaNz v (D.equivalence.eqv_symm hBetaMap)
      let ext := extendEmbeddedRatField E1.base p hp β hBetaNz m hmNz hmDeg hmIrr hDvd v hmRoot
      let E2 : EmbeddedGaussianField D :=
        { base := ext.ext
          iElem := ext.incl.toFun E1.iElem
          map_iElem := D.equivalence.eqv_trans (ext.map_incl E1.iElem) E1.map_iElem }
      exact ⟨E2, ext.incl.comp incl1, ext.gen,
        fun x => D.equivalence.eqv_trans (ext.map_incl (incl1.toFun x)) (hIncl1 x), ext.map_gen⟩

/-- Embed any validly evaluated constant `RadicalTower 0 h` into an `EmbeddedGaussianField D`. -/
private theorem embedConstantRadicalTower {V : Type*} {D : RadicalEvalDomain V} :
    {h : Nat} → (tower : RadicalTower 0 h) → (u : Fin h → V) →
    tower.ValidIn D.toEvalStructure Fin.elim0 u →
    ∃ (E : EmbeddedGaussianField D) (uF : Fin h → AlgElem E.base.field.toFinAlgebra),
      ∀ k : Fin h, D.eqv (E.base.map (uF k)) (u k)
  | 0, .nil, _, _ => ⟨baseEmbeddedGaussianField D, Fin.elim0, fun k => Fin.elim0 k⟩
  | j + 1, .snoc base stage, u, hValid => by
      obtain ⟨hBaseValid, r, hrEval, hrPow⟩ := hValid
      obtain ⟨E0, uF0, huF0⟩ := embedConstantRadicalTower base (fun i => u i.castSucc) hBaseValid
      have hEnv : ∀ i : Fin (0 + j),
          D.eqv (E0.base.map (uF0 ⟨i.val, by have hi := i.isLt; omega0⟩))
            (combineEnv Fin.elim0 (fun k : Fin j => u k.castSucc) i) := fun i => by
        have hEq : combineEnv Fin.elim0 (fun k : Fin j => u k.castSucc) i =
            u (⟨i.val, by have hi := i.isLt; omega0⟩ : Fin j).castSucc := by
          have hR := combineEnv_right (V := V) Fin.elim0 (fun k : Fin j => u k.castSucc)
            ⟨i.val, by have hi := i.isLt; omega0⟩
          have hIdx : (⟨0 + i.val, by have hi := i.isLt; omega0⟩ : Fin (0 + j)) = i :=
            Fin.ext (Nat.zero_add i.val)
          rw [hIdx] at hR; exact hR
        rw [hEq]; exact huF0 _
      obtain ⟨rAlg, hrAlg⟩ := evalRatExprInField E0 hEnv hrEval
      have hDeg1 : 1 ≤ stage.degree := Nat.le_trans (by decide : 1 ≤ 2) stage.degree_ge_two
      have hPowEq : D.eqv (D.pow (u ⟨j, Nat.lt_succ_self j⟩) stage.degree) (E0.base.map rAlg) :=
        D.equivalence.eqv_trans hrPow (D.equivalence.eqv_symm hrAlg)
      obtain ⟨E1, incl, uLastAlg, hIncl, huLast⟩ :=
        adjoinRadicalInV stage.degree hDeg1 E0 rAlg (u ⟨j, Nat.lt_succ_self j⟩) hPowEq
      let uF1 : Fin (j + 1) → AlgElem E1.base.field.toFinAlgebra := fun k =>
        if hk : k.val < j then incl.toFun (uF0 ⟨k.val, hk⟩) else uLastAlg
      refine ⟨E1, uF1, fun k => ?_⟩
      dsimp only [uF1]
      by_cases hk : k.val < j
      · rw [dite_eq_left hk]
        exact D.equivalence.eqv_trans (hIncl (uF0 ⟨k.val, hk⟩)) (huF0 ⟨k.val, hk⟩)
      · rw [dite_eq_right hk]
        have hkEq : k = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; have hlt := k.isLt; omega0)
        rw [hkEq]; exact huLast

end FormulaNecessity

/-- **Constant Radical-Formula Necessity (general `RadicalEvalDomain`)**:
If a constant `RadicalFormula 0 h` (with arbitrary guarded divisions and Gaussian-rational
constants) has a valid evaluation in any `RadicalEvalDomain V` whose output `y : V` is a root
of an irreducible polynomial `f ∈ ℚ[X]`, then the splitting field's Galois group `Gal(f)`
must be solvable. -/
theorem solvable_of_constant_radicalFormula {V : Type*} (D : RadicalEvalDomain V)
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → V) (hValid : F.tower.ValidIn D.toEvalStructure Fin.elim0 u)
    (y : V) (hOut : F.output.EvalIn D.toEvalStructure (combineEnv Fin.elim0 u) y)
    {f : DensePolynomial Rational} (hfNz : f.isZero = false) (hfIrred : PolyIrreducible f)
    (S : SplittingFieldData f)
    (hRoot : D.isZero (evalPolyInRingEval D.toRingEval f y)) :
    ∃ s : Nat, Action.Trivial (derivedAt S.autGroup.regularAction s) := by
  obtain ⟨E, uF, huF⟩ := embedConstantRadicalTower F.tower u hValid
  have hEnv : ∀ i : Fin (0 + h),
      D.eqv (E.base.map (uF ⟨i.val, by have hi := i.isLt; omega0⟩)) (combineEnv Fin.elim0 u i) := fun i => by
    have hEq : combineEnv Fin.elim0 u i = u ⟨i.val, by have hi := i.isLt; omega0⟩ := by
      have hR := combineEnv_right (V := V) Fin.elim0 u ⟨i.val, by have hi := i.isLt; omega0⟩
      have hIdx : (⟨0 + i.val, by have hi := i.isLt; omega0⟩ : Fin (0 + h)) = i :=
        Fin.ext (Nat.zero_add i.val)
      rw [hIdx] at hR; exact hR
    rw [hEq]; exact huF _
  obtain ⟨yAlg, hyAlg⟩ := evalRatExprInField E hEnv hOut
  -- Show `E.base.map (evalPolyAlg f yAlg) ≈ evalPolyInRingEval D.toRingEval f y ≈ 0`!
  have hEvalEq : D.eqv (E.base.map (evalPolyAlg f yAlg)) (evalPolyInRingEval D.toRingEval f y) := by
    have hGo : ∀ (cs : List Rational) (accF : AlgElem E.base.field.toFinAlgebra) (accV : V),
        D.eqv (E.base.map accF) accV →
        D.eqv (E.base.map (cs.foldl (fun a c => a * yAlg + AlgElem.scalar c) accF))
              (cs.foldl (fun a c => D.add (D.mul a y) (D.ofGaussian ⟨c, 0⟩)) accV) := by
      intro cs
      induction cs with
      | nil => intro _ _ h; exact h
      | cons c rest ih =>
          intro accF accV hAcc
          apply ih
          exact D.equivalence.eqv_trans (E.base.map_add _ _)
            (D.equivalence.add_congr (D.equivalence.eqv_trans (E.base.map_mul accF yAlg)
              (D.equivalence.mul_congr hAcc hyAlg))
              (E.base.map_scalar c))
    exact hGo f.coeffs 0 (D.ofGaussian 0) E.base.map_zero
  have hRootAlg : evalPolyAlg f yAlg = 0 :=
    embedded_eq_zero_of_map_isZero E.base
      ((D.equivalence.isZero_iff _).mpr (D.equivalence.eqv_trans hEvalEq ((D.equivalence.isZero_iff _).mp hRoot)))
  let cl := fieldRadicalTower_solvable_galois_closure charZero_rational rationalFactorizer E.base.tower
  let yM : AlgElem cl.field.toFinAlgebra := cl.emb.toFun yAlg
  have hRootM : evalPolyAlg f yM = 0 := by
    dsimp only [yM]
    rw [← evalPolyAlg_hom cl.emb.toAlgHom f yAlg, hRootAlg, cl.emb.toAlgHom.map_zero]
  exact ⟨cl.depth, solvable_of_irred_root_in_galois charZero_rational rationalFactorizer
    hfNz hfIrred S cl.autGroup cl.isGalois cl.solvable yM hRootM⟩

/-- **Obstruction for Nonsolvable Irreducible Polynomials**:
If an irreducible polynomial `f ∈ ℚ[X]` has nonsolvable Galois group `S.autGroup`, then
no constant `RadicalFormula 0 h` can evaluate in any `RadicalEvalDomain` to any root of `f`. -/
theorem not_constant_radicalFormula_of_nonsolvable {V : Type*} (D : RadicalEvalDomain V)
    {f : DensePolynomial Rational} (hfNz : f.isZero = false) (hfIrred : PolyIrreducible f)
    (S : SplittingFieldData f)
    (hNonsolv : ¬ ∃ s : Nat, Action.Trivial (derivedAt S.autGroup.regularAction s))
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → V) (hValid : F.tower.ValidIn D.toEvalStructure Fin.elim0 u)
    (y : V) (hOut : F.output.EvalIn D.toEvalStructure (combineEnv Fin.elim0 u) y) :
    ¬ D.isZero (evalPolyInRingEval D.toRingEval f y) := fun hRoot =>
  hNonsolv (solvable_of_constant_radicalFormula D F u hValid y hOut hfNz hfIrred S hRoot)

/-- **Obstruction in Exact Gaussian Rationals (`Canonical`)**:
If an irreducible polynomial `f ∈ ℚ[X]` has nonsolvable Galois group `S.autGroup`, then
no constant `RadicalFormula 0 h` can validly evaluate in `Canonical` to any root of `f`. -/
theorem not_constant_radicalFormula_exactGaussian_of_nonsolvable
    {f : DensePolynomial Rational} (hfNz : f.isZero = false) (hfIrred : PolyIrreducible f)
    (S : SplittingFieldData f)
    (hNonsolv : ¬ ∃ s : Nat, Action.Trivial (derivedAt S.autGroup.regularAction s))
    {h : Nat} (F : RadicalFormula 0 h)
    (u : Fin h → Canonical) (hValid : F.tower.ValidIn RingEval.exactGaussian.toEvalStructure Fin.elim0 u)
    (y : Canonical) (hOut : F.output.EvalIn RingEval.exactGaussian.toEvalStructure (combineEnv Fin.elim0 u) y) :
    evalPolyInRingEval RingEval.exactGaussian f y ≠ 0 :=
  not_constant_radicalFormula_of_nonsolvable RadicalEvalDomain.exactGaussian
    hfNz hfIrred S hNonsolv F u hValid y hOut

end Purelib.Algebra.Galois

