module

import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Basic
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Multivariate.Sparse.Coefficients
public import Purelib.Polynomial.Multivariate.Sparse.Constant
public import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
public import Purelib.Algebra.Radical.Syntax
public import Purelib.Algebra.Radical.CharPoly

/-!
# Finite-rank integral radical-tower algebras and Drazin elimination

Converts any sequential radical formula `Phi : RadicalFormula n h` into an
explicit denominator-free finite-rank integral algebra `IntegralTower n h r`
over `BasePoly n := Sparse Canonical n`, using finite Cayley–Hamilton and Drazin
pseudo-inverses to eliminate every displayed denominator (including zero-divisors
from reducible or split radical stages) and accumulate one explicit nonzero
exceptional polynomial `E_Phi : BasePoly n`.
-/

public section

namespace Purelib.Algebra.Radical.Elimination

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Field (mul_ne_zero_direct)
open Purelib.Polynomial.Multivariate
open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.CharPoly

/-- Base polynomial ring `Q[i][a_0, ..., a_(n-1)]` over Gaussian rationals. -/
abbrev BasePoly (n : Nat) := Sparse Canonical n

/-- Constructive decidable equality on `BasePoly n` via canonical term lists. -/
instance instDecidableEqBasePoly {n : Nat} : DecidableEq (BasePoly n) := fun a b =>
  if h : a.terms = b.terms then
    isTrue (by cases a; cases b; cases h; rfl)
  else
    isFalse (fun eq => h (congrArg Sparse.terms eq))

/-- The constant-one base polynomial is nonzero. -/
theorem basePoly_one_ne_zero {n : Nat} : (1 : BasePoly n) ≠ 0 := by
  intro h
  have hEval := congrArg (Sparse.eval (fun _ : Fin n => (0 : Canonical))) h
  change (Sparse.constant (arity := n) (1 : Canonical)).eval _ = (Sparse.zero (arity := n)).eval _ at hEval
  rw [Sparse.eval_constant, Sparse.eval_zero] at hEval
  exact (by decide : (1 : Canonical) ≠ 0) hEval

/-- Product of two nonzero base polynomials is nonzero. -/
theorem basePoly_mul_ne_zero {n : Nat} {p q : BasePoly n} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 :=
  Sparse.mul_ne_zero (fun _ _ => mul_ne_zero_direct) hp hq

/-- Natural powers of a nonzero base polynomial are nonzero. -/
theorem basePoly_pow_ne_zero {n : Nat} {p : BasePoly n} (hp : p ≠ 0) :
    (k : Nat) → p ^ k ≠ 0
  | 0 => basePoly_one_ne_zero
  | k + 1 => by
      rw [pow_succ]
      exact basePoly_mul_ne_zero (basePoly_pow_ne_zero hp k) hp

/-- Nonzero base polynomials have nonempty canonical term lists. -/
theorem basePoly_terms_ne_nil {n : Nat} {p : BasePoly n} (hp : p ≠ 0) : p.terms ≠ [] := by
  intro hNil
  apply hp
  apply Sparse.ext
  intro m
  change Terms.coefficient m p.terms = 0
  rw [hNil]
  rfl

/-- Evaluation of a base polynomial product is the product of evaluations. -/
theorem basePoly_eval_mul {n : Nat} (a : Fin n → Canonical) (p q : BasePoly n) :
    (p * q).eval a = p.eval a * q.eval a :=
  Sparse.eval_mul a p q

/-- Evaluation of a base polynomial power is the power of its evaluation. -/
theorem basePoly_eval_pow {n : Nat} (a : Fin n → Canonical) (p : BasePoly n) :
    (k : Nat) → (p ^ k).eval a = p.eval a ^ k
  | 0 => by
      change (Sparse.constant (arity := n) (1 : Canonical)).eval a = 1
      exact Sparse.eval_constant a 1
  | k + 1 => by
      rw [pow_succ, pow_succ, basePoly_eval_mul, basePoly_eval_pow a p k]

/-- Nonzero evaluation of a product implies nonzero evaluation of the left factor. -/
theorem eval_ne_zero_left_of_mul {n : Nat} {a : Fin n → Canonical} {p q : BasePoly n}
    (h : (p * q).eval a ≠ 0) : p.eval a ≠ 0 := by
  intro hp
  apply h
  rw [basePoly_eval_mul, hp, zero_mul]

/-- Nonzero evaluation of a product implies nonzero evaluation of the right factor. -/
theorem eval_ne_zero_right_of_mul {n : Nat} {a : Fin n → Canonical} {p q : BasePoly n}
    (h : (p * q).eval a ≠ 0) : q.eval a ≠ 0 := by
  intro hq
  apply h
  rw [basePoly_eval_mul, hq, mul_zero]

namespace RingEval

set_option genInjectivity false in
/-- Equivalence relation, zero characterization, and operation congruence laws for an `EvalStructure`. -/
structure EquivalenceLaws {V : Type*} (E : EvalStructure V) : Prop where
  /-- Reflexivity of `eqv`. -/
  eqv_refl : ∀ x, E.eqv x x
  /-- Symmetry of `eqv`. -/
  eqv_symm : ∀ {x y}, E.eqv x y → E.eqv y x
  /-- Transitivity of `eqv`. -/
  eqv_trans : ∀ {x y z}, E.eqv x y → E.eqv y z → E.eqv x z
  /-- Zero predicate characterizes equivalence to `ofGaussian 0`. -/
  isZero_iff : ∀ x, E.isZero x ↔ E.eqv x (E.ofGaussian 0)
  /-- Double-negation stability of `isZero` (holds constructively for `∀ eps > 0, P eps` with decidable `P`). -/
  isZero_of_not_not : ∀ {x}, ¬ ¬ E.isZero x → E.isZero x
  /-- Congruence of addition. -/
  add_congr : ∀ {a1 a2 b1 b2}, E.eqv a1 a2 → E.eqv b1 b2 → E.eqv (E.add a1 b1) (E.add a2 b2)
  /-- Congruence of negation. -/
  neg_congr : ∀ {a1 a2}, E.eqv a1 a2 → E.eqv (E.neg a1) (E.neg a2)
  /-- Congruence of subtraction. -/
  sub_congr : ∀ {a1 a2 b1 b2}, E.eqv a1 a2 → E.eqv b1 b2 → E.eqv (E.sub a1 b1) (E.sub a2 b2)
  /-- Congruence of multiplication. -/
  mul_congr : ∀ {a1 a2 b1 b2}, E.eqv a1 a2 → E.eqv b1 b2 → E.eqv (E.mul a1 b1) (E.mul a2 b2)

set_option genInjectivity false in
/-- Additive ring laws modulo `eqv` for an `EvalStructure`. -/
structure AdditiveLaws {V : Type*} (E : EvalStructure V) : Prop where
  /-- Addition is associative. -/
  add_assoc : ∀ x y z, E.eqv (E.add (E.add x y) z) (E.add x (E.add y z))
  /-- Addition is commutative. -/
  add_comm : ∀ x y, E.eqv (E.add x y) (E.add y x)
  /-- Zero is left additive identity. -/
  zero_add : ∀ x, E.eqv (E.add (E.ofGaussian 0) x) x
  /-- Left additive inverse. -/
  neg_add_cancel : ∀ x, E.eqv (E.add (E.neg x) x) (E.ofGaussian 0)
  /-- Subtraction agrees with adding negation. -/
  sub_eq_add_neg : ∀ x y, E.eqv (E.sub x y) (E.add x (E.neg y))

set_option genInjectivity false in
/-- Multiplicative, distributive, and power laws modulo `eqv` for an `EvalStructure`. -/
structure MultiplicativeLaws {V : Type*} (E : EvalStructure V) : Prop where
  /-- Multiplication is associative. -/
  mul_assoc : ∀ x y z, E.eqv (E.mul (E.mul x y) z) (E.mul x (E.mul y z))
  /-- Multiplication is commutative. -/
  mul_comm : ∀ x y, E.eqv (E.mul x y) (E.mul y x)
  /-- One is left multiplicative identity. -/
  one_mul : ∀ x, E.eqv (E.mul (E.ofGaussian 1) x) x
  /-- Left distributivity. -/
  left_distrib : ∀ x y z, E.eqv (E.mul x (E.add y z)) (E.add (E.mul x y) (E.mul x z))
  /-- Power at `0` is `1`. -/
  pow_zero : ∀ x, E.eqv (E.pow x 0) (E.ofGaussian 1)
  /-- Power at `k + 1` multiplies by `x`. -/
  pow_succ : ∀ x k, E.eqv (E.pow x (k + 1)) (E.mul (E.pow x k) x)

set_option genInjectivity false in
/-- Additive, multiplicative, distributive, and power laws modulo `eqv` for an `EvalStructure`. -/
structure ArithmeticLaws {V : Type*} (E : EvalStructure V) : Prop where
  /-- Additive ring laws modulo `eqv`. -/
  additive : AdditiveLaws E
  /-- Multiplicative, distributive, and power laws modulo `eqv`. -/
  multiplicative : MultiplicativeLaws E

namespace ArithmeticLaws

/-- Addition is associative. -/
theorem add_assoc {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x y z, E.eqv (E.add (E.add x y) z) (E.add x (E.add y z)) :=
  laws.additive.add_assoc

/-- Addition is commutative. -/
theorem add_comm {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x y, E.eqv (E.add x y) (E.add y x) :=
  laws.additive.add_comm

/-- Zero is left additive identity. -/
theorem zero_add {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x, E.eqv (E.add (E.ofGaussian 0) x) x :=
  laws.additive.zero_add

/-- Left additive inverse. -/
theorem neg_add_cancel {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x, E.eqv (E.add (E.neg x) x) (E.ofGaussian 0) :=
  laws.additive.neg_add_cancel

/-- Subtraction agrees with adding negation. -/
theorem sub_eq_add_neg {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x y, E.eqv (E.sub x y) (E.add x (E.neg y)) :=
  laws.additive.sub_eq_add_neg

/-- Multiplication is associative. -/
theorem mul_assoc {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x y z, E.eqv (E.mul (E.mul x y) z) (E.mul x (E.mul y z)) :=
  laws.multiplicative.mul_assoc

/-- Multiplication is commutative. -/
theorem mul_comm {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x y, E.eqv (E.mul x y) (E.mul y x) :=
  laws.multiplicative.mul_comm

/-- One is left multiplicative identity. -/
theorem one_mul {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x, E.eqv (E.mul (E.ofGaussian 1) x) x :=
  laws.multiplicative.one_mul

/-- Left distributivity. -/
theorem left_distrib {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x y z, E.eqv (E.mul x (E.add y z)) (E.add (E.mul x y) (E.mul x z)) :=
  laws.multiplicative.left_distrib

/-- Power at `0` is `1`. -/
theorem pow_zero {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x, E.eqv (E.pow x 0) (E.ofGaussian 1) :=
  laws.multiplicative.pow_zero

/-- Power at `k + 1` multiplies by `x`. -/
theorem pow_succ {V : Type*} {E : EvalStructure V} (laws : ArithmeticLaws E) :
    ∀ x k, E.eqv (E.pow x (k + 1)) (E.mul (E.pow x k) x) :=
  laws.multiplicative.pow_succ

end ArithmeticLaws

set_option genInjectivity false in
/-- Gaussian-rational embedding homomorphisms and constructive cancellation laws for an `EvalStructure`. -/
structure EmbeddingLaws {V : Type*} (E : EvalStructure V) : Prop where
  /-- Embedding preserves addition. -/
  ofGaussian_add : ∀ a b, E.eqv (E.ofGaussian (a + b)) (E.add (E.ofGaussian a) (E.ofGaussian b))
  /-- Embedding preserves negation. -/
  ofGaussian_neg : ∀ a, E.eqv (E.ofGaussian (-a)) (E.neg (E.ofGaussian a))
  /-- Embedding preserves multiplication. -/
  ofGaussian_mul : ∀ a b, E.eqv (E.ofGaussian (a * b)) (E.mul (E.ofGaussian a) (E.ofGaussian b))
  /-- Nonzero Gaussian rationals remain nonzero under embedding. -/
  ofGaussian_ne_zero : ∀ {c : Canonical}, c ≠ 0 → ¬ E.isZero (E.ofGaussian c)
  /-- Constructive cancellation: a nonzero factor dividing zero forces the other factor to be zero. -/
  zero_of_mul_zero_of_ne_zero : ∀ {x y}, ¬ E.isZero x → E.isZero (E.mul x y) → E.isZero y

end RingEval

set_option genInjectivity false in
/-- Algebraic ring-up-to-equivalence interface supporting both exact fields (`Canonical`)
and constructive complex ball values (`BallValue`) with constructive nonzero cancellation. -/
structure RingEval (V : Type*) extends EvalStructure V where
  /-- Equivalence relation, zero characterization, and operation congruence laws. -/
  equivalence : RingEval.EquivalenceLaws toEvalStructure
  /-- Additive, multiplicative, distributive, and power laws modulo `eqv`. -/
  arithmetic : RingEval.ArithmeticLaws toEvalStructure
  /-- Gaussian-rational embedding homomorphisms and constructive cancellation laws. -/
  embedding : RingEval.EmbeddingLaws toEvalStructure

/-- Exact Gaussian-rational instance of `RingEval`. -/
@[expose] def RingEval.exactGaussian : RingEval Canonical where
  toEvalStructure := EvalStructure.exactGaussian
  equivalence :=
    { eqv_refl := fun _ => rfl
      eqv_symm := fun h => h.symm
      eqv_trans := fun h1 h2 => h1.trans h2
      isZero_iff := fun _ => Iff.rfl
      isZero_of_not_not := fun {x} h => by
        by_cases hx : x = 0
        · exact hx
        · exact False.elim (h hx)
      add_congr := fun h1 h2 => congrArg₂ (· + ·) h1 h2
      neg_congr := fun h => congrArg (- ·) h
      sub_congr := fun h1 h2 => congrArg₂ (· - ·) h1 h2
      mul_congr := fun h1 h2 => congrArg₂ (· * ·) h1 h2 }
  arithmetic :=
    { additive :=
        { add_assoc := _root_.add_assoc
          add_comm := _root_.add_comm
          zero_add := _root_.zero_add
          neg_add_cancel := _root_.neg_add_cancel
          sub_eq_add_neg := _root_.sub_eq_add_neg }
      multiplicative :=
        { mul_assoc := _root_.mul_assoc
          mul_comm := _root_.mul_comm
          one_mul := _root_.one_mul
          left_distrib := _root_.left_distrib
          pow_zero := _root_.pow_zero
          pow_succ := _root_.pow_succ } }
  embedding :=
    { ofGaussian_add := fun _ _ => rfl
      ofGaussian_neg := fun _ => rfl
      ofGaussian_mul := fun _ _ => rfl
      ofGaussian_ne_zero := fun h => h
      zero_of_mul_zero_of_ne_zero := fun {x y} hx hxy => by
        by_cases hy : y = 0
        · exact hy
        · exact False.elim (mul_ne_zero_direct hx hy hxy) }

namespace RingEval

variable {V : Type*} (R : RingEval V)

/-- Right additive identity. -/
theorem add_zero (x : V) : R.eqv (R.add x (R.ofGaussian 0)) x :=
  R.equivalence.eqv_trans (R.arithmetic.add_comm _ _) (R.arithmetic.zero_add x)

/-- Right multiplicative identity. -/
theorem mul_one (x : V) : R.eqv (R.mul x (R.ofGaussian 1)) x :=
  R.equivalence.eqv_trans (R.arithmetic.mul_comm _ _) (R.arithmetic.one_mul x)

/-- Right distributivity. -/
theorem right_distrib (x y z : V) : R.eqv (R.mul (R.add x y) z) (R.add (R.mul x z) (R.mul y z)) :=
  R.equivalence.eqv_trans (R.arithmetic.mul_comm _ _)
    (R.equivalence.eqv_trans (R.arithmetic.left_distrib z x y) (R.equivalence.add_congr (R.arithmetic.mul_comm z x)
      (R.arithmetic.mul_comm z y)))

/-- Helper cancelling a left summand `a` from `(-a) + (a + b) ≈ b`. -/
theorem neg_add_cancel_left (a b : V) : R.eqv (R.add (R.neg a) (R.add a b)) b :=
  R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc (R.neg a) a b))
    (R.equivalence.eqv_trans (R.equivalence.add_congr (R.arithmetic.neg_add_cancel a) (R.equivalence.eqv_refl b))
      (R.arithmetic.zero_add b))

/-- Multiplication by zero on the right yields zero. -/
theorem mul_zero (x : V) : R.eqv (R.mul x (R.ofGaussian 0)) (R.ofGaussian 0) := by
  let a := R.mul x (R.ofGaussian 0)
  have h1 : R.eqv (R.add a a) a :=
    R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.left_distrib x (R.ofGaussian 0) (R.ofGaussian 0)))
      (R.equivalence.mul_congr (R.equivalence.eqv_refl x) (R.arithmetic.zero_add (R.ofGaussian 0)))
  have h2 : R.eqv (R.add (R.neg a) (R.add a a)) (R.add (R.neg a) a) :=
    R.equivalence.add_congr (R.equivalence.eqv_refl (R.neg a)) h1
  exact R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.neg_add_cancel_left a a)) (R.equivalence.eqv_trans h2
    (R.arithmetic.neg_add_cancel a))

/-- Multiplication by zero on the left yields zero. -/
theorem zero_mul (x : V) : R.eqv (R.mul (R.ofGaussian 0) x) (R.ofGaussian 0) :=
  R.equivalence.eqv_trans (R.arithmetic.mul_comm _ _) (R.mul_zero x)

/-- `eqv` transports `isZero`. -/
theorem isZero_of_eqv {x y : V} (h : R.eqv x y) (hy : R.isZero y) : R.isZero x :=
  (R.equivalence.isZero_iff x).mpr (R.equivalence.eqv_trans h ((R.equivalence.isZero_iff y).mp hy))

/-- Right additive inverse. -/
theorem add_neg_cancel (x : V) : R.eqv (R.add x (R.neg x)) (R.ofGaussian 0) :=
  R.equivalence.eqv_trans (R.arithmetic.add_comm _ _) (R.arithmetic.neg_add_cancel x)

/-- `x * (-y) ≈ -(x * y)`. -/
theorem mul_neg (x y : V) : R.eqv (R.mul x (R.neg y)) (R.neg (R.mul x y)) := by
  have hSum : R.eqv (R.add (R.mul x y) (R.mul x (R.neg y))) (R.ofGaussian 0) :=
    R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.left_distrib x y (R.neg y)))
      (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl x) (R.add_neg_cancel y)) (R.mul_zero x))
  have hStep := R.equivalence.add_congr (R.equivalence.eqv_refl (R.neg (R.mul x y))) hSum
  exact R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.neg_add_cancel_left (R.mul x y) (R.mul x (R.neg y))))
    (R.equivalence.eqv_trans hStep (R.add_zero _))

/-- `(-x) * y ≈ -(x * y)`. -/
theorem neg_mul (x y : V) : R.eqv (R.mul (R.neg x) y) (R.neg (R.mul x y)) :=
  R.equivalence.eqv_trans (R.arithmetic.mul_comm _ _) (R.equivalence.eqv_trans (R.mul_neg y x) (R.equivalence.neg_congr
    (R.arithmetic.mul_comm y x)))

/-- `x + y ≈ 0 → y ≈ -x`. -/
theorem eqv_neg_of_add_zero {x y : V} (h : R.eqv (R.add x y) (R.ofGaussian 0)) :
    R.eqv y (R.neg x) := by
  have hStep := R.equivalence.add_congr (R.equivalence.eqv_refl (R.neg x)) h
  exact R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.neg_add_cancel_left x y)) (R.equivalence.eqv_trans hStep
    (R.add_zero _))

/-- `-(x + y) ≈ -x + -y`. -/
theorem neg_add (x y : V) : R.eqv (R.neg (R.add x y)) (R.add (R.neg x) (R.neg y)) := by
  have hSum : R.eqv (R.add (R.add x y) (R.add (R.neg x) (R.neg y))) (R.ofGaussian 0) := by
    have s1 := R.arithmetic.add_assoc x y (R.add (R.neg x) (R.neg y))
    have s2 : R.eqv (R.add y (R.add (R.neg x) (R.neg y))) (R.add (R.neg x) (R.add y (R.neg y))) :=
      R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc y (R.neg x) (R.neg y)))
        (R.equivalence.eqv_trans (R.equivalence.add_congr (R.arithmetic.add_comm y (R.neg x)) (R.equivalence.eqv_refl
          (R.neg y)))
          (R.arithmetic.add_assoc (R.neg x) y (R.neg y)))
    have s3 : R.eqv (R.add y (R.add (R.neg x) (R.neg y))) (R.neg x) :=
      R.equivalence.eqv_trans s2 (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl (R.neg x))
        (R.add_neg_cancel y)) (R.add_zero _))
    exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl x) s3)
      (R.add_neg_cancel x))
  exact R.equivalence.eqv_symm (R.eqv_neg_of_add_zero hSum)

/-- `-(-x) ≈ x`. -/
theorem neg_neg (x : V) : R.eqv (R.neg (R.neg x)) x :=
  R.equivalence.eqv_symm (R.eqv_neg_of_add_zero (R.arithmetic.neg_add_cancel x))

/-- `x - y ≈ 0 → x ≈ y`. -/
theorem eqv_of_sub_zero {x y : V} (h : R.isZero (R.sub x y)) : R.eqv x y := by
  have hAdd : R.eqv (R.add x (R.neg y)) (R.ofGaussian 0) :=
    R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.sub_eq_add_neg x y))
      ((R.equivalence.isZero_iff _).mp h)
  have hStep := R.equivalence.add_congr hAdd (R.equivalence.eqv_refl y)
  have lhs : R.eqv (R.add (R.add x (R.neg y)) y) x :=
    R.equivalence.eqv_trans (R.arithmetic.add_assoc x (R.neg y) y)
      (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl x) (R.arithmetic.neg_add_cancel y))
        (R.add_zero x))
  exact R.equivalence.eqv_trans (R.equivalence.eqv_symm lhs) (R.equivalence.eqv_trans hStep (R.arithmetic.zero_add y))

/-- Left cancellation of a nonzero factor in `RingEval`. -/
theorem eqv_of_mul_cancel_left {c x y : V} (hc : ¬ R.isZero c)
    (h : R.eqv (R.mul c x) (R.mul c y)) : R.eqv x y := by
  have hDiff : R.isZero (R.mul c (R.sub x y)) := by
    apply (R.equivalence.isZero_iff _).mpr
    have s1 := R.equivalence.mul_congr (R.equivalence.eqv_refl c) (R.arithmetic.sub_eq_add_neg x y)
    have s2 := R.arithmetic.left_distrib c x (R.neg y)
    have s3 := R.equivalence.add_congr h (R.mul_neg c y)
    exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2 (R.equivalence.eqv_trans s3 (R.add_neg_cancel _)))
  exact R.eqv_of_sub_zero (R.embedding.zero_of_mul_zero_of_ne_zero hc hDiff)

/-- Right cancellation of a nonzero factor in `RingEval`. -/
theorem eqv_of_mul_cancel_right {c x y : V} (hc : ¬ R.isZero c)
    (h : R.eqv (R.mul x c) (R.mul y c)) : R.eqv x y :=
  R.eqv_of_mul_cancel_left hc (R.equivalence.eqv_trans (R.arithmetic.mul_comm c x) (R.equivalence.eqv_trans h
    (R.arithmetic.mul_comm y c)))

/-- Congruence of `pow`. -/
theorem pow_congr {x y : V} (h : R.eqv x y) : (k : Nat) → R.eqv (R.pow x k) (R.pow y k)
  | 0 => R.equivalence.eqv_trans (R.arithmetic.pow_zero x) (R.equivalence.eqv_symm (R.arithmetic.pow_zero y))
  | k + 1 =>
      R.equivalence.eqv_trans (R.arithmetic.pow_succ x k)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (pow_congr h k) h) (R.equivalence.eqv_symm
          (R.arithmetic.pow_succ y k)))

/-- `pow x (a + b) ≈ mul (pow x a) (pow x b)`. -/
theorem pow_add (x : V) (a : Nat) : (b : Nat) →
    R.eqv (R.pow x (a + b)) (R.mul (R.pow x a) (R.pow x b))
  | 0 => R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.mul_one _))
      (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.equivalence.eqv_symm (R.arithmetic.pow_zero x)))
  | b + 1 =>
      R.equivalence.eqv_trans (R.arithmetic.pow_succ x (a + b))
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (pow_add x a b) (R.equivalence.eqv_refl x))
          (R.equivalence.eqv_trans (R.arithmetic.mul_assoc _ _ _)
            (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.equivalence.eqv_symm (R.arithmetic.pow_succ x b)))))

/-- `pow (mul x y) k ≈ mul (pow x k) (pow y k)`. -/
theorem mul_pow (x y : V) : (k : Nat) →
    R.eqv (R.pow (R.mul x y) k) (R.mul (R.pow x k) (R.pow y k))
  | 0 => R.equivalence.eqv_trans (R.arithmetic.pow_zero _)
      (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.one_mul _))
        (R.equivalence.mul_congr (R.equivalence.eqv_symm (R.arithmetic.pow_zero x)) (R.equivalence.eqv_symm
          (R.arithmetic.pow_zero y))))
  | k + 1 => by
      have ih := mul_pow x y k
      have step1 := R.equivalence.eqv_trans (R.arithmetic.pow_succ (R.mul x y) k) (R.equivalence.mul_congr ih
        (R.equivalence.eqv_refl (R.mul x y)))
      have step2 : R.eqv (R.mul (R.mul (R.pow x k) (R.pow y k)) (R.mul x y))
          (R.mul (R.mul (R.pow x k) x) (R.mul (R.pow y k) y)) := by
        have s1 := R.arithmetic.mul_assoc (R.pow x k) (R.pow y k) (R.mul x y)
        have s2 : R.eqv (R.mul (R.pow y k) (R.mul x y)) (R.mul x (R.mul (R.pow y k) y)) :=
          R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc (R.pow y k) x y))
            (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm (R.pow y k) x)
              (R.equivalence.eqv_refl y))
              (R.arithmetic.mul_assoc x (R.pow y k) y))
        have s3 := R.equivalence.eqv_trans s1 (R.equivalence.mul_congr (R.equivalence.eqv_refl (R.pow x k)) s2)
        exact R.equivalence.eqv_trans s3 (R.equivalence.eqv_symm (R.arithmetic.mul_assoc (R.pow x k) x (R.mul
          (R.pow y k) y)))
      exact R.equivalence.eqv_trans step1 (R.equivalence.eqv_trans step2
        (R.equivalence.mul_congr (R.equivalence.eqv_symm (R.arithmetic.pow_succ x k)) (R.equivalence.eqv_symm
          (R.arithmetic.pow_succ y k))))

/-- `ofGaussian` preserves natural powers. -/
theorem ofGaussian_pow (c : Canonical) : (k : Nat) →
    R.eqv (R.ofGaussian (c ^ k)) (R.pow (R.ofGaussian c) k)
  | 0 => R.equivalence.eqv_symm (R.arithmetic.pow_zero _)
  | k + 1 => by
      rw [_root_.pow_succ]
      exact R.equivalence.eqv_trans (R.embedding.ofGaussian_mul _ _)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (ofGaussian_pow c k) (R.equivalence.eqv_refl _))
          (R.equivalence.eqv_symm (R.arithmetic.pow_succ _ k)))

/-- Product of two nonzero elements is nonzero. -/
theorem mul_ne_zero {x y : V} (hx : ¬ R.isZero x) (hy : ¬ R.isZero y) :
    ¬ R.isZero (R.mul x y) :=
  fun hxy => hy (R.embedding.zero_of_mul_zero_of_ne_zero hx hxy)

/-- Natural powers of a nonzero element are nonzero. -/
theorem pow_ne_zero {x : V} (hx : ¬ R.isZero x) : (k : Nat) → ¬ R.isZero (R.pow x k)
  | 0 => fun h0 =>
      R.embedding.ofGaussian_ne_zero (by decide : (1 : Canonical) ≠ 0)
        (R.isZero_of_eqv (R.equivalence.eqv_symm (R.arithmetic.pow_zero x)) h0)
  | k + 1 => fun hk =>
      R.mul_ne_zero (pow_ne_zero hx k) hx
        (R.isZero_of_eqv (R.equivalence.eqv_symm (R.arithmetic.pow_succ x k)) hk)

/-- If `x ^ k ≈ 0`, then `x ≈ 0`. -/
theorem isZero_of_pow_zero {x : V} {k : Nat} (hk : R.isZero (R.pow x k)) : R.isZero x :=
  R.equivalence.isZero_of_not_not fun hx => R.pow_ne_zero hx k hk

/-- Finite sum in `RingEval`. -/
@[expose] def sumFin : {N : Nat} → (Fin N → V) → V
  | 0, _ => R.ofGaussian 0
  | _ + 1, f => R.add (f 0) (sumFin (fun i => f i.succ))

/-- Congruence of `sumFin`. -/
theorem sumFin_congr : {N : Nat} → {f g : Fin N → V} →
    (∀ i, R.eqv (f i) (g i)) → R.eqv (R.sumFin f) (R.sumFin g)
  | 0, _, _, _ => R.equivalence.eqv_refl _
  | _ + 1, _, _, h => R.equivalence.add_congr (h 0) (sumFin_congr fun i => h i.succ)

/-- Sum of zeros is zero. -/
theorem sumFin_zero : (N : Nat) → R.eqv (R.sumFin (fun _ : Fin N => R.ofGaussian 0)) (R.ofGaussian 0)
  | 0 => R.equivalence.eqv_refl _
  | N + 1 => R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (sumFin_zero N))
      (R.arithmetic.zero_add _)

/-- `sumFin` preserves addition. -/
theorem sumFin_add : {N : Nat} → (f g : Fin N → V) →
    R.eqv (R.sumFin (fun i => R.add (f i) (g i))) (R.add (R.sumFin f) (R.sumFin g))
  | 0, _, _ => R.equivalence.eqv_symm (R.arithmetic.zero_add _)
  | _ + 1, f, g => by
      have ih := sumFin_add (fun i => f i.succ) (fun i => g i.succ)
      have s1 := R.equivalence.add_congr (R.equivalence.eqv_refl (R.add (f 0) (g 0))) ih
      have swap4 : ∀ a b c d : V,
          R.eqv (R.add (R.add a b) (R.add c d)) (R.add (R.add a c) (R.add b d)) := by
        intro a b c d
        have t1 := R.arithmetic.add_assoc a b (R.add c d)
        have t2 : R.eqv (R.add b (R.add c d)) (R.add c (R.add b d)) :=
          R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc b c d))
            (R.equivalence.eqv_trans (R.equivalence.add_congr (R.arithmetic.add_comm b c) (R.equivalence.eqv_refl d))
              (R.arithmetic.add_assoc c b d))
        exact R.equivalence.eqv_trans t1 (R.equivalence.eqv_trans (R.equivalence.add_congr
          (R.equivalence.eqv_refl a) t2) (R.equivalence.eqv_symm (R.arithmetic.add_assoc a c _)))
      exact R.equivalence.eqv_trans s1 (swap4 _ _ _ _)

/-- `sumFin` preserves negation. -/
theorem sumFin_neg : {N : Nat} → (f : Fin N → V) →
    R.eqv (R.sumFin (fun i => R.neg (f i))) (R.neg (R.sumFin f))
  | 0, _ => by
      have h0 : (-0 : Canonical) = 0 := neg_zero
      have eq1 : R.eqv (R.ofGaussian (-0 : Canonical)) (R.neg (R.ofGaussian 0)) := R.embedding.ofGaussian_neg 0
      rw [h0] at eq1
      exact eq1
  | _ + 1, f =>
      R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (sumFin_neg (fun i => f i.succ)))
        (R.equivalence.eqv_symm (R.neg_add _ _))

/-- `sumFin` commutes with left multiplication. -/
theorem sumFin_mul_left (c : V) : {N : Nat} → (f : Fin N → V) →
    R.eqv (R.sumFin (fun i => R.mul c (f i))) (R.mul c (R.sumFin f))
  | 0, _ => R.equivalence.eqv_symm (R.mul_zero c)
  | _ + 1, f =>
      R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (sumFin_mul_left c (fun i =>
        f i.succ)))
        (R.equivalence.eqv_symm (R.arithmetic.left_distrib c _ _))

/-- `sumFin` commutes with right multiplication. -/
theorem sumFin_mul_right (c : V) : {N : Nat} → (f : Fin N → V) →
    R.eqv (R.sumFin (fun i => R.mul (f i) c)) (R.mul (R.sumFin f) c)
  | 0, _ => R.equivalence.eqv_symm (R.zero_mul c)
  | _ + 1, f =>
      R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (sumFin_mul_right c (fun i =>
        f i.succ)))
        (R.equivalence.eqv_symm (R.right_distrib _ _ c))

/-- Swap two nested `sumFin`s. -/
theorem sumFin_swap : {M N : Nat} → (f : Fin M → Fin N → V) →
    R.eqv (R.sumFin (fun i => R.sumFin (fun j => f i j)))
      (R.sumFin (fun j => R.sumFin (fun i => f i j)))
  | 0, N, _ => R.equivalence.eqv_symm (R.sumFin_zero N)
  | _ + 1, _, f =>
      R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (sumFin_swap (fun i j => f i.succ j)))
        (R.equivalence.eqv_symm (R.sumFin_add (fun j => f 0 j) (fun j => R.sumFin (fun i => f i.succ j))))

/-- Kronecker-delta `sumFin` extracts the single entry. -/
theorem sumFin_single : {N : Nat} → (k : Fin N) → (v : V) →
    R.eqv (R.sumFin (fun i : Fin N => if i = k then v else R.ofGaussian 0)) v
  | 0, k, _ => Fin.elim0 k
  | N + 1, k, v => by
      refine Fin.cases ?_ ?_ k
      · unfold sumFin
        dsimp only
        rw [ite_eq_left rfl]
        have zRest : R.eqv (R.sumFin (fun i : Fin N =>
            if i.succ = (0 : Fin (N + 1)) then v else R.ofGaussian 0)) (R.ofGaussian 0) :=
          R.equivalence.eqv_trans (R.sumFin_congr fun i => by
            rw [ite_eq_right (Fin.succ_ne_zero i)]; exact R.equivalence.eqv_refl _) (R.sumFin_zero N)
        exact R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl v) zRest) (R.add_zero v)
      · intro k'
        unfold sumFin
        dsimp only
        rw [ite_eq_right (Fin.succ_ne_zero k').symm]
        have eqRest : R.eqv (R.sumFin (fun i : Fin N => if i.succ = k'.succ then v else R.ofGaussian 0))
            (R.sumFin (fun i : Fin N => if i = k' then v else R.ofGaussian 0)) := by
          apply R.sumFin_congr; intro i
          by_cases h : i = k'
          · rw [ite_eq_left (congrArg Fin.succ h), ite_eq_left h]; exact R.equivalence.eqv_refl _
          · rw [ite_eq_right (fun eq => h (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))), ite_eq_right h]
            exact R.equivalence.eqv_refl _
        exact R.equivalence.eqv_trans (R.arithmetic.zero_add _) (R.equivalence.eqv_trans eqRest (sumFin_single k' v))

/-- `ofGaussian` commutes with `finSum`. -/
theorem ofGaussian_finSum : {N : Nat} → (f : Fin N → Canonical) →
    R.eqv (R.ofGaussian (finSum f)) (R.sumFin (fun i => R.ofGaussian (f i)))
  | 0, _ => R.equivalence.eqv_refl _
  | _ + 1, f =>
      R.equivalence.eqv_trans (R.embedding.ofGaussian_add (f 0) (finSum fun i => f i.succ))
        (R.equivalence.add_congr (R.equivalence.eqv_refl _) (ofGaussian_finSum (fun i => f i.succ)))

/-- Helper casting the index bound of `sumFin` along `X = Y`. -/
private theorem sumFin_cast {X Y : Nat} (hXY : X = Y) (u : Fin X → V) :
    R.eqv (R.sumFin u) (R.sumFin (fun i : Fin Y => u ⟨i.val, hXY ▸ i.isLt⟩)) := by
  subst hXY
  exact R.sumFin_congr fun _ => R.equivalence.eqv_refl _

/-- Split `sumFin` over `A + B` into the prefix `A` and suffix `B`. -/
private theorem sumFin_add_split : (A B : Nat) → (g : Fin (A + B) → V) →
    R.eqv (R.sumFin g)
      (R.add (R.sumFin (fun i : Fin A => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right A B)⟩))
        (R.sumFin (fun j : Fin B => g ⟨A + j.val, Nat.add_lt_add_left j.isLt A⟩)))
  | 0, B, g => by
      have eq0 : 0 + B = B := Nat.zero_add B
      have s1 := R.sumFin_cast eq0 g
      have s2 : R.eqv (R.sumFin fun j : Fin B => g ⟨j.val, eq0.symm ▸ j.isLt⟩)
          (R.sumFin fun j : Fin B => g ⟨0 + j.val, Nat.add_lt_add_left j.isLt 0⟩) :=
        R.sumFin_congr fun j => by
          have eqIdx : (⟨j.val, eq0.symm ▸ j.isLt⟩ : Fin (0 + B)) = ⟨0 + j.val, Nat.add_lt_add_left j.isLt 0⟩ :=
            Fin.ext (Nat.zero_add j.val).symm
          rw [eqIdx]; exact R.equivalence.eqv_refl _
      exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2 (R.equivalence.eqv_symm (R.arithmetic.zero_add _)))
  | A + 1, B, g => by
      have hAssoc : (A + 1) + B = (A + B) + 1 := Nat.succ_add A B
      have s1 := R.sumFin_cast hAssoc g
      let gTail : Fin (A + B) → V := fun i => g ⟨i.val + 1, hAssoc.symm ▸ Nat.succ_lt_succ i.isLt⟩
      have ih := sumFin_add_split A B gTail
      have s2 : R.eqv (R.sumFin fun i : Fin ((A + B) + 1) => g ⟨i.val, hAssoc.symm ▸ i.isLt⟩)
          (R.add (g ⟨0, hAssoc.symm ▸ Nat.zero_lt_succ (A + B)⟩)
            (R.add (R.sumFin fun i : Fin A => gTail ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right A B)⟩)
              (R.sumFin fun j : Fin B => gTail ⟨A + j.val, Nat.add_lt_add_left j.isLt A⟩))) :=
        R.equivalence.add_congr (R.equivalence.eqv_refl _) ih
      have sHead : R.eqv
          (R.add (g ⟨0, hAssoc.symm ▸ Nat.zero_lt_succ (A + B)⟩)
            (R.sumFin fun i : Fin A => gTail ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right A B)⟩))
          (R.sumFin fun i : Fin (A + 1) => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (A + 1) B)⟩) :=
        R.equivalence.add_congr (R.equivalence.eqv_refl _) (R.sumFin_congr fun _ => R.equivalence.eqv_refl _)
      have sTail : R.eqv
          (R.sumFin fun j : Fin B => gTail ⟨A + j.val, Nat.add_lt_add_left j.isLt A⟩)
          (R.sumFin fun j : Fin B => g ⟨(A + 1) + j.val, Nat.add_lt_add_left j.isLt (A + 1)⟩) :=
        R.sumFin_congr fun j => by
          have eqIdx : (⟨(A + j.val) + 1, hAssoc.symm ▸ Nat.succ_lt_succ (Nat.add_lt_add_left j.isLt A)⟩ :
              Fin ((A + 1) + B)) = ⟨(A + 1) + j.val, Nat.add_lt_add_left j.isLt (A + 1)⟩ :=
            Fin.ext (Nat.succ_add A j.val).symm
          change R.eqv (g ⟨(A + j.val) + 1, _⟩) (g ⟨(A + 1) + j.val, _⟩)
          rw [eqIdx]; exact R.equivalence.eqv_refl _
      exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2
        (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
          (R.equivalence.add_congr sHead sTail)))

/-- Product-index sum decomposition `∑_{idx < M * D} f idx ≈ ∑_{q < D} ∑_{r < M} f (q * M + r)`. -/
theorem sumFin_prod (M : Nat) (hM : 0 < M) : (D : Nat) → (f : Fin (M * D) → V) →
    R.eqv (R.sumFin f)
      (R.sumFin (fun q : Fin D => R.sumFin (fun r : Fin M =>
        f ⟨q.val * M + r.val, by
          have h1 : q.val * M + r.val < q.val * M + M := Nat.add_lt_add_left r.isLt _
          have h2 : q.val * M + M = (q.val + 1) * M := by rw [Nat.succ_mul]
          have h3 : (q.val + 1) * M ≤ D * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt q.isLt)
          rw [Nat.mul_comm M D]
          exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩)))
  | 0, _ => R.equivalence.eqv_refl _
  | D + 1, f => by
      have hMul : M * (D + 1) = M + M * D := by rw [Nat.mul_succ, Nat.add_comm]
      let f' : Fin (M + M * D) → V := fun i => f ⟨i.val, hMul.symm ▸ i.isLt⟩
      have s1 := R.sumFin_cast hMul f
      have s2 := R.sumFin_add_split M (M * D) f'
      have ih := sumFin_prod M hM D (fun j : Fin (M * D) => f' ⟨M + j.val, Nat.add_lt_add_left j.isLt M⟩)
      have headEq : R.eqv
          (R.sumFin fun r : Fin M => f' ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right M (M * D))⟩)
          (R.sumFin fun r : Fin M => f ⟨0 * M + r.val, by
            have h0 : 0 * M + r.val = r.val := by rw [Nat.zero_mul, Nat.zero_add]
            rw [h0, hMul]; exact Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right M (M * D))⟩) := by
        apply R.sumFin_congr; intro r
        have h0 : 0 * M + r.val = r.val := by rw [Nat.zero_mul, Nat.zero_add]
        have eqIdx : (⟨r.val, hMul.symm ▸ Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right M (M * D))⟩ : Fin (M * (D + 1))) =
            ⟨0 * M + r.val, by rw [h0, hMul]; exact Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right M (M * D))⟩ :=
          Fin.ext h0.symm
        change R.eqv (f ⟨r.val, _⟩) (f ⟨0 * M + r.val, _⟩)
        rw [eqIdx]; exact R.equivalence.eqv_refl _
      have tailEq : R.eqv
          (R.sumFin fun q : Fin D => R.sumFin fun r : Fin M =>
            f' ⟨M + (q.val * M + r.val), by
              have h1 : q.val * M + r.val < q.val * M + M := Nat.add_lt_add_left r.isLt _
              have h2 : q.val * M + M = (q.val + 1) * M := by rw [Nat.succ_mul]
              have h3 : (q.val + 1) * M ≤ D * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt q.isLt)
              rw [Nat.mul_comm M D]
              exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (h2 ▸ h1) h3) M⟩)
          (R.sumFin fun q : Fin D => R.sumFin fun r : Fin M =>
            f ⟨q.succ.val * M + r.val, by
              have h1 : q.succ.val * M + r.val < q.succ.val * M + M := Nat.add_lt_add_left r.isLt _
              have h2 : q.succ.val * M + M = (q.succ.val + 1) * M := by rw [Nat.succ_mul]
              have h3 : (q.succ.val + 1) * M ≤ (D + 1) * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt q.succ.isLt)
              rw [Nat.mul_comm M (D + 1)]
              exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩) := by
        apply R.sumFin_congr; intro q
        apply R.sumFin_congr; intro r
        have hArith : M + (q.val * M + r.val) = q.succ.val * M + r.val := by
          change M + (q.val * M + r.val) = (q.val + 1) * M + r.val
          rw [Nat.succ_mul, Nat.add_comm (q.val * M) M, Nat.add_assoc]
        dsimp only [f']
        have hEq : f ⟨M + (q.val * M + r.val), hMul.symm ▸ by
              have h1 : q.val * M + r.val < q.val * M + M := Nat.add_lt_add_left r.isLt _
              have h2 : q.val * M + M = (q.val + 1) * M := by rw [Nat.succ_mul]
              have h3 : (q.val + 1) * M ≤ D * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt q.isLt)
              rw [Nat.mul_comm M D]
              exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (h2 ▸ h1) h3) M⟩ =
            f ⟨q.succ.val * M + r.val, by
              have h1 : q.succ.val * M + r.val < q.succ.val * M + M := Nat.add_lt_add_left r.isLt _
              have h2 : q.succ.val * M + M = (q.succ.val + 1) * M := by rw [Nat.succ_mul]
              have h3 : (q.succ.val + 1) * M ≤ (D + 1) * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt q.succ.isLt)
              rw [Nat.mul_comm M (D + 1)]
              exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩ :=
          congrArg f (Fin.ext hArith)
        rw [hEq]
        exact R.equivalence.eqv_refl _
      exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2 (R.equivalence.add_congr headEq
        (R.equivalence.eqv_trans ih tailEq)))

end RingEval

set_option genInjectivity false in
/-- Denominator-free finite-rank integral radical tower
`A_j = R[v_0, ..., v_{j-1}] / (v_i ^ d_i - P_i)` indexed by height `j` and algebraic rank `r`. -/
inductive IntegralTower (n : Nat) : Nat → Nat → Type where
  /-- Height-0 base algebra `A_0 = BasePoly n` (rank `1`). -/
  | nil : IntegralTower n 0 1
  /-- Adjoin an integral radical generator `v_j ^ degree = rel` over `base` of rank `r`. -/
  | snoc {j r : Nat} (base : IntegralTower n j r) (degree : Nat) (degreePos : 0 < degree)
      (rel : Fin r → BasePoly n) : IntegralTower n (j + 1) (r * degree)

/-- The rank `r` of any `IntegralTower n j r` is strictly positive. -/
theorem IntegralTower.rank_pos {n : Nat} : {j r : Nat} → IntegralTower n j r → 0 < r
  | 0, 1, .nil => Nat.zero_lt_one
  | _ + 1, _, .snoc base _ dPos _ => Nat.mul_pos (rank_pos base) dPos

/-- Element of an integral tower algebra of rank `r`. -/
abbrev AlgElem (n r : Nat) := Fin r → BasePoly n

/-- Zero element of rank `r`. -/
@[expose] def algZero (n r : Nat) : AlgElem n r :=
  fun _ => 0

/-- Unit element `1` of rank `r` (sits in basis coordinate `0`). -/
@[expose] def algOne (n r : Nat) : AlgElem n r :=
  fun i => if i.val = 0 then 1 else 0

/-- Basis vector `e_k` of rank `r`. -/
@[expose] def algBasisVec (n r : Nat) (k : Fin r) : AlgElem n r :=
  fun i => if i = k then 1 else 0

/-- Addition in `AlgElem n r`. -/
@[expose] def algAdd {n r : Nat} (u v : AlgElem n r) : AlgElem n r :=
  fun i => u i + v i

/-- Negation in `AlgElem n r`. -/
@[expose] def algNeg {n r : Nat} (u : AlgElem n r) : AlgElem n r :=
  fun i => -u i

/-- Subtraction in `AlgElem n r`. -/
@[expose] def algSub {n r : Nat} (u v : AlgElem n r) : AlgElem n r :=
  fun i => u i - v i

/-- Scalar multiplication by `c : BasePoly n`. -/
@[expose] def algSmul {n r : Nat} (c : BasePoly n) (u : AlgElem n r) : AlgElem n r :=
  fun i => c * u i

/-- Embed a base polynomial `c : BasePoly n` into rank `r` along unit coordinate `0`. -/
@[expose] def algEmbed (n r : Nat) (c : BasePoly n) : AlgElem n r :=
  algSmul c (algOne n r)

/-- Lift an element of rank `r` into rank `r * d` (degree-0 slot). -/
@[expose] def algLift {n r d : Nat} (u : AlgElem n r) : AlgElem n (r * d) :=
  fun idx => if h : idx.val < r then u ⟨idx.val, h⟩ else 0

/-- The newly adjoined generator `v_j` in rank `r * d` (sits in slot `1`, index `r`). -/
@[expose] def algGen (n r d : Nat) : AlgElem n (r * d) :=
  fun idx => if idx.val = r then 1 else 0

/-- Extract slice `q : Fin d` of an element of rank `r * d`. -/
@[expose] def algSlice {n r d : Nat} (u : AlgElem n (r * d)) (q : Fin d) : AlgElem n r :=
  fun i => u ⟨q.val * r + i.val, by
    have h1 : q.val * r + i.val < q.val * r + r := Nat.add_lt_add_left i.isLt _
    have h2 : q.val * r + r = (q.val + 1) * r := by rw [Nat.succ_mul]
    have h3 : (q.val + 1) * r ≤ d * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt q.isLt)
    rw [Nat.mul_comm r d]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩

/-- Exact multiplication in `IntegralTower n j r`, reducing `v_j ^ d ↦ rel` at each stage. -/
@[expose] def algMul {n : Nat} : {j r : Nat} → IntegralTower n j r →
    AlgElem n r → AlgElem n r → AlgElem n r
  | 0, 1, .nil, u, v => fun _ => u 0 * v 0
  | _ + 1, _, .snoc (r := r) base d _ rel, u, v => fun idx =>
      let qTarget := idx.val / r
      let rTarget : Fin r := ⟨idx.val % r, Nat.mod_lt idx.val base.rank_pos⟩
      finSum fun q1 : Fin d => finSum fun q2 : Fin d =>
        if q1.val + q2.val < d then
          if q1.val + q2.val = qTarget then algMul base (algSlice u q1) (algSlice v q2) rTarget
          else 0
        else
          if q1.val + q2.val - d = qTarget then
            algMul base rel (algMul base (algSlice u q1) (algSlice v q2)) rTarget
          else 0

/-- Natural power in `IntegralTower n j r`. -/
@[expose] def algPow {n j r : Nat} (T : IntegralTower n j r) (u : AlgElem n r) : Nat → AlgElem n r
  | 0 => algOne n r
  | k + 1 => algMul T (algPow T u k) u

/-- Left-multiplication `r × r` matrix `M_W` over `BasePoly n`: column `k` is `W * e_k`. -/
@[expose] def mulMat {n j r : Nat} (T : IntegralTower n j r) (W : AlgElem n r) : Mat (BasePoly n) r :=
  fun i k => algMul T W (algBasisVec n r k) i

/-- Apply a univariate polynomial `p : UniPoly (BasePoly n)` to `W` via column `0` of `evalPolyMat`. -/
@[expose] def algPolyApply {n j r : Nat} (T : IntegralTower n j r) (W : AlgElem n r)
    (p : UniPoly (BasePoly n)) : AlgElem n r :=
  fun i => evalPolyMat (mulMat T W) p i ⟨0, T.rank_pos⟩

section EvaluationHom

variable {V : Type*} (R : RingEval V)

/-- Evaluate the monomial basis of `IntegralTower n j r` at an integral tuple `v : Fin j → V`. -/
@[expose] def evalBasis {n : Nat} : {j r : Nat} → IntegralTower n j r → (Fin j → V) → Fin r → V
  | 0, 1, .nil, _, _ => R.ofGaussian 1
  | j + 1, _, .snoc (r := r) base _ _ _, v, idx =>
      let q := idx.val / r
      let i : Fin r := ⟨idx.val % r, Nat.mod_lt idx.val base.rank_pos⟩
      R.mul (evalBasis base (fun k => v k.castSucc) i) (R.pow (v ⟨j, Nat.lt_succ_self j⟩) q)

/-- `evalBasis` is congruent in the integral tuple `v`. -/
theorem evalBasis_congr {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) →
    {v1 v2 : Fin j → V} → (∀ k, R.eqv (v1 k) (v2 k)) →
    ∀ idx : Fin r, R.eqv (evalBasis R T v1 idx) (evalBasis R T v2 idx)
  | 0, 1, .nil, _, _, _, _ => R.equivalence.eqv_refl _
  | j + 1, _, .snoc base _ _ _, _, _, hv, _ =>
      R.equivalence.mul_congr
        (evalBasis_congr base (fun k => hv k.castSucc) _)
        (R.pow_congr (hv ⟨j, Nat.lt_succ_self j⟩) _)

/-- Basis index `0` always evaluates to `1`. -/
theorem evalBasis_zero {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) → (v : Fin j → V) →
    R.eqv (evalBasis R T v ⟨0, T.rank_pos⟩) (R.ofGaussian 1)
  | 0, 1, .nil, _ => R.equivalence.eqv_refl _
  | _ + 1, _, .snoc (r := r) base _ _ _, v => by
      change R.eqv (R.mul (evalBasis R base (fun i => v i.castSucc) ⟨0 % r, _⟩)
          (R.pow (v _) (0 / r))) (R.ofGaussian 1)
      have hMod : (⟨0 % r, Nat.mod_lt 0 base.rank_pos⟩ : Fin r) = ⟨0, base.rank_pos⟩ :=
        Fin.ext (Nat.zero_mod r)
      have hDiv : 0 / r = 0 := Nat.zero_div r
      rw [hMod, hDiv]
      exact R.equivalence.eqv_trans (R.equivalence.mul_congr (evalBasis_zero base _) (R.arithmetic.pow_zero _))
        (R.arithmetic.one_mul _)

/-- Evaluate an algebra element `w : AlgElem n r` at exact base point `a : Fin n → Canonical`
and integral radical tuple `v : Fin j → V`. -/
@[expose] def evalAlg {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (w : AlgElem n r) : V :=
  R.sumFin fun idx => R.mul (R.ofGaussian ((w idx).eval a)) (evalBasis R T v idx)

/-- `evalAlg` is congruent in the integral tuple `v`. -/
theorem evalAlg_congr_v {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    {v1 v2 : Fin j → V} (hv : ∀ k, R.eqv (v1 k) (v2 k)) (w : AlgElem n r) :
    R.eqv (evalAlg R T a v1 w) (evalAlg R T a v2 w) :=
  R.sumFin_congr fun idx => R.equivalence.mul_congr (R.equivalence.eqv_refl _) (evalBasis_congr R T hv idx)

/-- Validity of an integral radical tuple `v : Fin j → V` for `T` over `a : Fin n → Canonical`:
every stage satisfies `v_i ^ d_i ≈ evalAlg T_i a v_{<i} rel_i`. -/
@[expose] def ValidIntegral {n : Nat} : {j r : Nat} → IntegralTower n j r →
    (Fin n → Canonical) → (Fin j → V) → Prop
  | 0, 1, .nil, _, _ => True
  | j + 1, _, .snoc base d _ rel, a, v =>
      let vInit : Fin j → V := fun i => v i.castSucc
      let vLast : V := v ⟨j, Nat.lt_succ_self j⟩
      ValidIntegral base a vInit ∧ R.eqv (R.pow vLast d) (evalAlg R base a vInit rel)

/-- `ValidIntegral` transports across pointwise `R.eqv` on `v`. -/
theorem ValidIntegral.congr {n : Nat} : {j r : Nat} → {T : IntegralTower n j r} →
    {a : Fin n → Canonical} → {v1 v2 : Fin j → V} →
    (∀ k, R.eqv (v1 k) (v2 k)) → ValidIntegral R T a v1 → ValidIntegral R T a v2
  | 0, 1, .nil, _, _, _, _, _ => True.intro
  | j + 1, _, .snoc base d _ rel, a, _, _, hv, hVal => by
      obtain ⟨hBase, hLast⟩ := hVal
      exact ⟨ValidIntegral.congr (fun k => hv k.castSucc) hBase,
        R.equivalence.eqv_trans (R.pow_congr (R.equivalence.eqv_symm (hv ⟨j, Nat.lt_succ_self j⟩)) d)
          (R.equivalence.eqv_trans hLast (evalAlg_congr_v R base a (fun k => hv k.castSucc) rel))⟩

/-- `evalAlg` of `algZero` is `0`. -/
theorem evalAlg_zero {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical) (v : Fin j → V) :
    R.eqv (evalAlg R T a v (algZero n r)) (R.ofGaussian 0) := by
  unfold evalAlg algZero
  exact R.equivalence.eqv_trans (R.sumFin_congr fun _ => by
    change R.eqv (R.mul (R.ofGaussian ((Sparse.zero (arity := n)).eval a)) _) _
    rw [Sparse.eval_zero]; exact R.zero_mul _) (R.sumFin_zero r)

/-- `evalAlg` of `algOne` is `1`. -/
theorem evalAlg_one {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical) (v : Fin j → V) :
    R.eqv (evalAlg R T a v (algOne n r)) (R.ofGaussian 1) := by
  unfold evalAlg algOne
  have eqDelta : R.eqv
      (R.sumFin fun idx : Fin r =>
        R.mul (R.ofGaussian ((if idx.val = 0 then (1 : BasePoly n) else 0).eval a)) (evalBasis R T v idx))
      (R.sumFin fun idx : Fin r =>
        if idx = ⟨0, T.rank_pos⟩ then R.ofGaussian 1 else R.ofGaussian 0) := by
    apply R.sumFin_congr; intro idx
    by_cases h : idx = ⟨0, T.rank_pos⟩
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      change R.eqv (R.mul (R.ofGaussian ((Sparse.constant (arity := n) (1 : Canonical)).eval a)) _) _
      rw [Sparse.eval_constant]
      exact R.equivalence.eqv_trans (R.arithmetic.one_mul _) (evalBasis_zero R T v)
    · have hv : idx.val ≠ 0 := fun eq => h (Fin.ext eq)
      rw [ite_eq_right hv, ite_eq_right h]
      change R.eqv (R.mul (R.ofGaussian ((Sparse.zero (arity := n)).eval a)) _) _
      rw [Sparse.eval_zero]; exact R.zero_mul _
  exact R.equivalence.eqv_trans eqDelta (R.sumFin_single ⟨0, T.rank_pos⟩ (R.ofGaussian 1))

/-- `evalAlg` of `algBasisVec k` is `evalBasis R T v k`. -/
theorem evalAlg_basisVec {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (k : Fin r) :
    R.eqv (evalAlg R T a v (algBasisVec n r k)) (evalBasis R T v k) := by
  unfold evalAlg algBasisVec
  have eqDelta : R.eqv
      (R.sumFin fun idx : Fin r =>
        R.mul (R.ofGaussian ((if idx = k then (1 : BasePoly n) else 0).eval a)) (evalBasis R T v idx))
      (R.sumFin fun idx : Fin r =>
        if idx = k then evalBasis R T v k else R.ofGaussian 0) := by
    apply R.sumFin_congr; intro idx
    by_cases h : idx = k
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      change R.eqv (R.mul (R.ofGaussian ((Sparse.constant (arity := n) (1 : Canonical)).eval a)) _) _
      rw [Sparse.eval_constant]
      exact R.arithmetic.one_mul _
    · rw [ite_eq_right h, ite_eq_right h]
      change R.eqv (R.mul (R.ofGaussian ((Sparse.zero (arity := n)).eval a)) _) _
      rw [Sparse.eval_zero]; exact R.zero_mul _
  exact R.equivalence.eqv_trans eqDelta (R.sumFin_single k (evalBasis R T v k))

/-- `evalAlg` preserves addition. -/
theorem evalAlg_add {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (u w : AlgElem n r) :
    R.eqv (evalAlg R T a v (algAdd u w)) (R.add (evalAlg R T a v u) (evalAlg R T a v w)) := by
  unfold evalAlg algAdd
  have each : ∀ idx, R.eqv (R.mul (R.ofGaussian ((u idx + w idx).eval a)) (evalBasis R T v idx))
      (R.add (R.mul (R.ofGaussian ((u idx).eval a)) (evalBasis R T v idx))
        (R.mul (R.ofGaussian ((w idx).eval a)) (evalBasis R T v idx))) := by
    intro idx
    change R.eqv (R.mul (R.ofGaussian ((Sparse.add (u idx) (w idx)).eval a)) _) _
    rw [Sparse.eval_add]
    exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.embedding.ofGaussian_add _ _) (R.equivalence.eqv_refl _))
      (R.right_distrib _ _ _)
  exact R.equivalence.eqv_trans (R.sumFin_congr each) (R.sumFin_add _ _)

/-- `evalAlg` preserves negation. -/
theorem evalAlg_neg {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (u : AlgElem n r) :
    R.eqv (evalAlg R T a v (algNeg u)) (R.neg (evalAlg R T a v u)) := by
  unfold evalAlg algNeg
  have each : ∀ idx, R.eqv (R.mul (R.ofGaussian ((-u idx).eval a)) (evalBasis R T v idx))
      (R.neg (R.mul (R.ofGaussian ((u idx).eval a)) (evalBasis R T v idx))) := by
    intro idx
    change R.eqv (R.mul (R.ofGaussian ((Sparse.neg (u idx)).eval a)) _) _
    rw [Sparse.eval_neg]
    exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.embedding.ofGaussian_neg _) (R.equivalence.eqv_refl _))
      (R.neg_mul _ _)
  exact R.equivalence.eqv_trans (R.sumFin_congr each) (R.sumFin_neg _)

/-- `evalAlg` preserves subtraction. -/
theorem evalAlg_sub {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (u w : AlgElem n r) :
    R.eqv (evalAlg R T a v (algSub u w)) (R.sub (evalAlg R T a v u) (evalAlg R T a v w)) := by
  have subEq : ∀ idx, algSub u w idx = algAdd u (algNeg w) idx := fun idx => sub_eq_add_neg _ _
  have c1 : R.eqv (evalAlg R T a v (algSub u w)) (evalAlg R T a v (algAdd u (algNeg w))) :=
    R.sumFin_congr fun idx => by rw [subEq idx]; exact R.equivalence.eqv_refl _
  exact R.equivalence.eqv_trans c1
    (R.equivalence.eqv_trans (evalAlg_add R T a v u (algNeg w))
      (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (evalAlg_neg R T a v w))
        (R.equivalence.eqv_symm (R.arithmetic.sub_eq_add_neg _ _))))

/-- `evalAlg` preserves base scalar multiplication. -/
theorem evalAlg_smul {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (c : BasePoly n) (u : AlgElem n r) :
    R.eqv (evalAlg R T a v (algSmul c u)) (R.mul (R.ofGaussian (c.eval a)) (evalAlg R T a v u)) := by
  unfold evalAlg algSmul
  have each : ∀ idx, R.eqv (R.mul (R.ofGaussian ((c * u idx).eval a)) (evalBasis R T v idx))
      (R.mul (R.ofGaussian (c.eval a)) (R.mul (R.ofGaussian ((u idx).eval a)) (evalBasis R T v idx))) := by
    intro idx
    rw [basePoly_eval_mul]
    exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.embedding.ofGaussian_mul _ _) (R.equivalence.eqv_refl _))
      (R.arithmetic.mul_assoc _ _ _)
  exact R.equivalence.eqv_trans (R.sumFin_congr each) (R.sumFin_mul_left _ _)

/-- `evalAlg` of `algEmbed c` is `R.ofGaussian (c.eval a)`. -/
theorem evalAlg_embed {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (c : BasePoly n) :
    R.eqv (evalAlg R T a v (algEmbed n r c)) (R.ofGaussian (c.eval a)) :=
  R.equivalence.eqv_trans (evalAlg_smul R T a v c (algOne n r))
    (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (evalAlg_one R T a v)) (R.mul_one _))

/-- Evaluation of a `.snoc` element decomposes by slices `q : Fin d`. -/
theorem evalAlg_snoc_eq_slices {n j r : Nat} (base : IntegralTower n j r) (d : Nat) (dPos : 0 < d)
    (rel : AlgElem n r) (a : Fin n → Canonical) (v : Fin (j + 1) → V)
    (u : AlgElem n (r * d)) :
    R.eqv (evalAlg R (.snoc base d dPos rel) a v u)
      (R.sumFin fun q : Fin d =>
        R.mul (evalAlg R base a (fun i => v i.castSucc) (algSlice u q))
          (R.pow (v ⟨j, Nat.lt_succ_self j⟩) q.val)) := by
  unfold evalAlg
  have prodSplit := R.sumFin_prod r base.rank_pos d
    (fun idx => R.mul (R.ofGaussian ((u idx).eval a)) (evalBasis R (.snoc base d dPos rel) v idx))
  refine R.equivalence.eqv_trans prodSplit (R.sumFin_congr fun q => ?_)
  refine R.equivalence.eqv_trans (R.sumFin_congr fun i => ?_) (R.sumFin_mul_right _ _)
  have hDiv : (q.val * r + i.val) / r = q.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ base.rank_pos,
      Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hMod : (⟨(q.val * r + i.val) % r, Nat.mod_lt _ base.rank_pos⟩ : Fin r) = i :=
    Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])
  change R.eqv (R.mul (R.ofGaussian ((algSlice u q i).eval a))
      (R.mul (evalBasis R base (fun k => v k.castSucc)
          ⟨(q.val * r + i.val) % r, _⟩)
        (R.pow (v ⟨j, Nat.lt_succ_self j⟩) ((q.val * r + i.val) / r)))) _
  rw [hDiv, hMod]
  exact R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _)

/-- `evalAlg` of `algLift u` agrees with `evalAlg base u`. -/
theorem evalAlg_lift {n j r : Nat} (base : IntegralTower n j r) (d : Nat) (dPos : 0 < d)
    (rel : AlgElem n r) (a : Fin n → Canonical) (v : Fin (j + 1) → V) (u : AlgElem n r) :
    R.eqv (evalAlg R (.snoc base d dPos rel) a v (algLift u))
      (evalAlg R base a (fun i => v i.castSucc) u) := by
  refine R.equivalence.eqv_trans (evalAlg_snoc_eq_slices R base d dPos rel a v (algLift u)) ?_
  have eqDelta : R.eqv
      (R.sumFin fun q : Fin d =>
        R.mul (evalAlg R base a (fun i => v i.castSucc) (algSlice (algLift (d := d) u) q))
          (R.pow (v ⟨j, Nat.lt_succ_self j⟩) q.val))
      (R.sumFin fun q : Fin d =>
        if q = ⟨0, dPos⟩ then evalAlg R base a (fun i => v i.castSucc) u else R.ofGaussian 0) := by
    apply R.sumFin_congr; intro q
    by_cases hq : q = ⟨0, dPos⟩
    · subst hq
      rw [ite_eq_left rfl]
      have sliceEq : ∀ i : Fin r, algSlice (algLift (d := d) u) ⟨0, dPos⟩ i = u i := by
        intro i
        unfold algSlice algLift
        have hLt : 0 * r + i.val < r := by rw [Nat.zero_mul, Nat.zero_add]; exact i.isLt
        rw [dite_eq_left hLt]
        exact congrArg u (Fin.ext (by dsimp only; rw [Nat.zero_mul, Nat.zero_add]))
      have s1 : R.eqv (evalAlg R base a (fun i => v i.castSucc) (algSlice (algLift (d := d) u) ⟨0, dPos⟩))
          (evalAlg R base a (fun i => v i.castSucc) u) :=
        R.sumFin_congr fun i => by rw [sliceEq i]; exact R.equivalence.eqv_refl _
      exact R.equivalence.eqv_trans (R.equivalence.mul_congr s1 (R.arithmetic.pow_zero _)) (R.mul_one _)
    · rw [ite_eq_right hq]
      have hqPos : 0 < q.val := Nat.pos_of_ne_zero fun eq => hq (Fin.ext eq)
      have sliceZero : ∀ i : Fin r, algSlice (algLift (d := d) u) q i = 0 := by
        intro i
        unfold algSlice algLift
        have hGe : r ≤ q.val * r + i.val :=
          Nat.le_trans (Nat.le_mul_of_pos_left r hqPos) (Nat.le_add_right _ _)
        rw [dite_eq_right (Nat.not_lt_of_ge hGe)]
      have s1 : R.eqv (evalAlg R base a (fun i => v i.castSucc) (algSlice (algLift (d := d) u) q)) (R.ofGaussian 0) :=
        R.equivalence.eqv_trans (R.sumFin_congr fun i => by rw [sliceZero i]; exact R.equivalence.eqv_refl _)
          (evalAlg_zero R base a _)
      exact R.equivalence.eqv_trans (R.equivalence.mul_congr s1 (R.equivalence.eqv_refl _)) (R.zero_mul _)
  exact R.equivalence.eqv_trans eqDelta (R.sumFin_single ⟨0, dPos⟩ _)

/-- `evalAlg` of `algGen` equals the top radical `v_j` whenever `2 ≤ d`. -/
theorem evalAlg_gen {n j r : Nat} (base : IntegralTower n j r) (d : Nat) (dPos : 0 < d)
    (dGeTwo : 2 ≤ d) (rel : AlgElem n r) (a : Fin n → Canonical) (v : Fin (j + 1) → V) :
    R.eqv (evalAlg R (.snoc base d dPos rel) a v (algGen n r d))
      (v ⟨j, Nat.lt_succ_self j⟩) := by
  have h1Lt : 1 < d := Nat.lt_of_lt_of_le (by decide : 1 < 2) dGeTwo
  refine R.equivalence.eqv_trans (evalAlg_snoc_eq_slices R base d dPos rel a v (algGen n r d)) ?_
  have eqDelta : R.eqv
      (R.sumFin fun q : Fin d =>
        R.mul (evalAlg R base a (fun i => v i.castSucc) (algSlice (algGen n r d) q))
          (R.pow (v ⟨j, Nat.lt_succ_self j⟩) q.val))
      (R.sumFin fun q : Fin d =>
        if q = ⟨1, h1Lt⟩ then v ⟨j, Nat.lt_succ_self j⟩ else R.ofGaussian 0) := by
    apply R.sumFin_congr; intro q
    by_cases hq : q = ⟨1, h1Lt⟩
    · subst hq
      rw [ite_eq_left rfl]
      have sliceOne : ∀ i : Fin r, algSlice (algGen n r d) ⟨1, h1Lt⟩ i = algOne n r i := by
        intro i
        unfold algSlice algGen algOne
        change (if 1 * r + i.val = r then (1 : BasePoly n) else 0) = if i.val = 0 then 1 else 0
        rw [Nat.one_mul]
        by_cases hi : i.val = 0
        · rw [hi, Nat.add_zero, ite_eq_left rfl, ite_eq_left rfl]
        · have hNe : r + i.val ≠ r := fun eq =>
            hi (Nat.add_left_cancel (eq.trans (Nat.add_zero r).symm))
          rw [ite_eq_right hNe, ite_eq_right hi]
      have s1 : R.eqv (evalAlg R base a (fun i => v i.castSucc) (algSlice (algGen n r d) ⟨1, h1Lt⟩))
          (R.ofGaussian 1) :=
        R.equivalence.eqv_trans (R.sumFin_congr fun i => by rw [sliceOne i]; exact R.equivalence.eqv_refl _)
          (evalAlg_one R base a _)
      have pow1 : R.eqv (R.pow (v ⟨j, Nat.lt_succ_self j⟩) 1) (v ⟨j, Nat.lt_succ_self j⟩) :=
        R.equivalence.eqv_trans (R.arithmetic.pow_succ _ 0)
          (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.pow_zero _) (R.equivalence.eqv_refl _))
            (R.arithmetic.one_mul _))
      exact R.equivalence.eqv_trans (R.equivalence.mul_congr s1 pow1) (R.arithmetic.one_mul _)
    · rw [ite_eq_right hq]
      have sliceZero : ∀ i : Fin r, algSlice (algGen n r d) q i = 0 := by
        intro i
        unfold algSlice algGen
        change (if q.val * r + i.val = r then (1 : BasePoly n) else 0) = 0
        have hNe : q.val * r + i.val ≠ r := by
          intro eq
          have hDiv := congrArg (fun x => x / r) eq
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ base.rank_pos,
            Nat.div_eq_of_lt i.isLt, Nat.zero_add, Nat.div_self base.rank_pos] at hDiv
          exact hq (Fin.ext hDiv)
        rw [ite_eq_right hNe]
      have s1 : R.eqv (evalAlg R base a (fun i => v i.castSucc) (algSlice (algGen n r d) q))
          (R.ofGaussian 0) :=
        R.equivalence.eqv_trans (R.sumFin_congr fun i => by rw [sliceZero i]; exact R.equivalence.eqv_refl _)
          (evalAlg_zero R base a _)
      exact R.equivalence.eqv_trans (R.equivalence.mul_congr s1 (R.equivalence.eqv_refl _)) (R.zero_mul _)
  exact R.equivalence.eqv_trans eqDelta (R.sumFin_single ⟨1, h1Lt⟩ _)

/-- `evalAlg` preserves `algMul` whenever `ValidIntegral R T a v` holds. -/
theorem evalAlg_mul {n j r : Nat} (T : IntegralTower n j r) :
    ∀ (a : Fin n → Canonical) (v : Fin j → V), ValidIntegral R T a v → (u w : AlgElem n r) →
    R.eqv (evalAlg R T a v (algMul T u w)) (R.mul (evalAlg R T a v u) (evalAlg R T a v w)) := by
  induction T with
  | nil =>
      intro a _ _ u w
      change R.eqv
        (R.add (R.mul (R.ofGaussian ((u 0 * w 0).eval a)) (R.ofGaussian 1)) (R.ofGaussian 0))
        (R.mul
          (R.add (R.mul (R.ofGaussian ((u 0).eval a)) (R.ofGaussian 1)) (R.ofGaussian 0))
          (R.add (R.mul (R.ofGaussian ((w 0).eval a)) (R.ofGaussian 1)) (R.ofGaussian 0)))
      rw [basePoly_eval_mul]
      have lhs : R.eqv (R.add (R.mul (R.ofGaussian ((u 0).eval a * (w 0).eval a)) (R.ofGaussian 1)) (R.ofGaussian 0))
          (R.mul (R.ofGaussian ((u 0).eval a)) (R.ofGaussian ((w 0).eval a))) :=
        R.equivalence.eqv_trans (R.add_zero _)
          (R.equivalence.eqv_trans (R.mul_one _) (R.embedding.ofGaussian_mul ((u 0).eval a) ((w 0).eval a)))
      have r1 : R.eqv (R.add (R.mul (R.ofGaussian ((u 0).eval a)) (R.ofGaussian 1)) (R.ofGaussian 0))
          (R.ofGaussian ((u 0).eval a)) :=
        R.equivalence.eqv_trans (R.add_zero _) (R.mul_one _)
      have r2 : R.eqv (R.add (R.mul (R.ofGaussian ((w 0).eval a)) (R.ofGaussian 1)) (R.ofGaussian 0))
          (R.ofGaussian ((w 0).eval a)) :=
        R.equivalence.eqv_trans (R.add_zero _) (R.mul_one _)
      exact R.equivalence.eqv_trans lhs (R.equivalence.eqv_symm (R.equivalence.mul_congr r1 r2))
  | @snoc j r base d dPos rel ih =>
      intro a v hValid u w
      obtain ⟨hBaseValid, hRel⟩ := hValid
      let vInit : Fin j → V := fun i => v i.castSucc
      let vLast : V := v ⟨j, Nat.lt_succ_self j⟩
      have lhsSplit := evalAlg_snoc_eq_slices R base d dPos rel a v (algMul (.snoc base d dPos rel) u w)
      have rhsU := evalAlg_snoc_eq_slices R base d dPos rel a v u
      have rhsW := evalAlg_snoc_eq_slices R base d dPos rel a v w
      have eachSlice : ∀ q : Fin d,
          R.eqv (R.mul (evalAlg R base a vInit (algSlice (algMul (.snoc base d dPos rel) u w) q))
              (R.pow vLast q.val))
            (R.sumFin fun q1 : Fin d => R.sumFin fun q2 : Fin d =>
              if q1.val + q2.val < d then
                if q1.val + q2.val = q.val then
                  R.mul (R.mul (evalAlg R base a vInit (algSlice u q1))
                      (evalAlg R base a vInit (algSlice w q2)))
                    (R.pow vLast q.val)
                else R.ofGaussian 0
              else
                if q1.val + q2.val - d = q.val then
                  R.mul (R.mul (evalAlg R base a vInit rel)
                      (R.mul (evalAlg R base a vInit (algSlice u q1))
                        (evalAlg R base a vInit (algSlice w q2))))
                    (R.pow vLast q.val)
                else R.ofGaussian 0) := by
        intro q
        have evalFinSum : ∀ (i : Fin r),
            R.eqv (R.ofGaussian ((algSlice (algMul (.snoc base d dPos rel) u w) q i).eval a))
              (R.sumFin fun q1 : Fin d => R.sumFin fun q2 : Fin d =>
                if q1.val + q2.val < d then
                  if q1.val + q2.val = q.val then
                    R.ofGaussian ((algMul base (algSlice u q1) (algSlice w q2) i).eval a)
                  else R.ofGaussian 0
                else
                  if q1.val + q2.val - d = q.val then
                    R.ofGaussian ((algMul base rel (algMul base (algSlice u q1) (algSlice w q2)) i).eval a)
                  else R.ofGaussian 0) := by
          intro i
          have hDiv : (q.val * r + i.val) / r = q.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ base.rank_pos,
              Nat.div_eq_of_lt i.isLt, Nat.zero_add]
          have hMod : (⟨(q.val * r + i.val) % r, Nat.mod_lt _ base.rank_pos⟩ : Fin r) = i :=
            Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])
          have evalFS : ∀ {M : Nat} (g : Fin M → BasePoly n),
              (finSum g).eval a = finSum (fun k => (g k).eval a) := by
            intro M; induction M with
            | zero => intro _; exact Sparse.eval_zero a
            | succ M ih =>
                intro g
                change (Sparse.add (g 0) (finSum fun k => g k.succ)).eval a = _
                rw [Sparse.eval_add, ih]; rfl
          have hSliceEq : algSlice (algMul (.snoc base d dPos rel) u w) q i =
              finSum fun q1 : Fin d => finSum fun q2 : Fin d =>
                if q1.val + q2.val < d then
                  if q1.val + q2.val = (q.val * r + i.val) / r then
                    algMul base (algSlice u q1) (algSlice w q2)
                      ⟨(q.val * r + i.val) % r, Nat.mod_lt _ base.rank_pos⟩
                  else 0
                else
                  if q1.val + q2.val - d = (q.val * r + i.val) / r then
                    algMul base rel (algMul base (algSlice u q1) (algSlice w q2))
                      ⟨(q.val * r + i.val) % r, Nat.mod_lt _ base.rank_pos⟩
                  else 0 := rfl
          rw [hSliceEq, evalFS]
          refine R.equivalence.eqv_trans (R.ofGaussian_finSum _) (R.sumFin_congr fun q1 => ?_)
          rw [evalFS]
          refine R.equivalence.eqv_trans (R.ofGaussian_finSum _) (R.sumFin_congr fun q2 => ?_)
          rw [hDiv, hMod]
          by_cases hLt : q1.val + q2.val < d
          · rw [ite_eq_left hLt, ite_eq_left hLt]
            by_cases hEq : q1.val + q2.val = q.val
            · rw [ite_eq_left hEq, ite_eq_left hEq]; exact R.equivalence.eqv_refl _
            · rw [ite_eq_right hEq, ite_eq_right hEq]
              change R.eqv (R.ofGaussian ((Sparse.zero (arity := n)).eval a)) _
              rw [Sparse.eval_zero]; exact R.equivalence.eqv_refl _
          · rw [ite_eq_right hLt, ite_eq_right hLt]
            by_cases hEq : q1.val + q2.val - d = q.val
            · rw [ite_eq_left hEq, ite_eq_left hEq]; exact R.equivalence.eqv_refl _
            · rw [ite_eq_right hEq, ite_eq_right hEq]
              change R.eqv (R.ofGaussian ((Sparse.zero (arity := n)).eval a)) _
              rw [Sparse.eval_zero]; exact R.equivalence.eqv_refl _
        unfold evalAlg
        have step1 : R.eqv
            (R.sumFin fun i : Fin r =>
              R.mul (R.ofGaussian ((algSlice (algMul (.snoc base d dPos rel) u w) q i).eval a))
                (evalBasis R base vInit i))
            (R.sumFin fun q1 : Fin d => R.sumFin fun q2 : Fin d =>
              R.sumFin fun i : Fin r =>
                R.mul (if q1.val + q2.val < d then
                    if q1.val + q2.val = q.val then
                      R.ofGaussian ((algMul base (algSlice u q1) (algSlice w q2) i).eval a)
                    else R.ofGaussian 0
                  else
                    if q1.val + q2.val - d = q.val then
                      R.ofGaussian ((algMul base rel (algMul base (algSlice u q1) (algSlice w q2)) i).eval a)
                    else R.ofGaussian 0) (evalBasis R base vInit i)) := by
          let F : Fin r → Fin d → Fin d → V := fun i q1 q2 =>
            if q1.val + q2.val < d then
              if q1.val + q2.val = q.val then
                R.ofGaussian ((algMul base (algSlice u q1) (algSlice w q2) i).eval a)
              else R.ofGaussian 0
            else
              if q1.val + q2.val - d = q.val then
                R.ofGaussian ((algMul base rel (algMul base (algSlice u q1) (algSlice w q2)) i).eval a)
              else R.ofGaussian 0
          have s1 : R.eqv
              (R.sumFin fun i : Fin r =>
                R.mul (R.ofGaussian ((algSlice (algMul (.snoc base d dPos rel) u w) q i).eval a))
                  (evalBasis R base vInit i))
              (R.sumFin fun i : Fin r => R.sumFin fun q1 : Fin d =>
                R.mul (R.sumFin fun q2 : Fin d => F i q1 q2) (evalBasis R base vInit i)) :=
            R.sumFin_congr fun i =>
              R.equivalence.eqv_trans (R.equivalence.mul_congr (evalFinSum i) (R.equivalence.eqv_refl
                (evalBasis R base vInit i)))
                (R.equivalence.eqv_symm (R.sumFin_mul_right (evalBasis R base vInit i)
                  (fun q1 => R.sumFin fun q2 => F i q1 q2)))
          have s2 := R.sumFin_swap (fun i q1 =>
            R.mul (R.sumFin fun q2 : Fin d => F i q1 q2) (evalBasis R base vInit i))
          have s3 : R.eqv
              (R.sumFin fun q1 : Fin d => R.sumFin fun i : Fin r =>
                R.mul (R.sumFin fun q2 : Fin d => F i q1 q2) (evalBasis R base vInit i))
              (R.sumFin fun q1 : Fin d => R.sumFin fun q2 : Fin d => R.sumFin fun i : Fin r =>
                R.mul (F i q1 q2) (evalBasis R base vInit i)) :=
            R.sumFin_congr fun q1 =>
              R.equivalence.eqv_trans
                (R.sumFin_congr fun i => R.equivalence.eqv_symm (R.sumFin_mul_right (evalBasis R base vInit i)
                  (F i q1)))
                (R.sumFin_swap (fun i q2 => R.mul (F i q1 q2) (evalBasis R base vInit i)))
          exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2 s3)
        have step2 := R.equivalence.eqv_trans (R.equivalence.mul_congr step1 (R.equivalence.eqv_refl
          (R.pow vLast q.val)))
          (R.equivalence.eqv_symm (R.sumFin_mul_right (R.pow vLast q.val) _))
        refine R.equivalence.eqv_trans step2 (R.sumFin_congr fun q1 => ?_)
        refine R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.sumFin_mul_right _ _)) (R.sumFin_congr fun q2 => ?_)
        by_cases hLt : q1.val + q2.val < d
        · rw [ite_eq_left hLt]
          by_cases hEq : q1.val + q2.val = q.val
          · rw [ite_eq_left hEq]
            refine R.equivalence.eqv_trans (R.equivalence.mul_congr (R.sumFin_congr fun i => ?_)
              (R.equivalence.eqv_refl _))
              (R.equivalence.mul_congr (ih a vInit hBaseValid (algSlice u q1) (algSlice w q2))
                (R.equivalence.eqv_refl _))
            rw [ite_eq_left hLt, ite_eq_left hEq]; exact R.equivalence.eqv_refl _
          · rw [ite_eq_right hEq]
            refine R.equivalence.eqv_trans (R.equivalence.mul_congr (R.sumFin_congr fun i => ?_)
              (R.equivalence.eqv_refl _))
              (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.sumFin_zero _) (R.equivalence.eqv_refl _))
                (R.zero_mul _))
            rw [ite_eq_left hLt, ite_eq_right hEq]; exact R.zero_mul _
        · rw [ite_eq_right hLt]
          by_cases hEq : q1.val + q2.val - d = q.val
          · rw [ite_eq_left hEq]
            have ih1 := ih a vInit hBaseValid rel (algMul base (algSlice u q1) (algSlice w q2))
            have ih2 := ih a vInit hBaseValid (algSlice u q1) (algSlice w q2)
            refine R.equivalence.eqv_trans (R.equivalence.mul_congr (R.sumFin_congr fun i => ?_)
              (R.equivalence.eqv_refl _))
              (R.equivalence.mul_congr (R.equivalence.eqv_trans ih1 (R.equivalence.mul_congr
                (R.equivalence.eqv_refl _) ih2)) (R.equivalence.eqv_refl _))
            rw [ite_eq_right hLt, ite_eq_left hEq]; exact R.equivalence.eqv_refl _
          · rw [ite_eq_right hEq]
            refine R.equivalence.eqv_trans (R.equivalence.mul_congr (R.sumFin_congr fun i => ?_)
              (R.equivalence.eqv_refl _))
              (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.sumFin_zero _) (R.equivalence.eqv_refl _))
                (R.zero_mul _))
            rw [ite_eq_right hLt, ite_eq_right hEq]; exact R.zero_mul _
      have swap1 := R.equivalence.eqv_trans (R.sumFin_congr eachSlice) (R.sumFin_swap _)
      have swap2 : R.eqv
          (R.sumFin fun q1 : Fin d => R.sumFin fun q : Fin d => R.sumFin fun q2 : Fin d =>
            if q1.val + q2.val < d then
              if q1.val + q2.val = q.val then
                R.mul (R.mul (evalAlg R base a vInit (algSlice u q1))
                    (evalAlg R base a vInit (algSlice w q2)))
                  (R.pow vLast q.val)
              else R.ofGaussian 0
            else
              if q1.val + q2.val - d = q.val then
                R.mul (R.mul (evalAlg R base a vInit rel)
                    (R.mul (evalAlg R base a vInit (algSlice u q1))
                      (evalAlg R base a vInit (algSlice w q2))))
                  (R.pow vLast q.val)
              else R.ofGaussian 0)
          (R.sumFin fun q1 : Fin d => R.sumFin fun q2 : Fin d =>
            R.mul (R.mul (evalAlg R base a vInit (algSlice u q1)) (R.pow vLast q1.val))
              (R.mul (evalAlg R base a vInit (algSlice w q2)) (R.pow vLast q2.val))) := by
        apply R.sumFin_congr; intro q1
        refine R.equivalence.eqv_trans (R.sumFin_swap _) (R.sumFin_congr fun q2 => ?_)
        have rearr : ∀ A B : V,
            R.eqv (R.mul (R.mul A B) (R.pow vLast (q1.val + q2.val)))
              (R.mul (R.mul A (R.pow vLast q1.val)) (R.mul B (R.pow vLast q2.val))) := by
          intro A B
          have pAdd := R.pow_add vLast q1.val q2.val
          have s1 := R.equivalence.mul_congr (R.equivalence.eqv_refl (R.mul A B)) pAdd
          have s2 := R.arithmetic.mul_assoc A B (R.mul (R.pow vLast q1.val) (R.pow vLast q2.val))
          have s3 : R.eqv (R.mul B (R.mul (R.pow vLast q1.val) (R.pow vLast q2.val)))
              (R.mul (R.pow vLast q1.val) (R.mul B (R.pow vLast q2.val))) :=
            R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _))
              (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm _ _) (R.equivalence.eqv_refl _))
                (R.arithmetic.mul_assoc _ _ _))
          exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2
            (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl A) s3) (R.equivalence.eqv_symm
              (R.arithmetic.mul_assoc _ _ _))))
        by_cases hLt : q1.val + q2.val < d
        · let target : Fin d := ⟨q1.val + q2.val, hLt⟩
          have eqS : R.eqv
              (R.sumFin fun q : Fin d =>
                if q1.val + q2.val < d then
                  if q1.val + q2.val = q.val then
                    R.mul (R.mul (evalAlg R base a vInit (algSlice u q1))
                        (evalAlg R base a vInit (algSlice w q2)))
                      (R.pow vLast q.val)
                  else R.ofGaussian 0
                else
                  if q1.val + q2.val - d = q.val then
                    R.mul (R.mul (evalAlg R base a vInit rel)
                        (R.mul (evalAlg R base a vInit (algSlice u q1))
                          (evalAlg R base a vInit (algSlice w q2))))
                      (R.pow vLast q.val)
                  else R.ofGaussian 0)
              (R.sumFin fun q : Fin d =>
                if q = target then
                  R.mul (R.mul (evalAlg R base a vInit (algSlice u q1))
                      (evalAlg R base a vInit (algSlice w q2)))
                    (R.pow vLast (q1.val + q2.val))
                else R.ofGaussian 0) := by
            apply R.sumFin_congr; intro q
            rw [ite_eq_left hLt]
            by_cases hq : q = target
            · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl]; exact R.equivalence.eqv_refl _
            · have hNe : q1.val + q2.val ≠ q.val := fun eq => hq (Fin.ext eq.symm)
              rw [ite_eq_right hNe, ite_eq_right hq]; exact R.equivalence.eqv_refl _
          exact R.equivalence.eqv_trans eqS (R.equivalence.eqv_trans (R.sumFin_single target _) (rearr _ _))
        · have hGe : d ≤ q1.val + q2.val := Nat.le_of_not_lt hLt
          have hSubLt : q1.val + q2.val - d < d :=
            Nat.sub_lt_left_of_lt_add hGe (Nat.add_lt_add q1.isLt q2.isLt)
          let target : Fin d := ⟨q1.val + q2.val - d, hSubLt⟩
          have eqS : R.eqv
              (R.sumFin fun q : Fin d =>
                if q1.val + q2.val < d then
                  if q1.val + q2.val = q.val then
                    R.mul (R.mul (evalAlg R base a vInit (algSlice u q1))
                        (evalAlg R base a vInit (algSlice w q2)))
                      (R.pow vLast q.val)
                  else R.ofGaussian 0
                else
                  if q1.val + q2.val - d = q.val then
                    R.mul (R.mul (evalAlg R base a vInit rel)
                        (R.mul (evalAlg R base a vInit (algSlice u q1))
                          (evalAlg R base a vInit (algSlice w q2))))
                      (R.pow vLast q.val)
                  else R.ofGaussian 0)
              (R.sumFin fun q : Fin d =>
                if q = target then
                  R.mul (R.mul (evalAlg R base a vInit rel)
                      (R.mul (evalAlg R base a vInit (algSlice u q1))
                        (evalAlg R base a vInit (algSlice w q2))))
                    (R.pow vLast (q1.val + q2.val - d))
                else R.ofGaussian 0) := by
            apply R.sumFin_congr; intro q
            rw [ite_eq_right hLt]
            by_cases hq : q = target
            · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl]; exact R.equivalence.eqv_refl _
            · have hNe : q1.val + q2.val - d ≠ q.val := fun eq => hq (Fin.ext eq.symm)
              rw [ite_eq_right hNe, ite_eq_right hq]; exact R.equivalence.eqv_refl _
          have collapse := R.equivalence.eqv_trans eqS (R.sumFin_single target _)
          have powCombine : R.eqv
              (R.mul (R.mul (evalAlg R base a vInit rel)
                  (R.mul (evalAlg R base a vInit (algSlice u q1))
                    (evalAlg R base a vInit (algSlice w q2))))
                (R.pow vLast (q1.val + q2.val - d)))
              (R.mul (R.mul (evalAlg R base a vInit (algSlice u q1))
                  (evalAlg R base a vInit (algSlice w q2)))
                (R.pow vLast (q1.val + q2.val))) := by
            let prod := R.mul (evalAlg R base a vInit (algSlice u q1)) (evalAlg R base a vInit (algSlice w q2))
            let pRem := R.pow vLast (q1.val + q2.val - d)
            have s1 := R.equivalence.mul_congr (R.equivalence.mul_congr (R.equivalence.eqv_symm hRel)
              (R.equivalence.eqv_refl prod)) (R.equivalence.eqv_refl pRem)
            have s2 := R.arithmetic.mul_assoc (R.pow vLast d) prod pRem
            have s3 := R.arithmetic.mul_comm (R.pow vLast d) (R.mul prod pRem)
            have s4 := R.arithmetic.mul_assoc prod pRem (R.pow vLast d)
            have s4' := R.equivalence.mul_congr (R.equivalence.eqv_refl prod) (R.arithmetic.mul_comm pRem
              (R.pow vLast d))
            have hSumD : d + (q1.val + q2.val - d) = q1.val + q2.val := Nat.add_sub_of_le hGe
            have hPowEq : R.pow vLast (d + (q1.val + q2.val - d)) = R.pow vLast (q1.val + q2.val) :=
              congrArg (R.pow vLast) hSumD
            have s5 : R.eqv (R.mul (R.pow vLast d) pRem) (R.pow vLast (q1.val + q2.val)) := by
              change R.eqv (R.mul (R.pow vLast d) (R.pow vLast (q1.val + q2.val - d))) _
              rw [← hPowEq]
              exact R.equivalence.eqv_symm (R.pow_add vLast d (q1.val + q2.val - d))
            exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2 (R.equivalence.eqv_trans s3
              (R.equivalence.eqv_trans s4 (R.equivalence.eqv_trans s4' (R.equivalence.mul_congr
                (R.equivalence.eqv_refl prod) s5)))))
          exact R.equivalence.eqv_trans collapse (R.equivalence.eqv_trans powCombine (rearr _ _))
      have factorRhs : R.eqv
          (R.sumFin fun q1 : Fin d => R.sumFin fun q2 : Fin d =>
            R.mul (R.mul (evalAlg R base a vInit (algSlice u q1)) (R.pow vLast q1.val))
              (R.mul (evalAlg R base a vInit (algSlice w q2)) (R.pow vLast q2.val)))
          (R.mul (R.sumFin fun q1 : Fin d => R.mul (evalAlg R base a vInit (algSlice u q1)) (R.pow vLast q1.val))
            (R.sumFin fun q2 : Fin d => R.mul (evalAlg R base a vInit (algSlice w q2)) (R.pow vLast q2.val))) :=
        R.equivalence.eqv_trans (R.sumFin_congr fun q1 => R.sumFin_mul_left _ _) (R.sumFin_mul_right _ _)
      exact R.equivalence.eqv_trans lhsSplit (R.equivalence.eqv_trans swap1 (R.equivalence.eqv_trans swap2
        (R.equivalence.eqv_trans factorRhs (R.equivalence.eqv_symm (R.equivalence.mul_congr rhsU rhsW)))))

/-- `evalAlg` preserves natural powers `algPow`. -/
theorem evalAlg_pow {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (hValid : ValidIntegral R T a v) (u : AlgElem n r) :
    (k : Nat) → R.eqv (evalAlg R T a v (algPow T u k)) (R.pow (evalAlg R T a v u) k)
  | 0 => R.equivalence.eqv_trans (evalAlg_one R T a v) (R.equivalence.eqv_symm (R.arithmetic.pow_zero _))
  | k + 1 =>
      R.equivalence.eqv_trans (evalAlg_mul R T a v hValid (algPow T u k) u)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (evalAlg_pow T a v hValid u k) (R.equivalence.eqv_refl _))
          (R.equivalence.eqv_symm (R.arithmetic.pow_succ _ k)))

/-- Evaluate a univariate polynomial term list at base point `a` and scalar `x : V`. -/
@[expose] def evalUniPolyTerms {n : Nat} (a : Fin n → Canonical) (x : V) :
    List (Term (BasePoly n) 1) → V
  | [] => R.ofGaussian 0
  | t :: rest =>
      R.add (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg t.monomial)))
        (evalUniPolyTerms a x rest)

/-- Evaluate a univariate polynomial `p : UniPoly (BasePoly n)` at `(a, x)`. -/
@[expose] def evalUniPoly {n : Nat} (a : Fin n → Canonical) (p : UniPoly (BasePoly n)) (x : V) : V :=
  evalUniPolyTerms R a x p.terms

/-- Left-eigenvector law for `mulMat T W`: `b * M_W = eval(W) • b`. -/
private theorem evalBasis_mulMat {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (hValid : ValidIntegral R T a v) (W : AlgElem n r) (k : Fin r) :
    R.eqv (R.sumFin fun i : Fin r =>
        R.mul (R.ofGaussian ((mulMat T W i k).eval a)) (evalBasis R T v i))
      (R.mul (evalAlg R T a v W) (evalBasis R T v k)) := by
  change R.eqv (evalAlg R T a v (algMul T W (algBasisVec n r k))) _
  exact R.equivalence.eqv_trans (evalAlg_mul R T a v hValid W (algBasisVec n r k))
    (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (evalAlg_basisVec R T a v k))

/-- Left-eigenvector law for matrix powers: `b * (M_W ^ e) = eval(W)^e • b`. -/
private theorem evalBasis_matPow {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (hValid : ValidIntegral R T a v) (W : AlgElem n r) :
    (e : Nat) → (k : Fin r) →
    R.eqv (R.sumFin fun i : Fin r =>
        R.mul (R.ofGaussian ((matPow (mulMat T W) e i k).eval a)) (evalBasis R T v i))
      (R.mul (R.pow (evalAlg R T a v W) e) (evalBasis R T v k))
  | 0, k => by
      have eqDelta : R.eqv
          (R.sumFin fun i : Fin r =>
            R.mul (R.ofGaussian ((matId (S := BasePoly n) r i k).eval a)) (evalBasis R T v i))
          (R.sumFin fun i : Fin r => if i = k then evalBasis R T v k else R.ofGaussian 0) := by
        apply R.sumFin_congr; intro i
        unfold matId
        by_cases h : i = k
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
          change R.eqv (R.mul (R.ofGaussian ((Sparse.constant (arity := n) (1 : Canonical)).eval a)) _) _
          rw [Sparse.eval_constant]; exact R.arithmetic.one_mul _
        · rw [ite_eq_right h, ite_eq_right h]
          change R.eqv (R.mul (R.ofGaussian ((Sparse.zero (arity := n)).eval a)) _) _
          rw [Sparse.eval_zero]; exact R.zero_mul _
      exact R.equivalence.eqv_trans eqDelta
        (R.equivalence.eqv_trans (R.sumFin_single k _)
          (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.one_mul _))
            (R.equivalence.mul_congr (R.equivalence.eqv_symm (R.arithmetic.pow_zero _)) (R.equivalence.eqv_refl _))))
  | e + 1, k => by
      have evalFS : ∀ {M : Nat} (g : Fin M → BasePoly n),
          (finSum g).eval a = finSum (fun m => (g m).eval a) := by
        intro M; induction M with
        | zero => intro _; exact Sparse.eval_zero a
        | succ M ih =>
            intro g
            change (Sparse.add (g 0) (finSum fun m => g m.succ)).eval a = _
            rw [Sparse.eval_add, ih]; rfl
      have s1 : R.eqv
          (R.sumFin fun i : Fin r =>
            R.mul (R.ofGaussian ((matMul (mulMat T W) (matPow (mulMat T W) e) i k).eval a))
              (evalBasis R T v i))
          (R.sumFin fun m : Fin r =>
            R.mul (R.ofGaussian ((matPow (mulMat T W) e m k).eval a))
              (R.sumFin fun i : Fin r =>
                R.mul (R.ofGaussian ((mulMat T W i m).eval a)) (evalBasis R T v i))) := by
        have stepA : R.eqv
            (R.sumFin fun i : Fin r =>
              R.mul (R.ofGaussian ((matMul (mulMat T W) (matPow (mulMat T W) e) i k).eval a))
                (evalBasis R T v i))
            (R.sumFin fun i : Fin r => R.sumFin fun m : Fin r =>
              R.mul (R.ofGaussian ((matPow (mulMat T W) e m k).eval a))
                (R.mul (R.ofGaussian ((mulMat T W i m).eval a)) (evalBasis R T v i))) := by
          apply R.sumFin_congr; intro i
          unfold matMul
          rw [evalFS]
          refine R.equivalence.eqv_trans (R.equivalence.mul_congr (R.ofGaussian_finSum _) (R.equivalence.eqv_refl _)) ?_
          refine R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.sumFin_mul_right _ _)) (R.sumFin_congr fun m => ?_)
          rw [basePoly_eval_mul]
          refine R.equivalence.eqv_trans (R.equivalence.mul_congr (R.embedding.ofGaussian_mul _ _)
            (R.equivalence.eqv_refl _)) ?_
          exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm _ _)
            (R.equivalence.eqv_refl _)) (R.arithmetic.mul_assoc _ _ _)
        exact R.equivalence.eqv_trans stepA (R.equivalence.eqv_trans (R.sumFin_swap _) (R.sumFin_congr fun m =>
          R.sumFin_mul_left _ _))
      have s2 : R.eqv
          (R.sumFin fun m : Fin r =>
            R.mul (R.ofGaussian ((matPow (mulMat T W) e m k).eval a))
              (R.sumFin fun i : Fin r =>
                R.mul (R.ofGaussian ((mulMat T W i m).eval a)) (evalBasis R T v i)))
          (R.mul (evalAlg R T a v W)
            (R.sumFin fun m : Fin r =>
              R.mul (R.ofGaussian ((matPow (mulMat T W) e m k).eval a)) (evalBasis R T v m))) := by
        refine R.equivalence.eqv_trans (R.sumFin_congr fun m => ?_) (R.sumFin_mul_left _ _)
        refine R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _)
          (evalBasis_mulMat R T a v hValid W m)) ?_
        exact R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _))
          (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm _ _) (R.equivalence.eqv_refl _))
            (R.arithmetic.mul_assoc _ _ _))
      have ih := evalBasis_matPow T a v hValid W e k
      exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) ih)
          (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _))
            (R.equivalence.mul_congr (R.equivalence.eqv_trans (R.arithmetic.mul_comm _ _) (R.equivalence.eqv_symm
              (R.arithmetic.pow_succ _ e))) (R.equivalence.eqv_refl _)))))

/-- Evaluating `algPolyApply T W p` in `RingEval` equals `evalUniPoly R a p (evalAlg R T a v W)`. -/
theorem evalAlg_algPolyApply {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (hValid : ValidIntegral R T a v) (W : AlgElem n r) (p : UniPoly (BasePoly n)) :
    R.eqv (evalAlg R T a v (algPolyApply T W p)) (evalUniPoly R a p (evalAlg R T a v W)) := by
  unfold evalAlg algPolyApply evalPolyMat evalUniPoly
  let wMat : Fin r → Monomial 1 → BasePoly n := fun i m =>
    matPow (mulMat T W) (uniDeg m) i ⟨0, T.rank_pos⟩
  have stepList : ∀ (ts : List (Term (BasePoly n) 1)),
      R.eqv (R.sumFin fun i : Fin r =>
          R.mul (R.ofGaussian ((Terms.weightedSum (wMat i) ts).eval a)) (evalBasis R T v i))
        (R.mul (evalUniPolyTerms R a (evalAlg R T a v W) ts) (evalBasis R T v ⟨0, T.rank_pos⟩)) := by
    intro ts
    induction ts with
    | nil =>
        refine R.equivalence.eqv_trans (R.sumFin_congr fun _ => ?_)
          (R.equivalence.eqv_trans (R.sumFin_zero _) (R.equivalence.eqv_symm (R.zero_mul _)))
        change R.eqv (R.mul (R.ofGaussian ((Sparse.zero (arity := n)).eval a)) _) _
        rw [Sparse.eval_zero]; exact R.zero_mul _
    | cons t rest ih =>
        have splitAdd : R.eqv
            (R.sumFin fun i : Fin r =>
              R.mul (R.ofGaussian ((Sparse.add (t.coefficient * wMat i t.monomial)
                (Terms.weightedSum (wMat i) rest)).eval a)) (evalBasis R T v i))
            (R.add
              (R.sumFin fun i : Fin r =>
                R.mul (R.ofGaussian ((t.coefficient * wMat i t.monomial).eval a)) (evalBasis R T v i))
              (R.sumFin fun i : Fin r =>
                R.mul (R.ofGaussian ((Terms.weightedSum (wMat i) rest).eval a)) (evalBasis R T v i))) := by
          refine R.equivalence.eqv_trans (R.sumFin_congr fun i => ?_) (R.sumFin_add _ _)
          rw [Sparse.eval_add]
          exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.embedding.ofGaussian_add _ _)
            (R.equivalence.eqv_refl _)) (R.right_distrib _ _ _)
        have headTerm : R.eqv
            (R.sumFin fun i : Fin r =>
              R.mul (R.ofGaussian ((t.coefficient * wMat i t.monomial).eval a)) (evalBasis R T v i))
            (R.mul (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow (evalAlg R T a v W) (uniDeg t.monomial)))
              (evalBasis R T v ⟨0, T.rank_pos⟩)) := by
          have pullC : R.eqv
              (R.sumFin fun i : Fin r =>
                R.mul (R.ofGaussian ((t.coefficient * wMat i t.monomial).eval a)) (evalBasis R T v i))
              (R.mul (R.ofGaussian (t.coefficient.eval a))
                (R.sumFin fun i : Fin r =>
                  R.mul (R.ofGaussian ((wMat i t.monomial).eval a)) (evalBasis R T v i))) := by
            refine R.equivalence.eqv_trans (R.sumFin_congr fun i => ?_) (R.sumFin_mul_left _ _)
            rw [basePoly_eval_mul]
            exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.embedding.ofGaussian_mul _ _)
              (R.equivalence.eqv_refl _)) (R.arithmetic.mul_assoc _ _ _)
          exact R.equivalence.eqv_trans pullC
            (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _)
              (evalBasis_matPow R T a v hValid W (uniDeg t.monomial) ⟨0, T.rank_pos⟩))
              (R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _)))
        exact R.equivalence.eqv_trans splitAdd (R.equivalence.eqv_trans (R.equivalence.add_congr headTerm ih)
          (R.equivalence.eqv_symm (R.right_distrib _ _ _)))
  exact R.equivalence.eqv_trans (stepList p.terms)
    (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (evalBasis_zero R T v)) (R.mul_one _))

/-- Helper: `evalUniPolyTerms` respects `Terms.insert`. -/
private theorem evalUniPolyTerms_insert {n : Nat} (a : Fin n → Canonical) (x : V)
    (t : Term (BasePoly n) 1) (ts : List (Term (BasePoly n) 1)) :
    R.eqv (evalUniPolyTerms R a x (Terms.insert t ts))
      (R.add (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg t.monomial)))
        (evalUniPolyTerms R a x ts)) := by
  induction ts with
  | nil =>
      unfold Terms.insert
      by_cases h0 : t.coefficient = 0
      · rw [ite_eq_left h0]
        change R.eqv (R.ofGaussian 0)
          (R.add (R.mul (R.ofGaussian ((t.coefficient).eval a)) _) (R.ofGaussian 0))
        rw [h0]
        change R.eqv (R.ofGaussian 0)
          (R.add (R.mul (R.ofGaussian ((Sparse.zero (arity := n)).eval a)) _) (R.ofGaussian 0))
        rw [Sparse.eval_zero]
        exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.add_zero _) (R.zero_mul _))
      · rw [ite_eq_right h0]; exact R.equivalence.eqv_refl _
  | cons first rest ih =>
      unfold Terms.insert
      by_cases h0 : t.coefficient = 0
      · rw [ite_eq_left h0]
        have z : R.eqv (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg t.monomial)))
            (R.ofGaussian 0) := by
          rw [h0]; change R.eqv (R.mul (R.ofGaussian ((Sparse.zero (arity := n)).eval a)) _) _
          rw [Sparse.eval_zero]; exact R.zero_mul _
        exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.equivalence.add_congr z (R.equivalence.eqv_refl _))
          (R.arithmetic.zero_add _))
      · rw [ite_eq_right h0]
        by_cases hLess : Monomial.Less t.monomial first.monomial
        · rw [ite_eq_left hLess]; exact R.equivalence.eqv_refl _
        · rw [ite_eq_right hLess]
          by_cases hEq : t.monomial = first.monomial
          · rw [ite_eq_left hEq]
            by_cases hSum : t.coefficient + first.coefficient = 0
            · rw [ite_eq_left hSum]
              have cancel : R.eqv
                  (R.add (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg first.monomial)))
                    (R.mul (R.ofGaussian (first.coefficient.eval a)) (R.pow x (uniDeg first.monomial))))
                  (R.ofGaussian 0) := by
                have hAdd : t.coefficient.eval a + first.coefficient.eval a = 0 := by
                  rw [← Sparse.eval_add]
                  change (t.coefficient + first.coefficient).eval a = 0
                  rw [hSum]; exact Sparse.eval_zero a
                exact R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.right_distrib _ _ _))
                  (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_trans (R.equivalence.eqv_symm
                    (R.embedding.ofGaussian_add _ _))
                    (by rw [hAdd]; exact R.equivalence.eqv_refl _)) (R.equivalence.eqv_refl _)) (R.zero_mul _))
              rw [hEq]
              exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.equivalence.eqv_symm
                (R.arithmetic.add_assoc _ _ _))
                (R.equivalence.eqv_trans (R.equivalence.add_congr cancel (R.equivalence.eqv_refl _))
                  (R.arithmetic.zero_add _)))
            · rw [ite_eq_right hSum, hEq]
              change R.eqv (R.add (R.mul (R.ofGaussian ((Sparse.add t.coefficient first.coefficient).eval a)) _) _) _
              rw [Sparse.eval_add]
              exact R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_trans (R.equivalence.mul_congr
                (R.embedding.ofGaussian_add _ _) (R.equivalence.eqv_refl _))
                (R.right_distrib _ _ _)) (R.equivalence.eqv_refl _)) (R.arithmetic.add_assoc _ _ _)
          · rw [ite_eq_right hEq]
            exact R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) ih)
              (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
                (R.equivalence.eqv_trans (R.equivalence.add_congr (R.arithmetic.add_comm _ _)
                  (R.equivalence.eqv_refl _)) (R.arithmetic.add_assoc _ _ _)))

/-- `evalUniPoly` preserves addition. -/
theorem evalUniPoly_add {n : Nat} (a : Fin n → Canonical) (p q : UniPoly (BasePoly n)) (x : V) :
    R.eqv (evalUniPoly R a (p + q) x) (R.add (evalUniPoly R a p x) (evalUniPoly R a q x)) := by
  have acc : ∀ (ls accList : List (Term (BasePoly n) 1)),
      R.eqv (evalUniPolyTerms R a x (Terms.accumulate ls accList))
        (R.add (evalUniPolyTerms R a x ls) (evalUniPolyTerms R a x accList)) := by
    intro ls
    induction ls with
    | nil => intro accList; exact R.equivalence.eqv_symm (R.arithmetic.zero_add _)
    | cons t rest ih =>
        intro accList
        change R.eqv (evalUniPolyTerms R a x (Terms.accumulate rest (Terms.insert t accList))) _
        exact R.equivalence.eqv_trans (ih _)
          (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _)
            (evalUniPolyTerms_insert R a x t accList))
            (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
              (R.equivalence.add_congr (R.arithmetic.add_comm _ _) (R.equivalence.eqv_refl _))))
  change R.eqv (evalUniPolyTerms R a x (Terms.merge p.terms q.terms)) _
  rw [Terms.merge_eq_accumulate p.canonical q.canonical]
  exact acc p.terms q.terms

/-- `evalUniPoly` of `constPoly c` is `R.ofGaussian (c.eval a)`. -/
theorem evalUniPoly_constPoly {n : Nat} (a : Fin n → Canonical) (c : BasePoly n) (x : V) :
    R.eqv (evalUniPoly R a (constPoly c) x) (R.ofGaussian (c.eval a)) := by
  unfold evalUniPoly constPoly Sparse.constant Sparse.ofTerms Terms.accumulate Terms.insert
  by_cases h0 : c = 0
  · rw [ite_eq_left h0, h0]
    change R.eqv (R.ofGaussian 0) (R.ofGaussian ((Sparse.zero (arity := n)).eval a))
    rw [Sparse.eval_zero]; exact R.equivalence.eqv_refl _
  · rw [ite_eq_right h0]
    change R.eqv (R.add (R.mul (R.ofGaussian (c.eval a)) (R.pow x 0)) (R.ofGaussian 0)) _
    exact R.equivalence.eqv_trans (R.add_zero _)
      (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.arithmetic.pow_zero x))
        (R.mul_one _))

/-- `evalUniPoly` of `varX` is `x`. -/
theorem evalUniPoly_varX {n : Nat} (a : Fin n → Canonical) (x : V) :
    R.eqv (evalUniPoly R a varX x) x := by
  unfold evalUniPoly varX Sparse.ofTerms Terms.accumulate Terms.insert
  rw [ite_eq_right (basePoly_one_ne_zero (n := n))]
  change R.eqv (R.add (R.mul (R.ofGaussian ((Sparse.constant (arity := n) (1 : Canonical)).eval a)) (R.pow x 1))
    (R.ofGaussian 0)) x
  rw [Sparse.eval_constant]
  have pow1 : R.eqv (R.pow x 1) x :=
    R.equivalence.eqv_trans (R.arithmetic.pow_succ x 0) (R.equivalence.eqv_trans (R.equivalence.mul_congr
      (R.arithmetic.pow_zero x) (R.equivalence.eqv_refl x)) (R.arithmetic.one_mul x))
  exact R.equivalence.eqv_trans (R.add_zero _) (R.equivalence.eqv_trans (R.arithmetic.one_mul _) pow1)

/-- `evalUniPoly` preserves multiplication. -/
theorem evalUniPoly_mul {n : Nat} (a : Fin n → Canonical) (p q : UniPoly (BasePoly n)) (x : V) :
    R.eqv (evalUniPoly R a (p * q) x) (R.mul (evalUniPoly R a p x) (evalUniPoly R a q x)) := by
  have mulTerm : ∀ (t : Term (BasePoly n) 1) (rs acc : List (Term (BasePoly n) 1)),
      R.eqv (evalUniPolyTerms R a x (Terms.multiplyTerm t rs acc))
        (R.add (R.mul (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg t.monomial)))
            (evalUniPolyTerms R a x rs))
          (evalUniPolyTerms R a x acc)) := by
    intro t rs
    induction rs with
    | nil =>
        intro acc
        exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.equivalence.add_congr (R.mul_zero _)
          (R.equivalence.eqv_refl _)) (R.arithmetic.zero_add _))
    | cons r rest ih =>
        intro acc
        change R.eqv (evalUniPolyTerms R a x (Terms.multiplyTerm t rest
          (Terms.insert ⟨Monomial.add t.monomial r.monomial, t.coefficient * r.coefficient⟩ acc))) _
        have hDegAdd : uniDeg (Monomial.add t.monomial r.monomial) = uniDeg t.monomial + uniDeg r.monomial := by
          cases t.monomial with | cons e1 t1 => cases t1; cases r.monomial with | cons e2 t2 => cases t2; rfl
        have termProd : R.eqv
            (R.mul (R.ofGaussian ((t.coefficient * r.coefficient).eval a))
              (R.pow x (uniDeg (Monomial.add t.monomial r.monomial))))
            (R.mul (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg t.monomial)))
              (R.mul (R.ofGaussian (r.coefficient.eval a)) (R.pow x (uniDeg r.monomial)))) := by
          rw [basePoly_eval_mul, hDegAdd]
          have s1 := R.equivalence.mul_congr
            (R.embedding.ofGaussian_mul (t.coefficient.eval a) (r.coefficient.eval a))
            (R.pow_add x (uniDeg t.monomial) (uniDeg r.monomial))
          have s2 := R.arithmetic.mul_assoc (R.ofGaussian (t.coefficient.eval a)) (R.ofGaussian (r.coefficient.eval a))
            (R.mul (R.pow x (uniDeg t.monomial)) (R.pow x (uniDeg r.monomial)))
          have s3 : R.eqv (R.mul (R.ofGaussian (r.coefficient.eval a))
              (R.mul (R.pow x (uniDeg t.monomial)) (R.pow x (uniDeg r.monomial))))
              (R.mul (R.pow x (uniDeg t.monomial))
                (R.mul (R.ofGaussian (r.coefficient.eval a)) (R.pow x (uniDeg r.monomial)))) :=
            R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _))
              (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm _ _) (R.equivalence.eqv_refl _))
                (R.arithmetic.mul_assoc _ _ _))
          exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2
            (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) s3) (R.equivalence.eqv_symm
              (R.arithmetic.mul_assoc _ _ _))))
        have sStep := R.equivalence.eqv_trans (ih _)
          (R.equivalence.add_congr (R.equivalence.eqv_refl _)
            (R.equivalence.eqv_trans
              (evalUniPolyTerms_insert R a x
                ⟨Monomial.add t.monomial r.monomial, t.coefficient * r.coefficient⟩ acc)
              (R.equivalence.add_congr termProd (R.equivalence.eqv_refl _))))
        have swap : R.eqv
            (R.add (R.mul (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg t.monomial)))
                (evalUniPolyTerms R a x rest))
              (R.add (R.mul (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg t.monomial)))
                  (R.mul (R.ofGaussian (r.coefficient.eval a)) (R.pow x (uniDeg r.monomial))))
                (evalUniPolyTerms R a x acc)))
            (R.add (R.mul (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg t.monomial)))
                (R.add (R.mul (R.ofGaussian (r.coefficient.eval a)) (R.pow x (uniDeg r.monomial)))
                  (evalUniPolyTerms R a x rest)))
              (evalUniPolyTerms R a x acc)) :=
          R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
            (R.equivalence.add_congr (R.equivalence.eqv_trans (R.arithmetic.add_comm _ _) (R.equivalence.eqv_symm
              (R.arithmetic.left_distrib _ _ _))) (R.equivalence.eqv_refl _))
        exact R.equivalence.eqv_trans sStep swap
  have mulAll : ∀ (ls rs acc : List (Term (BasePoly n) 1)),
      R.eqv (evalUniPolyTerms R a x (Terms.multiply ls rs acc))
        (R.add (R.mul (evalUniPolyTerms R a x ls) (evalUniPolyTerms R a x rs))
          (evalUniPolyTerms R a x acc)) := by
    intro ls
    induction ls with
    | nil =>
        intro rs acc
        exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.equivalence.add_congr (R.zero_mul _)
          (R.equivalence.eqv_refl _)) (R.arithmetic.zero_add _))
    | cons t rest ih =>
        intro rs acc
        change R.eqv (evalUniPolyTerms R a x (Terms.multiply rest rs (Terms.multiplyTerm t rs acc))) _
        exact R.equivalence.eqv_trans (ih rs _)
          (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (mulTerm t rs acc))
            (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
              (R.equivalence.add_congr (R.equivalence.eqv_trans (R.arithmetic.add_comm _ _) (R.equivalence.eqv_symm
                (R.right_distrib _ _ _))) (R.equivalence.eqv_refl _))))
  have acc : ∀ (ls accList : List (Term (BasePoly n) 1)),
      R.eqv (evalUniPolyTerms R a x (Terms.accumulate ls accList))
        (R.add (evalUniPolyTerms R a x ls) (evalUniPolyTerms R a x accList)) := by
    intro ls
    induction ls with
    | nil => intro accList; exact R.equivalence.eqv_symm (R.arithmetic.zero_add _)
    | cons t rest ih =>
        intro accList
        change R.eqv (evalUniPolyTerms R a x (Terms.accumulate rest (Terms.insert t accList))) _
        exact R.equivalence.eqv_trans (ih _)
          (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _)
            (evalUniPolyTerms_insert R a x t accList))
            (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
              (R.equivalence.add_congr (R.arithmetic.add_comm _ _) (R.equivalence.eqv_refl _))))
  have bal : R.eqv (evalUniPolyTerms R a x (Terms.multiplyBalanced p.terms q.terms))
      (evalUniPolyTerms R a x (Terms.multiply p.terms q.terms [])) :=
    Terms.multiplyBalanced_hom R.eqv (R.ofGaussian 0) R.add R.equivalence.eqv_refl R.equivalence.eqv_symm
      R.equivalence.eqv_trans R.equivalence.add_congr R.add_zero R.arithmetic.add_assoc R.arithmetic.add_comm
      (evalUniPolyTerms R a x) (R.equivalence.eqv_refl _) acc
      (fun t rs => R.mul (R.mul (R.ofGaussian (t.coefficient.eval a)) (R.pow x (uniDeg t.monomial)))
        (evalUniPolyTerms R a x rs))
      mulTerm p.terms q.terms q.canonical
  exact R.equivalence.eqv_trans bal (R.equivalence.eqv_trans (mulAll p.terms q.terms []) (R.add_zero _))

/-- `evalUniPoly` of `varX ^ k` is `R.pow x k`. -/
theorem evalUniPoly_varX_pow {n : Nat} (a : Fin n → Canonical) (x : V) :
    (k : Nat) → R.eqv (evalUniPoly R a (varX ^ k) x) (R.pow x k)
  | 0 => R.equivalence.eqv_trans (evalUniPoly_constPoly R a 1 x)
      (by
        change R.eqv (R.ofGaussian ((Sparse.constant (arity := n) (1 : Canonical)).eval a)) _
        rw [Sparse.eval_constant]; exact R.equivalence.eqv_symm (R.arithmetic.pow_zero x))
  | k + 1 => by
      rw [pow_succ]
      exact R.equivalence.eqv_trans (evalUniPoly_mul R a (varX ^ k) varX x)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (evalUniPoly_varX_pow a x k) (evalUniPoly_varX R a x))
          (R.equivalence.eqv_symm (R.arithmetic.pow_succ x k)))

/-- Cayley–Hamilton in any `RingEval V`: `chi_W(a, evalAlg W) ≈ 0`. -/
theorem evalUniPoly_charPoly_zero {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (hValid : ValidIntegral R T a v) (W : AlgElem n r) :
    R.isZero (evalUniPoly R a (charPoly (mulMat T W)) (evalAlg R T a v W)) := by
  have hApply := evalAlg_algPolyApply R T a v hValid W (charPoly (mulMat T W))
  have hZero : ∀ idx : Fin r, algPolyApply T W (charPoly (mulMat T W)) idx = 0 :=
    fun idx => cayley_hamilton (mulMat T W) idx ⟨0, T.rank_pos⟩
  have hEvalZero : R.eqv (evalAlg R T a v (algPolyApply T W (charPoly (mulMat T W)))) (R.ofGaussian 0) :=
    R.equivalence.eqv_trans (R.sumFin_congr fun idx => by rw [hZero idx]; exact R.equivalence.eqv_refl _)
      (evalAlg_zero R T a v)
  exact (R.equivalence.isZero_iff _).mpr (R.equivalence.eqv_trans (R.equivalence.eqv_symm hApply) hEvalZero)

/-- Nilpotent branch of the characteristic-polynomial dichotomy: if `r ≤ d.order`, then `evalAlg W ≈ 0`. -/
theorem charPoly_dichotomy_nilpotent {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (hValid : ValidIntegral R T a v) (W : AlgElem n r)
    (hGe : r ≤ (lowestTermDecomp (charPoly (mulMat T W))
      (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).order) :
    R.isZero (evalAlg R T a v W) := by
  have hChi := evalUniPoly_charPoly_zero R T a v hValid W
  have hEqPow := charPoly_eq_pow_of_order_ge (mulMat T W) basePoly_one_ne_zero hGe
  rw [hEqPow] at hChi
  exact R.isZero_of_pow_zero (R.isZero_of_eqv (R.equivalence.eqv_symm (evalUniPoly_varX_pow R a _ r)) hChi)

/-- Non-nilpotent Drazin pseudo-inverse and gap equation for any `W : AlgElem n r`. -/
theorem charPoly_dichotomy_drazin {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical)
    (v : Fin j → V) (hValid : ValidIntegral R T a v) (W : AlgElem n r)
    (hNz : ¬ R.isZero (evalAlg R T a v W)) :
    let d := lowestTermDecomp (charPoly (mulMat T W)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
    R.eqv (R.mul (evalAlg R T a v W) (evalAlg R T a v (algNeg (algPolyApply T W d.tail))))
      (R.ofGaussian (d.coeff.eval a)) := by
  intro d
  have hChi := evalUniPoly_charPoly_zero R T a v hValid W
  have hFac := lowestTermDecomp_eq (charPoly (mulMat T W)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
  change charPoly (mulMat T W) = varX ^ d.order * (constPoly d.coeff + varX * d.tail) at hFac
  rw [hFac] at hChi
  let x := evalAlg R T a v W
  have hMul : R.isZero (R.mul (R.pow x d.order)
      (R.add (R.ofGaussian (d.coeff.eval a)) (R.mul x (evalUniPoly R a d.tail x)))) := by
    have s1 := evalUniPoly_mul R a (varX ^ d.order) (constPoly d.coeff + varX * d.tail) x
    have s2 := R.equivalence.mul_congr (evalUniPoly_varX_pow R a x d.order)
      (R.equivalence.eqv_trans (evalUniPoly_add R a (constPoly d.coeff) (varX * d.tail) x)
        (R.equivalence.add_congr (evalUniPoly_constPoly R a d.coeff x)
          (R.equivalence.eqv_trans (evalUniPoly_mul R a varX d.tail x)
            (R.equivalence.mul_congr (evalUniPoly_varX R a x) (R.equivalence.eqv_refl _)))))
    exact R.isZero_of_eqv (R.equivalence.eqv_symm (R.equivalence.eqv_trans s1 s2)) hChi
  have hInnerZero : R.isZero (R.add (R.ofGaussian (d.coeff.eval a)) (R.mul x (evalUniPoly R a d.tail x))) :=
    R.embedding.zero_of_mul_zero_of_ne_zero (R.pow_ne_zero hNz d.order) hMul
  have hNegEq : R.eqv (R.mul x (evalUniPoly R a d.tail x)) (R.neg (R.ofGaussian (d.coeff.eval a))) :=
    R.eqv_neg_of_add_zero ((R.equivalence.isZero_iff _).mp hInnerZero)
  have hApply := evalAlg_algPolyApply R T a v hValid W d.tail
  have hNegApply := R.equivalence.eqv_trans (evalAlg_neg R T a v (algPolyApply T W d.tail))
    (R.equivalence.neg_congr hApply)
  exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl x) hNegApply)
    (R.equivalence.eqv_trans (R.mul_neg x (evalUniPoly R a d.tail x))
      (R.equivalence.eqv_trans (R.equivalence.neg_congr hNegEq) (R.neg_neg _)))

end EvaluationHom

/-! ### Recursive elimination of rational expressions, radical towers, and formulas -/

set_option genInjectivity false in
/-- Outcome of eliminating a `RatExpr (n + j)` inside an `IntegralTower n j r` with
radical scaling denominators `scales : Fin j → BasePoly n`. -/
inductive RatElimResult {n j r : Nat} (T : IntegralTower n j r) (scales : Fin j → BasePoly n)
    (e : RatExpr (n + j)) : Type where
  /-- Some displayed denominator in `e` is nilpotent in `T`: no valid evaluation exists where `E ≠ 0`. -/
  | nilpotent (E : BasePoly n) (hENz : E ≠ 0)
      (refute : ∀ {V : Type*} (R : RingEval V) (a : Fin n → Canonical)
        (u v : Fin j → V) (val : V),
        E.eval a ≠ 0 →
        ValidIntegral R T a v →
        (∀ i : Fin j, R.eqv (v i) (R.mul (R.ofGaussian ((scales i).eval a)) (u i))) →
        e.EvalIn R.toEvalStructure (combineEnv (fun k => R.ofGaussian (a k)) u) val →
        False)
  /-- `e` evaluates to `num / den` on every valid branch where `E ≠ 0`. -/
  | regular (num : AlgElem n r) (den : BasePoly n) (denNz : den ≠ 0)
      (E : BasePoly n) (hENz : E ≠ 0)
      (denDiv : ∀ a, E.eval a ≠ 0 → den.eval a ≠ 0)
      (sound : ∀ {V : Type*} (R : RingEval V) (a : Fin n → Canonical)
        (u v : Fin j → V) (val : V),
        E.eval a ≠ 0 →
        ValidIntegral R T a v →
        (∀ i : Fin j, R.eqv (v i) (R.mul (R.ofGaussian ((scales i).eval a)) (u i))) →
        e.EvalIn R.toEvalStructure (combineEnv (fun k => R.ofGaussian (a k)) u) val →
        R.eqv (R.mul (R.ofGaussian (den.eval a)) val) (evalAlg R T a v num))

/-- Lift the `k`-th radical variable `v_k` into `IntegralTower n j r` along the tower spine. -/
@[expose] def towerVarElem {n : Nat} : {j r : Nat} → IntegralTower n j r → (k : Fin j) → AlgElem n r
  | 0, 1, .nil, k => Fin.elim0 k
  | j + 1, _, .snoc (r := r) base d _ _, k =>
      if h : k.val < j then
        algLift (d := d) (towerVarElem base ⟨k.val, h⟩)
      else
        algGen n r d

/-- Every stage of an integral tower built from a `RadicalTower` has `2 ≤ degree`. -/
@[expose] def AllDegGeTwo {n : Nat} : {j r : Nat} → IntegralTower n j r → Prop
  | 0, 1, .nil => True
  | _ + 1, _, .snoc base d _ _ => AllDegGeTwo base ∧ 2 ≤ d

/-- Evaluating `towerVarElem T k` recovers `v k`. -/
theorem evalAlg_towerVarElem {V : Type*} (R : RingEval V) {n : Nat} :
    {j r : Nat} → (T : IntegralTower n j r) → AllDegGeTwo T →
    (a : Fin n → Canonical) → (v : Fin j → V) → (k : Fin j) →
    R.eqv (evalAlg R T a v (towerVarElem T k)) (v k)
  | 0, 1, .nil, _, _, _, k => Fin.elim0 k
  | j + 1, _, .snoc base d dPos rel, hDeg, a, v, k => by
      obtain ⟨hBaseDeg, hDeg2⟩ := hDeg
      have hDef : towerVarElem (.snoc base d dPos rel) k =
          if h : k.val < j then algLift (d := d) (towerVarElem base ⟨k.val, h⟩) else algGen n _ d := rfl
      rw [hDef]
      by_cases h : k.val < j
      · rw [dite_eq_left h]
        have eqK : (⟨k.val, h⟩ : Fin j).castSucc = k := Fin.ext rfl
        refine R.equivalence.eqv_trans (evalAlg_lift R base d dPos rel a v _) ?_
        have ih := evalAlg_towerVarElem R base hBaseDeg a (fun i => v i.castSucc) ⟨k.val, h⟩
        rwa [eqK] at ih
      · rw [dite_eq_right h]
        have eqK : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = k :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h) (Nat.le_of_lt_succ k.isLt))
        rw [← eqK]
        exact evalAlg_gen R base d dPos hDeg2 rel a v

/-- Eliminate any multivariate rational expression `e : RatExpr (n + j)` inside `T`. -/
def eliminateRatExpr {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    (scales : Fin j → BasePoly n) (hScalesNz : ∀ i, scales i ≠ 0) :
    (e : RatExpr (n + j)) → RatElimResult T scales e
  | .const c =>
      .regular (algEmbed n r (Sparse.constant c)) 1 basePoly_one_ne_zero 1 basePoly_one_ne_zero
        (fun _ h => h)
        (fun R a _ v val _ _ _ hEv => by
          cases hEv with
          | const _ _ h =>
              have h1 : (1 : BasePoly n).eval a = 1 := Sparse.eval_constant a 1
              have hc : (Sparse.constant (arity := n) c).eval a = c := Sparse.eval_constant a c
              rw [h1]
              refine R.equivalence.eqv_trans (R.arithmetic.one_mul val) (R.equivalence.eqv_trans h ?_)
              have he := evalAlg_embed R T a v (Sparse.constant c)
              rw [hc] at he
              exact R.equivalence.eqv_symm he)
  | .var idx =>
      if h : idx.val < n then
        let k : Fin n := ⟨idx.val, h⟩
        .regular (algEmbed n r (Sparse.atom k)) 1 basePoly_one_ne_zero 1 basePoly_one_ne_zero
          (fun _ h1 => h1)
          (fun R a u v val _ _ _ hEv => by
            cases hEv with
            | var _ _ hEq =>
                have h1 : (1 : BasePoly n).eval a = 1 := Sparse.eval_constant a 1
                have ha : (Sparse.atom k).eval a = a k := Sparse.eval_atom a k
                have hComb : combineEnv (fun m => R.ofGaussian (a m)) u idx = R.ofGaussian (a k) := by
                  unfold combineEnv; rw [dite_eq_left h]
                rw [h1]
                refine R.equivalence.eqv_trans (R.arithmetic.one_mul val) (R.equivalence.eqv_trans hEq ?_)
                rw [hComb]
                have he := evalAlg_embed R T a v (Sparse.atom k)
                rw [ha] at he
                exact R.equivalence.eqv_symm he)
      else
        let k : Fin j := ⟨idx.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩
        .regular (towerVarElem T k) (scales k) (hScalesNz k) (scales k) (hScalesNz k)
          (fun _ hs => hs)
          (fun R a u v val _ _ hScale hEv => by
            cases hEv with
            | var _ _ hEq =>
                have hComb : combineEnv (fun m => R.ofGaussian (a m)) u idx = u k := by
                  unfold combineEnv; rw [dite_eq_right h]
                rw [hComb] at hEq
                exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) hEq)
                  (R.equivalence.eqv_trans (R.equivalence.eqv_symm (hScale k))
                    (R.equivalence.eqv_symm (evalAlg_towerVarElem R T hDeg a v k))))
  | .neg inner =>
      match eliminateRatExpr T hDeg scales hScalesNz inner with
      | .nilpotent E hENz hRef =>
          .nilpotent E hENz fun R a u v _ hE hVal hSc hEv => by
            cases hEv with | neg hIn _ => exact hRef R a u v _ hE hVal hSc hIn
      | .regular num den denNz E hENz denDiv sound =>
          .regular (algNeg num) den denNz E hENz denDiv
            (fun R a u v val hE hVal hSc hEv => by
              cases hEv with
              | neg hIn hEq =>
                  have hs := sound R a u v _ hE hVal hSc hIn
                  exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) hEq)
                    (R.equivalence.eqv_trans (R.mul_neg _ _)
                      (R.equivalence.eqv_trans (R.equivalence.neg_congr hs) (R.equivalence.eqv_symm
                        (evalAlg_neg R T a v num)))))
  | .add l rExpr =>
      match eliminateRatExpr T hDeg scales hScalesNz l with
      | .nilpotent E hENz hRef =>
          .nilpotent E hENz fun R a u v _ hE hVal hSc hEv => by
            cases hEv with | add hl _ _ => exact hRef R a u v _ hE hVal hSc hl
      | .regular n1 d1 d1Nz E1 hE1Nz d1Div s1 =>
          match eliminateRatExpr T hDeg scales hScalesNz rExpr with
          | .nilpotent E2 hE2Nz hRef =>
              .nilpotent E2 hE2Nz fun R a u v _ hE hVal hSc hEv => by
                cases hEv with | add _ hr _ => exact hRef R a u v _ hE hVal hSc hr
          | .regular n2 d2 d2Nz E2 hE2Nz d2Div s2 =>
              .regular (algAdd (algSmul d2 n1) (algSmul d1 n2)) (d1 * d2)
                (basePoly_mul_ne_zero d1Nz d2Nz) (E1 * E2) (basePoly_mul_ne_zero hE1Nz hE2Nz)
                (fun a hE => by
                  rw [basePoly_eval_mul]
                  exact mul_ne_zero_direct
                    (d1Div a (eval_ne_zero_left_of_mul hE))
                    (d2Div a (eval_ne_zero_right_of_mul hE)))
                (fun {V} R a u v val hE hVal hSc hEv => by
                  cases hEv with
                  | add hl hr hEq =>
                      have h1 := s1 R a u v _ (eval_ne_zero_left_of_mul hE) hVal hSc hl
                      have h2 := s2 R a u v _ (eval_ne_zero_right_of_mul hE) hVal hSc hr
                      rw [basePoly_eval_mul]
                      have p1 := R.equivalence.eqv_trans (R.equivalence.mul_congr (R.embedding.ofGaussian_mul
                        (d1.eval a) (d2.eval a)) hEq)
                        (R.arithmetic.left_distrib _ _ _)
                      have t1 : R.eqv (R.mul (R.mul (R.ofGaussian (d1.eval a)) (R.ofGaussian (d2.eval a))) _)
                          (evalAlg R T a v (algSmul d2 n1)) :=
                        R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm _ _)
                          (R.equivalence.eqv_refl _))
                          (R.equivalence.eqv_trans (R.arithmetic.mul_assoc _ _ _)
                            (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) h1)
                              (R.equivalence.eqv_symm (evalAlg_smul R T a v d2 n1))))
                      have t2 : R.eqv (R.mul (R.mul (R.ofGaussian (d1.eval a)) (R.ofGaussian (d2.eval a))) _)
                          (evalAlg R T a v (algSmul d1 n2)) :=
                        R.equivalence.eqv_trans (R.arithmetic.mul_assoc _ _ _)
                          (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) h2)
                            (R.equivalence.eqv_symm (evalAlg_smul R T a v d1 n2)))
                      exact R.equivalence.eqv_trans p1 (R.equivalence.eqv_trans (R.equivalence.add_congr t1 t2)
                        (R.equivalence.eqv_symm (evalAlg_add R T a v _ _))))
  | .sub l rExpr =>
      match eliminateRatExpr T hDeg scales hScalesNz l with
      | .nilpotent E hENz hRef =>
          .nilpotent E hENz fun R a u v _ hE hVal hSc hEv => by
            cases hEv with | sub hl _ _ => exact hRef R a u v _ hE hVal hSc hl
      | .regular n1 d1 d1Nz E1 hE1Nz d1Div s1 =>
          match eliminateRatExpr T hDeg scales hScalesNz rExpr with
          | .nilpotent E2 hE2Nz hRef =>
              .nilpotent E2 hE2Nz fun R a u v _ hE hVal hSc hEv => by
                cases hEv with | sub _ hr _ => exact hRef R a u v _ hE hVal hSc hr
          | .regular n2 d2 d2Nz E2 hE2Nz d2Div s2 =>
              .regular (algSub (algSmul d2 n1) (algSmul d1 n2)) (d1 * d2)
                (basePoly_mul_ne_zero d1Nz d2Nz) (E1 * E2) (basePoly_mul_ne_zero hE1Nz hE2Nz)
                (fun a hE => by
                  rw [basePoly_eval_mul]
                  exact mul_ne_zero_direct
                    (d1Div a (eval_ne_zero_left_of_mul hE))
                    (d2Div a (eval_ne_zero_right_of_mul hE)))
                (fun {V} R a u v val hE hVal hSc hEv => by
                  cases hEv with
                  | sub hl hr hEq =>
                      have h1 := s1 R a u v _ (eval_ne_zero_left_of_mul hE) hVal hSc hl
                      have h2 := s2 R a u v _ (eval_ne_zero_right_of_mul hE) hVal hSc hr
                      rw [basePoly_eval_mul]
                      have p1 := R.equivalence.eqv_trans
                        (R.equivalence.mul_congr (R.embedding.ofGaussian_mul (d1.eval a) (d2.eval a))
                          (R.equivalence.eqv_trans hEq (R.arithmetic.sub_eq_add_neg _ _)))
                        (R.arithmetic.left_distrib _ _ _)
                      have t1 : R.eqv (R.mul (R.mul (R.ofGaussian (d1.eval a)) (R.ofGaussian (d2.eval a))) _)
                          (evalAlg R T a v (algSmul d2 n1)) :=
                        R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm _ _)
                          (R.equivalence.eqv_refl _))
                          (R.equivalence.eqv_trans (R.arithmetic.mul_assoc _ _ _)
                            (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) h1)
                              (R.equivalence.eqv_symm (evalAlg_smul R T a v d2 n1))))
                      have t2 : R.eqv (R.mul (R.mul (R.ofGaussian (d1.eval a)) (R.ofGaussian (d2.eval a))) (R.neg _))
                          (R.neg (evalAlg R T a v (algSmul d1 n2))) :=
                        R.equivalence.eqv_trans (R.mul_neg _ _)
                          (R.equivalence.neg_congr (R.equivalence.eqv_trans (R.arithmetic.mul_assoc _ _ _)
                            (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) h2)
                              (R.equivalence.eqv_symm (evalAlg_smul R T a v d1 n2)))))
                      exact R.equivalence.eqv_trans p1
                        (R.equivalence.eqv_trans (R.equivalence.add_congr t1 t2)
                          (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.sub_eq_add_neg _ _))
                            (R.equivalence.eqv_symm (evalAlg_sub R T a v _ _)))))
  | .mul l rExpr =>
      match eliminateRatExpr T hDeg scales hScalesNz l with
      | .nilpotent E hENz hRef =>
          .nilpotent E hENz fun R a u v _ hE hVal hSc hEv => by
            cases hEv with | mul hl _ _ => exact hRef R a u v _ hE hVal hSc hl
      | .regular n1 d1 d1Nz E1 hE1Nz d1Div s1 =>
          match eliminateRatExpr T hDeg scales hScalesNz rExpr with
          | .nilpotent E2 hE2Nz hRef =>
              .nilpotent E2 hE2Nz fun R a u v _ hE hVal hSc hEv => by
                cases hEv with | mul _ hr _ => exact hRef R a u v _ hE hVal hSc hr
          | .regular n2 d2 d2Nz E2 hE2Nz d2Div s2 =>
              .regular (algMul T n1 n2) (d1 * d2)
                (basePoly_mul_ne_zero d1Nz d2Nz) (E1 * E2) (basePoly_mul_ne_zero hE1Nz hE2Nz)
                (fun a hE => by
                  rw [basePoly_eval_mul]
                  exact mul_ne_zero_direct
                    (d1Div a (eval_ne_zero_left_of_mul hE))
                    (d2Div a (eval_ne_zero_right_of_mul hE)))
                (fun {V} R a u v val hE hVal hSc hEv => by
                  cases hEv with
                  | mul hl hr hEq =>
                      have h1 := s1 R a u v _ (eval_ne_zero_left_of_mul hE) hVal hSc hl
                      have h2 := s2 R a u v _ (eval_ne_zero_right_of_mul hE) hVal hSc hr
                      rw [basePoly_eval_mul]
                      have p1 := R.equivalence.mul_congr (R.embedding.ofGaussian_mul (d1.eval a) (d2.eval a)) hEq
                      have rearr : ∀ a1 a2 b1 b2 : V,
                          R.eqv (R.mul (R.mul a1 a2) (R.mul b1 b2)) (R.mul (R.mul a1 b1) (R.mul a2 b2)) := by
                        intro a1 a2 b1 b2
                        have x1 := R.arithmetic.mul_assoc a1 a2 (R.mul b1 b2)
                        have x2 : R.eqv (R.mul a2 (R.mul b1 b2)) (R.mul b1 (R.mul a2 b2)) :=
                          R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _))
                            (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm _ _)
                              (R.equivalence.eqv_refl _)) (R.arithmetic.mul_assoc _ _ _))
                        exact R.equivalence.eqv_trans x1
                          (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl a1) x2)
                            (R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _)))
                      exact R.equivalence.eqv_trans p1
                        (R.equivalence.eqv_trans (rearr _ _ _ _)
                          (R.equivalence.eqv_trans (R.equivalence.mul_congr h1 h2) (R.equivalence.eqv_symm
                            (evalAlg_mul R T a v hVal n1 n2)))))
  | .div num den =>
      match eliminateRatExpr T hDeg scales hScalesNz num with
      | .nilpotent E hENz hRef =>
          .nilpotent E hENz fun R a u v _ hE hVal hSc hEv => by
            cases hEv with | div hNum _ _ _ => exact hRef R a u v _ hE hVal hSc hNum
      | .regular n1 d1 d1Nz E1 hE1Nz d1Div s1 =>
          match eliminateRatExpr T hDeg scales hScalesNz den with
          | .nilpotent E2 hE2Nz hRef =>
              .nilpotent E2 hE2Nz fun R a u v _ hE hVal hSc hEv => by
                cases hEv with | div _ hDen _ _ => exact hRef R a u v _ hE hVal hSc hDen
          | .regular n2 d2 d2Nz E2 hE2Nz d2Div s2 =>
              let decomp := lowestTermDecomp (charPoly (mulMat T n2))
                (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
              if hNil : r ≤ decomp.order then
                .nilpotent E2 hE2Nz fun R a u v _ hE2 hVal hSc hEv => by
                  cases hEv with
                  | div _ hDen hDenNz _ =>
                      have hs2 := s2 R a u v _ hE2 hVal hSc hDen
                      have hN2Zero := charPoly_dichotomy_nilpotent R T a v hVal n2 hNil
                      have hProdZero : R.isZero (R.mul (R.ofGaussian (d2.eval a)) _) :=
                        R.isZero_of_eqv hs2 hN2Zero
                      have hD2Nz : ¬ R.isZero (R.ofGaussian (d2.eval a)) :=
                        R.embedding.ofGaussian_ne_zero (d2Div a hE2)
                      exact hDenNz (R.embedding.zero_of_mul_zero_of_ne_zero hD2Nz hProdZero)
              else
                let em := decomp.coeff
                have emNz : em ≠ 0 := lowestTermDecomp_coeff_ne_zero _ _
                let invVec := algNeg (algPolyApply T n2 decomp.tail)
                let newNum := algMul T (algSmul d2 n1) invVec
                let newDen := d1 * em
                let newE := (E1 * E2) * em
                have newDenNz : newDen ≠ 0 := basePoly_mul_ne_zero d1Nz emNz
                have newENz : newE ≠ 0 := basePoly_mul_ne_zero (basePoly_mul_ne_zero hE1Nz hE2Nz) emNz
                .regular newNum newDen newDenNz newE newENz
                  (fun a hE => by
                    rw [basePoly_eval_mul]
                    exact mul_ne_zero_direct
                      (d1Div a (eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul hE)))
                      (eval_ne_zero_right_of_mul hE))
                  (fun {V} R a u v val hE hVal hSc hEv => by
                    cases hEv with
                    | @div _ _ _ vd _ hNum hDen hDenNz hMul =>
                        have hE1 : E1.eval a ≠ 0 := eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul hE)
                        have hE2 : E2.eval a ≠ 0 := eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul hE)
                        have hs1 := s1 R a u v _ hE1 hVal hSc hNum
                        have hs2 := s2 R a u v _ hE2 hVal hSc hDen
                        have hD2Nz : ¬ R.isZero (R.ofGaussian (d2.eval a)) :=
                          R.embedding.ofGaussian_ne_zero (d2Div a hE2)
                        have hN2Nz : ¬ R.isZero (evalAlg R T a v n2) := fun z =>
                          hDenNz (R.embedding.zero_of_mul_zero_of_ne_zero hD2Nz (R.isZero_of_eqv hs2 z))
                        have hDrazin := charPoly_dichotomy_drazin R T a v hVal n2 hN2Nz
                        apply R.eqv_of_mul_cancel_left hDenNz
                        apply R.eqv_of_mul_cancel_left hD2Nz
                        have lhsStep : R.eqv
                            (R.mul (R.ofGaussian (d2.eval a))
                              (R.mul vd (R.mul (R.ofGaussian (newDen.eval a)) val)))
                            (R.mul (R.ofGaussian (em.eval a))
                              (R.mul (R.ofGaussian (d2.eval a)) (evalAlg R T a v n1))) := by
                          rw [basePoly_eval_mul]
                          have x1 := R.equivalence.mul_congr (R.equivalence.eqv_refl (R.ofGaussian (d2.eval a)))
                            (R.equivalence.mul_congr (R.equivalence.eqv_refl vd)
                              (R.equivalence.mul_congr (R.embedding.ofGaussian_mul (d1.eval a) (em.eval a))
                                (R.equivalence.eqv_refl val)))
                          have x2 : ∀ c2 vd c1 ce w : V,
                              R.eqv (R.mul c2 (R.mul vd (R.mul (R.mul c1 ce) w)))
                                (R.mul ce (R.mul c2 (R.mul c1 (R.mul w vd)))) := by
                            intro c2 vd c1 ce w
                            have a1 := R.equivalence.mul_congr (R.equivalence.eqv_refl c2)
                              (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc vd
                                (R.mul c1 ce) w))
                                (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm vd
                                  (R.mul c1 ce)) (R.equivalence.eqv_refl w))
                                  (R.equivalence.eqv_trans (R.arithmetic.mul_assoc (R.mul c1 ce) vd w)
                                    (R.equivalence.eqv_trans (R.arithmetic.mul_assoc c1 ce (R.mul vd w))
                                      (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl c1)
                                          (R.equivalence.mul_congr (R.equivalence.eqv_refl ce)
                                            (R.arithmetic.mul_comm vd w)))
                                        (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc c1 ce
                                          (R.mul w vd)))
                                          (R.equivalence.eqv_trans (R.equivalence.mul_congr
                                            (R.arithmetic.mul_comm c1 ce) (R.equivalence.eqv_refl _))
                                            (R.arithmetic.mul_assoc ce c1 (R.mul w vd)))))))))
                            exact R.equivalence.eqv_trans a1
                              (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc c2 ce _))
                                (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm c2 ce)
                                  (R.equivalence.eqv_refl _))
                                  (R.arithmetic.mul_assoc ce c2 _)))
                          exact R.equivalence.eqv_trans x1 (R.equivalence.eqv_trans (x2 _ _ _ _ _)
                            (R.equivalence.mul_congr (R.equivalence.eqv_refl _)
                              (R.equivalence.mul_congr (R.equivalence.eqv_refl _)
                                (R.equivalence.eqv_trans (R.equivalence.mul_congr
                                  (R.equivalence.eqv_refl _) hMul) hs1))))
                        have rhsStep : R.eqv
                            (R.mul (R.ofGaussian (d2.eval a))
                              (R.mul vd (evalAlg R T a v newNum)))
                            (R.mul (R.ofGaussian (em.eval a))
                              (R.mul (R.ofGaussian (d2.eval a)) (evalAlg R T a v n1))) := by
                          have sAlg : R.eqv (evalAlg R T a v newNum)
                              (R.mul (R.mul (R.ofGaussian (d2.eval a)) (evalAlg R T a v n1))
                                (evalAlg R T a v invVec)) :=
                            R.equivalence.eqv_trans (evalAlg_mul R T a v hVal (algSmul d2 n1) invVec)
                              (R.equivalence.mul_congr (evalAlg_smul R T a v d2 n1) (R.equivalence.eqv_refl _))
                          have y1 := R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc _ _ _))
                            (R.equivalence.mul_congr hs2 sAlg)
                          have y2 : ∀ A B C : V,
                              R.eqv (R.mul A (R.mul B C)) (R.mul (R.mul A C) B) := by
                            intro A B C
                            exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl A)
                              (R.arithmetic.mul_comm B C))
                              (R.equivalence.eqv_symm (R.arithmetic.mul_assoc A C B))
                          exact R.equivalence.eqv_trans y1 (R.equivalence.eqv_trans (y2 _ _ _)
                            (R.equivalence.mul_congr hDrazin (R.equivalence.eqv_refl _)))
                        exact R.equivalence.eqv_trans lhsStep (R.equivalence.eqv_symm rhsStep))

set_option genInjectivity false in
/-- Outcome of eliminating a `RadicalTower n h` into an `IntegralTower n h r`. -/
inductive TowerElimResult {n : Nat} : {h : Nat} → RadicalTower n h → Type where
  /-- Some stage's radicand contains a nilpotent denominator: no valid tower branch exists where `E ≠ 0`. -/
  | invalid {h : Nat} {tower : RadicalTower n h} (E : BasePoly n) (hENz : E ≠ 0)
      (refute : ∀ {V : Type*} (R : RingEval V) (a : Fin n → Canonical) (u : Fin h → V),
        E.eval a ≠ 0 → tower.ValidIn R.toEvalStructure (fun k => R.ofGaussian (a k)) u → False) :
      TowerElimResult tower
  /-- Successful elimination producing the integral tower `T`, base scaling factors `scales`,
  exceptional polynomial `E ≠ 0`, and complete soundness. -/
  | regular {h : Nat} {tower : RadicalTower n h}
      (r : Nat) (T : IntegralTower n h r) (hDeg : AllDegGeTwo T)
      (scales : Fin h → BasePoly n) (hScalesNz : ∀ i, scales i ≠ 0)
      (E : BasePoly n) (hENz : E ≠ 0)
      (scalesDiv : ∀ a, E.eval a ≠ 0 → ∀ i, (scales i).eval a ≠ 0)
      (sound : ∀ {V : Type*} (R : RingEval V) (a : Fin n → Canonical) (u : Fin h → V),
        E.eval a ≠ 0 →
        tower.ValidIn R.toEvalStructure (fun k => R.ofGaussian (a k)) u →
        ValidIntegral R T a (fun i => R.mul (R.ofGaussian ((scales i).eval a)) (u i))) :
      TowerElimResult tower

/-- Recursively eliminate a `RadicalTower n h` into a denominator-free `IntegralTower n h r`. -/
def eliminateTower {n : Nat} : {h : Nat} → (tower : RadicalTower n h) → TowerElimResult tower
  | 0, .nil =>
      .regular 1 .nil True.intro (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        1 basePoly_one_ne_zero (fun _ _ i => Fin.elim0 i)
        (fun _ _ _ _ _ => True.intro)
  | j + 1, .snoc base stage =>
      match eliminateTower base with
      | .invalid E hENz hRef =>
          .invalid E hENz fun R a u hE hVal => hRef R a (fun i => u i.castSucc) hE hVal.1
      | .regular rBase Tbase hDegBase scalesBase hScalesBaseNz Ebase hEbaseNz scalesDivBase soundBase =>
          match eliminateRatExpr Tbase hDegBase scalesBase hScalesBaseNz stage.radicand with
          | .nilpotent Erad hEradNz hRefRad =>
              let Eall := Ebase * Erad
              .invalid Eall (basePoly_mul_ne_zero hEbaseNz hEradNz)
                fun R a u hE hVal => by
                  obtain ⟨hBaseVal, rVal, hrEval, _⟩ := hVal
                  have hV := soundBase R a (fun i => u i.castSucc) (eval_ne_zero_left_of_mul hE) hBaseVal
                  exact hRefRad R a (fun i => u i.castSucc)
                    (fun i => R.mul (R.ofGaussian ((scalesBase i).eval a)) (u i.castSucc)) rVal
                    (eval_ne_zero_right_of_mul hE) hV (fun _ => R.equivalence.eqv_refl _) hrEval
          | .regular radNum radDen radDenNz Erad hEradNz _ soundRad =>
              let dPos : 0 < stage.degree :=
                Nat.lt_of_lt_of_le (by decide : 0 < 2) stage.degree_ge_two
              let rel : AlgElem n rBase := algSmul (radDen ^ (stage.degree - 1)) radNum
              let Tnext : IntegralTower n (j + 1) (rBase * stage.degree) :=
                .snoc Tbase stage.degree dPos rel
              let Enext := (Ebase * Erad) * radDen
              have EnextNz : Enext ≠ 0 :=
                basePoly_mul_ne_zero (basePoly_mul_ne_zero hEbaseNz hEradNz) radDenNz
              let scalesNext : Fin (j + 1) → BasePoly n := fun i =>
                if h : i.val < j then scalesBase ⟨i.val, h⟩ else radDen
              have scalesNextNz : ∀ i, scalesNext i ≠ 0 := fun i => by
                dsimp only [scalesNext]
                by_cases h : i.val < j
                · rw [dite_eq_left h]; exact hScalesBaseNz ⟨i.val, h⟩
                · rw [dite_eq_right h]; exact radDenNz
              .regular (rBase * stage.degree) Tnext ⟨hDegBase, stage.degree_ge_two⟩ scalesNext scalesNextNz
                Enext EnextNz
                (fun a hE i => by
                  dsimp only [scalesNext]
                  by_cases h : i.val < j
                  · rw [dite_eq_left h]
                    exact scalesDivBase a
                      (eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul hE))
                      ⟨i.val, h⟩
                  · rw [dite_eq_right h]
                    exact eval_ne_zero_right_of_mul hE)
                (fun {V} R a u hE hVal => by
                  obtain ⟨hBaseVal, rVal, hrEval, huPow⟩ := hVal
                  have hEbase : Ebase.eval a ≠ 0 :=
                    eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul hE)
                  have hErad : Erad.eval a ≠ 0 :=
                    eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul hE)
                  let vInit : Fin j → V := fun i =>
                    R.mul (R.ofGaussian ((scalesNext i.castSucc).eval a)) (u i.castSucc)
                  have hScEq : ∀ i : Fin j, scalesNext i.castSucc = scalesBase i := fun i => by
                    dsimp only [scalesNext]
                    have hLt : i.castSucc.val < j := i.isLt
                    exact dite_eq_left hLt
                  have hVInit : ValidIntegral R Tbase a vInit :=
                    ValidIntegral.congr R (fun i => by dsimp only [vInit]; rw [hScEq i]; exact R.equivalence.eqv_refl _)
                      (soundBase R a (fun i => u i.castSucc) hEbase hBaseVal)
                  have hScLast : scalesNext ⟨j, Nat.lt_succ_self j⟩ = radDen := by
                    dsimp only [scalesNext]; rw [dite_eq_right (Nat.lt_irrefl j)]
                  have hRad := soundRad R a (fun i => u i.castSucc) vInit rVal hErad hVInit
                    (fun i => by dsimp only [vInit]; rw [hScEq i]; exact R.equivalence.eqv_refl _) hrEval
                  refine ⟨hVInit, ?_⟩
                  change R.eqv (R.pow (R.mul (R.ofGaussian ((scalesNext ⟨j, Nat.lt_succ_self j⟩).eval a))
                      (u ⟨j, Nat.lt_succ_self j⟩)) stage.degree)
                    (evalAlg R Tbase a vInit rel)
                  rw [hScLast]
                  have hExp : (stage.degree - 1) + 1 = stage.degree :=
                    Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) stage.degree_ge_two)
                  have s1 := R.mul_pow (R.ofGaussian (radDen.eval a)) (u ⟨j, Nat.lt_succ_self j⟩) stage.degree
                  have s2 := R.equivalence.mul_congr
                    (R.equivalence.eqv_refl (R.pow (R.ofGaussian (radDen.eval a)) stage.degree)) huPow
                  have s3 : R.eqv (R.pow (R.ofGaussian (radDen.eval a)) stage.degree)
                      (R.mul (R.ofGaussian ((radDen ^ (stage.degree - 1)).eval a))
                        (R.ofGaussian (radDen.eval a))) := by
                    rw [basePoly_eval_pow]
                    have pSplit : R.eqv (R.pow (R.ofGaussian (radDen.eval a)) stage.degree)
                        (R.mul (R.pow (R.ofGaussian (radDen.eval a)) (stage.degree - 1))
                          (R.ofGaussian (radDen.eval a))) := by
                      have := R.arithmetic.pow_succ (R.ofGaussian (radDen.eval a)) (stage.degree - 1)
                      rwa [hExp] at this
                    exact R.equivalence.eqv_trans pSplit
                      (R.equivalence.mul_congr (R.equivalence.eqv_symm (R.ofGaussian_pow _ _))
                        (R.equivalence.eqv_refl _))
                  exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2
                    (R.equivalence.eqv_trans (R.equivalence.mul_congr s3 (R.equivalence.eqv_refl rVal))
                      (R.equivalence.eqv_trans (R.arithmetic.mul_assoc _ _ _)
                        (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) hRad)
                          (R.equivalence.eqv_symm (evalAlg_smul R Tbase a vInit (radDen ^
                            (stage.degree - 1)) radNum)))))))

/-- Recursively collect the product of lowest nonzero coefficients of `charPoly (mulMat T_i rel_i)`
at every stage of an `IntegralTower n h r`. -/
@[expose] def integralTowerGapPoly {n : Nat} : {h r : Nat} → IntegralTower n h r → BasePoly n
  | 0, 1, .nil => 1
  | _ + 1, _, .snoc base _ _ rel =>
      let d := lowestTermDecomp (charPoly (mulMat base rel))
        (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
      integralTowerGapPoly base * d.coeff

/-- `integralTowerGapPoly T` is always nonzero. -/
theorem integralTowerGapPoly_ne_zero {n : Nat} : {h r : Nat} → (T : IntegralTower n h r) →
    integralTowerGapPoly T ≠ 0
  | 0, 1, .nil => basePoly_one_ne_zero
  | _ + 1, _, .snoc base _ _ _ =>
      basePoly_mul_ne_zero (integralTowerGapPoly_ne_zero base)
        (lowestTermDecomp_coeff_ne_zero _ _)

/-- Helper: cleared monic polynomial residual `den^n * G_n(num / den, a)` in `IntegralTower n h r`. -/
@[expose] def monicResidualAux {n h r : Nat} (T : IntegralTower n h r) (num : AlgElem n r)
    (den : BasePoly n) : Nat → AlgElem n r
  | 0 => algZero n r
  | k + 1 =>
      let prev := monicResidualAux T num den k
      if hk : k < n then
        algAdd prev (algSmul (Sparse.atom ⟨k, hk⟩ * den ^ (n - k)) (algPow T num k))
      else prev

/-- Cleared monic polynomial residual `den^n * G_n(num / den, a)` in `T`. -/
@[expose] def monicResidualElem {n h r : Nat} (T : IntegralTower n h r) (num : AlgElem n r)
    (den : BasePoly n) : AlgElem n r :=
  algAdd (algPow T num n) (monicResidualAux T num den n)

/-- Evaluate the lower-degree terms `∑_{k < m} a_k z^k` of `G_n(z, a)` in `RingEval V`. -/
@[expose] def evalGenericMonicAux {V : Type*} (R : RingEval V) {n : Nat}
    (a : Fin n → Canonical) (z : V) : Nat → V
  | 0 => R.ofGaussian 0
  | k + 1 =>
      let prev := evalGenericMonicAux R a z k
      if hk : k < n then R.add prev (R.mul (R.ofGaussian (a ⟨k, hk⟩)) (R.pow z k)) else prev

/-- Evaluate `G_n(z, a) = z^n + ∑_{k < n} a_k z^k` in `RingEval V`. -/
@[expose] def evalGenericMonic {V : Type*} (R : RingEval V) {n : Nat}
    (a : Fin n → Canonical) (z : V) : V :=
  R.add (R.pow z n) (evalGenericMonicAux R a z n)

/-- `evalAlg` of `monicResidualAux` equals `den^n * evalGenericMonicAux` whenever `den * z ≈ num`. -/
private theorem evalAlg_monicResidualAux {V : Type*} (R : RingEval V) {n h r : Nat}
    (T : IntegralTower n h r) (a : Fin n → Canonical) (v : Fin h → V) (hVal : ValidIntegral R T a v)
    (num : AlgElem n r) (den : BasePoly n) (z : V)
    (hNum : R.eqv (R.mul (R.ofGaussian (den.eval a)) z) (evalAlg R T a v num)) :
    (k : Nat) → k ≤ n →
    R.eqv (evalAlg R T a v (monicResidualAux T num den k))
      (R.mul (R.pow (R.ofGaussian (den.eval a)) n) (evalGenericMonicAux R a z k))
  | 0, _ => R.equivalence.eqv_trans (evalAlg_zero R T a v) (R.equivalence.eqv_symm (R.mul_zero _))
  | k + 1, hk => by
      have hkLt : k < n := Nat.lt_of_succ_le hk
      have ih := evalAlg_monicResidualAux R T a v hVal num den z hNum k (Nat.le_of_succ_le hk)
      unfold monicResidualAux evalGenericMonicAux
      rw [dite_eq_left hkLt, dite_eq_left hkLt]
      have hAdd := evalAlg_add R T a v (monicResidualAux T num den k)
        (algSmul (Sparse.atom ⟨k, hkLt⟩ * den ^ (n - k)) (algPow T num k))
      have termEq : R.eqv
          (evalAlg R T a v (algSmul (Sparse.atom ⟨k, hkLt⟩ * den ^ (n - k)) (algPow T num k)))
          (R.mul (R.pow (R.ofGaussian (den.eval a)) n)
            (R.mul (R.ofGaussian (a ⟨k, hkLt⟩)) (R.pow z k))) := by
        have s1 := evalAlg_smul R T a v (Sparse.atom ⟨k, hkLt⟩ * den ^ (n - k)) (algPow T num k)
        have s2 := evalAlg_pow R T a v hVal num k
        rw [basePoly_eval_mul, Sparse.eval_atom, basePoly_eval_pow] at s1
        have hPowNum : R.eqv (R.pow (evalAlg R T a v num) k)
            (R.mul (R.pow (R.ofGaussian (den.eval a)) k) (R.pow z k)) :=
          R.equivalence.eqv_trans (R.pow_congr (R.equivalence.eqv_symm hNum) k)
            (R.mul_pow (R.ofGaussian (den.eval a)) z k)
        have hCombine : R.eqv
            (R.mul (R.ofGaussian (a ⟨k, hkLt⟩ * den.eval a ^ (n - k)))
              (R.mul (R.pow (R.ofGaussian (den.eval a)) k) (R.pow z k)))
            (R.mul (R.pow (R.ofGaussian (den.eval a)) n)
              (R.mul (R.ofGaussian (a ⟨k, hkLt⟩)) (R.pow z k))) := by
          have c1 : R.eqv
              (R.mul (R.ofGaussian (a ⟨k, hkLt⟩ * den.eval a ^ (n - k)))
                (R.mul (R.pow (R.ofGaussian (den.eval a)) k) (R.pow z k)))
              (R.mul (R.mul (R.ofGaussian (a ⟨k, hkLt⟩)) (R.pow (R.ofGaussian (den.eval a)) (n - k)))
                (R.mul (R.pow (R.ofGaussian (den.eval a)) k) (R.pow z k))) :=
            R.equivalence.mul_congr
              (R.equivalence.eqv_trans (R.embedding.ofGaussian_mul (a ⟨k, hkLt⟩) (den.eval a ^ (n - k)))
                (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.ofGaussian_pow (den.eval a) (n - k))))
              (R.equivalence.eqv_refl _)
          have hSumExp : (n - k) + k = n := Nat.sub_add_cancel (Nat.le_of_lt hkLt)
          have hPowEq : R.pow (R.ofGaussian (den.eval a)) ((n - k) + k) =
              R.pow (R.ofGaussian (den.eval a)) n :=
            congrArg (R.pow (R.ofGaussian (den.eval a))) hSumExp
          have cPow : R.eqv
              (R.mul (R.pow (R.ofGaussian (den.eval a)) (n - k)) (R.pow (R.ofGaussian (den.eval a)) k))
              (R.pow (R.ofGaussian (den.eval a)) n) := by
            rw [← hPowEq]
            exact R.equivalence.eqv_symm (R.pow_add (R.ofGaussian (den.eval a)) (n - k) k)
          have rearr : ∀ A B C D : V,
              R.eqv (R.mul (R.mul A B) (R.mul C D)) (R.mul (R.mul B C) (R.mul A D)) := by
            intro A B C D
            have r1 := R.arithmetic.mul_assoc A B (R.mul C D)
            have r2 := R.equivalence.mul_congr (R.equivalence.eqv_refl A) (R.equivalence.eqv_symm
              (R.arithmetic.mul_assoc B C D))
            have r3 := R.equivalence.eqv_symm (R.arithmetic.mul_assoc A (R.mul B C) D)
            have r4 := R.equivalence.mul_congr (R.arithmetic.mul_comm A (R.mul B C)) (R.equivalence.eqv_refl D)
            exact R.equivalence.eqv_trans r1 (R.equivalence.eqv_trans r2 (R.equivalence.eqv_trans r3
              (R.equivalence.eqv_trans r4 (R.arithmetic.mul_assoc _ A D))))
          exact R.equivalence.eqv_trans c1 (R.equivalence.eqv_trans (rearr _ _ _ _) (R.equivalence.mul_congr cPow
            (R.equivalence.eqv_refl _)))
        exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _)
          (R.equivalence.eqv_trans s2 hPowNum)) hCombine)
      exact R.equivalence.eqv_trans hAdd (R.equivalence.eqv_trans (R.equivalence.add_congr ih termEq)
        (R.equivalence.eqv_symm (R.arithmetic.left_distrib _ _ _)))

/-- `evalAlg` of `monicResidualElem` equals `den^n * G_n(z, a)` whenever `den * z ≈ num`. -/
theorem evalAlg_monicResidualElem {V : Type*} (R : RingEval V) {n h r : Nat}
    (T : IntegralTower n h r) (a : Fin n → Canonical) (v : Fin h → V) (hVal : ValidIntegral R T a v)
    (num : AlgElem n r) (den : BasePoly n) (z : V)
    (hNum : R.eqv (R.mul (R.ofGaussian (den.eval a)) z) (evalAlg R T a v num)) :
    R.eqv (evalAlg R T a v (monicResidualElem T num den))
      (R.mul (R.pow (R.ofGaussian (den.eval a)) n) (evalGenericMonic R a z)) := by
  unfold monicResidualElem evalGenericMonic
  have hLead : R.eqv (evalAlg R T a v (algPow T num n))
      (R.mul (R.pow (R.ofGaussian (den.eval a)) n) (R.pow z n)) :=
    R.equivalence.eqv_trans (evalAlg_pow R T a v hVal num n)
      (R.equivalence.eqv_trans (R.pow_congr (R.equivalence.eqv_symm hNum) n) (R.mul_pow _ z n))
  have hTail := evalAlg_monicResidualAux R T a v hVal num den z hNum n (Nat.le_refl n)
  exact R.equivalence.eqv_trans (evalAlg_add R T a v _ _)
    (R.equivalence.eqv_trans (R.equivalence.add_congr hLead hTail) (R.equivalence.eqv_symm
      (R.arithmetic.left_distrib _ _ _)))

set_option genInjectivity false in
/-- Complete algebraic elimination certificate for a `RadicalFormula n h`. -/
inductive FormulaElimResult {n h : Nat} (Phi : RadicalFormula n h) : Type where
  /-- Some displayed denominator in `Phi` is nilpotent: no valid evaluation exists where `E ≠ 0`. -/
  | invalid (E : BasePoly n) (hENz : E ≠ 0)
      (refute : ∀ {V : Type*} (R : RingEval V) (a : Fin n → Canonical) (u : Fin h → V) (val : V),
        E.eval a ≠ 0 →
        Phi.tower.ValidIn R.toEvalStructure (fun k => R.ofGaussian (a k)) u →
        Phi.output.EvalIn R.toEvalStructure (combineEnv (fun k => R.ofGaussian (a k)) u) val →
        False)
  /-- Regular elimination yielding an integral tower `T`, output representation `outNum / outDen`,
  cleared residual `monicResidualElem T outNum outDen`, and one explicit nonzero exceptional
  polynomial `E_Phi ≠ 0` divisible by every stage gap, denominator, and residual gap. -/
  | regular (r : Nat) (T : IntegralTower n h r) (hDeg : AllDegGeTwo T)
      (scales : Fin h → BasePoly n) (hScalesNz : ∀ i, scales i ≠ 0)
      (outNum : AlgElem n r) (outDen : BasePoly n) (outDenNz : outDen ≠ 0)
      (E : BasePoly n) (hENz : E ≠ 0)
      (scalesDiv : ∀ a, E.eval a ≠ 0 → ∀ i, (scales i).eval a ≠ 0)
      (outDenDiv : ∀ a, E.eval a ≠ 0 → outDen.eval a ≠ 0)
      (towerGapDiv : ∀ a, E.eval a ≠ 0 → (integralTowerGapPoly T).eval a ≠ 0)
      (resGapDiv : ∀ a, E.eval a ≠ 0 →
        (lowestTermDecomp (charPoly (mulMat T (monicResidualElem T outNum outDen)))
          (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval a ≠ 0)
      (sound : ∀ {V : Type*} (R : RingEval V) (a : Fin n → Canonical) (u : Fin h → V) (val : V),
        E.eval a ≠ 0 →
        Phi.tower.ValidIn R.toEvalStructure (fun k => R.ofGaussian (a k)) u →
        Phi.output.EvalIn R.toEvalStructure (combineEnv (fun k => R.ofGaussian (a k)) u) val →
        ValidIntegral R T a (fun i => R.mul (R.ofGaussian ((scales i).eval a)) (u i)) ∧
        R.eqv (R.mul (R.ofGaussian (outDen.eval a)) val)
          (evalAlg R T a (fun i => R.mul (R.ofGaussian ((scales i).eval a)) (u i)) outNum))

/-- Eliminate any `RadicalFormula n h` into either an invalidity certificate or a complete
regular integral-tower representation with one explicit nonzero exceptional polynomial `E_Phi`. -/
def eliminateFormula {n h : Nat} (Phi : RadicalFormula n h) : FormulaElimResult Phi :=
  match eliminateTower Phi.tower with
  | .invalid Et hEtNz hRef =>
      .invalid Et hEtNz fun R a u _ hE hVal _ => hRef R a u hE hVal
  | .regular r T hDeg scales hScalesNz Et hEtNz scalesDiv soundT =>
      match eliminateRatExpr T hDeg scales hScalesNz Phi.output with
      | .nilpotent Eo hEoNz hRefOut =>
          let Eall := Et * Eo
          .invalid Eall (basePoly_mul_ne_zero hEtNz hEoNz) fun R a u val hE hVal hOut =>
            let v := fun i => R.mul (R.ofGaussian ((scales i).eval a)) (u i)
            have hV := soundT R a u (eval_ne_zero_left_of_mul hE) hVal
            hRefOut R a u v val (eval_ne_zero_right_of_mul hE) hV (fun _ => R.equivalence.eqv_refl _) hOut
      | .regular outNum outDen outDenNz Eo hEoNz outDenDiv soundOut =>
          let resElem := monicResidualElem T outNum outDen
          let resDecomp := lowestTermDecomp (charPoly (mulMat T resElem))
            (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
          have resCoeffNz : resDecomp.coeff ≠ 0 := lowestTermDecomp_coeff_ne_zero _ _
          let Egap := integralTowerGapPoly T
          have EgapNz : Egap ≠ 0 := integralTowerGapPoly_ne_zero T
          let Eall := ((Et * Eo) * Egap) * resDecomp.coeff
          have EallNz : Eall ≠ 0 :=
            basePoly_mul_ne_zero
              (basePoly_mul_ne_zero (basePoly_mul_ne_zero hEtNz hEoNz) EgapNz) resCoeffNz
          .regular r T hDeg scales hScalesNz outNum outDen outDenNz Eall EallNz
            (fun a hE => scalesDiv a
              (eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul hE))))
            (fun a hE => outDenDiv a
              (eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul hE))))
            (fun _ hE => eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul hE))
            (fun _ hE => eval_ne_zero_right_of_mul hE)
            (fun R a u val hE hVal hOut =>
              have hEt : Et.eval a ≠ 0 :=
                eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul hE))
              have hEo : Eo.eval a ≠ 0 :=
                eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul hE))
              have hV := soundT R a u hEt hVal
              ⟨hV, soundOut R a u _ val hEo hV (fun _ => R.equivalence.eqv_refl _) hOut⟩)

end Purelib.Algebra.Radical.Elimination
