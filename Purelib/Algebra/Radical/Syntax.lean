module

public import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Radical-tower syntax and generic branch semantics

Defines finite multivariate rational expressions over Gaussian-rational constants
(retaining every displayed denominator guard without silent cancellation),
arbitrary-height sequential radical towers `u_j ^ d_j = R_j(a, u_1, ..., u_(j-1))`
with `d_j ≥ 2`, and radical formulas targeting degree-`n` monic polynomials.
-/

public section

namespace Purelib.Algebra.Radical

open Purelib.Data.Gaussian.Basic (Canonical)

set_option genInjectivity false in
/-- Finite multivariate rational expression over Gaussian-rational constants.

Every division node retains its displayed denominator expression without silent
algebraic cancellation, so division by zero on any branch is faithfully guarded.
-/
inductive RatExpr (arity : Nat) : Type where
  /-- Exact Gaussian-rational constant. -/
  | const (value : Canonical)
  /-- Variable reading coordinate `index`. -/
  | var (index : Fin arity)
  /-- Sum of two rational expressions. -/
  | add (left right : RatExpr arity)
  /-- Negation of a rational expression. -/
  | neg (inner : RatExpr arity)
  /-- Difference of two rational expressions. -/
  | sub (left right : RatExpr arity)
  /-- Product of two rational expressions. -/
  | mul (left right : RatExpr arity)
  /-- Quotient `num / den` requiring `den` to evaluate nonzero on the branch. -/
  | div (num den : RatExpr arity)
  deriving DecidableEq

set_option genInjectivity false in
/-- One stage of a radical tower adjoining a `degree`-th root (`degree ≥ 2`)
of a rational expression in the `n` base coefficients and `j` prior radicals. -/
structure RadicalStage (n j : Nat) where
  /-- Root extraction degree `d_j ≥ 2`. -/
  degree : Nat
  /-- Witness that the root degree is at least two. -/
  degree_ge_two : 2 ≤ degree
  /-- Radicand rational expression in the `n` base variables and `j` prior radicals. -/
  radicand : RatExpr (n + j)

set_option genInjectivity false in
/-- A finite sequential radical tower of height `h` over `n` base polynomial coefficients. -/
inductive RadicalTower (n : Nat) : Nat → Type where
  /-- Empty tower of height `0` (pure rational functions of the `n` base coefficients). -/
  | nil : RadicalTower n 0
  /-- Adjoin one radical stage `u_j ^ d_j = R_j(a, u_0, ..., u_{j-1})` on top of `base`. -/
  | snoc {j : Nat} (base : RadicalTower n j) (stage : RadicalStage n j) : RadicalTower n (j + 1)

/-- Total algebraic rank `∏_{i < h} d_i` of the finite-rank quotient algebra of a radical tower. -/
@[expose] def RadicalTower.rank {n : Nat} : {h : Nat} → RadicalTower n h → Nat
  | 0, .nil => 1
  | _ + 1, .snoc base stage => base.rank * stage.degree

/-- The rank of any radical tower is strictly positive. -/
theorem RadicalTower.rank_pos {n : Nat} : {h : Nat} → (tower : RadicalTower n h) → 0 < tower.rank
  | 0, .nil => Nat.zero_lt_one
  | _ + 1, .snoc base stage =>
      Nat.mul_pos (rank_pos base) (Nat.lt_of_lt_of_le (by decide : 0 < 2) stage.degree_ge_two)

set_option genInjectivity false in
/-- A complete radical formula of height `h` for degree-`n` polynomials:
a radical tower of height `h` together with a displayed rational output expression. -/
structure RadicalFormula (n h : Nat) where
  /-- Underlying sequential radical tower. -/
  tower : RadicalTower n h
  /-- Final rational expression combining the `n` coefficients and `h` radicals. -/
  output : RatExpr (n + h)

/-- Combine a base tuple `a : Fin n → V` and radical tuple `u : Fin j → V` into `Fin (n + j) → V`. -/
@[expose] def combineEnv {V : Type*} {n j : Nat} (a : Fin n → V) (u : Fin j → V) : Fin (n + j) → V :=
  fun i =>
    if h : i.val < n then a ⟨i.val, h⟩
    else u ⟨i.val - n, by omega0⟩

/-- Reading a base index from `combineEnv a u` recovers `a`. -/
theorem combineEnv_left {V : Type*} {n j : Nat} (a : Fin n → V) (u : Fin j → V) (k : Fin n) :
    combineEnv a u ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right n j)⟩ = a k := by
  unfold combineEnv
  rw [dite_eq_left k.isLt]

/-- Reading a radical index from `combineEnv a u` recovers `u`. -/
theorem combineEnv_right {V : Type*} {n j : Nat} (a : Fin n → V) (u : Fin j → V) (k : Fin j) :
    combineEnv a u ⟨n + k.val, Nat.add_lt_add_left k.isLt n⟩ = u k := by
  unfold combineEnv
  have notLt : ¬ n + k.val < n := by omega0
  rw [dite_eq_right notLt]
  have idxEq : (⟨n + k.val - n, by omega0⟩ : Fin j) = k := Fin.ext (by dsimp only; omega0)
  rw [idxEq]

set_option genInjectivity false in
/-- Semantic algebra interface for evaluating `RatExpr` and `RadicalTower` over any carrier
(exact Gaussian rationals, constructive complex ball values, or rings) with an explicit
equivalence relation `eqv` and zero predicate `isZero`. -/
structure EvalStructure (V : Type*) where
  /-- Embed exact Gaussian-rational constants. -/
  ofGaussian : Canonical → V
  /-- Addition operation. -/
  add : V → V → V
  /-- Negation operation. -/
  neg : V → V
  /-- Subtraction operation. -/
  sub : V → V → V
  /-- Multiplication operation. -/
  mul : V → V → V
  /-- Natural power operation. -/
  pow : V → Nat → V
  /-- Operational equality relation on `V`. -/
  eqv : V → V → Prop
  /-- Zero predicate on `V`. -/
  isZero : V → Prop

/-- Inductive guarded evaluation relation `RatExpr.EvalIn S env e v`, requiring every
displayed denominator to satisfy `¬ S.isZero denVal` and `S.eqv (S.mul v denVal) numVal`. -/
inductive RatExpr.EvalIn {V : Type*} (S : EvalStructure V) {arity : Nat}
    (env : Fin arity → V) : RatExpr arity → V → Prop where
  /-- Constant evaluation matching `S.ofGaussian c`. -/
  | const (c : Canonical) (v : V) (h : S.eqv v (S.ofGaussian c)) :
      EvalIn S env (.const c) v
  /-- Variable lookup matching `env i`. -/
  | var (i : Fin arity) (v : V) (h : S.eqv v (env i)) :
      EvalIn S env (.var i) v
  /-- Addition of two evaluated subexpressions. -/
  | add {l r : RatExpr arity} {vl vr v : V}
      (hl : EvalIn S env l vl) (hr : EvalIn S env r vr) (h : S.eqv v (S.add vl vr)) :
      EvalIn S env (.add l r) v
  /-- Negation of an evaluated subexpression. -/
  | neg {e : RatExpr arity} {ve v : V}
      (he : EvalIn S env e ve) (h : S.eqv v (S.neg ve)) :
      EvalIn S env (.neg e) v
  /-- Difference of two evaluated subexpressions. -/
  | sub {l r : RatExpr arity} {vl vr v : V}
      (hl : EvalIn S env l vl) (hr : EvalIn S env r vr) (h : S.eqv v (S.sub vl vr)) :
      EvalIn S env (.sub l r) v
  /-- Product of two evaluated subexpressions. -/
  | mul {l r : RatExpr arity} {vl vr v : V}
      (hl : EvalIn S env l vl) (hr : EvalIn S env r vr) (h : S.eqv v (S.mul vl vr)) :
      EvalIn S env (.mul l r) v
  /-- Quotient guarded by `¬ S.isZero vd` and `S.eqv (S.mul v vd) vn`. -/
  | div {num den : RatExpr arity} {vn vd v : V}
      (hnum : EvalIn S env num vn) (hden : EvalIn S env den vd)
      (hdenNz : ¬ S.isZero vd) (h : S.eqv (S.mul v vd) vn) :
      EvalIn S env (.div num den) v

/-- Validity of a radical assignment `u : Fin h → V` for a tower over base point `a : Fin n → V`:
every stage's radicand evaluates (with all displayed denominators nonzero) to `r_j`,
and `u_j ^ d_j ≈ r_j`. -/
@[expose] def RadicalTower.ValidIn {V : Type*} (S : EvalStructure V) {n : Nat} :
    {h : Nat} → RadicalTower n h → (Fin n → V) → (Fin h → V) → Prop
  | 0, .nil, _, _ => True
  | j + 1, .snoc base stage, a, u =>
      let uInit : Fin j → V := fun i => u i.castSucc
      let uLast : V := u ⟨j, Nat.lt_succ_self j⟩
      base.ValidIn S a uInit ∧
      ∃ r : V, stage.radicand.EvalIn S (combineEnv a uInit) r ∧
        S.eqv (S.pow uLast stage.degree) r

/-- Exact evaluation structure on any commutative ring containing `Canonical`. -/
@[expose] def EvalStructure.exactGaussian : EvalStructure Canonical where
  ofGaussian := id
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  pow := (· ^ ·)
  eqv := Eq
  isZero x := x = 0

end Purelib.Algebra.Radical
