module

public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Data.Fin.Bijection.Derived.Projection
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.LinearAlgebra.Matrix.NormalForm.Basic
public import Purelib.LinearAlgebra.Matrix.NormalForm.Compute
public import Purelib.LinearAlgebra.Matrix.NormalForm.Coordinates
public import Purelib.LinearAlgebra.Matrix.Rectangular
import Purelib.NumberTheory.Prime.Factor
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
import Purelib.Data.Rat.Fraction.Order.Cast
import Purelib.Data.Nat.Induction
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Solvable Galois automorphism groups, Artin's theorem, and prime-cyclic series

This module constructs:
1. Explicit finite groups (`FinGroup`), decidable boolean subgroups (`Subgroup`),
   commutator subgroups, and constructive prime-cyclic subnormal series from
   solvability (`Action.Trivial (derivedAt G.regularAction d)`).
2. Explicit Galois automorphism groups (`AutoGroup L`) of finite field
   extensions `L : FinFieldExt K N`, Dedekind linear independence, Reynolds
   fixed subfields via `NormalForm.compute`, Artin's dimension theorem, and
   explicit prime-degree cyclic field steps (`CyclicPrimeExt`).
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Data.Vector
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action derived derivedAt DerivedMember)
open Purelib.LinearAlgebra.Matrix (Rectangular NormalForm)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)

/-! ## Finite boolean helpers, pigeonhole, and strong recursion in `Type` -/

/-- Type-valued strong recursion on `Nat` by structural recursion on a bound (no `WellFounded.fix`). -/
def strongRecType {motive : Nat → Type _}
    (step : ∀ n, (∀ m, m < n → motive m) → motive n) (n : Nat) : motive n :=
  let rec go : (bound : Nat) → ∀ m, m < bound → motive m
    | 0, _, h => False.elim (Nat.not_lt_zero _ h)
    | bound + 1, m, h =>
        step m fun k hk => go bound k (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ h))
  go (n + 1) n (Nat.lt_succ_self n)

/-- Characteristic-zero predicate for a commutative ring: every positive natural cast is nonzero. -/
abbrev CharZeroField (K : Type*) [CommRing K] : Prop :=
  ∀ n : Nat, 0 < n → (n : K) ≠ 0

/-- The canonical rational field has characteristic zero. -/
theorem charZero_rational : CharZeroField Rational := fun _ hn =>
  Purelib.Data.Rat.Fraction.Order.Cast.rational_natCast_nonzero (Nat.ne_of_gt hn)

/-- Natural casts into `AlgElem A` agree with base-ring scalar embeddings. -/
theorem AlgElem.natCast_eq_scalar {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d} :
    (n : Nat) → (n : AlgElem A) = AlgElem.scalar (A := A) (n : K)
  | 0 => by rw [Nat.cast_zero, Nat.cast_zero, AlgElem.scalar_zero]
  | n + 1 => by
      rw [Nat.cast_succ, Nat.cast_succ, AlgElem.scalar_add, AlgElem.scalar_one,
        AlgElem.natCast_eq_scalar n]

/-- Every finite field extension of a characteristic-zero explicit field has characteristic zero. -/
theorem charZero_finFieldExt {K : Type*} [ExplicitField K] [DecidableEq K] {d : Nat}
    (hK : CharZeroField K) (F : FinFieldExt K d) : CharZeroField (AlgElem F.toFinAlgebra) := by
  intro n hn hZero
  rw [AlgElem.natCast_eq_scalar, ← AlgElem.scalar_zero (A := F.toFinAlgebra)] at hZero
  exact hK n hn (F.scalar_injective hZero)

/-- Reindex a finite sum along an explicit `Bijection n n`. -/
theorem sumFin_bijection {K : Type*} [CommRing K] {n : Nat}
    (e : Bijection n n) (f : Fin n → K) :
    sumFin (fun i => f (e.forward i)) = sumFin f := by
  calc
    sumFin (fun i => f (e.forward i))
        = sumFin (fun i => sumFin (fun j => if j = e.forward i then f j else 0)) :=
          sumFin_congr fun i => (sumFin_ite_eq (e.forward i) f).symm
    _ = sumFin (fun j => sumFin (fun i => if j = e.forward i then f j else 0)) := sumFin_swap _
    _ = sumFin (fun j => sumFin (fun i => if i = e.backward j then f j else 0)) := by
          apply sumFin_congr; intro j; apply sumFin_congr; intro i
          by_cases h : i = e.backward j
          · subst h; rw [e.forward_backward, ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', e.backward_forward]))]
    _ = sumFin f := sumFin_congr fun j => sumFin_ite_eq (e.backward j) (fun _ => f j)

/-- Check whether any `i : Fin n` satisfies boolean predicate `p`. -/
@[expose] def anyFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, p => p ⟨0, Nat.zero_lt_succ _⟩ || anyFin (fun i => p i.succ)

theorem anyFin_eq_true : {n : Nat} → {p : Fin n → Bool} →
    anyFin p = true ↔ ∃ i : Fin n, p i = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | n + 1, p => by
      constructor
      · intro h
        unfold anyFin at h
        cases h0 : p ⟨0, Nat.zero_lt_succ n⟩ with
        | true => exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
        | false =>
            rw [h0, Bool.false_or] at h
            obtain ⟨i, hi⟩ := (anyFin_eq_true (n := n) (p := fun j => p j.succ)).mp h
            exact ⟨i.succ, hi⟩
      · rintro ⟨i, hi⟩
        unfold anyFin
        rcases i with ⟨v, hv⟩
        cases v with
        | zero => rw [hi]; rfl
        | succ k =>
            have hTail : anyFin (fun j : Fin n => p j.succ) = true :=
              (anyFin_eq_true (n := n)).mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hv⟩, hi⟩
            rw [hTail, Bool.or_true]

theorem anyFin_eq_false {n : Nat} {p : Fin n → Bool} :
    anyFin p = false ↔ ∀ i : Fin n, p i = false := by
  constructor
  · intro h i
    cases hi : p i with
    | false => rfl
    | true =>
        have hT : anyFin p = true := anyFin_eq_true.mpr ⟨i, hi⟩
        rw [h] at hT; exact Bool.noConfusion hT
  · intro h
    cases hA : anyFin p with
    | false => rfl
    | true =>
        obtain ⟨i, hi⟩ := anyFin_eq_true.mp hA
        rw [h i] at hi; exact Bool.noConfusion hi

/-- Find the first `i : Fin n` satisfying boolean predicate `p`. -/
@[expose] def findFin? : {n : Nat} → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
      if p ⟨0, Nat.zero_lt_succ n⟩ then some ⟨0, Nat.zero_lt_succ n⟩
      else match findFin? (fun i : Fin n => p i.succ) with
        | some i => some i.succ
        | none => none

theorem findFin?_eq_some : {n : Nat} → {p : Fin n → Bool} → {i : Fin n} →
    findFin? p = some i → p i = true
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, p, i, h => by
      unfold findFin? at h
      cases h0 : p ⟨0, Nat.zero_lt_succ n⟩ with
      | true =>
          rw [h0, ite_eq_left rfl] at h
          have hEq : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i := Option.some.inj h
          rw [← hEq]; exact h0
      | false =>
          rw [h0, ite_eq_right (fun e => Bool.noConfusion e)] at h
          cases hRec : findFin? (fun j : Fin n => p j.succ) with
          | none => rw [hRec] at h; cases h
          | some j =>
              rw [hRec] at h
              have hEq : j.succ = i := Option.some.inj h
              rw [← hEq]; exact findFin?_eq_some (p := fun k : Fin n => p k.succ) hRec

theorem findFin?_eq_none : {n : Nat} → {p : Fin n → Bool} →
    findFin? p = none → ∀ i : Fin n, p i = false
  | 0, _, _, i => Fin.elim0 i
  | n + 1, p, h, i => by
      unfold findFin? at h
      cases h0 : p ⟨0, Nat.zero_lt_succ n⟩ with
      | true =>
          rw [h0, ite_eq_left rfl] at h
          cases h
      | false =>
          rw [h0, ite_eq_right (fun e => Bool.noConfusion e)] at h
          cases hRec : findFin? (fun j : Fin n => p j.succ) with
          | some j => rw [hRec] at h; cases h
          | none =>
              rcases i with ⟨v, hv⟩
              cases v with
              | zero => exact h0
              | succ k =>
                  exact findFin?_eq_none (p := fun j : Fin n => p j.succ) hRec ⟨k, Nat.lt_of_succ_lt_succ hv⟩

/-- Convert a boolean to `1` (`true`) or `0` (`false`). -/
@[expose] def boolToNat : Bool → Nat
  | true => 1
  | false => 0

/-- Count the number of `i : Fin n` with `p i = true`. -/
@[expose] def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => boolToNat (p ⟨0, Nat.zero_lt_succ n⟩) + countFin (fun i : Fin n => p i.succ)

theorem countFin_le : {n : Nat} → (p : Fin n → Bool) → countFin p ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, p => by
      unfold countFin
      have hRec := countFin_le (fun i : Fin n => p i.succ)
      cases p ⟨0, Nat.zero_lt_succ n⟩ <;> dsimp only [boolToNat] <;> omega0

theorem countFin_congr : {n : Nat} → {p q : Fin n → Bool} →
    (∀ i, p i = q i) → countFin p = countFin q
  | 0, _, _, _ => rfl
  | n + 1, p, q, h => by
      unfold countFin
      rw [h ⟨0, Nat.zero_lt_succ n⟩, countFin_congr (fun i : Fin n => h i.succ)]

theorem countFin_mono : {n : Nat} → {p q : Fin n → Bool} →
    (∀ i, p i = true → q i = true) → countFin p ≤ countFin q
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, p, q, h => by
      unfold countFin
      have hRec := countFin_mono (fun i : Fin n => h i.succ)
      cases hp : p ⟨0, Nat.zero_lt_succ n⟩ with
      | false =>
          cases q ⟨0, Nat.zero_lt_succ n⟩ <;> dsimp only [boolToNat] <;> omega0
      | true =>
          rw [h ⟨0, Nat.zero_lt_succ n⟩ hp]; dsimp only [boolToNat]; omega0

theorem countFin_lt_of_extra : {n : Nat} → {p q : Fin n → Bool} →
    (∀ i, p i = true → q i = true) → (i0 : Fin n) → p i0 = false → q i0 = true →
    countFin p < countFin q
  | 0, _, _, _, i0, _, _ => Fin.elim0 i0
  | n + 1, p, q, h, i0, hp0, hq0 => by
      unfold countFin
      rcases i0 with ⟨v, hv⟩
      cases v with
      | zero =>
          have hRec := countFin_mono (fun i : Fin n => h i.succ)
          rw [hp0, hq0]; dsimp only [boolToNat]; omega0
      | succ k =>
          have hRec := countFin_lt_of_extra (fun i : Fin n => h i.succ)
            ⟨k, Nat.lt_of_succ_lt_succ hv⟩ hp0 hq0
          cases hp : p ⟨0, Nat.zero_lt_succ n⟩ with
          | false =>
              cases q ⟨0, Nat.zero_lt_succ n⟩ <;> dsimp only [boolToNat] <;> omega0
          | true =>
              rw [h ⟨0, Nat.zero_lt_succ n⟩ hp]; dsimp only [boolToNat]; omega0

theorem countFin_pos_of_mem {n : Nat} {p : Fin n → Bool} (i0 : Fin n) (h : p i0 = true) :
    0 < countFin p := by
  have hZ : ∀ m : Nat, countFin (fun _ : Fin m => false) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        change 0 + countFin (fun _ : Fin m => false) = 0
        rw [Nat.zero_add, ih]
  rw [← hZ n]
  exact countFin_lt_of_extra (fun _ hf => Bool.noConfusion hf) i0 rfl h

theorem countFin_eq_zero_iff {n : Nat} {p : Fin n → Bool} :
    countFin p = 0 ↔ ∀ i : Fin n, p i = false := by
  constructor
  · intro h i
    cases hi : p i with
    | false => rfl
    | true =>
        have hPos := countFin_pos_of_mem i hi
        omega0
  · intro h
    induction n with
    | zero => rfl
    | succ m ih =>
        unfold countFin
        rw [h ⟨0, Nat.zero_lt_succ m⟩]
        change 0 + countFin (fun i : Fin m => p i.succ) = 0
        rw [Nat.zero_add]
        exact ih (fun i => h i.succ)

/-- Integer sum representation of `countFin`. -/
theorem countFin_eq_sumFin_int : {n : Nat} → (p : Fin n → Bool) →
    (countFin p : Int) = sumFin (fun i : Fin n => if p i = true then (1 : Int) else 0)
  | 0, _ => rfl
  | n + 1, p => by
      unfold countFin
      rw [sumFin_succ, Int.natCast_add, countFin_eq_sumFin_int (fun i : Fin n => p i.succ)]
      have h0Eq : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
      rw [h0Eq]
      cases hp : p ⟨0, Nat.zero_lt_succ n⟩ with
      | false =>
          rw [ite_eq_right (fun h => Bool.noConfusion h)]; rfl
      | true =>
          rw [ite_eq_left rfl]; rfl

/-- Natural cast of `countFin p` into any commutative ring equals the indicator `sumFin`. -/
theorem countFin_cast_eq_sumFin {K : Type*} [CommRing K] : {n : Nat} → (p : Fin n → Bool) →
    (countFin p : K) = sumFin (fun i : Fin n => if p i = true then (1 : K) else 0)
  | 0, _ => AddMonoidWithOne.natCast_zero
  | n + 1, p => by
      unfold countFin
      rw [sumFin_succ]
      have h0Eq : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
      rw [h0Eq]
      cases hp : p ⟨0, Nat.zero_lt_succ n⟩ with
      | false =>
          rw [ite_eq_right (fun h => Bool.noConfusion h)]
          change ((0 + countFin (fun i : Fin n => p i.succ) : Nat) : K) =
            0 + sumFin (fun i : Fin n => if p i.succ = true then (1 : K) else 0)
          rw [Nat.zero_add, zero_add]
          exact countFin_cast_eq_sumFin (fun i : Fin n => p i.succ)
      | true =>
          rw [ite_eq_left rfl]
          change ((1 + countFin (fun i : Fin n => p i.succ) : Nat) : K) =
            1 + sumFin (fun i : Fin n => if p i.succ = true then (1 : K) else 0)
          rw [Nat.add_comm 1]
          exact (AddMonoidWithOne.natCast_succ (countFin fun i : Fin n => p i.succ)).trans
            ((add_comm _ 1).trans (congrArg (1 + ·) (countFin_cast_eq_sumFin (fun i : Fin n => p i.succ))))

/-- Constructive finite pigeonhole principle on `Fin (n + 1) → Fin n`. -/
theorem fin_pigeonhole : {n : Nat} → (f : Fin (n + 1) → Fin n) →
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_one⟩)
  | n + 1, f => by
      let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      let v0 : Fin (n + 1) := f lastIdx
      cases hFound : findFin? (fun i : Fin (n + 1) => decide (f i.castSucc = v0)) with
      | some i =>
          have hEq : f i.castSucc = v0 := of_decide_eq_true (findFin?_eq_some hFound)
          exact ⟨i.castSucc, lastIdx, i.isLt, hEq⟩
      | none =>
          have hNe : ∀ i : Fin (n + 1), f i.castSucc ≠ v0 := by
            intro i hEq
            have hF := findFin?_eq_none hFound i
            rw [decide_eq_true hEq] at hF
            exact Bool.noConfusion hF
          let compress : Fin (n + 1) → Fin n := fun i =>
            if h : (f i.castSucc).val < v0.val then
              ⟨(f i.castSucc).val, by have := v0.isLt; omega0⟩
            else
              ⟨(f i.castSucc).val - 1, by
                have hNotEq : (f i.castSucc).val ≠ v0.val := fun e => hNe i (Fin.ext e)
                have hLt := (f i.castSucc).isLt
                omega0⟩
          obtain ⟨i, j, hij, hComp⟩ := fin_pigeonhole compress
          refine ⟨i.castSucc, j.castSucc, hij, Fin.ext ?_⟩
          have hVal := congrArg Fin.val hComp
          dsimp only [compress] at hVal
          have hNeI : (f i.castSucc).val ≠ v0.val := fun e => hNe i (Fin.ext e)
          have hNeJ : (f j.castSucc).val ≠ v0.val := fun e => hNe j (Fin.ext e)
          by_cases hi : (f i.castSucc).val < v0.val
          · rw [dite_eq_left hi] at hVal
            by_cases hj : (f j.castSucc).val < v0.val
            · rw [dite_eq_left hj] at hVal; exact hVal
            · rw [dite_eq_right hj] at hVal; dsimp only at hVal; omega0
          · rw [dite_eq_right hi] at hVal
            by_cases hj : (f j.castSucc).val < v0.val
            · rw [dite_eq_left hj] at hVal; dsimp only at hVal; omega0
            · rw [dite_eq_right hj] at hVal; dsimp only at hVal; omega0

/-! ## Explicit finite groups, boolean subgroups, and prime-cyclic series -/

set_option genInjectivity false in
/-- An explicit finite group with multiplication and inverse tables on `Fin order`. -/
structure FinGroup where
  /-- Cardinality of the group. -/
  order : Nat
  /-- Group order is strictly positive. -/
  order_pos : 0 < order
  /-- Identity element. -/
  id : Fin order
  /-- Multiplication table. -/
  mul : Fin order → Fin order → Fin order
  /-- Inverse table. -/
  inv : Fin order → Fin order
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  /-- Left identity law. -/
  id_mul : ∀ a, mul id a = a
  /-- Right identity law. -/
  mul_id : ∀ a, mul a id = a
  /-- Right inverse law. -/
  mul_inv : ∀ a, mul a (inv a) = id
  /-- Left inverse law. -/
  inv_mul : ∀ a, mul (inv a) a = id

constructive_injectivity FinGroup

namespace FinGroup

variable (G : FinGroup)

/-- Repeated multiplication `a ^ k` in `G`. -/
@[expose] def pow (a : Fin G.order) : Nat → Fin G.order
  | 0 => G.id
  | k + 1 => G.mul (pow a k) a

theorem pow_zero (a : Fin G.order) : G.pow a 0 = G.id := rfl
theorem pow_succ (a : Fin G.order) (k : Nat) : G.pow a (k + 1) = G.mul (G.pow a k) a := rfl
theorem pow_one (a : Fin G.order) : G.pow a 1 = a := G.id_mul a

theorem pow_add (a : Fin G.order) (m : Nat) : (n : Nat) →
    G.pow a (m + n) = G.mul (G.pow a m) (G.pow a n)
  | 0 => by rw [Nat.add_zero, pow_zero, G.mul_id]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, pow_add a m n, G.mul_assoc]

theorem pow_mul (a : Fin G.order) (m : Nat) : (n : Nat) →
    G.pow a (m * n) = G.pow (G.pow a m) n
  | 0 => by rw [Nat.mul_zero, pow_zero, pow_zero]
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_succ, pow_mul a m n]

theorem inv_id : G.inv G.id = G.id := by
  have h := G.id_mul (G.inv G.id)
  rw [G.mul_inv] at h
  exact h.symm

theorem inv_inv (a : Fin G.order) : G.inv (G.inv a) = a := by
  calc
    G.inv (G.inv a) = G.mul (G.inv (G.inv a)) G.id := (G.mul_id _).symm
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.inv_mul]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.id a := by rw [G.inv_mul]
    _ = a := G.id_mul a

theorem inv_mul_rev (a b : Fin G.order) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.id := by
    rw [G.mul_assoc a b, ← G.mul_assoc b (G.inv b), G.mul_inv, G.id_mul, G.mul_inv]
  calc
    G.inv (G.mul a b) = G.mul (G.inv (G.mul a b)) G.id := (G.mul_id _).symm
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) := by rw [h1]
    _ = G.mul (G.mul (G.inv (G.mul a b)) (G.mul a b)) (G.mul (G.inv b) (G.inv a)) :=
          (G.mul_assoc _ _ _).symm
    _ = G.mul G.id (G.mul (G.inv b) (G.inv a)) := by rw [G.inv_mul]
    _ = G.mul (G.inv b) (G.inv a) := G.id_mul _

theorem mul_left_cancel {a b c : Fin G.order} (h : G.mul a b = G.mul a c) : b = c := by
  have h' := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.id_mul, G.id_mul] at h'
  exact h'

theorem mul_right_cancel {a b c : Fin G.order} (h : G.mul b a = G.mul c a) : b = c := by
  have h' := congrArg (fun x => G.mul x (G.inv a)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_id, G.mul_id] at h'
  exact h'

/-- Commutator `b⁻¹ * a⁻¹ * b * a` matching `Bijection.commutator (leftMul a) (leftMul b)`. -/
@[expose] def comm (a b : Fin G.order) : Fin G.order :=
  G.mul (G.inv b) (G.mul (G.inv a) (G.mul b a))

theorem mul_comm_eq (a b : Fin G.order) : G.mul b a = G.mul (G.mul a b) (G.comm a b) := by
  unfold comm
  rw [G.mul_assoc a b, ← G.mul_assoc b (G.inv b), G.mul_inv, G.id_mul,
    ← G.mul_assoc a (G.inv a), G.mul_inv, G.id_mul]

/-- Left multiplication bijection `x ↦ g * x` on `Fin G.order`. -/
@[expose] def leftMul (g : Fin G.order) : Bijection G.order G.order where
  forward x := G.mul g x
  backward x := G.mul (G.inv g) x
  backward_forward x := by rw [← G.mul_assoc, G.inv_mul, G.id_mul]
  forward_backward x := by rw [← G.mul_assoc, G.mul_inv, G.id_mul]

theorem leftMul_id_same : Bijection.Same (G.leftMul G.id) (Bijection.identity G.order) :=
  fun x => G.id_mul x

theorem leftMul_mul_same (a b : Fin G.order) :
    Bijection.Same (Bijection.comp (G.leftMul b) (G.leftMul a)) (G.leftMul (G.mul b a)) :=
  fun x => (G.mul_assoc b a x).symm

theorem leftMul_inv_same (a : Fin G.order) :
    Bijection.Same (G.leftMul a).reverse (G.leftMul (G.inv a)) :=
  fun _ => rfl

theorem leftMul_comm_same (a b : Fin G.order) :
    Bijection.Same (Bijection.commutator (G.leftMul a) (G.leftMul b)) (G.leftMul (G.comm a b)) := by
  intro x
  change G.mul (G.inv b) (G.mul (G.inv a) (G.mul b (G.mul a x))) =
    G.mul (G.mul (G.inv b) (G.mul (G.inv a) (G.mul b a))) x
  rw [G.mul_assoc, G.mul_assoc, G.mul_assoc]

/-- Left regular permutation action of `G` on `Fin G.order`. -/
@[expose] def regularAction : Action G.order where
  contains b := ∃ g : Fin G.order, Bijection.Same b (G.leftMul g)
  identity := ⟨G.id, Bijection.same_symm G.leftMul_id_same⟩
  comp := by
    rintro left right ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨G.mul h g, fun x => ?_⟩
    change right.forward (left.forward x) = G.mul (G.mul h g) x
    rw [hg x]
    change right.forward (G.mul g x) = G.mul (G.mul h g) x
    rw [hh (G.mul g x)]
    exact (G.mul_assoc h g x).symm
  reverse := by
    rintro value ⟨g, hg⟩
    refine ⟨G.inv g, fun x => ?_⟩
    have hEq : value.forward (G.mul (G.inv g) x) = x := by
      rw [hg (G.mul (G.inv g) x)]; change G.mul g (G.mul (G.inv g) x) = x
      rw [← G.mul_assoc, G.mul_inv, G.id_mul]
    calc
      value.reverse.forward x = value.backward x := rfl
      _ = value.backward (value.forward (G.mul (G.inv g) x)) := congrArg value.backward hEq.symm
      _ = G.mul (G.inv g) x := value.backward_forward _
  same := by
    rintro left right hSame ⟨g, hg⟩
    exact ⟨g, Bijection.same_trans (Bijection.same_symm hSame) hg⟩

end FinGroup

set_option genInjectivity false in
/-- An explicit decidable subgroup of a finite group `G`. -/
structure Subgroup (G : FinGroup) where
  /-- Boolean membership predicate on `Fin G.order`. -/
  mem : Fin G.order → Bool
  /-- Identity belongs to the subgroup. -/
  mem_id : mem G.id = true
  /-- Closure under group multiplication. -/
  mem_mul : ∀ {a b}, mem a = true → mem b = true → mem (G.mul a b) = true
  /-- Closure under group inversion. -/
  mem_inv : ∀ {a}, mem a = true → mem (G.inv a) = true

constructive_injectivity Subgroup

namespace Subgroup

variable {G : FinGroup}

/-- Cardinality of a subgroup `H`. -/
@[expose] def card (H : Subgroup G) : Nat := countFin H.mem

theorem card_pos (H : Subgroup G) : 0 < H.card := countFin_pos_of_mem G.id H.mem_id

theorem card_le (H : Subgroup G) : H.card ≤ G.order := countFin_le H.mem

theorem mem_pow (H : Subgroup G) {a : Fin G.order} (ha : H.mem a = true) :
    (k : Nat) → H.mem (G.pow a k) = true
  | 0 => H.mem_id
  | k + 1 => H.mem_mul (H.mem_pow ha k) ha

/-- The whole group `G` as a subgroup. -/
@[expose] def top (G : FinGroup) : Subgroup G where
  mem _ := true
  mem_id := rfl
  mem_mul _ _ := rfl
  mem_inv _ := rfl

/-- The trivial subgroup `{id}` of `G`. -/
@[expose] def bot (G : FinGroup) : Subgroup G where
  mem g := decide (g = G.id)
  mem_id := decide_eq_true rfl
  mem_mul {a b} ha hb := by
    have ha' := of_decide_eq_true ha
    have hb' := of_decide_eq_true hb
    subst ha'; subst hb'; rw [G.id_mul]; exact decide_eq_true rfl
  mem_inv {a} ha := by
    have ha' := of_decide_eq_true ha
    subst ha'; rw [G.inv_id]; exact decide_eq_true rfl

theorem bot_card (G : FinGroup) : (bot G).card = 1 := by
  have hInt : ((bot G).card : Int) = 1 := by
    unfold card
    rw [countFin_eq_sumFin_int]
    calc
      sumFin (fun i : Fin G.order => if decide (i = G.id) = true then (1 : Int) else 0)
          = sumFin (fun i : Fin G.order => if i = G.id then (1 : Int) else 0) := by
            apply sumFin_congr; intro i
            by_cases h : i = G.id
            · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
            · rw [decide_eq_false h, ite_eq_right (fun e => Bool.noConfusion e), ite_eq_right h]
      _ = 1 := sumFin_ite_eq G.id (fun _ => (1 : Int))
  omega0

/-- Subgroup inclusion `H1 ⊆ H2`. -/
@[expose] def Le (H1 H2 : Subgroup G) : Prop := ∀ g, H1.mem g = true → H2.mem g = true

theorem le_refl (H : Subgroup G) : H.Le H := fun _ h => h
theorem le_trans {H1 H2 H3 : Subgroup G} (h12 : H1.Le H2) (h23 : H2.Le H3) : H1.Le H3 :=
  fun g hg => h23 g (h12 g hg)

/-- Normality `K ◁ H`: `K ⊆ H` and `H` normalizes `K`. -/
@[expose] def Normal (K H : Subgroup G) : Prop :=
  K.Le H ∧ ∀ h k, H.mem h = true → K.mem k = true → K.mem (G.mul h (G.mul k (G.inv h))) = true

/-- Relative abelianness `[H, H] ⊆ K`. -/
@[expose] def CommIn (H K : Subgroup G) : Prop :=
  ∀ a b, H.mem a = true → H.mem b = true → K.mem (G.comm a b) = true

/-! ### Finite subgroup generation by bounded multiplication closure -/

/-- One multiplication-closure step on a boolean subset of `G`. -/
private def closeStep (G : FinGroup) (S : Fin G.order → Bool) : Fin G.order → Bool :=
  fun g => S g || anyFin (fun a : Fin G.order => S a && S (G.mul (G.inv a) g))

private theorem closeStep_mono {S : Fin G.order → Bool} {g : Fin G.order} (h : S g = true) :
    closeStep G S g = true := by
  unfold closeStep; rw [h]; rfl

private theorem closeStep_mul {S : Fin G.order → Bool} {a b : Fin G.order}
    (ha : S a = true) (hb : S b = true) : closeStep G S (G.mul a b) = true := by
  unfold closeStep
  have hAny : anyFin (fun x : Fin G.order => S x && S (G.mul (G.inv x) (G.mul a b))) = true := by
    apply anyFin_eq_true.mpr
    refine ⟨a, ?_⟩
    rw [← G.mul_assoc, G.inv_mul, G.id_mul, ha, hb]; rfl
  rw [hAny, Bool.or_true]

private theorem closeStep_inv {S : Fin G.order → Bool}
    (hSym : ∀ x, S x = true → S (G.inv x) = true) {g : Fin G.order}
    (hg : closeStep G S g = true) : closeStep G S (G.inv g) = true := by
  unfold closeStep at hg
  cases hS : S g with
  | true => exact closeStep_mono (hSym g hS)
  | false =>
      rw [hS, Bool.false_or] at hg
      obtain ⟨a, ha⟩ := anyFin_eq_true.mp hg
      cases hSa : S a with
      | false => rw [hSa] at ha; exact Bool.noConfusion ha
      | true =>
          rw [hSa, Bool.true_and] at ha
          have hb : S (G.inv (G.mul (G.inv a) g)) = true := hSym _ ha
          have ha' : S (G.inv a) = true := hSym _ hSa
          have hEq : G.mul (G.inv (G.mul (G.inv a) g)) (G.inv a) = G.inv g := by
            rw [G.inv_mul_rev, G.inv_inv, G.mul_assoc, G.mul_inv, G.mul_id]
          rw [← hEq]
          exact closeStep_mul hb ha'

private theorem closeStep_closed_of_eq {S : Fin G.order → Bool}
    (hFix : ∀ g, closeStep G S g = S g) {a b : Fin G.order}
    (ha : S a = true) (hb : S b = true) : S (G.mul a b) = true := by
  rw [← hFix (G.mul a b)]
  exact closeStep_mul ha hb

/-- Symmetric hull of `S` containing `G.id`. -/
private def symHull (G : FinGroup) (S : Fin G.order → Bool) : Fin G.order → Bool :=
  fun g => decide (g = G.id) || S g || S (G.inv g)

private theorem symHull_id (G : FinGroup) (S : Fin G.order → Bool) :
    symHull G S G.id = true := by
  unfold symHull; rw [decide_eq_true rfl]; rfl

private theorem symHull_inv (G : FinGroup) (S : Fin G.order → Bool) (g : Fin G.order)
    (h : symHull G S g = true) : symHull G S (G.inv g) = true := by
  unfold symHull at h ⊢
  cases h1 : decide (g = G.id) with
  | true =>
      have hg := of_decide_eq_true h1; subst hg; rw [G.inv_id, decide_eq_true rfl]; rfl
  | false =>
      rw [h1, Bool.false_or] at h
      cases h2 : S g with
      | true => rw [G.inv_inv, h2, Bool.or_true]
      | false =>
          rw [h2, Bool.false_or] at h
          rw [h, Bool.or_true, Bool.true_or]

/-- Iterated `closeStep` starting from `symHull G S`. -/
private def genIter (G : FinGroup) (S : Fin G.order → Bool) : Nat → (Fin G.order → Bool)
  | 0 => symHull G S
  | k + 1 => closeStep G (genIter G S k)

private theorem genIter_id (S : Fin G.order → Bool) : (k : Nat) → genIter G S k G.id = true
  | 0 => symHull_id G S
  | k + 1 => closeStep_mono (genIter_id S k)

private theorem genIter_inv (S : Fin G.order → Bool) : (k : Nat) →
    ∀ g, genIter G S k g = true → genIter G S k (G.inv g) = true
  | 0 => symHull_inv G S
  | k + 1 => fun _ hg => closeStep_inv (genIter_inv S k) hg

private theorem genIter_mono_step (S : Fin G.order → Bool) (k : Nat) (g : Fin G.order)
    (h : genIter G S k g = true) : genIter G S (k + 1) g = true :=
  closeStep_mono h

private theorem genIter_stable_of_eq (S : Fin G.order → Bool) (k : Nat)
    (hEq : ∀ g, genIter G S (k + 1) g = genIter G S k g) :
    (m : Nat) → ∀ g, genIter G S (k + m) g = genIter G S k g
  | 0, _ => rfl
  | m + 1, g => by
      have ih := genIter_stable_of_eq S k hEq m
      change closeStep G (genIter G S (k + m)) g = genIter G S k g
      have hStep : closeStep G (genIter G S (k + m)) g = closeStep G (genIter G S k) g := by
        unfold closeStep
        rw [ih g]
        cases h1 : genIter G S k g with
        | true => rfl
        | false =>
            rw [Bool.false_or, Bool.false_or]
            have hAny : ∀ (p q : Fin G.order → Bool), (∀ i, p i = q i) → anyFin p = anyFin q := by
              intro p q hpq
              cases hp : anyFin p with
              | true =>
                  obtain ⟨i, hi⟩ := anyFin_eq_true.mp hp
                  exact (anyFin_eq_true.mpr ⟨i, (hpq i).symm.trans hi⟩).symm
              | false =>
                  have hF := anyFin_eq_false.mp hp
                  exact (anyFin_eq_false.mpr fun i => (hpq i).symm.trans (hF i)).symm
            exact hAny _ _ fun a => by rw [ih a, ih (G.mul (G.inv a) g)]
      rw [hStep]
      exact hEq g

private theorem genIter_reaches_fixpoint (S : Fin G.order → Bool) :
    ∀ g, closeStep G (genIter G S G.order) g = genIter G S G.order g := by
  have hExists : ∃ k : Nat, k ≤ G.order ∧ ∀ g, genIter G S (k + 1) g = genIter G S k g := by
    have hStep : ∀ t : Nat,
        (∃ k : Nat, k < t ∧ ∀ g, genIter G S (k + 1) g = genIter G S k g) ∨
        t < countFin (genIter G S t) := by
      intro t
      induction t with
      | zero => exact Or.inr (countFin_pos_of_mem G.id (genIter_id S 0))
      | succ t ih =>
          rcases ih with ⟨k, hk, hEq⟩ | hCard
          · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, hEq⟩
          · cases hFound : findFin? (fun g => decide (genIter G S (t + 1) g ≠ genIter G S t g)) with
            | none =>
                refine Or.inl ⟨t, Nat.lt_succ_self t, fun g => ?_⟩
                have hF := findFin?_eq_none hFound g
                by_cases hEq : genIter G S (t + 1) g = genIter G S t g
                · exact hEq
                · rw [decide_eq_true hEq] at hF; exact Bool.noConfusion hF
            | some g0 =>
                have hNe : genIter G S (t + 1) g0 ≠ genIter G S t g0 :=
                  of_decide_eq_true (findFin?_eq_some hFound)
                have hF0 : genIter G S t g0 = false := by
                  cases hg : genIter G S t g0 with
                  | false => rfl
                  | true => exact False.elim (hNe ((genIter_mono_step S t g0 hg).trans hg.symm))
                have hT0 : genIter G S (t + 1) g0 = true := by
                  cases hg : genIter G S (t + 1) g0 with
                  | true => rfl
                  | false => exact False.elim (hNe (hg.trans hF0.symm))
                have hLt := countFin_lt_of_extra (genIter_mono_step S t) g0 hF0 hT0
                exact Or.inr (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hCard) hLt)
    rcases hStep G.order with ⟨k, hk, hEq⟩ | hGt
    · exact ⟨k, Nat.le_of_lt hk, hEq⟩
    · exact False.elim (Nat.not_lt_of_ge (countFin_le (genIter G S G.order)) hGt)
  obtain ⟨k, hk, hEq⟩ := hExists
  intro g
  have hDiff : k + (G.order - k) = G.order := Nat.add_sub_cancel' hk
  have hNext : k + (G.order - k + 1) = G.order + 1 :=
    (Nat.add_assoc k (G.order - k) 1).symm.trans (congrArg (· + 1) hDiff)
  have h1 := genIter_stable_of_eq S k hEq (G.order - k) g
  have h2 := genIter_stable_of_eq S k hEq (G.order - k + 1) g
  rw [hDiff] at h1
  rw [hNext] at h2
  exact h2.trans h1.symm

/-- Subgroup of `G` generated by a boolean predicate `S : Fin G.order → Bool`. -/
def generated (G : FinGroup) (S : Fin G.order → Bool) : Subgroup G where
  mem := genIter G S G.order
  mem_id := genIter_id S G.order
  mem_mul ha hb := closeStep_closed_of_eq (genIter_reaches_fixpoint S) ha hb
  mem_inv ha := genIter_inv S G.order _ ha

theorem mem_generated_of_mem (S : Fin G.order → Bool) {g : Fin G.order} (h : S g = true) :
    (generated G S).mem g = true := by
  let rec hGo : (k : Nat) → genIter G S k g = true
    | 0 => by unfold genIter symHull; rw [h, Bool.or_true, Bool.true_or]
    | k + 1 => closeStep_mono (hGo k)
  exact hGo G.order

theorem generated_le_of_subset (S : Fin G.order → Bool) (H : Subgroup G)
    (hSub : ∀ g, S g = true → H.mem g = true) : (generated G S).Le H := by
  let rec hGo : (k : Nat) → ∀ g, genIter G S k g = true → H.mem g = true
    | 0, g, hg => by
        unfold genIter symHull at hg
        cases h1 : decide (g = G.id) with
        | true => rw [of_decide_eq_true h1]; exact H.mem_id
        | false =>
            rw [h1, Bool.false_or] at hg
            cases h2 : S g with
            | true => exact hSub g h2
            | false =>
                rw [h2, Bool.false_or] at hg
                have hInv := H.mem_inv (hSub (G.inv g) hg)
                rw [G.inv_inv] at hInv; exact hInv
    | k + 1, g, hg => by
        unfold genIter closeStep at hg
        cases h1 : genIter G S k g with
        | true => exact hGo k g h1
        | false =>
            rw [h1, Bool.false_or] at hg
            obtain ⟨a, ha⟩ := anyFin_eq_true.mp hg
            cases h2 : genIter G S k a with
            | false => rw [h2] at ha; exact Bool.noConfusion ha
            | true =>
                rw [h2, Bool.true_and] at ha
                have hProd := H.mem_mul (hGo k a h2) (hGo k _ ha)
                rw [← G.mul_assoc, G.mul_inv, G.id_mul] at hProd
                exact hProd
  exact hGo G.order

/-- Commutator subgroup `[H, H]` of `H`. -/
def derivedSubgroup (H : Subgroup G) : Subgroup G :=
  generated G (fun g => anyFin fun a : Fin G.order =>
    anyFin fun b : Fin G.order => H.mem a && H.mem b && decide (g = G.comm a b))

theorem derivedSubgroup_commIn (H : Subgroup G) : H.CommIn (derivedSubgroup H) := by
  intro a b ha hb
  apply mem_generated_of_mem
  apply anyFin_eq_true.mpr; refine ⟨a, anyFin_eq_true.mpr ⟨b, ?_⟩⟩
  rw [ha, hb, decide_eq_true rfl]; rfl

theorem derivedSubgroup_normal (H : Subgroup G) : (derivedSubgroup H).Normal H := by
  refine ⟨?_, ?_⟩
  · apply generated_le_of_subset
    intro g hg
    obtain ⟨a, ha⟩ := anyFin_eq_true.mp hg
    obtain ⟨b, hb⟩ := anyFin_eq_true.mp ha
    cases hMa : H.mem a with
    | false => rw [hMa] at hb; exact Bool.noConfusion hb
    | true =>
        rw [hMa, Bool.true_and] at hb
        cases hMb : H.mem b with
        | false => rw [hMb] at hb; exact Bool.noConfusion hb
        | true =>
            rw [hMb, Bool.true_and] at hb
            rw [of_decide_eq_true hb]
            exact H.mem_mul (H.mem_inv hMb) (H.mem_mul (H.mem_inv hMa) (H.mem_mul hMb hMa))
  · intro h k hh hk
    have hConjSub : ∀ x, (derivedSubgroup H).mem x = true →
        (derivedSubgroup H).mem (G.mul h (G.mul x (G.inv h))) = true := by
      let conjH : Subgroup G :=
        { mem := fun x => (derivedSubgroup H).mem (G.mul h (G.mul x (G.inv h)))
          mem_id := by rw [G.id_mul, G.mul_inv]; exact (derivedSubgroup H).mem_id
          mem_mul := fun {x y} hx hy => by
            have hEq : G.mul h (G.mul (G.mul x y) (G.inv h)) =
                G.mul (G.mul h (G.mul x (G.inv h))) (G.mul h (G.mul y (G.inv h))) := by
              calc
                G.mul h (G.mul (G.mul x y) (G.inv h))
                    = G.mul h (G.mul x (G.mul y (G.inv h))) := by rw [G.mul_assoc]
                _ = G.mul h (G.mul x (G.mul G.id (G.mul y (G.inv h)))) := by rw [G.id_mul]
                _ = G.mul h (G.mul x (G.mul (G.mul (G.inv h) h) (G.mul y (G.inv h)))) := by
                      rw [G.inv_mul]
                _ = G.mul (G.mul h (G.mul x (G.inv h))) (G.mul h (G.mul y (G.inv h))) := by
                      rw [G.mul_assoc, G.mul_assoc, G.mul_assoc]
            rw [hEq]; exact (derivedSubgroup H).mem_mul hx hy
          mem_inv := fun {x} hx => by
            have hEq : G.mul h (G.mul (G.inv x) (G.inv h)) =
                G.inv (G.mul h (G.mul x (G.inv h))) := by
              rw [G.inv_mul_rev, G.inv_mul_rev, G.inv_inv, G.mul_assoc]
            rw [hEq]; exact (derivedSubgroup H).mem_inv hx }
      apply generated_le_of_subset _ conjH
      intro g hg
      obtain ⟨a, ha⟩ := anyFin_eq_true.mp hg
      obtain ⟨b, hb⟩ := anyFin_eq_true.mp ha
      cases hMa : H.mem a with
      | false => rw [hMa] at hb; exact Bool.noConfusion hb
      | true =>
          rw [hMa, Bool.true_and] at hb
          cases hMb : H.mem b with
          | false => rw [hMb] at hb; exact Bool.noConfusion hb
          | true =>
              rw [hMb, Bool.true_and] at hb
              rw [of_decide_eq_true hb]
              let a' := G.mul h (G.mul a (G.inv h))
              let b' := G.mul h (G.mul b (G.inv h))
              have hEq : G.mul h (G.mul (G.comm a b) (G.inv h)) = G.comm a' b' := by
                have hConjMul : ∀ u v : Fin G.order,
                    G.mul (G.mul h (G.mul u (G.inv h))) (G.mul h (G.mul v (G.inv h))) =
                      G.mul h (G.mul (G.mul u v) (G.inv h)) := fun u v => by
                  rw [G.mul_assoc, G.mul_assoc, ← G.mul_assoc (G.inv h) h, G.inv_mul, G.id_mul,
                    ← G.mul_assoc u v]
                have hConjInv : ∀ u : Fin G.order,
                    G.inv (G.mul h (G.mul u (G.inv h))) = G.mul h (G.mul (G.inv u) (G.inv h)) := fun u => by
                  rw [G.inv_mul_rev, G.inv_mul_rev, G.inv_inv, G.mul_assoc]
                dsimp only [a', b', FinGroup.comm]
                rw [hConjInv b, hConjInv a, hConjMul b a, hConjMul (G.inv a), hConjMul (G.inv b)]
              change (derivedSubgroup H).mem (G.mul h (G.mul (G.comm a b) (G.inv h))) = true
              rw [hEq]
              exact derivedSubgroup_commIn H a' b'
                (H.mem_mul hh (H.mem_mul hMa (H.mem_inv hh)))
                (H.mem_mul hh (H.mem_mul hMb (H.mem_inv hh)))
    exact hConjSub k hk

/-- Any subgroup containing all commutators of `H` contains `derivedSubgroup H`. -/
theorem derivedSubgroup_le_of_commIn {H K : Subgroup G} (h : H.CommIn K) :
    (derivedSubgroup H).Le K := by
  apply generated_le_of_subset
  intro g hg
  obtain ⟨a, ha⟩ := anyFin_eq_true.mp hg
  obtain ⟨b, hb⟩ := anyFin_eq_true.mp ha
  cases hMa : H.mem a with
  | false => rw [hMa] at hb; exact Bool.noConfusion hb
  | true =>
      rw [hMa, Bool.true_and] at hb
      cases hMb : H.mem b with
      | false => rw [hMb] at hb; exact Bool.noConfusion hb
      | true =>
          rw [hMb, Bool.true_and] at hb
          rw [of_decide_eq_true hb]
          exact h a b hMa hMb

/-- Iterated derived subgroup `D^k(G)` starting from `top G`. -/
def derivedSeries (G : FinGroup) : Nat → Subgroup G
  | 0 => top G
  | k + 1 => derivedSubgroup (derivedSeries G k)

/-- Base step of the derived series: `D^0(G) = top G`. -/
theorem derivedSeries_zero (G : FinGroup) : derivedSeries G 0 = top G := by rfl

/-- Inductive step of the derived series: `D^{k+1}(G) = [D^k(G), D^k(G)]`. -/
theorem derivedSeries_succ (G : FinGroup) (k : Nat) :
    derivedSeries G (k + 1) = derivedSubgroup (derivedSeries G k) := by rfl

theorem derivedSubgroup_mem_action {A : Action G.order} {H : Subgroup G}
    (hH : ∀ g, H.mem g = true → A.contains (G.leftMul g)) :
    ∀ g, (derivedSubgroup H).mem g = true → (derived A).contains (G.leftMul g) := by
  let S : Fin G.order → Bool := fun g => anyFin fun a : Fin G.order =>
    anyFin fun b : Fin G.order => H.mem a && H.mem b && decide (g = G.comm a b)
  have hS : ∀ g, S g = true → (derived A).contains (G.leftMul g) := by
    intro g hg
    obtain ⟨a, ha⟩ := anyFin_eq_true.mp hg
    obtain ⟨b, hb⟩ := anyFin_eq_true.mp ha
    cases hMa : H.mem a with
    | false => rw [hMa] at hb; exact Bool.noConfusion hb
    | true =>
        rw [hMa, Bool.true_and] at hb
        cases hMb : H.mem b with
        | false => rw [hMb] at hb; exact Bool.noConfusion hb
        | true =>
            rw [hMb, Bool.true_and] at hb
            rw [of_decide_eq_true hb]
            exact DerivedMember.same
              (DerivedMember.commutator (hH a hMa) (hH b hMb))
              (G.leftMul_comm_same a b)
  let rec hGo : (t : Nat) → ∀ g, genIter G S t g = true → (derived A).contains (G.leftMul g)
    | 0, g, hg => by
        unfold genIter symHull at hg
        cases h1 : decide (g = G.id) with
        | true =>
            rw [of_decide_eq_true h1]
            exact DerivedMember.same DerivedMember.identity (Bijection.same_symm G.leftMul_id_same)
        | false =>
            rw [h1, Bool.false_or] at hg
            cases h2 : S g with
            | true => exact hS g h2
            | false =>
                rw [h2, Bool.false_or] at hg
                have hInv := DerivedMember.reverse (hS (G.inv g) hg)
                have hSame : Bijection.Same (G.leftMul (G.inv g)).reverse (G.leftMul g) := by
                  intro x
                  change G.mul (G.inv (G.inv g)) x = G.mul g x
                  rw [G.inv_inv]
                exact DerivedMember.same hInv hSame
    | t + 1, g, hg => by
        unfold genIter closeStep at hg
        cases h1 : genIter G S t g with
        | true => exact hGo t g h1
        | false =>
            rw [h1, Bool.false_or] at hg
            obtain ⟨a, ha⟩ := anyFin_eq_true.mp hg
            cases h2 : genIter G S t a with
            | false => rw [h2] at ha; exact Bool.noConfusion ha
            | true =>
                rw [h2, Bool.true_and] at ha
                have hComp := DerivedMember.comp (hGo t _ ha) (hGo t a h2)
                have hSame : Bijection.Same
                    (Bijection.comp (G.leftMul a) (G.leftMul (G.mul (G.inv a) g)))
                    (G.leftMul g) := by
                  intro x
                  change G.mul a (G.mul (G.mul (G.inv a) g) x) = G.mul g x
                  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_inv, G.id_mul]
                exact DerivedMember.same hComp hSame
  exact hGo G.order

theorem derivedSeries_mem_derivedAt (G : FinGroup) : (k : Nat) →
    ∀ g, (derivedSeries G k).mem g = true → (derivedAt G.regularAction k).contains (G.leftMul g)
  | 0, g, _ => ⟨g, Bijection.same_refl _⟩
  | k + 1, g, hg => derivedSubgroup_mem_action (derivedSeries_mem_derivedAt G k) g hg

theorem derivedSeries_eq_bot_of_trivial {G : FinGroup} {d : Nat}
    (hTriv : Action.Trivial (derivedAt G.regularAction d)) :
    ∀ g, (derivedSeries G d).mem g = (bot G).mem g := by
  intro g
  cases hM : (derivedSeries G d).mem g with
  | true =>
      have hCont := derivedSeries_mem_derivedAt G d g hM
      have hFix := hTriv hCont G.id
      change G.mul g G.id = G.id at hFix
      rw [G.mul_id] at hFix
      change true = decide (g = G.id)
      rw [decide_eq_true hFix]
  | false =>
      change false = decide (g = G.id)
      cases hEq : decide (g = G.id) with
      | false => rfl
      | true =>
          have hg := of_decide_eq_true hEq; subst hg
          rw [(derivedSeries G d).mem_id] at hM; exact Bool.noConfusion hM

/-! ### Prime-cyclic subnormal series refinement -/

set_option genInjectivity false in
/-- One prime-index normal cyclic step `K ◁ H` with prime index `p` and coset generator `gen`. -/
structure PrimeStep (G : FinGroup) (K H : Subgroup G) where
  /-- Prime index `[H : K] = p`. -/
  p : Nat
  /-- Witness that `p` is prime. -/
  pPrime : NumberTheory.Prime p
  /-- Explicit coset generator `gen ∈ H \ K`. -/
  gen : Fin G.order
  /-- Generator lies in the larger subgroup `H`. -/
  gen_mem : H.mem gen = true
  /-- Generator does not lie in the smaller subgroup `K`. -/
  gen_not_mem : K.mem gen = false
  /-- The `p`-th power of `gen` lands in `K`. -/
  gen_pow_mem : K.mem (G.pow gen p) = true
  /-- Normality `K ◁ H`. -/
  normal : Subgroup.Normal K H
  /-- Exact coset decomposition `H = ⨆_{j < p} gen^j K`. -/
  coset_decomp : ∀ x, H.mem x = true ↔
    ∃ j : Fin p, K.mem (G.mul (G.inv (G.pow gen j.val)) x) = true
  /-- Disjointness of the `p` cosets `gen^j K`. -/
  coset_disjoint : ∀ (j1 j2 : Fin p) (x : Fin G.order),
    K.mem (G.mul (G.inv (G.pow gen j1.val)) x) = true →
    K.mem (G.mul (G.inv (G.pow gen j2.val)) x) = true → j1 = j2

constructive_injectivity PrimeStep

theorem PrimeStep.card_eq {K H : Subgroup G} (step : PrimeStep G K H) :
    H.card = step.p * K.card := by
  have hInt : (H.card : Int) = (step.p : Int) * (K.card : Int) := by
    unfold card
    rw [countFin_eq_sumFin_int, countFin_eq_sumFin_int]
    have hPoint : ∀ x : Fin G.order,
        (if H.mem x = true then (1 : Int) else 0) =
          sumFin fun j : Fin step.p =>
            if K.mem (G.mul (G.inv (G.pow step.gen j.val)) x) = true then (1 : Int) else 0 := by
      intro x
      cases hH : H.mem x with
      | true =>
          rw [ite_eq_left rfl]
          obtain ⟨j0, hj0⟩ := (step.coset_decomp x).mp hH
          symm
          calc
            sumFin (fun j : Fin step.p =>
                if K.mem (G.mul (G.inv (G.pow step.gen j.val)) x) = true then (1 : Int) else 0)
                = sumFin (fun j : Fin step.p => if j = j0 then (1 : Int) else 0) := by
                  apply sumFin_congr; intro j
                  by_cases hj : j = j0
                  · subst hj; rw [ite_eq_left hj0, ite_eq_left rfl]
                  · rw [ite_eq_right hj, ite_eq_right (fun h => hj (step.coset_disjoint j j0 x h hj0))]
            _ = 1 := sumFin_ite_eq j0 (fun _ => (1 : Int))
      | false =>
          rw [ite_eq_right (fun h => Bool.noConfusion h)]
          symm
          calc
            sumFin (fun j : Fin step.p =>
                if K.mem (G.mul (G.inv (G.pow step.gen j.val)) x) = true then (1 : Int) else 0)
                = sumFin (fun _ : Fin step.p => (0 : Int)) := by
                  apply sumFin_congr; intro j
                  rw [ite_eq_right (fun hj => by
                    have hT := (step.coset_decomp x).mpr ⟨j, hj⟩
                    rw [hH] at hT; exact Bool.noConfusion hT)]
            _ = 0 := sumFin_zero
    rw [sumFin_congr hPoint, sumFin_swap]
    have hEach : ∀ j : Fin step.p,
        sumFin (fun x : Fin G.order =>
          if K.mem (G.mul (G.inv (G.pow step.gen j.val)) x) = true then (1 : Int) else 0) =
        sumFin (fun x : Fin G.order => if K.mem x = true then (1 : Int) else 0) := by
      intro j
      exact sumFin_bijection (G.leftMul (G.inv (G.pow step.gen j.val)))
        (fun x => if K.mem x = true then (1 : Int) else 0)
    rw [sumFin_congr hEach]
    have hConst : ∀ (m : Nat) (c : Int), sumFin (fun _ : Fin m => c) = (m : Int) * c := by
      intro m c
      induction m with
      | zero => change (0 : Int) = 0 * c; ring1
      | succ m ih => rw [sumFin_succ, ih, Int.natCast_succ]; ring1
    exact hConst step.p _
  have hCast : ((H.card : Int)) = ((step.p * K.card : Nat) : Int) := by
    rw [Int.natCast_mul]; exact hInt
  exact Int.ofNat.inj hCast

set_option genInjectivity false in
/-- A finite prime-cyclic subnormal chain `K = H_0 ◁ H_1 ◁ ... ◁ H_m = H`. -/
inductive PrimeCyclicChain (G : FinGroup) : Subgroup G → Subgroup G → Type where
  /-- Empty chain when the two subgroups are equal pointwise. -/
  | refl {K H : Subgroup G} (eq : ∀ g, K.mem g = H.mem g) : PrimeCyclicChain G K H
  /-- Prepend one prime-cyclic step `K ◁ M` before a chain `M ◁ ... ◁ H`. -/
  | cons {K M H : Subgroup G} (step : PrimeStep G K M) (rest : PrimeCyclicChain G M H) :
      PrimeCyclicChain G K H

/-- List of prime step degrees in a `PrimeCyclicChain`. -/
@[expose] def PrimeCyclicChain.primes : {K H : Subgroup G} → PrimeCyclicChain G K H → List Nat
  | _, _, .refl _ => []
  | _, _, .cons step rest => step.p :: rest.primes

/-- Every prime listed in `chain.primes` satisfies `NumberTheory.Prime`. -/
theorem PrimeCyclicChain.primes_prime : {K H : Subgroup G} → (c : PrimeCyclicChain G K H) →
    ∀ p, p ∈ c.primes → NumberTheory.Prime p
  | _, _, .refl _, _, h => False.elim (List.not_mem_nil h)
  | _, _, .cons step rest, p, h => by
      cases h with
      | head => exact step.pPrime
      | tail _ hTail => exact rest.primes_prime p hTail

/-- Concatenate two prime-cyclic chains `K ◁ ... ◁ M` and `M ◁ ... ◁ H`. -/
def PrimeCyclicChain.append : {K M H : Subgroup G} →
    PrimeCyclicChain G K M → PrimeCyclicChain G M H → PrimeCyclicChain G K H
  | _, _, _, .refl hEq, right =>
      match right with
      | .refl hEq2 => .refl fun g => (hEq g).trans (hEq2 g)
      | .cons step rest =>
          .cons
            { p := step.p
              pPrime := step.pPrime
              gen := step.gen
              gen_mem := step.gen_mem
              gen_not_mem := by rw [hEq]; exact step.gen_not_mem
              gen_pow_mem := by rw [hEq]; exact step.gen_pow_mem
              normal := ⟨fun g hg => step.normal.1 g (by rw [← hEq]; exact hg),
                fun h k hh hk => by rw [hEq]; exact step.normal.2 h k hh (by rw [← hEq]; exact hk)⟩
              coset_decomp := fun x => by
                constructor
                · intro hx
                  obtain ⟨j, hj⟩ := (step.coset_decomp x).mp hx
                  exact ⟨j, by rw [hEq]; exact hj⟩
                · rintro ⟨j, hj⟩
                  exact (step.coset_decomp x).mpr ⟨j, by rw [← hEq]; exact hj⟩
              coset_disjoint := fun j1 j2 x h1 h2 =>
                step.coset_disjoint j1 j2 x (by rw [← hEq]; exact h1) (by rw [← hEq]; exact h2) }
            rest
  | _, _, _, .cons step rest, right => .cons step (rest.append right)

/-- Structural search for the least positive `r ≥ k + 1` with `a ^ r ∈ K` within `fuel` steps. -/
private def minRelOrderAux (K : Subgroup G) (a : Fin G.order) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
      match K.mem (G.pow a (k + 1)) with
      | true => k + 1
      | false => minRelOrderAux K a fuel (k + 1)

private theorem minRelOrderAux_spec (K : Subgroup G) (a : Fin G.order) :
    ∀ (fuel k : Nat),
      (∀ j, 1 ≤ j → j < k + 1 → K.mem (G.pow a j) = false) →
      (∃ r, k + 1 ≤ r ∧ r ≤ k + fuel ∧ K.mem (G.pow a r) = true) →
      1 ≤ minRelOrderAux K a fuel k ∧
      K.mem (G.pow a (minRelOrderAux K a fuel k)) = true ∧
      ∀ j, 1 ≤ j → j < minRelOrderAux K a fuel k → K.mem (G.pow a j) = false
  | 0, k, _, ⟨r, hr1, hr2, _⟩ =>
      False.elim (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hr1)
        (Nat.add_zero k ▸ hr2))
  | fuel + 1, k, hPrev, ⟨r, hr1, hr2, hrM⟩ => by
      cases hCur : K.mem (G.pow a (k + 1)) with
      | true =>
          have hEq : minRelOrderAux K a (fuel + 1) k = k + 1 := by
            change (match K.mem (G.pow a (k + 1)) with | true => k + 1 | false => _) = k + 1
            rw [hCur]
          refine ⟨?_, ?_, fun j hj1 hj2 => ?_⟩
          · rw [hEq]; exact Nat.succ_pos k
          · rw [hEq]; exact hCur
          · rw [hEq] at hj2; exact hPrev j hj1 hj2
      | false =>
          have hEq : minRelOrderAux K a (fuel + 1) k = minRelOrderAux K a fuel (k + 1) := by
            change (match K.mem (G.pow a (k + 1)) with | true => _ | false => _) = _
            rw [hCur]
          have hRec := minRelOrderAux_spec K a fuel (k + 1)
            (fun j hj1 hj2 => by
              by_cases hJ : j = k + 1
              · rw [hJ]; exact hCur
              · exact hPrev j hj1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj2) hJ))
            ⟨r,
              by
                by_cases hR : r = k + 1
                · rw [hR, hCur] at hrM; exact Bool.noConfusion hrM
                · exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hr1 (Ne.symm hR)),
              by rw [Nat.succ_add, ← Nat.add_succ]; exact hr2,
              hrM⟩
          refine ⟨?_, ?_, fun j hj1 hj2 => ?_⟩
          · rw [hEq]; exact hRec.1
          · rw [hEq]; exact hRec.2.1
          · rw [hEq] at hj2; exact hRec.2.2 j hj1 hj2

/-- Minimal positive exponent `r ≥ 1` such that `a ^ r ∈ K`. -/
private def minRelOrder (K : Subgroup G) (a : Fin G.order) :
    { r : Nat // 1 ≤ r ∧ K.mem (G.pow a r) = true ∧ ∀ j, 1 ≤ j → j < r → K.mem (G.pow a j) = false } :=
  ⟨minRelOrderAux K a G.order 0, by
    have hEx : ∃ r : Nat, 1 ≤ r ∧ r ≤ 0 + G.order ∧ K.mem (G.pow a r) = true := by
      obtain ⟨i, j, hij, hEq⟩ := fin_pigeonhole (fun k : Fin (G.order + 1) => G.pow a k.val)
      have hDiff : i.val + (j.val - i.val) = j.val := Nat.add_sub_cancel' (Nat.le_of_lt hij)
      have hPowEq : G.mul (G.pow a i.val) (G.pow a (j.val - i.val)) = G.mul (G.pow a i.val) G.id := by
        rw [← G.pow_add, hDiff, G.mul_id]; exact hEq.symm
      have hId := G.mul_left_cancel hPowEq
      refine ⟨j.val - i.val, Nat.sub_pos_of_lt hij, ?_, ?_⟩
      · rw [Nat.zero_add]
        exact Nat.le_trans (Nat.sub_le j.val i.val) (Nat.le_of_lt_succ j.isLt)
      · rw [hId]; exact K.mem_id
    exact minRelOrderAux_spec K a G.order 0
      (fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2)) hEx⟩

/-- Adjoin one prime-order element `b ∈ H \ K` (with `b^p ∈ K`) to a normal abelian step `K ◁ H`. -/
private def adjoinPrimeGen {K H : Subgroup G}
    (hNorm : Subgroup.Normal K H) (hComm : Subgroup.CommIn H K)
    (p : Nat) (hp : NumberTheory.Prime p) (b : Fin G.order)
    (hbH : H.mem b = true) (hbPow : K.mem (G.pow b p) = true)
    (hbMin : ∀ j, 1 ≤ j → j < p → K.mem (G.pow b j) = false) :
    Σ (M : Subgroup G),
      PProd { step : PrimeStep G K M // step.p = p } (Subgroup.Normal M H ∧ Subgroup.CommIn H M) := by
  have hpPos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hSwapK : ∀ u k, H.mem u = true → K.mem k = true →
      K.mem (G.mul (G.inv u) (G.mul k u)) = true := by
    intro u k hu hk
    have h := hNorm.2 (G.inv u) k (H.mem_inv hu) hk
    rw [G.inv_inv] at h; exact h
  have hPowMod : ∀ m : Nat, K.mem (G.mul (G.inv (G.pow b (m % p))) (G.pow b m)) = true := by
    intro m
    have hDiv := Division.mod_add_div m p
    have hEq : G.mul (G.inv (G.pow b (m % p))) (G.pow b m) = G.pow (G.pow b p) (m / p) := by
      calc
        G.mul (G.inv (G.pow b (m % p))) (G.pow b m)
            = G.mul (G.inv (G.pow b (m % p))) (G.pow b (m % p + p * (m / p))) := by rw [hDiv]
        _ = G.mul (G.inv (G.pow b (m % p))) (G.mul (G.pow b (m % p)) (G.pow b (p * (m / p)))) := by
              rw [G.pow_add]
        _ = G.pow (G.pow b p) (m / p) := by
              rw [← G.mul_assoc, G.inv_mul, G.id_mul, G.pow_mul]
    rw [hEq]
    exact K.mem_pow hbPow (m / p)
  have hM_mul : ∀ {x y : Fin G.order},
      (∃ i : Fin p, K.mem (G.mul (G.inv (G.pow b i.val)) x) = true) →
      (∃ j : Fin p, K.mem (G.mul (G.inv (G.pow b j.val)) y) = true) →
      ∃ m : Fin p, K.mem (G.mul (G.inv (G.pow b m.val)) (G.mul x y)) = true := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    let k1 := G.mul (G.inv (G.pow b i.val)) x
    let k2 := G.mul (G.inv (G.pow b j.val)) y
    have hx : x = G.mul (G.pow b i.val) k1 := by
      dsimp only [k1]; rw [← G.mul_assoc, G.mul_inv, G.id_mul]
    have hy : y = G.mul (G.pow b j.val) k2 := by
      dsimp only [k2]; rw [← G.mul_assoc, G.mul_inv, G.id_mul]
    let m : Fin p := ⟨(i.val + j.val) % p, Nat.mod_lt _ hpPos⟩
    refine ⟨m, ?_⟩
    have hConj : K.mem (G.mul (G.inv (G.pow b j.val)) (G.mul k1 (G.pow b j.val))) = true :=
      hSwapK (G.pow b j.val) k1 (H.mem_pow hbH j.val) hi
    have hProd := K.mem_mul (hPowMod (i.val + j.val)) (K.mem_mul hConj hj)
    have hAlg : G.mul (G.inv (G.pow b m.val)) (G.mul x y) =
        G.mul (G.mul (G.inv (G.pow b m.val)) (G.pow b (i.val + j.val)))
          (G.mul (G.mul (G.inv (G.pow b j.val)) (G.mul k1 (G.pow b j.val))) k2) := by
      have hMid : G.mul (G.pow b j.val) (G.mul (G.inv (G.pow b j.val)) (G.mul k1 (G.pow b j.val))) =
          G.mul k1 (G.pow b j.val) := by
        rw [← G.mul_assoc, G.mul_inv, G.id_mul]
      calc
        G.mul (G.inv (G.pow b m.val)) (G.mul x y)
            = G.mul (G.inv (G.pow b m.val))
                (G.mul (G.pow b i.val) (G.mul (G.mul k1 (G.pow b j.val)) k2)) := by
              rw [hx, hy, G.mul_assoc (G.pow b i.val), ← G.mul_assoc k1 (G.pow b j.val)]
        _ = G.mul (G.inv (G.pow b m.val))
              (G.mul (G.pow b i.val)
                (G.mul (G.mul (G.pow b j.val)
                  (G.mul (G.inv (G.pow b j.val)) (G.mul k1 (G.pow b j.val)))) k2)) := by
              rw [hMid]
        _ = G.mul (G.mul (G.inv (G.pow b m.val)) (G.pow b (i.val + j.val)))
              (G.mul (G.mul (G.inv (G.pow b j.val)) (G.mul k1 (G.pow b j.val))) k2) := by
              rw [G.pow_add, G.mul_assoc (G.pow b j.val), ← G.mul_assoc (G.pow b i.val) (G.pow b j.val),
                ← G.mul_assoc (G.inv (G.pow b m.val))]
    rw [hAlg]; exact hProd
  have hM_inv : ∀ {x : Fin G.order},
      (∃ i : Fin p, K.mem (G.mul (G.inv (G.pow b i.val)) x) = true) →
      ∃ m : Fin p, K.mem (G.mul (G.inv (G.pow b m.val)) (G.inv x)) = true := by
    rintro x ⟨i, hi⟩
    let k1 := G.mul (G.inv (G.pow b i.val)) x
    have hx : x = G.mul (G.pow b i.val) k1 := by
      dsimp only [k1]; rw [← G.mul_assoc, G.mul_inv, G.id_mul]
    let mVal := (p - i.val) % p
    let m : Fin p := ⟨mVal, Nat.mod_lt _ hpPos⟩
    refine ⟨m, ?_⟩
    have hSum : m.val + i.val = if i.val = 0 then 0 else p := by
      dsimp only [m, mVal]
      by_cases h0 : i.val = 0
      · have hModSelf : p % p = 0 := by
          rw [Remainder.mod_eq_sub_mod (Nat.le_refl p), Nat.sub_self, Remainder.mod_eq_of_lt hpPos]
        rw [h0, Nat.sub_zero, hModSelf, ite_eq_left rfl]
      · have hLt : p - i.val < p := by omega0
        rw [Remainder.mod_eq_of_lt hLt, ite_eq_right h0]; omega0
    have hPowInK : K.mem (G.inv (G.pow b (m.val + i.val))) = true := by
      rw [hSum]
      by_cases h0 : i.val = 0
      · rw [ite_eq_left h0, G.pow_zero, G.inv_id]; exact K.mem_id
      · rw [ite_eq_right h0]; exact K.mem_inv hbPow
    have hKinv : K.mem (G.mul (G.inv (G.pow b m.val)) (G.mul (G.inv k1) (G.pow b m.val))) = true :=
      hSwapK (G.pow b m.val) (G.inv k1) (H.mem_pow hbH m.val) (K.mem_inv hi)
    have hProd := K.mem_mul hKinv hPowInK
    have hAlg : G.mul (G.inv (G.pow b m.val)) (G.inv x) =
        G.mul (G.mul (G.inv (G.pow b m.val)) (G.mul (G.inv k1) (G.pow b m.val)))
          (G.inv (G.pow b (m.val + i.val))) := by
      have hPowInv : G.inv (G.pow b (m.val + i.val)) =
          G.mul (G.inv (G.pow b m.val)) (G.inv (G.pow b i.val)) := by
        rw [Nat.add_comm, G.pow_add, G.inv_mul_rev]
      rw [hx, G.inv_mul_rev, hPowInv]
      calc
        G.mul (G.inv (G.pow b m.val)) (G.mul (G.inv k1) (G.inv (G.pow b i.val)))
            = G.mul (G.inv (G.pow b m.val))
                (G.mul (G.inv k1) (G.mul G.id (G.inv (G.pow b i.val)))) := by rw [G.id_mul]
        _ = G.mul (G.inv (G.pow b m.val))
              (G.mul (G.inv k1) (G.mul (G.mul (G.pow b m.val) (G.inv (G.pow b m.val)))
                (G.inv (G.pow b i.val)))) := by rw [G.mul_inv]
        _ = G.mul (G.mul (G.inv (G.pow b m.val)) (G.mul (G.inv k1) (G.pow b m.val)))
              (G.mul (G.inv (G.pow b m.val)) (G.inv (G.pow b i.val))) := by
              rw [G.mul_assoc (G.pow b m.val), ← G.mul_assoc (G.inv k1) (G.pow b m.val),
                ← G.mul_assoc (G.inv (G.pow b m.val))]
    rw [hAlg]; exact hProd
  let M : Subgroup G :=
    { mem := fun x => anyFin fun j : Fin p => K.mem (G.mul (G.inv (G.pow b j.val)) x)
      mem_id := anyFin_eq_true.mpr ⟨⟨0, hpPos⟩, by rw [G.pow_zero, G.inv_id, G.id_mul]; exact K.mem_id⟩
      mem_mul := fun ha hb => anyFin_eq_true.mpr (hM_mul (anyFin_eq_true.mp ha) (anyFin_eq_true.mp hb))
      mem_inv := fun ha => anyFin_eq_true.mpr (hM_inv (anyFin_eq_true.mp ha)) }
  have hMLeH : M.Le H := by
    intro x hx
    obtain ⟨j, hj⟩ := anyFin_eq_true.mp hx
    have hEq : x = G.mul (G.pow b j.val) (G.mul (G.inv (G.pow b j.val)) x) := by
      rw [← G.mul_assoc, G.mul_inv, G.id_mul]
    rw [hEq]
    exact H.mem_mul (H.mem_pow hbH j.val) (hNorm.1 _ hj)
  have hKLeM : K.Le M := fun x hx =>
    anyFin_eq_true.mpr ⟨⟨0, hpPos⟩, by rw [G.pow_zero, G.inv_id, G.id_mul]; exact hx⟩
  have hMNorm : Subgroup.Normal M H := by
    refine ⟨hMLeH, fun h x hh hx => ?_⟩
    obtain ⟨j, hj⟩ := anyFin_eq_true.mp hx
    let k := G.mul (G.inv (G.pow b j.val)) x
    have hxEq : x = G.mul (G.pow b j.val) k := by
      dsimp only [k]; rw [← G.mul_assoc, G.mul_inv, G.id_mul]
    apply anyFin_eq_true.mpr
    refine ⟨j, ?_⟩
    have hC1 : K.mem (G.comm (G.inv h) (G.pow b j.val)) = true :=
      hComm (G.inv h) (G.pow b j.val) (H.mem_inv hh) (H.mem_pow hbH j.val)
    have hC2 : K.mem (G.mul h (G.mul k (G.inv h))) = true := hNorm.2 h k hh hj
    have hAlg : G.mul (G.inv (G.pow b j.val)) (G.mul h (G.mul x (G.inv h))) =
        G.mul (G.comm (G.inv h) (G.pow b j.val)) (G.mul h (G.mul k (G.inv h))) := by
      rw [hxEq]; unfold FinGroup.comm; rw [G.inv_inv]
      calc
        G.mul (G.inv (G.pow b j.val)) (G.mul h (G.mul (G.mul (G.pow b j.val) k) (G.inv h)))
            = G.mul (G.inv (G.pow b j.val))
                (G.mul h (G.mul (G.pow b j.val) (G.mul G.id (G.mul k (G.inv h))))) := by
              rw [G.id_mul, G.mul_assoc]
        _ = G.mul (G.inv (G.pow b j.val))
              (G.mul h (G.mul (G.pow b j.val) (G.mul (G.mul (G.inv h) h) (G.mul k (G.inv h))))) := by
              rw [G.inv_mul]
        _ = G.mul (G.mul (G.inv (G.pow b j.val)) (G.mul h (G.mul (G.pow b j.val) (G.inv h))))
              (G.mul h (G.mul k (G.inv h))) := by
              rw [G.mul_assoc (G.inv h), ← G.mul_assoc (G.pow b j.val) (G.inv h),
                ← G.mul_assoc h (G.mul (G.pow b j.val) (G.inv h)),
                ← G.mul_assoc (G.inv (G.pow b j.val))]
    rw [hAlg]
    exact K.mem_mul hC1 hC2
  have hDisj : ∀ (j1 j2 : Fin p) (x : Fin G.order),
      K.mem (G.mul (G.inv (G.pow b j1.val)) x) = true →
      K.mem (G.mul (G.inv (G.pow b j2.val)) x) = true → j1 = j2 := by
    intro j1 j2 x h1 h2
    have hDiffInK : ∀ (u v : Fin p), u.val < v.val →
        K.mem (G.mul (G.inv (G.pow b u.val)) x) = true →
        K.mem (G.mul (G.inv (G.pow b v.val)) x) = true → False := by
      intro u v huv hu hv
      have hMul := K.mem_mul hu (K.mem_inv hv)
      have hEq : G.mul (G.mul (G.inv (G.pow b u.val)) x)
          (G.inv (G.mul (G.inv (G.pow b v.val)) x)) = G.pow b (v.val - u.val) := by
        rw [G.inv_mul_rev, G.inv_inv, G.mul_assoc, ← G.mul_assoc x (G.inv x), G.mul_inv, G.id_mul]
        have hAdd : u.val + (v.val - u.val) = v.val := Nat.add_sub_cancel' (Nat.le_of_lt huv)
        conv_lhs => rw [← hAdd, G.pow_add, ← G.mul_assoc, G.inv_mul, G.id_mul]
      rw [hEq] at hMul
      have hF := hbMin (v.val - u.val) (by omega0) (by have := v.isLt; omega0)
      rw [hF] at hMul; exact Bool.noConfusion hMul
    by_cases hEq : j1.val = j2.val
    · exact Fin.ext hEq
    · by_cases hLt : j1.val < j2.val
      · exact False.elim (hDiffInK j1 j2 hLt h1 h2)
      · exact False.elim (hDiffInK j2 j1 (by omega0) h2 h1)
  let hStep : PrimeStep G K M :=
    { p := p
      pPrime := hp
      gen := b
      gen_mem := anyFin_eq_true.mpr ⟨⟨1, hp2⟩, by rw [G.pow_one, G.inv_mul]; exact K.mem_id⟩
      gen_not_mem := by
        have h1 := hbMin 1 (Nat.le_refl 1) hp.one_lt
        rw [G.pow_one] at h1; exact h1
      gen_pow_mem := hbPow
      normal := ⟨hKLeM, fun h k hh hk => hNorm.2 h k (hMLeH h hh) hk⟩
      coset_decomp := fun x => anyFin_eq_true
      coset_disjoint := hDisj }
  exact ⟨M, ⟨⟨hStep, rfl⟩, hMNorm, fun a b ha hb => hKLeM _ (hComm a b ha hb)⟩⟩

/-- Constructively refine any normal abelian step `K ◁ H` (`[H, H] ⊆ K`) into a prime-cyclic chain. -/
def refineAbelianStep {K H : Subgroup G}
    (hNorm : Subgroup.Normal K H) (hComm : Subgroup.CommIn H K) : PrimeCyclicChain G K H :=
  let motive : Nat → Type := fun diff =>
    ∀ (K' : Subgroup G), Subgroup.Normal K' H → Subgroup.CommIn H K' →
      H.card - K'.card = diff → PrimeCyclicChain G K' H
  strongRecType (motive := motive) (fun diff ih K' hN' hC' hDiff =>
    match hFind : findFin? (fun a => H.mem a && !K'.mem a) with
    | none =>
        .refl fun g => by
          have hNo := findFin?_eq_none hFind g
          cases hH : H.mem g with
          | true =>
              cases hK : K'.mem g with
              | true => rfl
              | false => rw [hH, hK] at hNo; exact Bool.noConfusion hNo
          | false =>
              cases hK : K'.mem g with
              | false => rfl
              | true =>
                  have hT := hN'.1 g hK
                  rw [hH] at hT; exact Bool.noConfusion hT
    | some a => by
        have hBoth := findFin?_eq_some hFind
        have haH : H.mem a = true := by
          cases h1 : H.mem a with
          | true => rfl
          | false => rw [h1] at hBoth; exact Bool.noConfusion hBoth
        have haNotK : K'.mem a = false := by
          cases h2 : K'.mem a with
          | false => rfl
          | true => rw [haH, h2] at hBoth; exact Bool.noConfusion hBoth
        let ⟨r, hr1, hrMem, hrMin⟩ := minRelOrder K' a
        have hr2 : 2 ≤ r := by
          by_cases hEq : r = 1
          · rw [hEq, G.pow_one] at hrMem; rw [haNotK] at hrMem; exact Bool.noConfusion hrMem
          · omega0
        let out := Purelib.NumberTheory.Prime.Factor.compute r hr2
        let p := out.factor
        have hpPrime : NumberTheory.Prime p := out.factorPrime
        have hpDvd : p ∣ r := out.factorDivides
        let q := r / p
        have hqp : q * p = r := Division.div_mul_cancel hpDvd
        let b := G.pow a q
        have hbH : H.mem b = true := H.mem_pow haH q
        have hbPow : K'.mem (G.pow b p) = true := by
          dsimp only [b]; rw [← G.pow_mul, hqp]; exact hrMem
        have hbMin : ∀ j, 1 ≤ j → j < p → K'.mem (G.pow b j) = false := by
          intro j hj1 hjp
          dsimp only [b]; rw [← G.pow_mul]
          have hqPos : 0 < q := by
            cases hqZ : q with
            | zero => rw [hqZ, Nat.zero_mul] at hqp; omega0
            | succ _ => exact Nat.zero_lt_succ _
          have h1 : 1 ≤ q * j := by
            have := Nat.mul_le_mul hqPos hj1; omega0
          have h2 : q * j < r := by
            rw [← hqp]
            have hSplit : p = j + (p - j) := by omega0
            rw [hSplit, Nat.mul_add]
            have hPosDiff : 0 < q * (p - j) := Nat.mul_pos hqPos (by omega0)
            omega0
          exact hrMin (q * j) h1 h2
        let ⟨M, ⟨⟨step, hStepP⟩, hMN, hMC⟩⟩ := adjoinPrimeGen hN' hC' p hpPrime b hbH hbPow hbMin
        have hCardM : M.card = p * K'.card := by rw [← hStepP]; exact step.card_eq
        have hCardLt : K'.card < M.card := by
          have hp2 := hpPrime.two_le
          have hPos := K'.card_pos
          rw [hCardM]
          have hGe : 2 * K'.card ≤ p * K'.card := Nat.mul_le_mul_right K'.card hp2
          omega0
        have hCardLe : M.card ≤ H.card := countFin_mono hMN.1
        have hDiffLt : H.card - M.card < diff := by omega0
        exact .cons step (ih (H.card - M.card) hDiffLt M hMN hMC rfl)
  ) (H.card - K.card) K hNorm hComm rfl

/-- Construct a prime-cyclic subnormal chain from `{id}` to `G` from derived-series triviality. -/
def solvablePrimeChain (G : FinGroup) {d : Nat}
    (hTriv : Action.Trivial (derivedAt G.regularAction d)) :
    PrimeCyclicChain G (Subgroup.bot G) (Subgroup.top G) :=
  let rec go : (k : Nat) → PrimeCyclicChain G (derivedSeries G k) (Subgroup.top G)
    | 0 => .refl fun _ => rfl
    | k + 1 =>
        let stepChain := refineAbelianStep (derivedSubgroup_normal (derivedSeries G k))
          (derivedSubgroup_commIn (derivedSeries G k))
        stepChain.append (go k)
  let hBot : ∀ g, (Subgroup.bot G).mem g = (derivedSeries G d).mem g := fun g =>
    (derivedSeries_eq_bot_of_trivial hTriv g).symm
  (PrimeCyclicChain.refl hBot).append (go d)

end Subgroup

/-! ## Relative field restriction `restrictK` and `CyclicPrimeExt` -/

/-- Restrict scalars of an `F.Elem`-algebra `E : FinAlgebra F.Elem p` down to `K` (`Vec K (p * dF)`). -/
def restrictK {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    (E : FinAlgebra (AlgElem F) p) : FinAlgebra K (p * dF) where
  one := unflattenVec fun i : Fin p => (E.one i).val
  mul x y := unflattenVec fun i : Fin p =>
    (E.mul (vectorOfFn fun a => (⟨rowSlice x a⟩ : AlgElem F))
           (vectorOfFn fun b => (⟨rowSlice y b⟩ : AlgElem F)) i).val
  mul_assoc x y z := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, unflattenVec_pairIdx]
    have h1 : (vectorOfFn fun a : Fin p =>
        (⟨rowSlice (unflattenVec fun i => (E.mul
          (vectorOfFn fun a' => (⟨rowSlice x a'⟩ : AlgElem F))
          (vectorOfFn fun b' => (⟨rowSlice y b'⟩ : AlgElem F)) i).val) a⟩ : AlgElem F)) =
        E.mul (vectorOfFn fun a' => ⟨rowSlice x a'⟩) (vectorOfFn fun b' => ⟨rowSlice y b'⟩) := by
      apply vector_ext; intro a
      rw [vectorOfFn_apply]
      exact AlgElem.ext_val (rowSlice_unflattenVec _ a)
    have h2 : (vectorOfFn fun b : Fin p =>
        (⟨rowSlice (unflattenVec fun i => (E.mul
          (vectorOfFn fun a' => (⟨rowSlice y a'⟩ : AlgElem F))
          (vectorOfFn fun b' => (⟨rowSlice z b'⟩ : AlgElem F)) i).val) b⟩ : AlgElem F)) =
        E.mul (vectorOfFn fun a' => ⟨rowSlice y a'⟩) (vectorOfFn fun b' => ⟨rowSlice z b'⟩) := by
      apply vector_ext; intro b
      rw [vectorOfFn_apply]
      exact AlgElem.ext_val (rowSlice_unflattenVec _ b)
    rw [h1, h2, E.mul_assoc]
  mul_comm x y := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, unflattenVec_pairIdx, E.mul_comm]
  one_mul x := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx]
    have h1 : (vectorOfFn fun a : Fin p =>
        (⟨rowSlice (unflattenVec fun i => (E.one i).val) a⟩ : AlgElem F)) = E.one := by
      apply vector_ext; intro a
      rw [vectorOfFn_apply]
      exact AlgElem.ext_val (rowSlice_unflattenVec _ a)
    rw [h1, E.one_mul, vectorOfFn_apply]
    exact rowSlice_apply x (fstIdx idx) (sndIdx idx)
  mul_add_left x y z := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx, vecAdd_apply, unflattenVec_pairIdx, unflattenVec_pairIdx,
      unflattenVec_pairIdx]
    have hAdd : (vectorOfFn fun b : Fin p => (⟨rowSlice (vecAdd y z) b⟩ : AlgElem F)) =
        vecAdd (vectorOfFn fun b => ⟨rowSlice y b⟩) (vectorOfFn fun b => ⟨rowSlice z b⟩) := by
      apply vector_ext; intro b
      rw [vectorOfFn_apply, vecAdd_apply, vectorOfFn_apply, vectorOfFn_apply]
      apply AlgElem.ext; intro j
      rw [AlgElem.add_val, vecAdd_apply, rowSlice_apply, rowSlice_apply, rowSlice_apply, vecAdd_apply]
    rw [hAdd, E.mul_add_left, vecAdd_apply, AlgElem.add_val, vecAdd_apply]
  mul_smul_left c x y := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx, vecSmul_apply, unflattenVec_pairIdx, unflattenVec_pairIdx]
    have hSm : (vectorOfFn fun a : Fin p => (⟨rowSlice (vecSmul c x) a⟩ : AlgElem F)) =
        vecSmul (AlgElem.scalar c) (vectorOfFn fun a => ⟨rowSlice x a⟩) := by
      apply vector_ext; intro a
      rw [vectorOfFn_apply, vecSmul_apply, vectorOfFn_apply, AlgElem.scalar_mul_eq_smul]
      apply AlgElem.ext; intro j
      rw [AlgElem.smul_val, vecSmul_apply, rowSlice_apply, rowSlice_apply, vecSmul_apply]
    rw [hSm, E.mul_smul_left, vecSmul_apply, AlgElem.scalar_mul_eq_smul, AlgElem.smul_val, vecSmul_apply]

/-- Pack an element of `E` (`FinAlgebra (AlgElem F) p`) into `restrictK E`. -/
@[expose] def restrictKPack {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    {E : FinAlgebra (AlgElem F) p} (x : AlgElem E) : AlgElem (restrictK E) :=
  ⟨unflattenVec fun i : Fin p => (x.val i).val⟩

/-- Unpack an element of `restrictK E` back into `AlgElem E`. -/
@[expose] def restrictKUnpack {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    {E : FinAlgebra (AlgElem F) p} (x : AlgElem (restrictK E)) : AlgElem E :=
  ⟨vectorOfFn fun i : Fin p => ⟨rowSlice x.val i⟩⟩

theorem restrictK_one {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    (E : FinAlgebra (AlgElem F) p) :
    (restrictK E).one = unflattenVec (fun i : Fin p => (E.one i).val) := by rfl

theorem restrictK_mul {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    (E : FinAlgebra (AlgElem F) p) (x y : Vec K (p * dF)) :
    (restrictK E).mul x y = unflattenVec fun i : Fin p =>
      (E.mul (vectorOfFn fun a => (⟨rowSlice x a⟩ : AlgElem F))
             (vectorOfFn fun b => (⟨rowSlice y b⟩ : AlgElem F)) i).val := by rfl

theorem restrictK_unpack_pack {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    {E : FinAlgebra (AlgElem F) p} (x : AlgElem E) :
    restrictKUnpack (restrictKPack x) = x := by
  apply AlgElem.ext; intro i
  unfold restrictKUnpack restrictKPack
  rw [vectorOfFn_apply]
  exact AlgElem.ext_val (rowSlice_unflattenVec (fun j => (x.val j).val) i)

theorem restrictK_pack_unpack {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    {E : FinAlgebra (AlgElem F) p} (x : AlgElem (restrictK E)) :
    restrictKPack (restrictKUnpack x) = x := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx]
  unfold restrictKPack restrictKUnpack
  rw [unflattenVec_pairIdx, vectorOfFn_apply]
  exact rowSlice_apply x.val (fstIdx idx) (sndIdx idx)

theorem restrictKPack_one {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    {E : FinAlgebra (AlgElem F) p} :
    restrictKPack (1 : AlgElem E) = 1 := AlgElem.ext_val (restrictK_one E).symm

theorem restrictKPack_add {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    {E : FinAlgebra (AlgElem F) p} (x y : AlgElem E) :
    restrictKPack (x + y) = restrictKPack x + restrictKPack y := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx]
  change (unflattenVec fun i => ((x + y).val i).val) (pairIdx (fstIdx idx) (sndIdx idx)) =
    (vecAdd (unflattenVec fun i => (x.val i).val) (unflattenVec fun i => (y.val i).val))
      (pairIdx (fstIdx idx) (sndIdx idx))
  rw [unflattenVec_pairIdx, vecAdd_apply, unflattenVec_pairIdx, unflattenVec_pairIdx,
    AlgElem.add_val, vecAdd_apply, AlgElem.add_val, vecAdd_apply]

theorem restrictKPack_mul {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    {E : FinAlgebra (AlgElem F) p} (x y : AlgElem E) :
    restrictKPack (x * y) = restrictKPack x * restrictKPack y := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx]
  change (unflattenVec fun i => ((x * y).val i).val) (pairIdx (fstIdx idx) (sndIdx idx)) =
    ((restrictK E).mul (unflattenVec fun i => (x.val i).val) (unflattenVec fun i => (y.val i).val))
      (pairIdx (fstIdx idx) (sndIdx idx))
  rw [restrictK_mul, unflattenVec_pairIdx, unflattenVec_pairIdx]
  have hx : (vectorOfFn fun a : Fin p =>
      (⟨rowSlice (unflattenVec fun j => (x.val j).val) a⟩ : AlgElem F)) = x.val :=
    vector_ext fun a => by rw [vectorOfFn_apply]; exact AlgElem.ext_val (rowSlice_unflattenVec _ a)
  have hy : (vectorOfFn fun b : Fin p =>
      (⟨rowSlice (unflattenVec fun j => (y.val j).val) b⟩ : AlgElem F)) = y.val :=
    vector_ext fun b => by rw [vectorOfFn_apply]; exact AlgElem.ext_val (rowSlice_unflattenVec _ b)
  rw [hx, hy]; rfl

theorem restrictKPack_smul {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    {E : FinAlgebra (AlgElem F) p} (c : K) (x : AlgElem E) :
    restrictKPack (AlgElem.smul (AlgElem.scalar c) x) = AlgElem.smul c (restrictKPack x) := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx]
  change (unflattenVec fun i => ((AlgElem.smul (AlgElem.scalar c) x).val i).val)
      (pairIdx (fstIdx idx) (sndIdx idx)) =
    (vecSmul c (unflattenVec fun i => (x.val i).val)) (pairIdx (fstIdx idx) (sndIdx idx))
  rw [unflattenVec_pairIdx, vecSmul_apply, unflattenVec_pairIdx, AlgElem.smul_val, vecSmul_apply,
    AlgElem.scalar_mul_eq_smul, AlgElem.smul_val, vecSmul_apply]

/-- Canonical `K`-algebra embedding `F → restrictK E`. -/
def restrictKScalarHom {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    (E : FinAlgebra (AlgElem F) p) : AlgHom F (restrictK E) where
  toFun c := restrictKPack (AlgElem.scalar (A := E) c)
  map_one := by rw [AlgElem.scalar_one, restrictKPack_one]
  map_add c1 c2 := by rw [AlgElem.scalar_add, restrictKPack_add]
  map_mul c1 c2 := by rw [AlgElem.scalar_mul, restrictKPack_mul]
  map_smul k c := by
    have hEq : AlgElem.scalar (A := E) (AlgElem.smul k c) =
        AlgElem.smul (AlgElem.scalar k) (AlgElem.scalar (A := E) c) := by
      rw [← AlgElem.scalar_mul_eq_smul k c, AlgElem.scalar_mul, AlgElem.scalar_mul_eq_smul]
    rw [hEq, restrictKPack_smul]

theorem restrictKScalarHom_apply {K : Type*} [CommRing K] {dF p : Nat} {F : FinAlgebra K dF}
    (E : FinAlgebra (AlgElem F) p) (c : AlgElem F) :
    (restrictKScalarHom E).toFun c = restrictKPack (AlgElem.scalar (A := E) c) := by
  rfl

/-- Iterate an algebra endomorphism `k` times. -/
@[expose] def iterateHom {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) : Nat → AlgElem A → AlgElem A
  | 0, x => x
  | k + 1, x => σ.toFun (iterateHom σ k x)

theorem iterateHom_zero {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) (x : AlgElem A) : iterateHom σ 0 x = x := rfl

theorem iterateHom_succ {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) (k : Nat) (x : AlgElem A) :
    iterateHom σ (k + 1) x = σ.toFun (iterateHom σ k x) := rfl

theorem iterateHom_add {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) (m : Nat) : (n : Nat) → (x : AlgElem A) →
    iterateHom σ (m + n) x = iterateHom σ n (iterateHom σ m x)
  | 0, _ => rfl
  | n + 1, x => by rw [Nat.add_succ, iterateHom_succ, iterateHom_succ, iterateHom_add σ m n x]

theorem iterateHom_one {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) : (k : Nat) → iterateHom σ k 1 = 1
  | 0 => rfl
  | k + 1 => by rw [iterateHom_succ, iterateHom_one σ k, σ.map_one]

theorem iterateHom_zero_elem {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) : (k : Nat) → iterateHom σ k 0 = 0
  | 0 => rfl
  | k + 1 => by rw [iterateHom_succ, iterateHom_zero_elem σ k, σ.map_zero]

theorem iterateHom_add_elem {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) : (k : Nat) → (x y : AlgElem A) →
    iterateHom σ k (x + y) = iterateHom σ k x + iterateHom σ k y
  | 0, _, _ => rfl
  | k + 1, x, y => by rw [iterateHom_succ, iterateHom_add_elem σ k x y, σ.map_add]; rfl

theorem iterateHom_mul_elem {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) : (k : Nat) → (x y : AlgElem A) →
    iterateHom σ k (x * y) = iterateHom σ k x * iterateHom σ k y
  | 0, _, _ => rfl
  | k + 1, x, y => by rw [iterateHom_succ, iterateHom_mul_elem σ k x y, σ.map_mul]; rfl

theorem iterateHom_smul_elem {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) : (k : Nat) → (c : K) → (x : AlgElem A) →
    iterateHom σ k (AlgElem.smul c x) = AlgElem.smul c (iterateHom σ k x)
  | 0, _, _ => rfl
  | k + 1, c, x => by rw [iterateHom_succ, iterateHom_smul_elem σ k c x, σ.map_smul]; rfl

theorem iterateHom_sumFin {K : Type*} [CommRing K] {d m : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) (k : Nat) (f : Fin m → AlgElem A) :
    iterateHom σ k (sumFin f) = sumFin fun i => iterateHom σ k (f i) :=
  map_sumFin (iterateHom σ k) (iterateHom_zero_elem σ k) (iterateHom_add_elem σ k) f

/-- `k`-th iterate of an algebra endomorphism packaged as an `AlgHom`. -/
@[expose] def iterateAlgHom {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}
    (σ : AlgHom A A) (k : Nat) : AlgHom A A where
  toFun := iterateHom σ k
  map_one := iterateHom_one σ k
  map_add := iterateHom_add_elem σ k
  map_mul := iterateHom_mul_elem σ k
  map_smul := iterateHom_smul_elem σ k

set_option genInjectivity false in
/-- An explicit prime-degree cyclic field extension `E / F` with generator `σ`. -/
structure CyclicPrimeExt (F : Type*) [ExplicitField F] (p : Nat) where
  /-- Primality of the degree `p`. -/
  pPrime : NumberTheory.Prime p
  /-- Explicit rank-`p` field extension over `F`. -/
  E : FinFieldExt F p
  /-- Cyclic generator `σ ∈ Gal(E / F)`. -/
  sigma : AlgHom E.toFinAlgebra E.toFinAlgebra
  /-- `σ^p = id`. -/
  sigma_pow_p : ∀ x, iterateHom sigma p x = x
  /-- `σ^k ≠ id` for `0 < k < p`. -/
  sigma_pow_ne_id : ∀ k, 0 < k → k < p → ∃ x, iterateHom sigma k x ≠ x
  /-- Fixed field of `σ` equals the base field `F`. -/
  fix_eq_scalar : ∀ x, sigma.toFun x = x → ∃ c : F, x = AlgElem.scalar c

constructive_injectivity CyclicPrimeExt

/-! ## Automorphism groups, Dedekind independence, fixed subfields, and Artin's theorem -/

set_option genInjectivity false in
/-- Identity, multiplication, and faithfulness laws for an explicit automorphism group. -/
structure AutoGroupLaws {K : Type*} [ExplicitField K] {N : Nat} (L : FinFieldExt K N)
    (G : FinGroup) (aut : Fin G.order → AlgHom L.toFinAlgebra L.toFinAlgebra) : Prop where
  /-- The identity index acts as the identity map. -/
  aut_id : ∀ x, (aut G.id).toFun x = x
  /-- Action respects group multiplication. -/
  aut_mul : ∀ a b x, (aut (G.mul a b)).toFun x = (aut a).toFun ((aut b).toFun x)
  /-- Faithfulness: distinct group elements act differently on `L`. -/
  faithful : ∀ a b, (∀ x, (aut a).toFun x = (aut b).toFun x) → a = b

set_option genInjectivity false in
/-- Explicit finite group of `K`-algebra automorphisms of `L : FinFieldExt K N`. -/
structure AutoGroup {K : Type*} [ExplicitField K] {N : Nat} (L : FinFieldExt K N)
    extends FinGroup where
  /-- Action of each group element as a `K`-algebra endomorphism of `L`. -/
  aut : Fin order → AlgHom L.toFinAlgebra L.toFinAlgebra
  /-- Identity, multiplication, and faithfulness laws for the action. -/
  laws : AutoGroupLaws L toFinGroup aut

constructive_injectivity AutoGroup

namespace AutoGroup

variable {K : Type*} [ExplicitField K] {N : Nat} {L : FinFieldExt K N}

/-- The identity index acts as the identity map. -/
theorem aut_id (G : AutoGroup L) : ∀ x, (G.aut G.id).toFun x = x :=
  G.laws.aut_id

/-- Action respects group multiplication. -/
theorem aut_mul (G : AutoGroup L) : ∀ a b x, (G.aut (G.mul a b)).toFun x = (G.aut a).toFun ((G.aut b).toFun x) :=
  G.laws.aut_mul

/-- Faithfulness: distinct group elements act differently on `L`. -/
theorem faithful (G : AutoGroup L) : ∀ a b, (∀ x, (G.aut a).toFun x = (G.aut b).toFun x) → a = b :=
  G.laws.faithful

/-- Galois hypothesis: `Fix_L(G) = K`. -/
@[expose] def IsGalois (G : AutoGroup L) : Prop :=
  ∀ x : AlgElem L.toFinAlgebra, (∀ g : Fin G.order, (G.aut g).toFun x = x) →
    ∃ c : K, x = AlgElem.scalar c

theorem aut_pow (G : AutoGroup L) (g : Fin G.order) : (k : Nat) → (x : AlgElem L.toFinAlgebra) →
    (G.aut (G.pow g k)).toFun x = iterateHom (G.aut g) k x
  | 0, x => G.aut_id x
  | k + 1, x => by
      rw [FinGroup.pow_succ, G.aut_mul, G.aut_pow g k, iterateHom_succ]
      have hComm : (G.aut (G.pow g k)).toFun ((G.aut g).toFun x) =
          (G.aut g).toFun ((G.aut (G.pow g k)).toFun x) := by
        rw [← G.aut_mul, ← G.aut_mul]
        have hPow : G.mul (G.pow g k) g = G.mul g (G.pow g k) := by
          have h1 : G.mul (G.pow g k) g = G.pow g (k + 1) := rfl
          have h2 : G.mul g (G.pow g k) = G.pow g (1 + k) := by
            rw [G.pow_add, G.pow_one]
          rw [h1, h2, Nat.add_comm]
        rw [hPow]
      rw [← G.aut_pow g k, hComm, G.aut_pow g k]

/-- Dedekind's lemma: pairwise distinct `K`-algebra homomorphisms `L → L` are `L`-linearly independent. -/
theorem dedekind_indep [DecidableEq K] {r : Nat} (φ : Fin r → AlgHom L.toFinAlgebra L.toFinAlgebra)
    (hDist : ∀ i j : Fin r, i ≠ j → ∃ y, (φ i).toFun y ≠ (φ j).toFun y)
    (c : Fin r → AlgElem L.toFinAlgebra)
    (hZero : ∀ x : AlgElem L.toFinAlgebra, sumFin (fun i => c i * (φ i).toFun x) = 0) :
    ∀ i : Fin r, c i = 0 := by
  let suppCount : (Fin r → AlgElem L.toFinAlgebra) → Nat := fun f =>
    countFin fun i : Fin r => !decide (f i = 0)
  have hStrong : ∀ s : Nat, ∀ f : Fin r → AlgElem L.toFinAlgebra, suppCount f = s →
      (∀ x, sumFin (fun i => f i * (φ i).toFun x) = 0) → ∀ i, f i = 0 := by
    intro s
    induction s using Purelib.Data.Nat.Induction.strong with
    | step s ih =>
        intro f hs hZ
        cases hF1 : findFin? (fun i : Fin r => !decide (f i = 0)) with
        | none =>
            intro i
            have hNo := findFin?_eq_none hF1 i
            by_cases hEq : f i = 0
            · exact hEq
            · rw [decide_eq_false hEq] at hNo; exact Bool.noConfusion hNo
        | some i0 =>
            have hi0Ne : f i0 ≠ 0 := by
              have hT := findFin?_eq_some hF1
              intro hEq; rw [decide_eq_true hEq] at hT; exact Bool.noConfusion hT
            cases hF2 : findFin? (fun i : Fin r => !decide (i = i0) && !decide (f i = 0)) with
            | none =>
                have hOnly : ∀ i : Fin r, i ≠ i0 → f i = 0 := by
                  intro i hi
                  have hNo := findFin?_eq_none hF2 i
                  rw [decide_eq_false hi] at hNo
                  by_cases hEq : f i = 0
                  · exact hEq
                  · rw [decide_eq_false hEq] at hNo; exact Bool.noConfusion hNo
                have h1 := hZ 1
                have hEq1 : sumFin (fun i => f i * (φ i).toFun 1) = f i0 := by
                  calc
                    sumFin (fun i => f i * (φ i).toFun 1)
                        = sumFin (fun i => if i = i0 then f i else 0) := by
                          apply sumFin_congr; intro i
                          by_cases hEq : i = i0
                          · subst hEq; rw [(φ i).map_one, mul_one, ite_eq_left rfl]
                          · rw [hOnly i hEq, zero_mul, ite_eq_right hEq]
                    _ = f i0 := sumFin_ite_eq i0 f
                rw [hEq1] at h1
                exact False.elim (hi0Ne h1)
            | some i1 =>
                have hBoth := findFin?_eq_some hF2
                have hi1Ne0 : i1 ≠ i0 := by
                  intro hEq; rw [decide_eq_true hEq] at hBoth; exact Bool.noConfusion hBoth
                have hfi1Ne : f i1 ≠ 0 := by
                  intro hEq; rw [decide_eq_true hEq] at hBoth
                  rw [Bool.not_true, Bool.and_false] at hBoth; exact Bool.noConfusion hBoth
                obtain ⟨y, hy⟩ := hDist i1 i0 hi1Ne0
                let f' : Fin r → AlgElem L.toFinAlgebra := fun i =>
                  f i * ((φ i).toFun y - (φ i0).toFun y)
                have hZ' : ∀ x, sumFin (fun i => f' i * (φ i).toFun x) = 0 := by
                  intro x
                  have h1 := hZ (y * x)
                  have h2 := congrArg (fun v => (φ i0).toFun y * v) (hZ x)
                  rw [mul_zero] at h2
                  have hSub : sumFin (fun i => f' i * (φ i).toFun x) =
                      sumFin (fun i => f i * (φ i).toFun (y * x)) -
                        (φ i0).toFun y * sumFin (fun i => f i * (φ i).toFun x) := by
                    rw [← sumFin_mul_left, ← sumFin_sub]
                    apply sumFin_congr; intro i
                    dsimp only [f']
                    rw [(φ i).map_mul]; ring1
                  rw [hSub, h1, h2]; ring1
                have hLt : suppCount f' < s := by
                  rw [← hs]
                  dsimp only [suppCount]
                  refine countFin_lt_of_extra ?_ i0 ?_ ?_
                  · intro i hi
                    by_cases hEq : f i = 0
                    · have hZero' : f' i = 0 := by dsimp only [f']; rw [hEq, zero_mul]
                      rw [decide_eq_true hZero'] at hi; exact Bool.noConfusion hi
                    · rw [decide_eq_false hEq]; rfl
                  · have hZero0 : f' i0 = 0 := by dsimp only [f']; ring1
                    rw [decide_eq_true hZero0]; rfl
                  · rw [decide_eq_false hi0Ne]; rfl
                have hAll0 := ih (suppCount f') hLt f' rfl hZ'
                have hF1Zero := hAll0 i1
                dsimp only [f'] at hF1Zero
                have hDiffNe : (φ i1).toFun y - (φ i0).toFun y ≠ 0 := by
                  intro hEq
                  apply hy
                  calc (φ i1).toFun y = ((φ i1).toFun y - (φ i0).toFun y) + (φ i0).toFun y := by ring1
                  _ = (φ i0).toFun y := by rw [hEq, zero_add]
                exact False.elim (L.mul_ne_zero_elem hfi1Ne hDiffNe hF1Zero)
  exact hStrong (suppCount c) c rfl hZero

/-! ### Reynolds projector and fixed subfield `fixedField H` -/

/-- Reynolds averaging projector `reynolds H x = (1 / |H|) ∑_{g ∈ H} g(x)`. -/
@[expose] def reynolds (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (x : AlgElem L.toFinAlgebra) : AlgElem L.toFinAlgebra :=
  AlgElem.smul ((H.card : K)⁻¹)
    (sumFin fun g : Fin G.order => if H.mem g = true then (G.aut g).toFun x else 0)

theorem reynolds_add (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (x y : AlgElem L.toFinAlgebra) :
    G.reynolds H (x + y) = G.reynolds H x + G.reynolds H y := by
  unfold reynolds
  rw [← AlgElem.smul_add, ← sumFin_add]
  apply congrArg (AlgElem.smul _)
  apply sumFin_congr; intro g
  cases hg : H.mem g with
  | true => rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, (G.aut g).map_add]
  | false =>
      have hNe : false ≠ true := fun e => Bool.noConfusion e
      rw [ite_eq_right hNe, ite_eq_right hNe, ite_eq_right hNe, add_zero]

theorem reynolds_smul (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (c : K) (x : AlgElem L.toFinAlgebra) :
    G.reynolds H (AlgElem.smul c x) = AlgElem.smul c (G.reynolds H x) := by
  unfold reynolds
  calc
    AlgElem.smul ((H.card : K)⁻¹)
        (sumFin fun g : Fin G.order => if H.mem g = true then (G.aut g).toFun (AlgElem.smul c x) else 0)
        = AlgElem.smul ((H.card : K)⁻¹)
            (sumFin fun g : Fin G.order => AlgElem.smul c (if H.mem g = true then (G.aut g).toFun x else 0)) := by
          apply congrArg (AlgElem.smul _)
          apply sumFin_congr; intro g
          cases hg : H.mem g with
          | true => rw [ite_eq_left rfl, ite_eq_left rfl, (G.aut g).map_smul]
          | false =>
              have hNe : false ≠ true := fun e => Bool.noConfusion e
              rw [ite_eq_right hNe, ite_eq_right hNe, AlgElem.smul_zero]
    _ = AlgElem.smul ((H.card : K)⁻¹)
          (AlgElem.smul c (sumFin fun g : Fin G.order => if H.mem g = true then (G.aut g).toFun x else 0)) := by
          rw [← AlgElem.smul_sumFin]
    _ = AlgElem.smul c (AlgElem.smul ((H.card : K)⁻¹)
          (sumFin fun g : Fin G.order => if H.mem g = true then (G.aut g).toFun x else 0)) := by
          rw [AlgElem.smul_smul, AlgElem.smul_smul, mul_comm]

theorem reynolds_eq_self_iff (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (x : AlgElem L.toFinAlgebra) :
    G.reynolds H x = x ↔ ∀ g : Fin G.order, H.mem g = true → (G.aut g).toFun x = x := by
  constructor
  · intro hFix g hg
    rw [← hFix]
    unfold reynolds
    rw [(G.aut g).map_smul, (G.aut g).map_sumFin]
    apply congrArg (AlgElem.smul _)
    have hEach : ∀ h : Fin G.order,
        (G.aut g).toFun (if H.mem h = true then (G.aut h).toFun x else 0) =
          if H.mem (G.mul g h) = true then (G.aut (G.mul g h)).toFun x else 0 := by
      intro h
      cases hh : H.mem h with
      | true =>
          rw [ite_eq_left rfl, ite_eq_left (H.mem_mul hg hh), G.aut_mul]
      | false =>
          rw [ite_eq_right (fun e => Bool.noConfusion e), (G.aut g).map_zero]
          have hMulF : H.mem (G.mul g h) = false := by
            cases hm : H.mem (G.mul g h) with
            | false => rfl
            | true =>
                have hT := H.mem_mul (H.mem_inv hg) hm
                rw [← G.mul_assoc, G.inv_mul, G.id_mul, hh] at hT
                exact Bool.noConfusion hT
          rw [ite_eq_right (fun e => Bool.noConfusion (hMulF.symm.trans e))]
    rw [sumFin_congr hEach]
    exact sumFin_bijection (G.leftMul g) (fun h => if H.mem h = true then (G.aut h).toFun x else 0)
  · intro hAll
    unfold reynolds
    have hSum : sumFin (fun g : Fin G.order => if H.mem g = true then (G.aut g).toFun x else 0) =
        AlgElem.smul (H.card : K) x := by
      have hScalar : (H.card : K) = sumFin fun g : Fin G.order => if H.mem g = true then (1 : K) else 0 :=
        countFin_cast_eq_sumFin H.mem
      rw [hScalar, ← AlgElem.scalar_mul_eq_smul]
      have hScSum : AlgElem.scalar (A := L.toFinAlgebra)
          (sumFin fun g : Fin G.order => if H.mem g = true then (1 : K) else 0) =
          sumFin fun g : Fin G.order =>
            AlgElem.scalar (A := L.toFinAlgebra) (if H.mem g = true then (1 : K) else 0) :=
        map_sumFin AlgElem.scalar AlgElem.scalar_zero AlgElem.scalar_add _
      rw [hScSum, ← sumFin_mul_right]
      apply sumFin_congr; intro g
      cases hg : H.mem g with
      | true => rw [ite_eq_left rfl, ite_eq_left rfl, hAll g hg, AlgElem.scalar_one, one_mul]
      | false =>
          rw [ite_eq_right (fun e => Bool.noConfusion e),
            ite_eq_right (fun e => Bool.noConfusion e), AlgElem.scalar_zero, zero_mul]
    rw [hSum, AlgElem.smul_smul, mul_comm ((H.card : K)⁻¹) (H.card : K),
      ExplicitField.mul_inv_cancel _ (hK H.card H.card_pos), AlgElem.one_smul]

/-- Matrix of `x ↦ reynolds H x - x` in the standard `K`-basis of `L`. -/
def fixedMatrix (G : AutoGroup L) (H : Subgroup G.toFinGroup) : Rectangular K N N :=
  Rectangular.ofFn fun row col =>
    (G.reynolds H (AlgElem.basisVec col) - AlgElem.basisVec col).val row

theorem fixedMatrix_apply (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (v : Vec K N) :
    Rectangular.apply (G.fixedMatrix H) v = (G.reynolds H ⟨v⟩ - ⟨v⟩).val := by
  apply vector_ext; intro row
  rw [Rectangular.apply_at]
  have hExp : (⟨v⟩ : AlgElem L.toFinAlgebra) = sumFin fun col : Fin N => AlgElem.smul (v col) (AlgElem.basisVec col) :=
    AlgElem.eq_sumFin_basisVec ⟨v⟩
  have hLin : G.reynolds H ⟨v⟩ - ⟨v⟩ =
      sumFin fun col : Fin N => AlgElem.smul (v col) (G.reynolds H (AlgElem.basisVec col) - AlgElem.basisVec col) := by
    conv_lhs => rw [hExp]
    rw [map_sumFin (G.reynolds H) (by
        have h0 := G.reynolds_smul H 0 (0 : AlgElem L.toFinAlgebra)
        rw [AlgElem.zero_smul, AlgElem.zero_smul] at h0; exact h0)
      (G.reynolds_add H), ← sumFin_sub]
    apply sumFin_congr; intro col
    rw [G.reynolds_smul]
    apply AlgElem.ext; intro j
    rw [AlgElem.sub_val, AlgElem.smul_val, AlgElem.smul_val, AlgElem.smul_val, AlgElem.sub_val,
      vecSub_apply, vecSmul_apply, vecSmul_apply, vecSmul_apply, vecSub_apply]
    ring1
  rw [hLin, AlgElem.sumFin_val]
  apply sumFin_congr; intro col
  rw [fixedMatrix, Rectangular.ofFn_apply, AlgElem.smul_val, vecSmul_apply]; ring1

variable [DecidableEq K]

/-- Cached normal form of `G.fixedMatrix H`. -/
def fixedNF (G : AutoGroup L) (H : Subgroup G.toFinGroup) : NormalForm (G.fixedMatrix H) :=
  NormalForm.compute (G.fixedMatrix H)

attribute [local irreducible] fixedNF

/-- `K`-dimension of the fixed subfield `Fix_L(H)`. -/
abbrev fixedDim (G : AutoGroup L) (H : Subgroup G.toFinGroup) : Nat :=
  N - (G.fixedNF H).rank

theorem fixed_iff_kernel (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (x : AlgElem L.toFinAlgebra) :
    (∀ g : Fin G.order, H.mem g = true → (G.aut g).toFun x = x) ↔
      (G.fixedNF H).kernelVector ((G.fixedNF H).kernelCoordinates x.val) = x.val := by
  refine Iff.trans (G.reynolds_eq_self_iff hK H x).symm (Iff.trans ?_ ((G.fixedNF H).kernel_iff x.val))
  rw [G.fixedMatrix_apply]
  constructor
  · intro h; rw [h]; apply vector_ext; intro i
    rw [AlgElem.sub_val, vecSub_apply, vectorOfFn_apply]; ring1
  · intro h
    apply AlgElem.ext; intro i
    have hi := congrArg (fun v : Vec K N => v i) h
    rw [AlgElem.sub_val, vecSub_apply, vectorOfFn_apply] at hi
    calc (G.reynolds H x).val i = ((G.reynolds H x).val i - x.val i) + x.val i := by ring1
    _ = x.val i := by rw [hi, zero_add]

theorem kernelVector_fixed (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (v : Vec K (G.fixedDim H)) :
    ∀ g : Fin G.order, H.mem g = true →
      (G.aut g).toFun ⟨(G.fixedNF H).kernelVector v⟩ = ⟨(G.fixedNF H).kernelVector v⟩ := by
  have hKer := ((G.fixedNF H).kernel_iff _).mp ((G.fixedNF H).matrix_kernelVector v)
  exact (G.fixed_iff_kernel hK H ⟨(G.fixedNF H).kernelVector v⟩).mpr hKer

private theorem kernelVector_add (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (u v : Vec K (G.fixedDim H)) :
    (G.fixedNF H).kernelVector (vecAdd u v) =
      vecAdd ((G.fixedNF H).kernelVector u) ((G.fixedNF H).kernelVector v) := by
  unfold NormalForm.kernelVector
  have hJoin : Split.join (G.fixedNF H).rank_le_columns
      (vectorOfFn fun _ => (0 : K)) (vecAdd u v) =
      vecAdd (Split.join (G.fixedNF H).rank_le_columns (vectorOfFn fun _ => 0) u)
             (Split.join (G.fixedNF H).rank_le_columns (vectorOfFn fun _ => 0) v) := by
    apply vector_ext; intro i
    rw [vecAdd_apply]
    by_cases h : i.val < (G.fixedNF H).rank
    · have hEq : i = ⟨i.val, Nat.lt_of_lt_of_le h (G.fixedNF H).rank_le_columns⟩ := rfl
      have h1 := Split.join_apply_take (G.fixedNF H).rank_le_columns
        (vectorOfFn fun _ => (0 : K)) (vecAdd u v) ⟨i.val, h⟩
      have h2 := Split.join_apply_take (G.fixedNF H).rank_le_columns
        (vectorOfFn fun _ => (0 : K)) u ⟨i.val, h⟩
      have h3 := Split.join_apply_take (G.fixedNF H).rank_le_columns
        (vectorOfFn fun _ => (0 : K)) v ⟨i.val, h⟩
      rw [h1, h2, h3, vectorOfFn_apply, add_zero]
    · let idx : Fin (N - (G.fixedNF H).rank) := ⟨i.val - (G.fixedNF H).rank, by have := i.isLt; omega0⟩
      have hPos : (⟨(G.fixedNF H).rank + idx.val, by have := idx.isLt; omega0⟩ : Fin N) = i :=
        Fin.ext (by change (G.fixedNF H).rank + (i.val - (G.fixedNF H).rank) = i.val; omega0)
      rw [← hPos, Split.join_apply_drop,
        Split.join_apply_drop, Split.join_apply_drop,
        vecAdd_apply]
  rw [hJoin]
  apply vector_ext; intro row
  rw [vecAdd_apply, Rectangular.apply_at, Rectangular.apply_at, Rectangular.apply_at, ← sumFin_add]
  apply sumFin_congr; intro col; rw [vecAdd_apply]; ring1

private theorem kernelVector_smul (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (c : K) (u : Vec K (G.fixedDim H)) :
    (G.fixedNF H).kernelVector (vecSmul c u) = vecSmul c ((G.fixedNF H).kernelVector u) := by
  unfold NormalForm.kernelVector
  have hJoin : Split.join (G.fixedNF H).rank_le_columns
      (vectorOfFn fun _ => (0 : K)) (vecSmul c u) =
      vecSmul c (Split.join (G.fixedNF H).rank_le_columns
        (vectorOfFn fun _ => (0 : K)) u) := by
    apply vector_ext; intro i
    rw [vecSmul_apply]
    by_cases h : i.val < (G.fixedNF H).rank
    · have h1 := Split.join_apply_take (G.fixedNF H).rank_le_columns
        (vectorOfFn fun _ => (0 : K)) (vecSmul c u) ⟨i.val, h⟩
      have h2 := Split.join_apply_take (G.fixedNF H).rank_le_columns
        (vectorOfFn fun _ => (0 : K)) u ⟨i.val, h⟩
      rw [h1, h2, vectorOfFn_apply, mul_zero]
    · let idx : Fin (N - (G.fixedNF H).rank) := ⟨i.val - (G.fixedNF H).rank, by have := i.isLt; omega0⟩
      have hPos : (⟨(G.fixedNF H).rank + idx.val, by have := idx.isLt; omega0⟩ : Fin N) = i :=
        Fin.ext (by change (G.fixedNF H).rank + (i.val - (G.fixedNF H).rank) = i.val; omega0)
      rw [← hPos, Split.join_apply_drop,
        Split.join_apply_drop, vecSmul_apply]
  rw [hJoin]
  apply vector_ext; intro row
  rw [vecSmul_apply, Rectangular.apply_at, Rectangular.apply_at, ← sumFin_mul_left]
  apply sumFin_congr; intro col; rw [vecSmul_apply]; ring1

private theorem kernelVector_zero (G : AutoGroup L) (H : Subgroup G.toFinGroup) :
    (G.fixedNF H).kernelVector (vecZero (G.fixedDim H)) = vecZero N := by
  have h := G.kernelVector_smul H 0 (vecZero (G.fixedDim H))
  have hZ1 : vecSmul (0 : K) (vecZero (G.fixedDim H)) = vecZero (G.fixedDim H) :=
    vector_ext fun i => by rw [vecSmul_apply, vecZero_apply, mul_zero]
  have hZ2 : vecSmul (0 : K) ((G.fixedNF H).kernelVector (vecZero (G.fixedDim H))) = vecZero N :=
    vector_ext fun i => by rw [vecSmul_apply, vecZero_apply, zero_mul]
  rw [hZ1, hZ2] at h; exact h

attribute [local irreducible] NormalForm.kernelVector NormalForm.kernelCoordinates

/-- Explicit fixed subfield `Fix_L(H)` as a `FinFieldExt K (G.fixedDim H)`. -/
def fixedField (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup) :
    FinFieldExt K (G.fixedDim H) where
  one := (G.fixedNF H).kernelCoordinates L.one
  mul x y := (G.fixedNF H).kernelCoordinates
    (L.mul ((G.fixedNF H).kernelVector x) ((G.fixedNF H).kernelVector y))
  mul_assoc x y z := by
    have hFixed : ∀ a b, (G.fixedNF H).kernelVector
        ((G.fixedNF H).kernelCoordinates
          (L.mul ((G.fixedNF H).kernelVector a) ((G.fixedNF H).kernelVector b))) =
        L.mul ((G.fixedNF H).kernelVector a) ((G.fixedNF H).kernelVector b) := by
      intro a b
      let ea : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector a⟩
      let eb : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector b⟩
      exact (G.fixed_iff_kernel hK H (ea * eb)).mp fun g hg => by
        rw [(G.aut g).map_mul, G.kernelVector_fixed hK H a g hg, G.kernelVector_fixed hK H b g hg]
    rw [hFixed x y, hFixed y z, L.mul_assoc]
  mul_comm x y := by rw [L.mul_comm]
  one_mul x := by
    have h1 : (G.fixedNF H).kernelVector ((G.fixedNF H).kernelCoordinates L.one) = L.one := by
      apply (G.fixed_iff_kernel hK H 1).mp
      intro g _; exact (G.aut g).map_one
    rw [h1, L.one_mul, (G.fixedNF H).kernelCoordinates_kernelVector]
  mul_add_left x y z := by
    rw [G.kernelVector_add H y z, L.mul_add_left]
    apply (G.fixedNF H).kernelVector_injective
    rw [G.kernelVector_add H]
    let ex : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector x⟩
    let ey : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector y⟩
    let ez : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector z⟩
    have hFixY : (G.fixedNF H).kernelVector ((G.fixedNF H).kernelCoordinates (ex * ey).val) = (ex * ey).val :=
      (G.fixed_iff_kernel hK H (ex * ey)).mp fun g hg => by
        rw [(G.aut g).map_mul, G.kernelVector_fixed hK H x g hg, G.kernelVector_fixed hK H y g hg]
    have hFixZ : (G.fixedNF H).kernelVector ((G.fixedNF H).kernelCoordinates (ex * ez).val) = (ex * ez).val :=
      (G.fixed_iff_kernel hK H (ex * ez)).mp fun g hg => by
        rw [(G.aut g).map_mul, G.kernelVector_fixed hK H x g hg, G.kernelVector_fixed hK H z g hg]
    have hFixSum : (G.fixedNF H).kernelVector ((G.fixedNF H).kernelCoordinates (ex * ey + ex * ez).val) =
        (ex * ey + ex * ez).val :=
      (G.fixed_iff_kernel hK H (ex * ey + ex * ez)).mp fun g hg => by
        rw [(G.aut g).map_add, (G.aut g).map_mul, (G.aut g).map_mul,
          G.kernelVector_fixed hK H x g hg, G.kernelVector_fixed hK H y g hg,
          G.kernelVector_fixed hK H z g hg]
    exact hFixSum.trans (by
      change vecAdd (ex * ey).val (ex * ez).val = _
      rw [← hFixY, ← hFixZ]
      rfl)
  mul_smul_left c x y := by
    rw [G.kernelVector_smul H c x, L.mul_smul_left]
    apply (G.fixedNF H).kernelVector_injective
    rw [G.kernelVector_smul H c]
    let ex : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector x⟩
    let ey : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector y⟩
    have hFix : (G.fixedNF H).kernelVector ((G.fixedNF H).kernelCoordinates (ex * ey).val) = (ex * ey).val :=
      (G.fixed_iff_kernel hK H (ex * ey)).mp fun g hg => by
        rw [(G.aut g).map_mul, G.kernelVector_fixed hK H x g hg, G.kernelVector_fixed hK H y g hg]
    have hFixSm : (G.fixedNF H).kernelVector
        ((G.fixedNF H).kernelCoordinates (AlgElem.smul c (ex * ey)).val) = (AlgElem.smul c (ex * ey)).val :=
      (G.fixed_iff_kernel hK H (AlgElem.smul c (ex * ey))).mp fun g hg => by
        rw [(G.aut g).map_smul, (G.aut g).map_mul, G.kernelVector_fixed hK H x g hg,
          G.kernelVector_fixed hK H y g hg]
    exact hFixSm.trans (by
      change vecSmul c (ex * ey).val = _
      rw [← hFix]
      rfl)
  inv x := (G.fixedNF H).kernelCoordinates (L.inv ((G.fixedNF H).kernelVector x))
  inv_zero := by
    rw [G.kernelVector_zero H, L.inv_zero]
    exact (G.fixedNF H).kernelCoordinates_zero
  mul_inv_cancel x hx := by
    let ex : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector x⟩
    have hKxNe : ex.val ≠ vecZero N := by
      intro hZ
      apply hx
      apply (G.fixedNF H).kernelVector_injective
      rw [G.kernelVector_zero H]
      exact hZ
    have hexNe : ex ≠ 0 := fun h => hKxNe (congrArg AlgElem.val h)
    have hInvFix : (G.fixedNF H).kernelVector ((G.fixedNF H).kernelCoordinates (ex⁻¹).val) = (ex⁻¹).val := by
      apply (G.fixed_iff_kernel hK H ex⁻¹).mp
      intro g hg
      have hMul : (G.aut g).toFun ex * (G.aut g).toFun ex⁻¹ = 1 := by
        rw [← (G.aut g).map_mul, L.mul_inv_cancel_elem ex hexNe, (G.aut g).map_one]
      have hFixEx : (G.aut g).toFun ex = ex := G.kernelVector_fixed hK H x g hg
      rw [hFixEx] at hMul
      have hL := congrArg (fun v => ex⁻¹ * v) hMul
      rw [mul_one, ← mul_assoc, mul_comm ex⁻¹ ex, L.mul_inv_cancel_elem ex hexNe, one_mul] at hL
      exact hL
    change (G.fixedNF H).kernelCoordinates
        (L.mul ex.val ((G.fixedNF H).kernelVector ((G.fixedNF H).kernelCoordinates (ex⁻¹).val))) =
      (G.fixedNF H).kernelCoordinates L.one
    rw [hInvFix]
    exact congrArg (G.fixedNF H).kernelCoordinates (L.mul_inv_cancel ex.val hKxNe)
  one_ne_zero := by
    intro hZ
    have h1 : (G.fixedNF H).kernelVector ((G.fixedNF H).kernelCoordinates L.one) = L.one :=
      (G.fixed_iff_kernel hK H 1).mp (fun g _ => (G.aut g).map_one)
    rw [hZ, G.kernelVector_zero H] at h1
    exact L.one_ne_zero h1.symm

/-- Canonical injective `K`-algebra embedding `Fix_L(H) ↪ L`. -/
def fixedFieldIncl (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup) :
    AlgEmbedding (G.fixedField hK H).toFinAlgebra L.toFinAlgebra where
  toFun x := ⟨(G.fixedNF H).kernelVector x.val⟩
  map_one := AlgElem.ext_val ((G.fixed_iff_kernel hK H 1).mp (fun g _ => (G.aut g).map_one))
  map_add x y := AlgElem.ext_val (G.kernelVector_add H x.val y.val)
  map_mul x y := by
    let ex : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector x.val⟩
    let ey : AlgElem L.toFinAlgebra := ⟨(G.fixedNF H).kernelVector y.val⟩
    exact AlgElem.ext_val ((G.fixed_iff_kernel hK H (ex * ey)).mp fun g hg => by
      rw [(G.aut g).map_mul, G.kernelVector_fixed hK H x.val g hg, G.kernelVector_fixed hK H y.val g hg])
  map_smul c x := AlgElem.ext_val (G.kernelVector_smul H c x.val)
  injective h := AlgElem.ext_val ((G.fixedNF H).kernelVector_injective _ _ (congrArg AlgElem.val h))

theorem fixedFieldIncl_fixed (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (x : AlgElem (G.fixedField hK H).toFinAlgebra) (g : Fin G.order) (hg : H.mem g = true) :
    (G.aut g).toFun ((G.fixedFieldIncl hK H).toFun x) = (G.fixedFieldIncl hK H).toFun x :=
  G.kernelVector_fixed hK H x.val g hg

/-- Lift an `H`-fixed element of `L` into `fixedField hK H`. -/
def fixedFieldLift (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (x : AlgElem L.toFinAlgebra) : AlgElem (G.fixedField hK H).toFinAlgebra :=
  ⟨(G.fixedNF H).kernelCoordinates x.val⟩

theorem fixedFieldIncl_lift (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (x : AlgElem L.toFinAlgebra) (hx : ∀ g, H.mem g = true → (G.aut g).toFun x = x) :
    (G.fixedFieldIncl hK H).toFun (G.fixedFieldLift hK H x) = x :=
  AlgElem.ext_val ((G.fixed_iff_kernel hK H x).mp hx)

theorem fixedFieldLift_incl (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (x : AlgElem (G.fixedField hK H).toFinAlgebra) :
    G.fixedFieldLift hK H ((G.fixedFieldIncl hK H).toFun x) = x :=
  AlgElem.ext_val ((G.fixedNF H).kernelCoordinates_kernelVector x.val)

/-- Inclusion `Fix_L(H) ↪ Fix_L(K)` for `K ⊆ H`. -/
def fixedFieldSubIncl (hK : CharZeroField K) (G : AutoGroup L)
    {KSub HSub : Subgroup G.toFinGroup} (hLe : KSub.Le HSub) :
    AlgEmbedding (G.fixedField hK HSub).toFinAlgebra (G.fixedField hK KSub).toFinAlgebra where
  toFun x := G.fixedFieldLift hK KSub ((G.fixedFieldIncl hK HSub).toFun x)
  map_one := by
    apply (G.fixedFieldIncl hK KSub).injective
    rw [G.fixedFieldIncl_lift hK KSub _ (fun g hg => by
        rw [(G.fixedFieldIncl hK HSub).map_one]; exact (G.aut g).map_one),
      (G.fixedFieldIncl hK HSub).map_one, (G.fixedFieldIncl hK KSub).map_one]
  map_add x y := by
    apply (G.fixedFieldIncl hK KSub).injective
    have hFix : ∀ z : AlgElem (G.fixedField hK HSub).toFinAlgebra,
        ∀ g, KSub.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK HSub).toFun z) =
          (G.fixedFieldIncl hK HSub).toFun z := fun z g hg =>
      G.kernelVector_fixed hK HSub z.val g (hLe g hg)
    rw [(G.fixedFieldIncl hK KSub).map_add, G.fixedFieldIncl_lift hK KSub _ (hFix (x + y)),
      G.fixedFieldIncl_lift hK KSub _ (hFix x), G.fixedFieldIncl_lift hK KSub _ (hFix y),
      (G.fixedFieldIncl hK HSub).map_add]
  map_mul x y := by
    apply (G.fixedFieldIncl hK KSub).injective
    have hFix : ∀ z : AlgElem (G.fixedField hK HSub).toFinAlgebra,
        ∀ g, KSub.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK HSub).toFun z) =
          (G.fixedFieldIncl hK HSub).toFun z := fun z g hg =>
      G.kernelVector_fixed hK HSub z.val g (hLe g hg)
    rw [(G.fixedFieldIncl hK KSub).map_mul, G.fixedFieldIncl_lift hK KSub _ (hFix (x * y)),
      G.fixedFieldIncl_lift hK KSub _ (hFix x), G.fixedFieldIncl_lift hK KSub _ (hFix y),
      (G.fixedFieldIncl hK HSub).map_mul]
  map_smul c x := by
    apply (G.fixedFieldIncl hK KSub).injective
    have hFix : ∀ z : AlgElem (G.fixedField hK HSub).toFinAlgebra,
        ∀ g, KSub.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK HSub).toFun z) =
          (G.fixedFieldIncl hK HSub).toFun z := fun z g hg =>
      G.kernelVector_fixed hK HSub z.val g (hLe g hg)
    rw [(G.fixedFieldIncl hK KSub).map_smul, G.fixedFieldIncl_lift hK KSub _ (hFix (AlgElem.smul c x)),
      G.fixedFieldIncl_lift hK KSub _ (hFix x), (G.fixedFieldIncl hK HSub).map_smul]
  injective {x y} h := by
    apply (G.fixedFieldIncl hK HSub).injective
    have hFix : ∀ z : AlgElem (G.fixedField hK HSub).toFinAlgebra,
        ∀ g, KSub.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK HSub).toFun z) =
          (G.fixedFieldIncl hK HSub).toFun z := fun z g hg =>
      G.kernelVector_fixed hK HSub z.val g (hLe g hg)
    have h2 := congrArg (G.fixedFieldIncl hK KSub).toFun h
    rw [G.fixedFieldIncl_lift hK KSub _ (hFix x), G.fixedFieldIncl_lift hK KSub _ (hFix y)] at h2
    exact h2

/-- When `G.IsGalois`, `fixedField hK (Subgroup.top G.toFinGroup)` is isomorphic to `baseAlg K`. -/
def fixedFieldTopIso (hK : CharZeroField K) (G : AutoGroup L) (hGal : G.IsGalois) :
    AlgIso (baseAlg K) (G.fixedField hK (Subgroup.top G.toFinGroup)).toFinAlgebra := by
  let Ftop := G.fixedField hK (Subgroup.top G.toFinGroup)
  let fwd : AlgHom (baseAlg K) Ftop.toFinAlgebra :=
    { toFun := fun c => AlgElem.scalar (c.val ⟨0, Nat.zero_lt_one⟩)
      map_one := by
        change AlgElem.scalar ((vectorOfFn fun _ : Fin 1 => (1 : K)) ⟨0, Nat.zero_lt_one⟩) = 1
        rw [vectorOfFn_apply, AlgElem.scalar_one]
      map_add := fun x y => by
        rw [AlgElem.add_val, vecAdd_apply, AlgElem.scalar_add]
      map_mul := fun x y => by
        change AlgElem.scalar ((vectorOfFn fun _ : Fin 1 =>
          x.val ⟨0, Nat.zero_lt_one⟩ * y.val ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩) = _
        rw [vectorOfFn_apply, AlgElem.scalar_mul]
      map_smul := fun k x => by
        rw [AlgElem.smul_val, vecSmul_apply, AlgElem.scalar_mul, AlgElem.scalar_mul_eq_smul] }
  have hExScalar : ∀ x : AlgElem Ftop.toFinAlgebra,
      ∃ c : K, x = AlgElem.scalar c := by
    intro x
    obtain ⟨c, hc⟩ := hGal ((G.fixedFieldIncl hK (Subgroup.top G.toFinGroup)).toFun x)
      (fun g => G.kernelVector_fixed hK (Subgroup.top G.toFinGroup) x.val g rfl)
    refine ⟨c, (G.fixedFieldIncl hK (Subgroup.top G.toFinGroup)).injective ?_⟩
    rw [hc, (G.fixedFieldIncl hK (Subgroup.top G.toFinGroup)).map_scalar]
  let oneIdx : Fin (G.fixedDim (Subgroup.top G.toFinGroup)) :=
    match hF : findFin? (fun i => !decide (Ftop.one i = 0)) with
    | some i => i
    | none =>
        False.elim (Ftop.one_ne_zero (vector_ext fun i => by
          have hNo := findFin?_eq_none hF i
          by_cases hEq : Ftop.one i = 0
          · exact hEq.trans (vecZero_apply i).symm
          · rw [decide_eq_false hEq] at hNo; exact Bool.noConfusion hNo))
  have hOneNe : Ftop.one oneIdx ≠ 0 := by
    dsimp only [oneIdx]
    split
    · rename_i i hF
      have hT := findFin?_eq_some hF
      intro hEq; rw [decide_eq_true hEq] at hT; exact Bool.noConfusion hT
    · rename_i hF
      exact False.elim (Ftop.one_ne_zero (vector_ext fun i => by
        have hNo := findFin?_eq_none hF i
        by_cases hEq : Ftop.one i = 0
        · exact hEq.trans (vecZero_apply i).symm
        · rw [decide_eq_false hEq] at hNo; exact Bool.noConfusion hNo))
  let readScalar : AlgElem Ftop.toFinAlgebra → K := fun x => x.val oneIdx * (Ftop.one oneIdx)⁻¹
  have hReadScalar : ∀ c : K, readScalar (AlgElem.scalar c) = c := by
    intro c
    dsimp only [readScalar]
    change (vecSmul c Ftop.one) oneIdx * (Ftop.one oneIdx)⁻¹ = c
    rw [vecSmul_apply, mul_assoc, ExplicitField.mul_inv_cancel _ hOneNe, mul_one]
  let bwd : AlgHom Ftop.toFinAlgebra (baseAlg K) :=
    { toFun := fun x => ⟨vectorOfFn fun _ => readScalar x⟩
      map_one := AlgElem.ext fun i => by
        have h1 := hReadScalar 1
        rw [AlgElem.scalar_one] at h1
        change (vectorOfFn fun _ => readScalar 1) i = (vectorOfFn fun _ => (1 : K)) i
        rw [vectorOfFn_apply, vectorOfFn_apply, h1]
      map_add := fun x y => by
        obtain ⟨cx, hcx⟩ := hExScalar x
        obtain ⟨cy, hcy⟩ := hExScalar y
        subst hcx; subst hcy
        rw [← AlgElem.scalar_add]
        apply AlgElem.ext; intro i
        rw [AlgElem.add_val, vecAdd_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply,
          hReadScalar, hReadScalar, hReadScalar]
      map_mul := fun x y => by
        obtain ⟨cx, hcx⟩ := hExScalar x
        obtain ⟨cy, hcy⟩ := hExScalar y
        subst hcx; subst hcy
        rw [← AlgElem.scalar_mul]
        apply AlgElem.ext; intro i
        change (vectorOfFn fun _ => readScalar (AlgElem.scalar (cx * cy))) i =
          (vectorOfFn fun _ => (vectorOfFn fun _ => readScalar (AlgElem.scalar cx)) ⟨0, Nat.zero_lt_one⟩ *
            (vectorOfFn fun _ => readScalar (AlgElem.scalar cy)) ⟨0, Nat.zero_lt_one⟩) i
        rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply,
          hReadScalar, hReadScalar, hReadScalar]
      map_smul := fun k x => by
        obtain ⟨cx, hcx⟩ := hExScalar x
        subst hcx
        rw [← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul]
        apply AlgElem.ext; intro i
        rw [AlgElem.smul_val, vecSmul_apply, vectorOfFn_apply, vectorOfFn_apply,
          hReadScalar, hReadScalar] }
  refine ⟨fwd, bwd, ?_, ?_⟩
  · intro x
    apply AlgElem.ext; intro i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst hi
    change (vectorOfFn fun _ => readScalar (AlgElem.scalar (x.val ⟨0, Nat.zero_lt_one⟩))) ⟨0, Nat.zero_lt_one⟩ = _
    rw [vectorOfFn_apply, hReadScalar]
  · intro y
    obtain ⟨c, hc⟩ := hExScalar y
    subst hc
    change AlgElem.scalar ((vectorOfFn fun _ => readScalar (AlgElem.scalar c)) ⟨0, Nat.zero_lt_one⟩) = _
    rw [vectorOfFn_apply, hReadScalar]

/-- `fixedField hK (Subgroup.bot G.toFinGroup)` is isomorphic to `L`. -/
def fixedFieldBotIso (hK : CharZeroField K) (G : AutoGroup L) :
    AlgIso (G.fixedField hK (Subgroup.bot G.toFinGroup)).toFinAlgebra L.toFinAlgebra := by
  let botH := Subgroup.bot G.toFinGroup
  have hAllFix : ∀ x : AlgElem L.toFinAlgebra, ∀ g, botH.mem g = true → (G.aut g).toFun x = x := by
    intro x g hg
    have hgId : g = G.id := of_decide_eq_true hg
    rw [hgId]; exact G.aut_id x
  let bwd : AlgHom L.toFinAlgebra (G.fixedField hK botH).toFinAlgebra :=
    { toFun := G.fixedFieldLift hK botH
      map_one := (G.fixedFieldIncl hK botH).injective (by
        rw [G.fixedFieldIncl_lift hK botH 1 (hAllFix 1), (G.fixedFieldIncl hK botH).map_one])
      map_add := fun x y => (G.fixedFieldIncl hK botH).injective (by
        rw [(G.fixedFieldIncl hK botH).map_add,
          G.fixedFieldIncl_lift hK botH _ (hAllFix _),
          G.fixedFieldIncl_lift hK botH _ (hAllFix _),
          G.fixedFieldIncl_lift hK botH _ (hAllFix _)])
      map_mul := fun x y => (G.fixedFieldIncl hK botH).injective (by
        rw [(G.fixedFieldIncl hK botH).map_mul,
          G.fixedFieldIncl_lift hK botH _ (hAllFix _),
          G.fixedFieldIncl_lift hK botH _ (hAllFix _),
          G.fixedFieldIncl_lift hK botH _ (hAllFix _)])
      map_smul := fun c x => (G.fixedFieldIncl hK botH).injective (by
        rw [(G.fixedFieldIncl hK botH).map_smul,
          G.fixedFieldIncl_lift hK botH _ (hAllFix _),
          G.fixedFieldIncl_lift hK botH _ (hAllFix _)]) }
  exact ⟨(G.fixedFieldIncl hK botH).toAlgHom, bwd,
    G.fixedFieldLift_incl hK botH,
    fun x => G.fixedFieldIncl_lift hK botH x (hAllFix x)⟩

end AutoGroup

/-! ## Relative field basis extraction and Artin's dimension theorem -/

section RelativeBasis

variable {K : Type*} [ExplicitField K]

/-- Matrix of `F`-linear combinations of `bs : Fin r → AlgElem E` as a `dE × (r * dF)` matrix over `K`. -/
def spanMatrix {dF dE r : Nat} {F : FinFieldExt K dF} {E : FinFieldExt K dE}
    (emb : AlgEmbedding F.toFinAlgebra E.toFinAlgebra)
    (bs : Fin r → AlgElem E.toFinAlgebra) : Rectangular K dE (r * dF) :=
  Rectangular.ofFn fun row col =>
    (emb.toFun (AlgElem.basisVec (sndIdx col)) * bs (fstIdx col)).val row

theorem spanMatrix_apply {dF dE r : Nat} {F : FinFieldExt K dF} {E : FinFieldExt K dE}
    (emb : AlgEmbedding F.toFinAlgebra E.toFinAlgebra)
    (bs : Fin r → AlgElem E.toFinAlgebra)
    (coords : Fin r → AlgElem F.toFinAlgebra) :
    Rectangular.apply (spanMatrix emb bs) (unflattenVec fun i => (coords i).val) =
      (sumFin fun i : Fin r => emb.toFun (coords i) * bs i).val := by
  apply vector_ext; intro row
  rw [Rectangular.apply_at, AlgElem.sumFin_val]
  have hExpand : ∀ i : Fin r,
      (emb.toFun (coords i) * bs i).val row =
        sumFin fun j : Fin dF =>
          (coords i).val j * (emb.toFun (AlgElem.basisVec j) * bs i).val row := by
    intro i
    have hC := AlgElem.eq_sumFin_basisVec (coords i)
    conv_lhs => rw [hC, emb.map_sumFin, ← sumFin_mul_right]
    rw [AlgElem.sumFin_val]
    apply sumFin_congr; intro j
    rw [emb.map_smul, AlgElem.smul_mul_left, AlgElem.smul_val, vecSmul_apply]
  rw [sumFin_congr hExpand]
  have hProd := sumFin_product r dF (fun col : Fin (r * dF) =>
    spanMatrix emb bs row col * (unflattenVec fun i => (coords i).val) col)
  rw [hProd]
  apply sumFin_congr; intro i
  apply sumFin_congr; intro j
  have hIdx : _root_.Fin.mkDivMod i j = pairIdx i j := by
    apply Fin.ext
    change dF * i.val + j.val = i.val * dF + j.val
    rw [Nat.mul_comm]
  rw [hIdx, spanMatrix, Rectangular.ofFn_apply, fstIdx_pairIdx, sndIdx_pairIdx,
    unflattenVec_pairIdx]; ring1

variable [DecidableEq K]

set_option genInjectivity false in
/-- An `F`-basis of `E` extracted greedily from the standard `K`-basis of `E`. -/
structure RelativeBasis {dF dE : Nat} (F : FinFieldExt K dF) (E : FinFieldExt K dE)
    (emb : AlgEmbedding F.toFinAlgebra E.toFinAlgebra) where
  /-- Degree `[E : F]`. -/
  deg : Nat
  /-- Explicit `F`-basis elements in `E`. -/
  basis : Fin deg → AlgElem E.toFinAlgebra
  /-- `F`-linear independence of `basis`. -/
  indep : ∀ cs : Fin deg → AlgElem F.toFinAlgebra,
    sumFin (fun i => emb.toFun (cs i) * basis i) = 0 → ∀ i, cs i = 0
  /-- Explicit `F`-coordinate extraction map. -/
  coords : AlgElem E.toFinAlgebra → Fin deg → AlgElem F.toFinAlgebra
  /-- Every `x ∈ E` expands in `basis` via `coords x`. -/
  span_eq : ∀ x : AlgElem E.toFinAlgebra,
    x = sumFin fun i : Fin deg => emb.toFun (coords x i) * basis i
  /-- Dimension identity `deg * dF = dE`. -/
  dim_eq : deg * dF = dE

/-- Greedy extraction of an explicit `F`-basis of `E` via `NormalForm.compute`. -/
def computeRelativeBasis {dF dE : Nat} (F : FinFieldExt K dF) (E : FinFieldExt K dE)
    (emb : AlgEmbedding F.toFinAlgebra E.toFinAlgebra) : RelativeBasis F E emb := by
  let rec go : (k : Nat) → (hk : k ≤ dE) →
      { pair : Σ (r : Nat), (Fin r → AlgElem E.toFinAlgebra) //
        (∀ cs : Fin pair.1 → AlgElem F.toFinAlgebra,
          sumFin (fun i => emb.toFun (cs i) * pair.2 i) = 0 → ∀ i, cs i = 0) ∧
        (∀ idx : Fin k, ∃ cs : Fin pair.1 → AlgElem F.toFinAlgebra,
          AlgElem.basisVec ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hk⟩ =
            sumFin fun i => emb.toFun (cs i) * pair.2 i) }
    | 0, _ => ⟨⟨0, Fin.elim0⟩, ⟨fun _ _ i => Fin.elim0 i, fun idx => Fin.elim0 idx⟩⟩
    | k + 1, hk => by
        let ⟨⟨r, bs⟩, ⟨hIndep, hSpan⟩⟩ := go k (Nat.le_of_succ_le hk)
        let M := spanMatrix emb bs
        let nf := NormalForm.compute M
        let eCur : AlgElem E.toFinAlgebra := AlgElem.basisVec ⟨k, hk⟩
        letI : DecidableEq (Vec K (dE - nf.rank)) := vecDecidableEq
        if hInSpan : nf.cokernelCoordinates eCur.val = vectorOfFn (fun _ => 0) then
          refine ⟨⟨r, bs⟩, ⟨hIndep, fun idx => ?_⟩⟩
          by_cases hLt : idx.val < k
          · exact hSpan ⟨idx.val, hLt⟩
          · have hEq : idx.val = k := by have := idx.isLt; omega0
            obtain ⟨src, hSrc⟩ := (nf.image_iff eCur.val).mpr hInSpan
            let cs : Fin r → AlgElem F.toFinAlgebra := fun i => ⟨rowSlice src i⟩
            refine ⟨cs, ?_⟩
            have hUnf : unflattenVec (fun i => (cs i).val) = src := by
              apply vector_ext; intro j
              rw [← pairIdx_fst_snd j, unflattenVec_pairIdx]
              exact rowSlice_apply src (fstIdx j) (sndIdx j)
            have hApply := spanMatrix_apply emb bs cs
            rw [hUnf, hSrc] at hApply
            have hIdxEq : (⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hk⟩ : Fin dE) = ⟨k, hk⟩ :=
              Fin.ext hEq
            rw [hIdxEq]
            exact AlgElem.ext_val hApply
        else
          let bs' : Fin (r + 1) → AlgElem E.toFinAlgebra := fun i =>
            if h : i.val < r then bs ⟨i.val, h⟩ else eCur
          have hIndep' : ∀ cs : Fin (r + 1) → AlgElem F.toFinAlgebra,
              sumFin (fun i => emb.toFun (cs i) * bs' i) = 0 → ∀ i, cs i = 0 := by
            intro cs hSum
            have hSplit : sumFin (fun i : Fin (r + 1) => emb.toFun (cs i) * bs' i) =
                sumFin (fun i : Fin r => emb.toFun (cs i.castSucc) * bs i) +
                  emb.toFun (cs (Fin.last r)) * eCur := by
              rw [sumFin_split (left := r) (right := 1)]
              apply congrArg₂ (· + ·)
              · apply sumFin_congr; intro i
                dsimp only [bs']
                have hCastLt : (Fin.castAdd 1 i).val < r := i.isLt
                rw [dite_eq_left hCastLt]
                rfl
              · rw [sumFin_succ]
                have hZero0 : sumFin (fun i : Fin 0 =>
                    emb.toFun (cs (Fin.natAdd r i.succ)) * bs' (Fin.natAdd r i.succ)) = 0 := rfl
                rw [hZero0, add_zero]
                have hLast : Fin.natAdd r (0 : Fin 1) = Fin.last r := Fin.ext (Nat.add_zero r)
                rw [hLast]
                dsimp only [bs']
                have hLastGe : ¬(Fin.last r).val < r := Nat.lt_irrefl r
                rw [dite_eq_right hLastGe]
            have hLastZero : cs (Fin.last r) = 0 := by
              by_cases hZ : cs (Fin.last r) = 0
              · exact hZ
              · exfalso
                let cLast := cs (Fin.last r)
                let coeffs : Fin r → AlgElem F.toFinAlgebra := fun i => -(cLast⁻¹ * cs i.castSucc)
                have hEqCur : eCur = sumFin fun i : Fin r => emb.toFun (coeffs i) * bs i := by
                  have h1 : emb.toFun cLast * eCur =
                      -(sumFin fun i : Fin r => emb.toFun (cs i.castSucc) * bs i) := by
                    calc
                      emb.toFun cLast * eCur =
                          (sumFin (fun i : Fin r => emb.toFun (cs i.castSucc) * bs i) +
                            emb.toFun cLast * eCur) -
                          sumFin (fun i : Fin r => emb.toFun (cs i.castSucc) * bs i) := by ring1
                      _ = 0 - sumFin (fun i : Fin r => emb.toFun (cs i.castSucc) * bs i) := by
                            rw [← hSplit, hSum]
                      _ = -(sumFin fun i : Fin r => emb.toFun (cs i.castSucc) * bs i) := by ring1
                  have h2 := congrArg (fun v => emb.toFun cLast⁻¹ * v) h1
                  rw [← mul_assoc, ← emb.map_mul, mul_comm cLast⁻¹ cLast,
                    F.mul_inv_cancel_elem cLast hZ, emb.map_one, one_mul] at h2
                  rw [h2, ← sumFin_neg, ← sumFin_mul_left]
                  apply sumFin_congr; intro i
                  dsimp only [coeffs]
                  rw [emb.map_neg, emb.map_mul]; ring1
                have hIn := (nf.image_iff eCur.val).mp
                  ⟨unflattenVec fun i => (coeffs i).val,
                    (spanMatrix_apply emb bs coeffs).trans (congrArg AlgElem.val hEqCur.symm)⟩
                exact hInSpan hIn
            rw [hLastZero, emb.map_zero, zero_mul, add_zero] at hSplit
            rw [hSplit] at hSum
            have hRest := hIndep (fun i => cs i.castSucc) hSum
            intro i
            by_cases hi : i.val < r
            · exact hRest ⟨i.val, hi⟩
            · have hEq : i = Fin.last r := Fin.ext (by change i.val = r; have := i.isLt; omega0)
              rw [hEq]; exact hLastZero
          refine ⟨⟨r + 1, bs'⟩, ⟨hIndep', fun idx => ?_⟩⟩
          by_cases hLt : idx.val < k
          · obtain ⟨cs, hcs⟩ := hSpan ⟨idx.val, hLt⟩
            refine ⟨fun i => if h : i.val < r then cs ⟨i.val, h⟩ else 0, ?_⟩
            rw [hcs, sumFin_split (left := r) (right := 1)]
            have hR : sumFin (fun i : Fin 1 =>
                emb.toFun (if h : (Fin.natAdd r i).val < r then cs ⟨(Fin.natAdd r i).val, h⟩ else 0) *
                  bs' (Fin.natAdd r i)) = 0 := by
              rw [sumFin_succ]
              have h0 : sumFin (fun j : Fin 0 =>
                  emb.toFun (if h : (Fin.natAdd r j.succ).val < r then cs ⟨(Fin.natAdd r j.succ).val, h⟩ else 0) *
                    bs' (Fin.natAdd r j.succ)) = 0 := rfl
              rw [h0, add_zero, dite_eq_right (by change ¬(r + 0 < r); omega0), emb.map_zero, zero_mul]
            rw [hR, add_zero]
            apply sumFin_congr; intro i
            dsimp only [bs']
            have hCastLt : (Fin.castAdd 1 i).val < r := i.isLt
            rw [dite_eq_left hCastLt, dite_eq_left hCastLt]
            rfl
          · have hEq : idx.val = k := by have := idx.isLt; omega0
            have hIdxEq : (⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hk⟩ : Fin dE) = ⟨k, hk⟩ :=
              Fin.ext hEq
            rw [hIdxEq]
            refine ⟨fun i => if i = Fin.last r then 1 else 0, ?_⟩
            symm
            calc
              sumFin (fun i : Fin (r + 1) =>
                  emb.toFun (if i = Fin.last r then 1 else 0) * bs' i)
                  = sumFin (fun i : Fin (r + 1) => if i = Fin.last r then eCur else 0) := by
                    apply sumFin_congr; intro i
                    by_cases hi : i = Fin.last r
                    · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, emb.map_one, one_mul]
                      dsimp only [bs']
                      have hLastGe : ¬(Fin.last r).val < r := Nat.lt_irrefl r
                      rw [dite_eq_right hLastGe]
                    · rw [ite_eq_right hi, ite_eq_right hi, emb.map_zero, zero_mul]
              _ = eCur := sumFin_ite_eq (Fin.last r) (fun _ => eCur)
  let ⟨⟨r, bs⟩, ⟨hIndep, hSpan⟩⟩ := go dE (Nat.le_refl dE)
  let M := spanMatrix emb bs
  let nf := NormalForm.compute M
  have hInj : ∀ v1 v2 : Vec K (r * dF), Rectangular.apply M v1 = Rectangular.apply M v2 → v1 = v2 := by
    intro v1 v2 hEq
    let c1 : Fin r → AlgElem F.toFinAlgebra := fun i => ⟨rowSlice v1 i⟩
    let c2 : Fin r → AlgElem F.toFinAlgebra := fun i => ⟨rowSlice v2 i⟩
    have hUnf : ∀ v : Vec K (r * dF), unflattenVec (fun i : Fin r => rowSlice v i) = v := fun v =>
      vector_ext fun idx => by rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, rowSlice_apply]
    have hDiff : sumFin (fun i : Fin r => emb.toFun (c1 i - c2 i) * bs i) = 0 := by
      have h1 := spanMatrix_apply emb bs c1
      have h2 := spanMatrix_apply emb bs c2
      rw [hUnf v1] at h1; rw [hUnf v2] at h2
      have hSumEq : sumFin (fun i : Fin r => emb.toFun (c1 i) * bs i) =
          sumFin (fun i : Fin r => emb.toFun (c2 i) * bs i) :=
        AlgElem.ext_val (h1.symm.trans (hEq.trans h2))
      calc
        sumFin (fun i : Fin r => emb.toFun (c1 i - c2 i) * bs i)
            = sumFin (fun i : Fin r => emb.toFun (c1 i) * bs i - emb.toFun (c2 i) * bs i) := by
              apply sumFin_congr; intro i; rw [emb.map_sub, sub_mul]
        _ = sumFin (fun i : Fin r => emb.toFun (c1 i) * bs i) -
              sumFin (fun i : Fin r => emb.toFun (c2 i) * bs i) := sumFin_sub _ _
        _ = 0 := by rw [hSumEq]; ring1
    have hZ := hIndep (fun i => c1 i - c2 i) hDiff
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    have hCi := hZ (fstIdx idx)
    have hEqC : c1 (fstIdx idx) = c2 (fstIdx idx) := by
      calc c1 (fstIdx idx) = (c1 (fstIdx idx) - c2 (fstIdx idx)) + c2 (fstIdx idx) := by ring1
      _ = c2 (fstIdx idx) := by rw [hCi, zero_add]
    have hAt := congrArg (fun e : AlgElem F.toFinAlgebra => e.val (sndIdx idx)) hEqC
    dsimp only [c1, c2] at hAt
    rw [rowSlice_apply, rowSlice_apply] at hAt
    exact hAt
  have hSurj : ∀ x : AlgElem E.toFinAlgebra, ∃ src : Vec K (r * dF), Rectangular.apply M src = x.val := by
    intro x
    let csFor : Fin dE → Fin r → AlgElem F.toFinAlgebra := fun idx =>
      let src := nf.imagePreimage (nf.imageCoordinates (AlgElem.basisVec (A := E.toFinAlgebra) idx).val)
      fun i => ⟨rowSlice src i⟩
    have hBasisImg : ∀ idx : Fin dE, nf.cokernelCoordinates (AlgElem.basisVec (A := E.toFinAlgebra) idx).val =
        vectorOfFn (fun _ => 0) := by
      intro idx
      obtain ⟨cs, hcs⟩ := hSpan idx
      exact (nf.image_iff _).mp ⟨unflattenVec fun i => (cs i).val,
        (spanMatrix_apply emb bs cs).trans (congrArg AlgElem.val hcs.symm)⟩
    have hBasisEq : ∀ idx : Fin dE,
        Rectangular.apply M (unflattenVec fun i => (csFor idx i).val) =
          (AlgElem.basisVec (A := E.toFinAlgebra) idx).val := by
      intro idx
      have hUnf : unflattenVec (fun i : Fin r => (csFor idx i).val) =
          nf.imagePreimage (nf.imageCoordinates (AlgElem.basisVec (A := E.toFinAlgebra) idx).val) :=
        vector_ext fun j => by rw [← pairIdx_fst_snd j, unflattenVec_pairIdx, rowSlice_apply]
      rw [hUnf, nf.matrix_imagePreimage, nf.imageVector_coordinates _ (hBasisImg idx)]
    let totalCs : Fin r → AlgElem F.toFinAlgebra := fun i =>
      sumFin fun idx : Fin dE => AlgElem.smul (x.val idx) (csFor idx i)
    refine ⟨unflattenVec fun i => (totalCs i).val, ?_⟩
    rw [spanMatrix_apply emb bs totalCs]
    apply congrArg AlgElem.val
    conv_rhs => rw [AlgElem.eq_sumFin_basisVec x]
    have hSwap : sumFin (fun i : Fin r => emb.toFun (totalCs i) * bs i) =
        sumFin (fun idx : Fin dE => AlgElem.smul (x.val idx)
          (sumFin fun i : Fin r => emb.toFun (csFor idx i) * bs i)) := by
      calc
        sumFin (fun i : Fin r => emb.toFun (totalCs i) * bs i)
            = sumFin (fun i : Fin r => sumFin fun idx : Fin dE =>
                AlgElem.smul (x.val idx) (emb.toFun (csFor idx i) * bs i)) := by
              apply sumFin_congr; intro i
              dsimp only [totalCs]
              rw [emb.map_sumFin, ← sumFin_mul_right]
              apply sumFin_congr; intro idx
              rw [emb.map_smul, AlgElem.smul_mul_left]
        _ = sumFin (fun idx : Fin dE => sumFin fun i : Fin r =>
              AlgElem.smul (x.val idx) (emb.toFun (csFor idx i) * bs i)) := sumFin_swap _
        _ = _ := sumFin_congr fun idx => (AlgElem.smul_sumFin (x.val idx) _).symm
    rw [hSwap]
    apply sumFin_congr; intro idx
    have hB : sumFin (fun i : Fin r => emb.toFun (csFor idx i) * bs i) = AlgElem.basisVec idx :=
      AlgElem.ext_val ((spanMatrix_apply emb bs (csFor idx)).symm.trans (hBasisEq idx))
    rw [hB]
  have hOneNe : (1 : K) ≠ 0 := by
    intro h0
    apply E.one_ne_zero
    have h1 := AlgElem.one_smul (1 : AlgElem E.toFinAlgebra)
    rw [h0, AlgElem.zero_smul] at h1
    exact congrArg AlgElem.val h1.symm
  have hLe1 : r * dF ≤ dE := nf.columns_le_rows_of_injective hOneNe hInj
  have hRankEq : nf.rank = dE := by
    by_cases hEq : nf.rank = dE
    · exact hEq
    · exfalso
      have hLt : nf.rank < dE := Nat.lt_of_le_of_ne nf.rank_le_rows hEq
      let idx : Fin (dE - nf.rank) := ⟨0, Nat.sub_pos_of_lt hLt⟩
      let w : Vec K dE := nf.complementVector (Purelib.LinearAlgebra.Vector.Unit.unitVector idx)
      obtain ⟨src, hSrc⟩ := hSurj ⟨w⟩
      have hCok := nf.cokernelCoordinates_matrix src
      rw [hSrc, nf.cokernelCoordinates_complementVector] at hCok
      have hAt := congrArg (fun v : Vec K (dE - nf.rank) => v idx) hCok
      rw [Purelib.LinearAlgebra.Vector.Unit.unitVector_apply, ite_eq_left rfl, vectorOfFn_apply] at hAt
      exact hOneNe hAt
  have hDimEq : r * dF = dE := Nat.le_antisymm hLe1 (hRankEq ▸ nf.rank_le_columns)
  let coordsFn : AlgElem E.toFinAlgebra → Fin r → AlgElem F.toFinAlgebra := fun x i =>
    ⟨rowSlice (nf.imagePreimage (nf.imageCoordinates x.val)) i⟩
  have hSpanAll : ∀ x : AlgElem E.toFinAlgebra,
      x = sumFin fun i : Fin r => emb.toFun (coordsFn x i) * bs i := by
    intro x
    obtain ⟨src, hSrc⟩ := hSurj x
    have hCok : nf.cokernelCoordinates x.val = vectorOfFn (fun _ => 0) :=
      (nf.image_iff x.val).mp ⟨src, hSrc⟩
    have hUnf : unflattenVec (fun i : Fin r => (coordsFn x i).val) =
        nf.imagePreimage (nf.imageCoordinates x.val) :=
      vector_ext fun j => by rw [← pairIdx_fst_snd j, unflattenVec_pairIdx, rowSlice_apply]
    have hEq := spanMatrix_apply emb bs (coordsFn x)
    rw [hUnf, nf.matrix_imagePreimage, nf.imageVector_coordinates x.val hCok] at hEq
    exact AlgElem.ext_val hEq
  exact ⟨r, bs, hIndep, coordsFn, hSpanAll, hDimEq⟩

/-- Pull back `E`'s field structure along a `RelativeBasis F E emb` to form a `FinFieldExt F.Elem r`
isomorphic (as a `K`-algebra via `restrictK`) to `E`. -/
def relativeFieldExt {dF dE : Nat} (F : FinFieldExt K dF) (E : FinFieldExt K dE)
    (emb : AlgEmbedding F.toFinAlgebra E.toFinAlgebra) (rb : RelativeBasis F E emb) :
    Σ (relE : FinFieldExt (AlgElem F.toFinAlgebra) rb.deg),
      AlgIso (restrictK relE.toFinAlgebra) E.toFinAlgebra := by
  let evalB : Vec (AlgElem F.toFinAlgebra) rb.deg → AlgElem E.toFinAlgebra :=
    fun v => sumFin fun i : Fin rb.deg => emb.toFun (v i) * rb.basis i
  let coordB : AlgElem E.toFinAlgebra → Vec (AlgElem F.toFinAlgebra) rb.deg :=
    fun x => vectorOfFn (rb.coords x)
  have hEvalCoord : ∀ x, evalB (coordB x) = x := by
    intro x
    dsimp only [evalB, coordB]
    have h := rb.span_eq x
    conv_rhs => rw [h]
    apply sumFin_congr; intro i; rw [vectorOfFn_apply]
  have hCoordEval : ∀ v, coordB (evalB v) = v := by
    intro v
    have hZero : sumFin (fun i : Fin rb.deg =>
        emb.toFun (coordB (evalB v) i - v i) * rb.basis i) = 0 := by
      calc
        sumFin (fun i : Fin rb.deg => emb.toFun (coordB (evalB v) i - v i) * rb.basis i)
            = evalB (coordB (evalB v)) - evalB v := by
              dsimp only [evalB]; rw [← sumFin_sub]
              apply sumFin_congr; intro i; rw [emb.map_sub, sub_mul]
        _ = 0 := by rw [hEvalCoord]; ring1
    have hInd := rb.indep (fun i => coordB (evalB v) i - v i) hZero
    apply vector_ext; intro i
    have hi := hInd i
    calc coordB (evalB v) i = (coordB (evalB v) i - v i) + v i := by ring1
    _ = v i := by rw [hi, zero_add]
  have hEvalAdd : ∀ u v, evalB (vecAdd u v) = evalB u + evalB v := by
    intro u v; dsimp only [evalB]; rw [← sumFin_add]
    apply sumFin_congr; intro i; rw [vecAdd_apply, emb.map_add, add_mul]
  have hEvalSmul : ∀ c u, evalB (vecSmul c u) = emb.toFun c * evalB u := by
    intro c u; dsimp only [evalB]; rw [← sumFin_mul_left]
    apply sumFin_congr; intro i; rw [vecSmul_apply, emb.map_mul, mul_assoc]
  have hEvalZero : evalB (vecZero rb.deg) = 0 := by
    dsimp only [evalB]
    calc sumFin (fun i : Fin rb.deg => emb.toFun (vecZero rb.deg i) * rb.basis i)
        = sumFin (fun _ : Fin rb.deg => (0 : AlgElem E.toFinAlgebra)) :=
          sumFin_congr fun i => by rw [vecZero_apply, emb.map_zero, zero_mul]
      _ = 0 := sumFin_zero
  have hCoordZero : coordB 0 = vecZero rb.deg := by
    rw [← hEvalZero, hCoordEval]
  have hCoordAdd : ∀ x y, coordB (x + y) = vecAdd (coordB x) (coordB y) := by
    intro x y
    rw [← hEvalCoord x, ← hEvalCoord y, ← hEvalAdd, hCoordEval, hCoordEval, hCoordEval]
  have hCoordSmul : ∀ c x, coordB (emb.toFun c * x) = vecSmul c (coordB x) := by
    intro c x
    rw [← hEvalCoord x, ← hEvalSmul, hCoordEval, hCoordEval]
  let relE : FinFieldExt (AlgElem F.toFinAlgebra) rb.deg :=
    { one := coordB 1
      mul := fun x y => coordB (evalB x * evalB y)
      mul_assoc := fun x y z => by rw [hEvalCoord, hEvalCoord, mul_assoc]
      mul_comm := fun x y => by rw [mul_comm]
      one_mul := fun x => by rw [hEvalCoord, one_mul, hCoordEval]
      mul_add_left := fun x y z => by rw [hEvalAdd, mul_add, hCoordAdd]
      mul_smul_left := fun c x y => by rw [hEvalSmul, mul_assoc, hCoordSmul]
      inv := fun x => coordB (evalB x)⁻¹
      inv_zero := by
        rw [hEvalZero]
        have hInv0 : (0 : AlgElem E.toFinAlgebra)⁻¹ = 0 := AlgElem.ext_val E.inv_zero
        rw [hInv0, hCoordZero]
      mul_inv_cancel := fun x hx => by
        have hxNe : evalB x ≠ 0 := by
          intro hZ; apply hx; rw [← hCoordEval x, hZ, hCoordZero]
        rw [hEvalCoord, E.mul_inv_cancel_elem _ hxNe]
      one_ne_zero := by
        intro hZ
        have h1 := congrArg evalB hZ
        rw [hEvalCoord, hEvalZero] at h1
        exact E.one_ne_zero (congrArg AlgElem.val h1) }
  let fwd : AlgHom (restrictK relE.toFinAlgebra) E.toFinAlgebra :=
    { toFun := fun x => evalB (restrictKUnpack x).val
      map_one := by
        change evalB (restrictKUnpack (restrictKPack (1 : AlgElem relE.toFinAlgebra))).val = 1
        rw [restrictK_unpack_pack]; exact hEvalCoord 1
      map_add := fun x y => by
        have hU : (restrictKUnpack (x + y)).val =
            vecAdd (restrictKUnpack x).val (restrictKUnpack y).val := by
          apply vector_ext; intro i
          unfold restrictKUnpack; rw [vecAdd_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
          apply AlgElem.ext; intro j
          change rowSlice (vecAdd x.val y.val) i j =
            ((⟨rowSlice x.val i⟩ : AlgElem F.toFinAlgebra) + ⟨rowSlice y.val i⟩).val j
          rw [rowSlice_apply, vecAdd_apply, AlgElem.add_val, vecAdd_apply, rowSlice_apply, rowSlice_apply]
        rw [hU, hEvalAdd]
      map_mul := fun x y => by
        have hU : (restrictKUnpack (x * y)).val =
            relE.mul (restrictKUnpack x).val (restrictKUnpack y).val := by
          apply vector_ext; intro i
          unfold restrictKUnpack
          rw [vectorOfFn_apply, AlgElem.mul_val, restrictK_mul]
          exact AlgElem.ext_val (rowSlice_unflattenVec _ i)
        rw [hU]; exact hEvalCoord _
      map_smul := fun c x => by
        have hU : (restrictKUnpack (AlgElem.smul c x)).val =
            vecSmul (AlgElem.scalar c) (restrictKUnpack x).val := by
          apply vector_ext; intro i
          unfold restrictKUnpack; rw [vecSmul_apply, vectorOfFn_apply, vectorOfFn_apply,
            AlgElem.scalar_mul_eq_smul]
          apply AlgElem.ext; intro j
          change rowSlice (vecSmul c x.val) i j = (AlgElem.smul c ⟨rowSlice x.val i⟩).val j
          rw [rowSlice_apply, vecSmul_apply, AlgElem.smul_val, vecSmul_apply, rowSlice_apply]
        rw [hU, hEvalSmul, emb.map_scalar, AlgElem.scalar_mul_eq_smul] }
  let bwd : AlgHom E.toFinAlgebra (restrictK relE.toFinAlgebra) :=
    { toFun := fun x => restrictKPack (⟨coordB x⟩ : AlgElem relE.toFinAlgebra)
      map_one := rfl
      map_add := fun x y => by
        rw [← restrictKPack_add]
        apply congrArg restrictKPack; exact AlgElem.ext_val (hCoordAdd x y)
      map_mul := fun x y => by
        rw [← restrictKPack_mul]
        apply congrArg restrictKPack
        apply AlgElem.ext_val
        change coordB (x * y) = coordB (evalB (coordB x) * evalB (coordB y))
        rw [hEvalCoord, hEvalCoord]
      map_smul := fun c x => by
        rw [← restrictKPack_smul]
        apply congrArg restrictKPack
        apply AlgElem.ext_val
        change coordB (AlgElem.smul c x) = vecSmul (AlgElem.scalar c) (coordB x)
        rw [← AlgElem.scalar_mul_eq_smul, ← emb.map_scalar, hCoordSmul] }
  refine ⟨relE, fwd, bwd, ?_, ?_⟩
  · intro x
    change restrictKPack (⟨coordB (evalB (restrictKUnpack x).val)⟩ : AlgElem relE.toFinAlgebra) = x
    rw [hCoordEval]
    exact restrictK_pack_unpack x
  · intro y
    change evalB (restrictKUnpack (restrictKPack (⟨coordB y⟩ : AlgElem relE.toFinAlgebra))).val = y
    rw [restrictK_unpack_pack]
    exact hEvalCoord y

theorem relativeFieldExt_scalar {dF dE : Nat} (F : FinFieldExt K dF) (E : FinFieldExt K dE)
    (emb : AlgEmbedding F.toFinAlgebra E.toFinAlgebra) (rb : RelativeBasis F E emb)
    (c : AlgElem F.toFinAlgebra) :
    (relativeFieldExt F E emb rb).2.toHom.toFun
      ((restrictKScalarHom (relativeFieldExt F E emb rb).1.toFinAlgebra).toFun c) =
      emb.toFun c := by
  dsimp only [relativeFieldExt, restrictKScalarHom]
  rw [restrictK_unpack_pack]
  calc
    sumFin (fun i : Fin rb.deg =>
        emb.toFun (vecSmul c (vectorOfFn (rb.coords 1)) i) * rb.basis i)
        = emb.toFun c * sumFin (fun i : Fin rb.deg => emb.toFun (rb.coords 1 i) * rb.basis i) := by
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro i
          rw [vecSmul_apply, vectorOfFn_apply, emb.map_mul, mul_assoc]
    _ = emb.toFun c * 1 := by rw [← rb.span_eq 1]
    _ = emb.toFun c := mul_one _

/-- Transport a `FinFieldExt` along a rank equality `r = p`. -/
def transportFinFieldExt {F : Type*} [ExplicitField F] {r p : Nat} (h : r = p)
    (E : FinFieldExt F r) : FinFieldExt F p := h ▸ E

/-- Transport `restrictK` isomorphism along `r = p`. -/
def transportRestrictKIso {dF r p : Nat} {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) r}
    (h : r = p) : AlgIso (restrictK (transportFinFieldExt h E).toFinAlgebra) (restrictK E.toFinAlgebra) := by
  cases h; exact AlgIso.refl _

theorem transportRestrictKIso_scalar {dF r p : Nat} {F : FinFieldExt K dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) r} (h : r = p) (c : AlgElem F.toFinAlgebra) :
    (transportRestrictKIso h).toHom.toFun ((restrictKScalarHom (transportFinFieldExt h E).toFinAlgebra).toFun c) =
      (restrictKScalarHom E.toFinAlgebra).toFun c := by
  cases h; rfl

end RelativeBasis

/-! ## Artin's dimension theorem and cyclic prime steps -/

namespace AutoGroup

variable {K : Type*} [ExplicitField K] [DecidableEq K] {N : Nat} {L : FinFieldExt K N}

/-- Enumerate the elements of subgroup `H` as an explicit injection `Fin H.card → Fin G.order`. -/
private def subgroupElems {G : FinGroup} (H : Subgroup G) :
    { f : Fin H.card → Fin G.order //
      (∀ i, H.mem (f i) = true) ∧
      (∀ i j, f i = f j → i = j) ∧
      (∀ g, H.mem g = true → ∃ i, f i = g) } := by
  let rec go : {n : Nat} → (p : Fin n → Bool) →
      { f : Fin (countFin p) → Fin n //
        (∀ i, p (f i) = true) ∧
        (∀ i j, f i = f j → i = j) ∧
        (∀ g, p g = true → ∃ i, f i = g) }
    | 0, _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun g => Fin.elim0 g⟩
    | n + 1, p => by
        let ⟨fTail, hMemT, hInjT, hSurjT⟩ := go (fun i : Fin n => p i.succ)
        cases h0 : p ⟨0, Nat.zero_lt_succ n⟩ with
        | false =>
            have hEq : countFin p = countFin (fun i : Fin n => p i.succ) := by
              change boolToNat (p ⟨0, Nat.zero_lt_succ n⟩) + countFin (fun i : Fin n => p i.succ) = _
              rw [h0]; exact Nat.zero_add _
            refine ⟨fun i => (fTail (Fin.cast hEq i)).succ, ?_, ?_, ?_⟩
            · intro i; exact hMemT _
            · intro i j hij
              have h1 := hInjT _ _ (Fin.ext (Nat.succ.inj (congrArg Fin.val hij)))
              have hVal : (Fin.cast hEq i).val = (Fin.cast hEq j).val := congrArg Fin.val h1
              exact Fin.ext hVal
            · intro g hg
              rcases g with ⟨v, hv⟩
              cases v with
              | zero => rw [h0] at hg; exact Bool.noConfusion hg
              | succ k =>
                  obtain ⟨i, hi⟩ := hSurjT ⟨k, Nat.lt_of_succ_lt_succ hv⟩ hg
                  refine ⟨Fin.cast hEq.symm i, Fin.ext ?_⟩
                  have hCast : Fin.cast hEq (Fin.cast hEq.symm i) = i := Fin.ext rfl
                  change (fTail (Fin.cast hEq (Fin.cast hEq.symm i))).val + 1 = k + 1
                  rw [hCast, hi]
        | true =>
            have hEq : countFin p = 1 + countFin (fun i : Fin n => p i.succ) := by
              change boolToNat (p ⟨0, Nat.zero_lt_succ n⟩) + countFin (fun i : Fin n => p i.succ) = _
              rw [h0]; rfl
            let f : Fin (countFin p) → Fin (n + 1) := fun i =>
              if h : i.val = 0 then ⟨0, Nat.zero_lt_succ n⟩
              else (fTail ⟨i.val - 1, by have := i.isLt; omega0⟩).succ
            refine ⟨f, ?_, ?_, ?_⟩
            · intro i; dsimp only [f]
              by_cases h : i.val = 0
              · rw [dite_eq_left h]; exact h0
              · rw [dite_eq_right h]; exact hMemT _
            · intro i j hij; dsimp only [f] at hij
              by_cases hi : i.val = 0
              · rw [dite_eq_left hi] at hij
                by_cases hj : j.val = 0
                · exact Fin.ext (hi.trans hj.symm)
                · rw [dite_eq_right hj] at hij
                  exact False.elim (Nat.noConfusion (congrArg Fin.val hij))
              · rw [dite_eq_right hi] at hij
                by_cases hj : j.val = 0
                · rw [dite_eq_left hj] at hij
                  exact False.elim (Nat.noConfusion (congrArg Fin.val hij))
                · rw [dite_eq_right hj] at hij
                  have h1 := hInjT _ _ (Fin.ext (Nat.succ.inj (congrArg Fin.val hij)))
                  have hVal := congrArg Fin.val h1
                  dsimp only at hVal
                  exact Fin.ext (by omega0)
            · intro g hg
              rcases g with ⟨v, hv⟩
              cases v with
              | zero =>
                  refine ⟨⟨0, by omega0⟩, ?_⟩
                  dsimp only [f]; rw [dite_eq_left rfl]
              | succ k =>
                  obtain ⟨i, hi⟩ := hSurjT ⟨k, Nat.lt_of_succ_lt_succ hv⟩ hg
                  refine ⟨⟨i.val + 1, by have := i.isLt; omega0⟩, ?_⟩
                  dsimp only [f]; rw [dite_eq_right (Nat.succ_ne_zero i.val)]
                  have hIdx : (⟨i.val + 1 - 1, by have := i.isLt; omega0⟩ :
                      Fin (countFin fun j : Fin n => p j.succ)) = i := Fin.ext (Nat.add_sub_cancel i.val 1)
                  change (fTail ⟨i.val + 1 - 1, _⟩).succ = ⟨k + 1, hv⟩
                  rw [hIdx, hi]; rfl
  exact go H.mem

/-- Artin's dimension theorem: `[L : Fix_L(H)] = |H|` for every subgroup `H` of `G`. -/
theorem artin_dim (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (rb : RelativeBasis (G.fixedField hK H) L (G.fixedFieldIncl hK H)) :
    rb.deg = H.card := by
  let ⟨elems, hElemMem, hElemInj, hElemSurj⟩ := subgroupElems H
  have hLe : rb.deg ≤ H.card := by
    by_cases hBound : rb.deg ≤ H.card
    · exact hBound
    · exfalso
      have hWide : H.card < rb.deg := Nat.lt_of_not_ge hBound
      let A : Rectangular (AlgElem L.toFinAlgebra) H.card rb.deg :=
        Rectangular.ofFn fun i j => (G.aut (elems i)).toFun (rb.basis j)
      have hOneNe : (1 : AlgElem L.toFinAlgebra) ≠ 0 :=
        fun h => L.one_ne_zero (congrArg AlgElem.val h)
      let w0 := NormalForm.computeWideKernel A hWide
      have hw0Ker : ∀ i : Fin H.card, sumFin (fun j : Fin rb.deg =>
          (G.aut (elems i)).toFun (rb.basis j) * w0 j) = 0 := by
        intro i
        have hAt := congrArg (fun v : Vec (AlgElem L.toFinAlgebra) H.card => v i)
          (NormalForm.matrix_computeWideKernel A hWide)
        rw [Rectangular.apply_at, vectorOfFn_apply] at hAt
        rw [← hAt]
        apply sumFin_congr; intro j; rw [Rectangular.ofFn_apply]
      have hw0Ne : w0 ≠ vectorOfFn (fun _ => 0) :=
        NormalForm.computeWideKernel_ne_zero A hWide hOneNe
      let suppSize : Vec (AlgElem L.toFinAlgebra) rb.deg → Nat := fun v =>
        countFin fun j : Fin rb.deg => !decide (v j = 0)
      have hMin : ∀ s : Nat, ∀ v : Vec (AlgElem L.toFinAlgebra) rb.deg,
          suppSize v = s → v ≠ vectorOfFn (fun _ => 0) →
          (∀ i : Fin H.card, sumFin (fun j => (G.aut (elems i)).toFun (rb.basis j) * v j) = 0) →
          False := by
        intro s
        induction s using Purelib.Data.Nat.Induction.strong with
        | step s ih =>
            intro v hs hvNe hvKer
            cases hF : findFin? (fun j : Fin rb.deg => !decide (v j = 0)) with
            | none =>
                apply hvNe; apply vector_ext; intro j
                have hNo := findFin?_eq_none hF j
                rw [vectorOfFn_apply]
                by_cases hEq : v j = 0
                · exact hEq
                · rw [decide_eq_false hEq] at hNo; exact Bool.noConfusion hNo
            | some j0 =>
                have hj0Ne : v j0 ≠ 0 := by
                  have hT := findFin?_eq_some hF
                  intro hEq; rw [decide_eq_true hEq] at hT; exact Bool.noConfusion hT
                let u : Vec (AlgElem L.toFinAlgebra) rb.deg :=
                  vectorOfFn fun j => (v j0)⁻¹ * v j
                have huJ0 : u j0 = 1 := by
                  dsimp only [u]; rw [vectorOfFn_apply, mul_comm, L.mul_inv_cancel_elem _ hj0Ne]
                have huKer : ∀ i : Fin H.card,
                    sumFin (fun j => (G.aut (elems i)).toFun (rb.basis j) * u j) = 0 := by
                  intro i
                  have h1 := congrArg (fun x => (v j0)⁻¹ * x) (hvKer i)
                  rw [mul_zero, ← sumFin_mul_left] at h1
                  rw [← h1]
                  apply sumFin_congr; intro j; dsimp only [u]; rw [vectorOfFn_apply]; ring1
                have huFixed : ∀ g : Fin G.order, H.mem g = true → ∀ j : Fin rb.deg,
                    (G.aut g).toFun (u j) = u j := by
                  intro g hg
                  let diff : Vec (AlgElem L.toFinAlgebra) rb.deg :=
                    vectorOfFn fun j => (G.aut g).toFun (u j) - u j
                  have hDiffKer : ∀ i : Fin H.card,
                      sumFin (fun j => (G.aut (elems i)).toFun (rb.basis j) * diff j) = 0 := by
                    intro i
                    obtain ⟨i', hi'⟩ := hElemSurj (G.mul (G.inv g) (elems i))
                      (H.mem_mul (H.mem_inv hg) (hElemMem i))
                    have hAp := congrArg (G.aut g).toFun (huKer i')
                    rw [(G.aut g).map_zero, (G.aut g).map_sumFin] at hAp
                    have hStep : sumFin (fun j => (G.aut (elems i)).toFun (rb.basis j) *
                        (G.aut g).toFun (u j)) = 0 := by
                      rw [← hAp]
                      apply sumFin_congr; intro j
                      rw [(G.aut g).map_mul, ← G.aut_mul, hi', ← G.mul_assoc, G.mul_inv, G.id_mul]
                    have hSub : sumFin (fun j => (G.aut (elems i)).toFun (rb.basis j) * diff j) =
                        sumFin (fun j => (G.aut (elems i)).toFun (rb.basis j) * (G.aut g).toFun (u j)) -
                          sumFin (fun j => (G.aut (elems i)).toFun (rb.basis j) * u j) := by
                      rw [← sumFin_sub]
                      apply sumFin_congr; intro j; dsimp only [diff]; rw [vectorOfFn_apply]; ring1
                    rw [hSub, hStep, huKer i]; ring1
                  let _ : DecidableEq (Vec (AlgElem L.toFinAlgebra) rb.deg) := vecDecidableEq
                  by_cases hDiffZ : diff = vectorOfFn (fun _ => 0)
                  · intro j
                    have hAt := congrArg (fun w : Vec (AlgElem L.toFinAlgebra) rb.deg => w j) hDiffZ
                    have hAt' : (G.aut g).toFun (u j) - u j = 0 :=
                      (vectorOfFn_apply (fun j => (G.aut g).toFun (u j) - u j) j).symm.trans
                        (hAt.trans (vectorOfFn_apply (fun _ => (0 : AlgElem L.toFinAlgebra)) j))
                    calc (G.aut g).toFun (u j) = ((G.aut g).toFun (u j) - u j) + u j := by ring1
                    _ = 0 + u j := by rw [hAt']
                    _ = u j := zero_add _
                  · exfalso
                    have hLt : suppSize diff < s := by
                      rw [← hs]
                      dsimp only [suppSize]
                      refine countFin_lt_of_extra ?_ j0 ?_ ?_
                      · intro j hj
                        by_cases hEq : v j = 0
                        · have huZ : u j = 0 := by dsimp only [u]; rw [vectorOfFn_apply, hEq, mul_zero]
                          have hDiffJ : diff j = 0 := by
                            dsimp only [diff]; rw [vectorOfFn_apply, huZ, (G.aut g).map_zero]; ring1
                          rw [decide_eq_true hDiffJ] at hj; exact Bool.noConfusion hj
                        · rw [decide_eq_false hEq]; rfl
                      · have hDiffJ0 : diff j0 = 0 := by
                          dsimp only [diff]; rw [vectorOfFn_apply, huJ0, (G.aut g).map_one]; ring1
                        rw [decide_eq_true hDiffJ0]; rfl
                      · rw [decide_eq_false hj0Ne]; rfl
                    exact ih (suppSize diff) hLt diff rfl hDiffZ hDiffKer
                let cs : Fin rb.deg → AlgElem (G.fixedField hK H).toFinAlgebra :=
                  fun j => G.fixedFieldLift hK H (u j)
                obtain ⟨iId, hiId⟩ := hElemSurj G.id H.mem_id
                have hLin0 : sumFin (fun j : Fin rb.deg =>
                    (G.fixedFieldIncl hK H).toFun (cs j) * rb.basis j) = 0 := by
                  have hAtId := huKer iId
                  rw [← hAtId]
                  apply sumFin_congr; intro j
                  rw [hiId, G.aut_id, G.fixedFieldIncl_lift hK H (u j) (fun g hg => huFixed g hg j),
                    mul_comm]
                have hCs0 := rb.indep cs hLin0 j0
                have hU0 := congrArg (G.fixedFieldIncl hK H).toFun hCs0
                rw [(G.fixedFieldIncl hK H).map_zero,
                  G.fixedFieldIncl_lift hK H (u j0) (fun g hg => huFixed g hg j0), huJ0] at hU0
                exact hOneNe hU0
      exact hMin (suppSize w0) w0 rfl hw0Ne hw0Ker
  have hGe : H.card ≤ rb.deg := by
    by_cases hBound : H.card ≤ rb.deg
    · exact hBound
    · exfalso
      have hWide : rb.deg < H.card := Nat.lt_of_not_ge hBound
      let B : Rectangular (AlgElem L.toFinAlgebra) rb.deg H.card :=
        Rectangular.ofFn fun i j => (G.aut (elems j)).toFun (rb.basis i)
      have hOneNe : (1 : AlgElem L.toFinAlgebra) ≠ 0 :=
        fun h => L.one_ne_zero (congrArg AlgElem.val h)
      let c := NormalForm.computeWideKernel B hWide
      have hcKer : ∀ i : Fin rb.deg,
          sumFin (fun j : Fin H.card => c j * (G.aut (elems j)).toFun (rb.basis i)) = 0 := by
        intro i
        have hAt := congrArg (fun v : Vec (AlgElem L.toFinAlgebra) rb.deg => v i)
          (NormalForm.matrix_computeWideKernel B hWide)
        rw [Rectangular.apply_at, vectorOfFn_apply] at hAt
        rw [← hAt]
        apply sumFin_congr; intro j; rw [Rectangular.ofFn_apply, mul_comm]
      have hcAll : ∀ x : AlgElem L.toFinAlgebra,
          sumFin (fun j : Fin H.card => c j * (G.aut (elems j)).toFun x) = 0 := by
        intro x
        conv_lhs => rw [rb.span_eq x]
        calc
          sumFin (fun j : Fin H.card => c j *
              (G.aut (elems j)).toFun (sumFin fun i : Fin rb.deg =>
                (G.fixedFieldIncl hK H).toFun (rb.coords x i) * rb.basis i))
              = sumFin (fun j : Fin H.card => sumFin fun i : Fin rb.deg =>
                  (G.fixedFieldIncl hK H).toFun (rb.coords x i) *
                    (c j * (G.aut (elems j)).toFun (rb.basis i))) := by
                apply sumFin_congr; intro j
                rw [(G.aut (elems j)).map_sumFin, ← sumFin_mul_left]
                apply sumFin_congr; intro i
                rw [(G.aut (elems j)).map_mul,
                  G.fixedFieldIncl_fixed hK H (rb.coords x i) (elems j) (hElemMem j)]
                ring1
          _ = sumFin (fun i : Fin rb.deg =>
                (G.fixedFieldIncl hK H).toFun (rb.coords x i) *
                  sumFin (fun j : Fin H.card => c j * (G.aut (elems j)).toFun (rb.basis i))) := by
                rw [sumFin_swap]
                apply sumFin_congr; intro i; rw [sumFin_mul_left]
          _ = sumFin (fun _ : Fin rb.deg => (0 : AlgElem L.toFinAlgebra)) :=
                sumFin_congr fun i => by rw [hcKer i, mul_zero]
          _ = 0 := sumFin_zero
      have hDist : ∀ i j : Fin H.card, i ≠ j →
          ∃ y, (G.aut (elems i)).toFun y ≠ (G.aut (elems j)).toFun y := by
        intro i j hij
        cases hFind : findFin? (fun y : Fin N =>
            !decide ((G.aut (elems i)).toFun (AlgElem.basisVec y) =
              (G.aut (elems j)).toFun (AlgElem.basisVec y))) with
        | none =>
            exfalso
            apply hij; apply hElemInj; apply G.faithful
            intro x
            rw [AlgElem.eq_sumFin_basisVec x, (G.aut (elems i)).map_sumFin, (G.aut (elems j)).map_sumFin]
            apply sumFin_congr; intro y
            have hNo := findFin?_eq_none hFind y
            have hEqY : (G.aut (elems i)).toFun (AlgElem.basisVec y) =
                (G.aut (elems j)).toFun (AlgElem.basisVec y) := by
              by_cases hEq : (G.aut (elems i)).toFun (AlgElem.basisVec y) =
                  (G.aut (elems j)).toFun (AlgElem.basisVec y)
              · exact hEq
              · rw [decide_eq_false hEq] at hNo; exact Bool.noConfusion hNo
            rw [(G.aut (elems i)).map_smul, (G.aut (elems j)).map_smul, hEqY]
        | some y =>
            refine ⟨AlgElem.basisVec y, ?_⟩
            have hT := findFin?_eq_some hFind
            intro hEq; rw [decide_eq_true hEq] at hT; exact Bool.noConfusion hT
      have hcZero := dedekind_indep (fun j => G.aut (elems j)) hDist (fun j => c j) hcAll
      apply NormalForm.computeWideKernel_ne_zero B hWide hOneNe
      apply vector_ext; intro j; rw [vectorOfFn_apply]; exact hcZero j
  exact Nat.le_antisymm hLe hGe

/-- Tower law consequence of Artin's theorem: `H.card * G.fixedDim H = N`. -/
theorem artin_card_mul_fixedDim (hK : CharZeroField K) (G : AutoGroup L) (H : Subgroup G.toFinGroup) :
    H.card * G.fixedDim H = N := by
  have hDeg := G.artin_dim hK H (computeRelativeBasis (G.fixedField hK H) L (G.fixedFieldIncl hK H))
  rw [← hDeg]
  exact (computeRelativeBasis (G.fixedField hK H) L (G.fixedFieldIncl hK H)).dim_eq

/-- Convert one prime-cyclic subgroup step `KSub ◁ HSub` into an explicit `CyclicPrimeExt`
of `Fix_L(KSub)` over `Fix_L(HSub)`, together with a `K`-algebra isomorphism to `fixedField KSub`. -/
def cyclicStepOfPrimeStep (hK : CharZeroField K) (G : AutoGroup L)
    {KSub HSub : Subgroup G.toFinGroup} (step : Subgroup.PrimeStep G.toFinGroup KSub HSub) :
    Σ (ext : CyclicPrimeExt (AlgElem (G.fixedField hK HSub).toFinAlgebra) step.p),
      { iso : AlgIso (restrictK ext.E.toFinAlgebra) (G.fixedField hK KSub).toFinAlgebra //
        ∀ c : AlgElem (G.fixedField hK HSub).toFinAlgebra,
          iso.toHom.toFun ((restrictKScalarHom ext.E.toFinAlgebra).toFun c) =
            (G.fixedFieldSubIncl hK step.normal.1).toFun c } := by
  let F := G.fixedField hK HSub
  let Esub := G.fixedField hK KSub
  let emb := G.fixedFieldSubIncl hK step.normal.1
  let rb := computeRelativeBasis F Esub emb
  have hDegEq : rb.deg = step.p := by
    have h1 := G.artin_card_mul_fixedDim hK HSub
    have h2 := G.artin_card_mul_fixedDim hK KSub
    have h3 : HSub.card = step.p * KSub.card := step.card_eq
    have h4 : rb.deg * G.fixedDim HSub = G.fixedDim KSub := rb.dim_eq
    have hEq : KSub.card * (rb.deg * G.fixedDim HSub) = KSub.card * (step.p * G.fixedDim HSub) := by
      calc
        KSub.card * (rb.deg * G.fixedDim HSub) = KSub.card * G.fixedDim KSub := by rw [h4]
        _ = N := h2
        _ = HSub.card * G.fixedDim HSub := h1.symm
        _ = (step.p * KSub.card) * G.fixedDim HSub := by rw [h3]
        _ = KSub.card * (step.p * G.fixedDim HSub) := by ring1
    have hKPos : 0 < KSub.card := KSub.card_pos
    have hDPos : 0 < G.fixedDim HSub := by
      cases hD : G.fixedDim HSub with
      | zero =>
          rw [hD, Nat.mul_zero] at h1
          have hNPos : 0 < N := by
            cases N with
            | zero =>
                exact False.elim (L.one_ne_zero (vector_ext fun i => Fin.elim0 i))
            | succ _ => exact Nat.zero_lt_succ _
          omega0
      | succ _ => exact Nat.zero_lt_succ _
    have hC1 : rb.deg * G.fixedDim HSub = step.p * G.fixedDim HSub :=
      Nat.eq_of_mul_eq_mul_left hKPos hEq
    exact Nat.eq_of_mul_eq_mul_right hDPos hC1
  let relPair := relativeFieldExt F Esub emb rb
  let relE0 := relPair.1
  let iso0 := relPair.2
  let relE : FinFieldExt (AlgElem F.toFinAlgebra) step.p := transportFinFieldExt hDegEq relE0
  let iso : AlgIso (restrictK relE.toFinAlgebra) Esub.toFinAlgebra :=
    (transportRestrictKIso hDegEq).trans iso0
  have hIsoScalar : ∀ c : AlgElem F.toFinAlgebra,
      iso.toHom.toFun ((restrictKScalarHom relE.toFinAlgebra).toFun c) = emb.toFun c := by
    intro c
    exact (congrArg iso0.toHom.toFun (transportRestrictKIso_scalar hDegEq c)).trans
      (relativeFieldExt_scalar F Esub emb rb c)
  have hGenPreservesEsub : ∀ x : AlgElem Esub.toFinAlgebra,
      ∀ k : Fin G.order, KSub.mem k = true →
        (G.aut k).toFun ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x)) =
          (G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x) := by
    intro x k hk
    have hConjK : KSub.mem (G.mul (G.inv step.gen) (G.mul k step.gen)) = true := by
      have h := step.normal.2 (G.inv step.gen) k (HSub.mem_inv step.gen_mem) hk
      rw [G.inv_inv] at h; exact h
    rw [← G.aut_mul]
    have hEqG : G.mul k step.gen = G.mul step.gen (G.mul (G.inv step.gen) (G.mul k step.gen)) := by
      rw [← G.mul_assoc, G.mul_inv, G.id_mul]
    rw [hEqG, G.aut_mul, G.fixedFieldIncl_fixed hK KSub x _ hConjK]
  let sigmaSub : AlgHom Esub.toFinAlgebra Esub.toFinAlgebra :=
    { toFun := fun x => G.fixedFieldLift hK KSub
        ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x))
      map_one := (G.fixedFieldIncl hK KSub).injective (by
        rw [G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub 1),
          (G.fixedFieldIncl hK KSub).map_one, (G.aut step.gen).map_one])
      map_add := fun x y => (G.fixedFieldIncl hK KSub).injective (by
        have hL := G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub (x + y))
        have hRx := G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub x)
        have hRy := G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub y)
        calc
          (G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
              ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun (x + y))))
              = (G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun (x + y)) := hL
          _ = (G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x) +
                (G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun y) := by
              rw [(G.fixedFieldIncl hK KSub).map_add, (G.aut step.gen).map_add]
          _ = (G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x))) +
              (G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun y))) := by
              rw [hRx, hRy]
          _ = (G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x)) +
              G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun y))) :=
              ((G.fixedFieldIncl hK KSub).map_add _ _).symm)
      map_mul := fun x y => (G.fixedFieldIncl hK KSub).injective (by
        have hL := G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub (x * y))
        have hRx := G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub x)
        have hRy := G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub y)
        calc
          (G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
              ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun (x * y))))
              = (G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun (x * y)) := hL
          _ = (G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x) *
                (G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun y) := by
              rw [(G.fixedFieldIncl hK KSub).map_mul, (G.aut step.gen).map_mul]
          _ = (G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x))) *
              (G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun y))) := by
              rw [hRx, hRy]
          _ = (G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x)) *
              G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun y))) :=
              ((G.fixedFieldIncl hK KSub).map_mul _ _).symm)
      map_smul := fun c x => (G.fixedFieldIncl hK KSub).injective (by
        have hL := G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub (AlgElem.smul c x))
        have hRx := G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub x)
        calc
          (G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
              ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun (AlgElem.smul c x))))
              = (G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun (AlgElem.smul c x)) := hL
          _ = AlgElem.smul c ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x)) := by
              rw [(G.fixedFieldIncl hK KSub).map_smul, (G.aut step.gen).map_smul]
          _ = AlgElem.smul c ((G.fixedFieldIncl hK KSub).toFun (G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x)))) := by
              rw [hRx]
          _ = (G.fixedFieldIncl hK KSub).toFun (AlgElem.smul c (G.fixedFieldLift hK KSub
                ((G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun x)))) :=
              ((G.fixedFieldIncl hK KSub).map_smul _ _).symm) }
  have hSigmaSubFixF : ∀ c : AlgElem F.toFinAlgebra, sigmaSub.toFun (emb.toFun c) = emb.toFun c := by
    intro c
    apply (G.fixedFieldIncl hK KSub).injective
    rw [G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub (emb.toFun c))]
    have hEmbL : (G.fixedFieldIncl hK KSub).toFun (emb.toFun c) =
        (G.fixedFieldIncl hK HSub).toFun c :=
      G.fixedFieldIncl_lift hK KSub _ (fun g hg =>
        G.kernelVector_fixed hK HSub c.val g (step.normal.1 g hg))
    rw [hEmbL]
    exact G.kernelVector_fixed hK HSub c.val step.gen step.gen_mem
  let rec hSigmaSubIter : (k : Nat) → (x : AlgElem Esub.toFinAlgebra) →
      (G.fixedFieldIncl hK KSub).toFun (iterateHom sigmaSub k x) =
        (G.aut (G.pow step.gen k)).toFun ((G.fixedFieldIncl hK KSub).toFun x)
    | 0, x => (G.aut_id _).symm
    | k + 1, x => by
        rw [iterateHom_succ, G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub _),
          hSigmaSubIter k x, ← G.aut_mul]
        have hPow : G.mul step.gen (G.pow step.gen k) = G.pow step.gen (k + 1) := by
          have h1 : G.mul step.gen (G.pow step.gen k) = G.pow step.gen (1 + k) := by
            rw [G.pow_add, G.pow_one]
          rw [h1, Nat.add_comm]
        rw [hPow]
  let sigmaRel : AlgHom relE.toFinAlgebra relE.toFinAlgebra :=
    { toFun := fun x => restrictKUnpack (iso.invHom.toFun (sigmaSub.toFun (iso.toHom.toFun (restrictKPack x))))
      map_one := by
        rw [restrictKPack_one, iso.toHom.map_one, sigmaSub.map_one, iso.invHom.map_one,
          ← restrictKPack_one, restrictK_unpack_pack]
      map_add := fun x y => by
        let rx := iso.invHom.toFun (sigmaSub.toFun (iso.toHom.toFun (restrictKPack x)))
        let ry := iso.invHom.toFun (sigmaSub.toFun (iso.toHom.toFun (restrictKPack y)))
        have hEq : restrictKPack (restrictKUnpack rx + restrictKUnpack ry) = rx + ry := by
          rw [restrictKPack_add, restrictK_pack_unpack, restrictK_pack_unpack]
        change restrictKUnpack (iso.invHom.toFun (sigmaSub.toFun (iso.toHom.toFun (restrictKPack (x + y))))) =
          restrictKUnpack rx + restrictKUnpack ry
        rw [restrictKPack_add, iso.toHom.map_add, sigmaSub.map_add, iso.invHom.map_add]
        change restrictKUnpack (rx + ry) = restrictKUnpack rx + restrictKUnpack ry
        rw [← hEq, restrictK_unpack_pack]
      map_mul := fun x y => by
        let rx := iso.invHom.toFun (sigmaSub.toFun (iso.toHom.toFun (restrictKPack x)))
        let ry := iso.invHom.toFun (sigmaSub.toFun (iso.toHom.toFun (restrictKPack y)))
        have hEq : restrictKPack (restrictKUnpack rx * restrictKUnpack ry) = rx * ry := by
          rw [restrictKPack_mul, restrictK_pack_unpack, restrictK_pack_unpack]
        change restrictKUnpack (iso.invHom.toFun (sigmaSub.toFun (iso.toHom.toFun (restrictKPack (x * y))))) =
          restrictKUnpack rx * restrictKUnpack ry
        rw [restrictKPack_mul, iso.toHom.map_mul, sigmaSub.map_mul, iso.invHom.map_mul]
        change restrictKUnpack (rx * ry) = restrictKUnpack rx * restrictKUnpack ry
        rw [← hEq, restrictK_unpack_pack]
      map_smul := fun c x => by
        let rx := iso.invHom.toFun (sigmaSub.toFun (iso.toHom.toFun (restrictKPack x)))
        change restrictKUnpack (iso.invHom.toFun (sigmaSub.toFun
          (iso.toHom.toFun (restrictKPack (AlgElem.smul c x))))) = AlgElem.smul c (restrictKUnpack rx)
        rw [← AlgElem.scalar_mul_eq_smul, restrictKPack_mul, iso.toHom.map_mul]
        have hScIso : iso.toHom.toFun (restrictKPack (AlgElem.scalar c)) = emb.toFun c :=
          hIsoScalar c
        rw [hScIso, sigmaSub.map_mul, hSigmaSubFixF c, iso.invHom.map_mul]
        have hScInv : iso.invHom.toFun (emb.toFun c) =
            (restrictKScalarHom relE.toFinAlgebra).toFun c := by
          rw [← hIsoScalar c, iso.left_inv]
        rw [hScInv]
        have hEq : restrictKPack (AlgElem.smul c (restrictKUnpack rx)) =
            (restrictKScalarHom relE.toFinAlgebra).toFun c * rx := by
          rw [← AlgElem.scalar_mul_eq_smul, restrictKPack_mul, restrictK_pack_unpack]; rfl
        change restrictKUnpack ((restrictKScalarHom relE.toFinAlgebra).toFun c * rx) =
          AlgElem.smul c (restrictKUnpack rx)
        rw [← hEq, restrictK_unpack_pack] }
  let rec hIterRel : (k : Nat) → (x : AlgElem relE.toFinAlgebra) →
      iso.toHom.toFun (restrictKPack (iterateHom sigmaRel k x)) =
        iterateHom sigmaSub k (iso.toHom.toFun (restrictKPack x))
    | 0, _ => rfl
    | k + 1, x => by
        rw [iterateHom_succ, iterateHom_succ]
        change iso.toHom.toFun (restrictKPack (restrictKUnpack
          (iso.invHom.toFun (sigmaSub.toFun (iso.toHom.toFun (restrictKPack (iterateHom sigmaRel k x))))))) = _
        rw [restrictK_pack_unpack, iso.right_inv, hIterRel k x]
  have hPowP : ∀ x : AlgElem relE.toFinAlgebra, iterateHom sigmaRel step.p x = x := by
    intro x
    have hEq := hIterRel step.p x
    have hFix : iterateHom sigmaSub step.p (iso.toHom.toFun (restrictKPack x)) =
        iso.toHom.toFun (restrictKPack x) := by
      apply (G.fixedFieldIncl hK KSub).injective
      rw [hSigmaSubIter step.p]
      exact G.kernelVector_fixed hK KSub _ (G.pow step.gen step.p) step.gen_pow_mem
    rw [hFix] at hEq
    have hPack := iso.toEmbedding.injective hEq
    have hU := congrArg restrictKUnpack hPack
    rw [restrictK_unpack_pack, restrictK_unpack_pack] at hU
    exact hU
  have hPowNe : ∀ k, 0 < k → k < step.p → ∃ x : AlgElem relE.toFinAlgebra, iterateHom sigmaRel k x ≠ x := by
    intro k hk1 hk2
    cases hFind : findFin? (fun i : Fin step.p =>
        !decide (iterateHom sigmaRel k (AlgElem.basisVec i) = AlgElem.basisVec i)) with
    | some i =>
        refine ⟨AlgElem.basisVec i, ?_⟩
        have hT := findFin?_eq_some hFind
        intro hEq; rw [decide_eq_true hEq] at hT; exact Bool.noConfusion hT
    | none =>
        exfalso
        have hAll : ∀ i : Fin step.p, iterateHom sigmaRel k (AlgElem.basisVec i) = AlgElem.basisVec i := by
          intro i
          have hNo := findFin?_eq_none hFind i
          by_cases hEq : iterateHom sigmaRel k (AlgElem.basisVec i) = AlgElem.basisVec i
          · exact hEq
          · rw [decide_eq_false hEq] at hNo; exact Bool.noConfusion hNo
        have hSubFix : ∀ y : AlgElem Esub.toFinAlgebra,
            (G.aut (G.pow step.gen k)).toFun ((G.fixedFieldIncl hK KSub).toFun y) =
              (G.fixedFieldIncl hK KSub).toFun y := by
          intro y
          let z := restrictKUnpack (iso.invHom.toFun y)
          have hFixZ : iterateHom sigmaRel k z = z := by
            rw [AlgElem.eq_sumFin_basisVec z, iterateHom_sumFin]
            apply sumFin_congr; intro i
            rw [iterateHom_smul_elem, hAll i]
          have hY : iterateHom sigmaSub k y = y := by
            have h1 := hIterRel k z
            rw [hFixZ] at h1
            have hz : iso.toHom.toFun (restrictKPack z) = y := by
              dsimp only [z]; rw [restrictK_pack_unpack, iso.right_inv]
            rw [hz] at h1; exact h1.symm
          rw [← hSigmaSubIter k y, hY]
        let Hgen := Subgroup.generated G.toFinGroup (fun g => KSub.mem g || decide (g = G.pow step.gen k))
        have hKLeGen : KSub.Le Hgen := fun g hg =>
          Subgroup.mem_generated_of_mem _ (by rw [hg]; rfl)
        have hGenMem : Hgen.mem (G.pow step.gen k) = true :=
          Subgroup.mem_generated_of_mem _ (by rw [decide_eq_true rfl, Bool.or_true])
        have hNotInK : KSub.mem (G.pow step.gen k) = false := by
          cases hM : KSub.mem (G.pow step.gen k) with
          | false => rfl
          | true =>
              have h1 : KSub.mem (G.mul (G.inv (G.pow step.gen k)) (G.pow step.gen k)) = true := by
                rw [G.inv_mul]; exact KSub.mem_id
              have h0 : KSub.mem (G.mul (G.inv (G.pow step.gen 0)) (G.pow step.gen k)) = true := by
                rw [G.pow_zero, G.inv_id, G.id_mul]; exact hM
              have hEq := step.coset_disjoint ⟨k, hk2⟩ ⟨0, step.pPrime.pos⟩ (G.pow step.gen k) h1 h0
              have hVal : k = 0 := congrArg Fin.val hEq
              omega0
        have hCardLt : KSub.card < Hgen.card :=
          countFin_lt_of_extra hKLeGen (G.pow step.gen k) hNotInK hGenMem
        have hEsubInFixGen : ∀ y : AlgElem Esub.toFinAlgebra,
            ∀ g, Hgen.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK KSub).toFun y) =
              (G.fixedFieldIncl hK KSub).toFun y := by
          intro y
          let stabY : Subgroup G.toFinGroup :=
            { mem := fun g => decide ((G.aut g).toFun ((G.fixedFieldIncl hK KSub).toFun y) =
                (G.fixedFieldIncl hK KSub).toFun y)
              mem_id := decide_eq_true (G.aut_id _)
              mem_mul := fun {a b} ha hb => decide_eq_true (by
                rw [G.aut_mul, of_decide_eq_true hb, of_decide_eq_true ha])
              mem_inv := fun {a} ha => decide_eq_true (by
                have hA := of_decide_eq_true ha
                have hEq := congrArg (G.aut (G.inv a)).toFun hA
                rw [← G.aut_mul, G.inv_mul, G.aut_id] at hEq
                exact hEq.symm) }
          have hLeStab : Hgen.Le stabY := by
            apply Subgroup.generated_le_of_subset _ stabY
            intro g hg
            cases hKg : KSub.mem g with
            | true => exact decide_eq_true (G.kernelVector_fixed hK KSub y.val g hKg)
            | false =>
                rw [hKg, Bool.false_or] at hg
                rw [of_decide_eq_true hg]
                exact decide_eq_true (hSubFix y)
          intro g hg
          exact of_decide_eq_true (hLeStab g hg)
        have hDimLe : G.fixedDim KSub ≤ G.fixedDim Hgen := by
          let subEmb : AlgEmbedding (G.fixedField hK KSub).toFinAlgebra (G.fixedField hK Hgen).toFinAlgebra :=
            { toFun := fun y => G.fixedFieldLift hK Hgen ((G.fixedFieldIncl hK KSub).toFun y)
              map_one := (G.fixedFieldIncl hK Hgen).injective (by
                rw [G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen 1),
                  (G.fixedFieldIncl hK KSub).map_one, (G.fixedFieldIncl hK Hgen).map_one])
              map_add := fun x y => (G.fixedFieldIncl hK Hgen).injective (by
                rw [(G.fixedFieldIncl hK Hgen).map_add,
                  G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen (x + y)),
                  G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen x),
                  G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen y),
                  (G.fixedFieldIncl hK KSub).map_add])
              map_mul := fun x y => (G.fixedFieldIncl hK Hgen).injective (by
                rw [(G.fixedFieldIncl hK Hgen).map_mul,
                  G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen (x * y)),
                  G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen x),
                  G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen y),
                  (G.fixedFieldIncl hK KSub).map_mul])
              map_smul := fun c x => (G.fixedFieldIncl hK Hgen).injective (by
                rw [(G.fixedFieldIncl hK Hgen).map_smul,
                  G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen (AlgElem.smul c x)),
                  G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen x),
                  (G.fixedFieldIncl hK KSub).map_smul])
              injective := fun {x y} h => (G.fixedFieldIncl hK KSub).injective (by
                have h2 := congrArg (G.fixedFieldIncl hK Hgen).toFun h
                rw [G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen x),
                  G.fixedFieldIncl_lift hK Hgen _ (hEsubInFixGen y)] at h2
                exact h2) }
          let rbSub := computeRelativeBasis (G.fixedField hK KSub) (G.fixedField hK Hgen) subEmb
          have hPos : 0 < rbSub.deg := by
            cases hR : rbSub.deg with
            | zero =>
                have hZ := rbSub.dim_eq; rw [hR, Nat.zero_mul] at hZ
                exact False.elim ((G.fixedField hK Hgen).one_ne_zero (vector_ext fun i => by
                  have := i.isLt; omega0))
            | succ _ => exact Nat.zero_lt_succ _
          have hMul := rbSub.dim_eq
          have h1 : 1 * G.fixedDim KSub ≤ rbSub.deg * G.fixedDim KSub :=
            Nat.mul_le_mul_right _ hPos
          omega0
        have hA1 := G.artin_card_mul_fixedDim hK KSub
        have hA2 := G.artin_card_mul_fixedDim hK Hgen
        have hDPos : 0 < G.fixedDim KSub := by
          cases hD : G.fixedDim KSub with
          | zero =>
              rw [hD, Nat.mul_zero] at hA1
              exact False.elim (L.one_ne_zero (vector_ext fun i => by have := i.isLt; omega0))
          | succ _ => exact Nat.zero_lt_succ _
        have hLtN : KSub.card * G.fixedDim KSub < Hgen.card * G.fixedDim Hgen := by
          have h1 : KSub.card * G.fixedDim KSub < Hgen.card * G.fixedDim KSub :=
            Nat.mul_lt_mul_of_pos_right hCardLt hDPos
          have h2 : Hgen.card * G.fixedDim KSub ≤ Hgen.card * G.fixedDim Hgen :=
            Nat.mul_le_mul_left Hgen.card hDimLe
          omega0
        omega0
  have hFixScalar : ∀ x : AlgElem relE.toFinAlgebra, sigmaRel.toFun x = x →
      ∃ c : AlgElem F.toFinAlgebra, x = AlgElem.scalar c := by
    intro x hx
    let y := iso.toHom.toFun (restrictKPack x)
    have hSigY : sigmaSub.toFun y = y := by
      have h1 := hIterRel 1 x
      rw [iterateHom_succ, iterateHom_zero, iterateHom_succ, iterateHom_zero, hx] at h1
      exact h1.symm
    have hGenY : (G.aut step.gen).toFun ((G.fixedFieldIncl hK KSub).toFun y) =
        (G.fixedFieldIncl hK KSub).toFun y := by
      have h1 := congrArg (G.fixedFieldIncl hK KSub).toFun hSigY
      rw [G.fixedFieldIncl_lift hK KSub _ (hGenPreservesEsub y)] at h1
      exact h1
    have hPowY : ∀ j : Nat, (G.aut (G.pow step.gen j)).toFun ((G.fixedFieldIncl hK KSub).toFun y) =
        (G.fixedFieldIncl hK KSub).toFun y := by
      intro j
      induction j with
      | zero => exact G.aut_id _
      | succ j ih => rw [FinGroup.pow_succ, G.aut_mul, hGenY, ih]
    have hHFix : ∀ h : Fin G.order, HSub.mem h = true →
        (G.aut h).toFun ((G.fixedFieldIncl hK KSub).toFun y) =
          (G.fixedFieldIncl hK KSub).toFun y := by
      intro h hh
      obtain ⟨j, hj⟩ := (step.coset_decomp h).mp hh
      have hEq : h = G.mul (G.pow step.gen j.val) (G.mul (G.inv (G.pow step.gen j.val)) h) := by
        rw [← G.mul_assoc, G.mul_inv, G.id_mul]
      rw [hEq, G.aut_mul, G.fixedFieldIncl_fixed hK KSub y _ hj, hPowY j.val]
    let c : AlgElem F.toFinAlgebra := G.fixedFieldLift hK HSub ((G.fixedFieldIncl hK KSub).toFun y)
    refine ⟨c, ?_⟩
    have hEmbC : emb.toFun c = y := by
      apply (G.fixedFieldIncl hK KSub).injective
      calc
        (G.fixedFieldIncl hK KSub).toFun (emb.toFun c)
            = (G.fixedFieldIncl hK HSub).toFun c :=
              G.fixedFieldIncl_lift hK KSub _ (fun g hg =>
                G.fixedFieldIncl_fixed hK HSub c g (step.normal.1 g hg))
        _ = (G.fixedFieldIncl hK KSub).toFun y :=
              G.fixedFieldIncl_lift hK HSub _ hHFix
    have hPack : restrictKPack x = (restrictKScalarHom relE.toFinAlgebra).toFun c := by
      apply iso.toEmbedding.injective
      change iso.toHom.toFun (restrictKPack x) = iso.toHom.toFun ((restrictKScalarHom relE.toFinAlgebra).toFun c)
      rw [hIsoScalar c, hEmbC]
    have hU := congrArg restrictKUnpack hPack
    rw [restrictK_unpack_pack] at hU
    change x = restrictKUnpack (restrictKPack (AlgElem.scalar c)) at hU
    rw [restrictK_unpack_pack] at hU
    exact hU
  exact ⟨⟨step.pPrime, relE, sigmaRel, hPowP, hPowNe, hFixScalar⟩, ⟨iso, hIsoScalar⟩⟩

end AutoGroup

end Purelib.Algebra.Galois

end
