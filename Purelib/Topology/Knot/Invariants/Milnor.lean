module

public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Truncated Magnus expansion and Milnor higher-order linking invariants

Implements the truncated degree-`≤ 3` Magnus group `{1 + u | deg u ≥ 1} ⊂ ℤ⟨⟨X_0, ..., X_{n-1}⟩⟩ / (deg ≥ 4)`
(`MagnusUnit n`) with exact closed-form multiplication and inversion, proved associative unital
group axioms under pointwise equality `MagnusUnit.Eq`, materialized table caching (`materialize`,
`materialize_eq`), the Artin braid group automorphism `magnusBraid : Word n → MagnusState n`,
and full zero-axiom Artin invariance `magnusBraid_artin`.

Extracts Milnor's pairwise linking numbers `milnorPair w i j` and triple linking numbers
`milnorTriple w i j k` (both proved Artin-invariant), together with executable strand deletion
`deleteStrand` for certifying the Brunnian property of links such as the Borromean rings.
-/

namespace Purelib.Topology.Knot.Invariants.Milnor

open Purelib.Data.Fin.Bijection
open Purelib.Data.Int
open Purelib.Data.List
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin

public section

/-! ## Local zero-axiom integer ring helpers -/

private theorem int_mul_zero (a : Int) : a * 0 = 0 := by
  rw [Arithmetic.mul_comm, Arithmetic.zero_mul]

/-! ## Degree-`≤ 3` truncated Magnus unit group -/

set_option genInjectivity false in
/-- Unit-constant element `1 + d1 + d2 + d3` of the truncated Magnus algebra
`ℤ⟨⟨X_0, ..., X_{n-1}⟩⟩ / (deg ≥ 4)`. -/
structure MagnusUnit (n : Nat) where
  /-- Degree-1 coefficient of `X_i`. -/
  d1 : Fin n → Int
  /-- Degree-2 coefficient of `X_i X_j`. -/
  d2 : Fin n → Fin n → Int
  /-- Degree-3 coefficient of `X_i X_j X_k`. -/
  d3 : Fin n → Fin n → Fin n → Int

/-- Pointwise equality of two truncated Magnus units (avoiding `funext`). -/
@[expose] def MagnusUnit.Eq {n : Nat} (x y : MagnusUnit n) : Prop :=
  (∀ i, x.d1 i = y.d1 i) ∧
  (∀ i j, x.d2 i j = y.d2 i j) ∧
  (∀ i j k, x.d3 i j k = y.d3 i j k)

/-- Reflexivity of `MagnusUnit.Eq`. -/
theorem MagnusUnit.Eq.refl {n : Nat} (x : MagnusUnit n) : MagnusUnit.Eq x x :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Symmetry of `MagnusUnit.Eq`. -/
theorem MagnusUnit.Eq.symm {n : Nat} {x y : MagnusUnit n} (h : MagnusUnit.Eq x y) :
    MagnusUnit.Eq y x :=
  ⟨fun i => (h.1 i).symm, fun i j => (h.2.1 i j).symm, fun i j k => (h.2.2 i j k).symm⟩

/-- Transitivity of `MagnusUnit.Eq`. -/
theorem MagnusUnit.Eq.trans {n : Nat} {x y z : MagnusUnit n}
    (h1 : MagnusUnit.Eq x y) (h2 : MagnusUnit.Eq y z) : MagnusUnit.Eq x z :=
  ⟨fun i => (h1.1 i).trans (h2.1 i),
   fun i j => (h1.2.1 i j).trans (h2.2.1 i j),
   fun i j k => (h1.2.2 i j k).trans (h2.2.2 i j k)⟩

/-- Identity element `1` of the truncated Magnus group. -/
@[expose] def MagnusUnit.one (n : Nat) : MagnusUnit n where
  d1 := fun _ => 0
  d2 := fun _ _ => 0
  d3 := fun _ _ _ => 0

/-- Free-group generator `x_g = 1 + X_g`. -/
@[expose] def MagnusUnit.gen {n : Nat} (g : Fin n) : MagnusUnit n where
  d1 := fun i => if i = g then 1 else 0
  d2 := fun _ _ => 0
  d3 := fun _ _ _ => 0

/-- Multiplication in `ℤ⟨⟨X_0, ..., X_{n-1}⟩⟩ / (deg ≥ 4)`. -/
@[expose] def MagnusUnit.mul {n : Nat} (x y : MagnusUnit n) : MagnusUnit n where
  d1 := fun i => x.d1 i + y.d1 i
  d2 := fun i j => x.d2 i j + x.d1 i * y.d1 j + y.d2 i j
  d3 := fun i j k => x.d3 i j k + x.d2 i j * y.d1 k + x.d1 i * y.d2 j k + y.d3 i j k

/-- Exact two-sided inverse `(1 + u)⁻¹ = 1 - u + u² - u³` in `ℤ⟨⟨X_0, ..., X_{n-1}⟩⟩ / (deg ≥ 4)`. -/
@[expose] def MagnusUnit.inv {n : Nat} (x : MagnusUnit n) : MagnusUnit n where
  d1 := fun i => -x.d1 i
  d2 := fun i j => -x.d2 i j + x.d1 i * x.d1 j
  d3 := fun i j k =>
    -x.d3 i j k + x.d2 i j * x.d1 k + x.d1 i * x.d2 j k - x.d1 i * x.d1 j * x.d1 k

/-- Defaulting list lookup `getListD xs idx fallback`, exposed for kernel reduction. -/
@[expose] def getListD {α : Type} : List α → Nat → α → α
  | [], _, fb => fb
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, fb => getListD xs k fb

private theorem getListD_ofFn {α : Type} {size : Nat} (f : Fin size → α)
    (index : Fin size) (fb : α) :
    getListD (List.ofFn f) index.val fb = f index := by
  induction size with
  | zero => exact Fin.elim0 index
  | succ size ih =>
      rw [OfFn.Basic.ofFn_succ]
      cases index with
      | mk v hv =>
          cases v with
          | zero => rfl
          | succ v' => exact ih (fun x => f x.succ) ⟨v', Nat.lt_of_succ_lt_succ hv⟩

/-- Materialize all `n + n² + n³` coefficients of `u` into finite lists so repeated braid
composition runs in linear time without closure nesting. -/
@[expose] def MagnusUnit.materialize {n : Nat} (u : MagnusUnit n) : MagnusUnit n :=
  let t1 : List Int := List.ofFn u.d1
  let t2 : List (List Int) := List.ofFn (fun i => List.ofFn (fun j => u.d2 i j))
  let t3 : List (List (List Int)) :=
    List.ofFn (fun i => List.ofFn (fun j => List.ofFn (fun k => u.d3 i j k)))
  { d1 := fun i => getListD t1 i.val 0
    d2 := fun i j => getListD (getListD t2 i.val []) j.val 0
    d3 := fun i j k => getListD (getListD (getListD t3 i.val []) j.val []) k.val 0 }

/-- `MagnusUnit.materialize` preserves every coefficient identically. -/
theorem MagnusUnit.materialize_eq {n : Nat} (u : MagnusUnit n) :
    MagnusUnit.Eq (MagnusUnit.materialize u) u := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact getListD_ofFn u.d1 i 0
  · intro i j
    change getListD (getListD (List.ofFn (fun a => List.ofFn (fun b => u.d2 a b))) i.val [])
      j.val 0 = u.d2 i j
    rw [getListD_ofFn, getListD_ofFn]
  · intro i j k
    change getListD (getListD (getListD
      (List.ofFn (fun a => List.ofFn (fun b => List.ofFn (fun c => u.d3 a b c))))
      i.val []) j.val []) k.val 0 = u.d3 i j k
    rw [getListD_ofFn, getListD_ofFn, getListD_ofFn]

/-- Congruence of `MagnusUnit.mul` with respect to pointwise equality. -/
theorem MagnusUnit.mul_congr {n : Nat} {x₁ x₂ y₁ y₂ : MagnusUnit n}
    (hx : MagnusUnit.Eq x₁ x₂) (hy : MagnusUnit.Eq y₁ y₂) :
    MagnusUnit.Eq (MagnusUnit.mul x₁ y₁) (MagnusUnit.mul x₂ y₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; change x₁.d1 i + y₁.d1 i = x₂.d1 i + y₂.d1 i; rw [hx.1, hy.1]
  · intro i j
    change x₁.d2 i j + x₁.d1 i * y₁.d1 j + y₁.d2 i j =
      x₂.d2 i j + x₂.d1 i * y₂.d1 j + y₂.d2 i j
    rw [hx.2.1, hx.1, hy.1, hy.2.1]
  · intro i j k
    change x₁.d3 i j k + x₁.d2 i j * y₁.d1 k + x₁.d1 i * y₁.d2 j k + y₁.d3 i j k =
      x₂.d3 i j k + x₂.d2 i j * y₂.d1 k + x₂.d1 i * y₂.d2 j k + y₂.d3 i j k
    rw [hx.2.2, hx.2.1, hy.1, hx.1, hy.2.1, hy.2.2]

/-- Congruence of `MagnusUnit.inv` with respect to pointwise equality. -/
theorem MagnusUnit.inv_congr {n : Nat} {x y : MagnusUnit n} (h : MagnusUnit.Eq x y) :
    MagnusUnit.Eq (MagnusUnit.inv x) (MagnusUnit.inv y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; change -x.d1 i = -y.d1 i; rw [h.1]
  · intro i j
    change -x.d2 i j + x.d1 i * x.d1 j = -y.d2 i j + y.d1 i * y.d1 j
    rw [h.2.1, h.1, h.1]
  · intro i j k
    change -x.d3 i j k + x.d2 i j * x.d1 k + x.d1 i * x.d2 j k - x.d1 i * x.d1 j * x.d1 k =
      -y.d3 i j k + y.d2 i j * y.d1 k + y.d1 i * y.d2 j k - y.d1 i * y.d1 j * y.d1 k
    rw [h.2.2, h.2.1, h.1, h.1, h.2.1, h.1]

/-- Associativity of `MagnusUnit.mul`. -/
theorem MagnusUnit.mul_assoc {n : Nat} (x y z : MagnusUnit n) :
    MagnusUnit.Eq (MagnusUnit.mul (MagnusUnit.mul x y) z)
      (MagnusUnit.mul x (MagnusUnit.mul y z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change (x.d1 i + y.d1 i) + z.d1 i = x.d1 i + (y.d1 i + z.d1 i)
    omega0
  · intro i j
    change (x.d2 i j + x.d1 i * y.d1 j + y.d2 i j) + (x.d1 i + y.d1 i) * z.d1 j + z.d2 i j =
      x.d2 i j + x.d1 i * (y.d1 j + z.d1 j) + (y.d2 i j + y.d1 i * z.d1 j + z.d2 i j)
    rw [Arithmetic.add_mul, Arithmetic.mul_add]
    omega0
  · intro i j k
    change (x.d3 i j k + x.d2 i j * y.d1 k + x.d1 i * y.d2 j k + y.d3 i j k) +
        (x.d2 i j + x.d1 i * y.d1 j + y.d2 i j) * z.d1 k +
        (x.d1 i + y.d1 i) * z.d2 j k + z.d3 i j k =
      x.d3 i j k + x.d2 i j * (y.d1 k + z.d1 k) +
        x.d1 i * (y.d2 j k + y.d1 j * z.d1 k + z.d2 j k) +
        (y.d3 i j k + y.d2 i j * z.d1 k + y.d1 i * z.d2 j k + z.d3 i j k)
    rw [Arithmetic.add_mul, Arithmetic.add_mul, Arithmetic.add_mul,
        Arithmetic.mul_add, Arithmetic.mul_add, Arithmetic.mul_add, Arithmetic.mul_assoc]
    omega0

/-- Left identity `1 * x ≈ x`. -/
theorem MagnusUnit.one_mul {n : Nat} (x : MagnusUnit n) :
    MagnusUnit.Eq (MagnusUnit.mul (MagnusUnit.one n) x) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; change 0 + x.d1 i = x.d1 i; omega0
  · intro i j; change 0 + 0 * x.d1 j + x.d2 i j = x.d2 i j; rw [Arithmetic.zero_mul]; omega0
  · intro i j k
    change 0 + 0 * x.d1 k + 0 * x.d2 j k + x.d3 i j k = x.d3 i j k
    rw [Arithmetic.zero_mul, Arithmetic.zero_mul]; omega0

/-- Right identity `x * 1 ≈ x`. -/
theorem MagnusUnit.mul_one {n : Nat} (x : MagnusUnit n) :
    MagnusUnit.Eq (MagnusUnit.mul x (MagnusUnit.one n)) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; change x.d1 i + 0 = x.d1 i; omega0
  · intro i j; change x.d2 i j + x.d1 i * 0 + 0 = x.d2 i j; rw [int_mul_zero]; omega0
  · intro i j k
    change x.d3 i j k + x.d2 i j * 0 + x.d1 i * 0 + 0 = x.d3 i j k
    rw [int_mul_zero, int_mul_zero]; omega0

/-- Right inverse `x * x⁻¹ ≈ 1`. -/
theorem MagnusUnit.mul_inv_cancel {n : Nat} (x : MagnusUnit n) :
    MagnusUnit.Eq (MagnusUnit.mul x (MagnusUnit.inv x)) (MagnusUnit.one n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; change x.d1 i + -x.d1 i = 0; omega0
  · intro i j
    change x.d2 i j + x.d1 i * (-x.d1 j) + (-x.d2 i j + x.d1 i * x.d1 j) = 0
    rw [Arithmetic.mul_neg]; omega0
  · intro i j k
    change x.d3 i j k + x.d2 i j * (-x.d1 k) +
        x.d1 i * (-x.d2 j k + x.d1 j * x.d1 k) +
        (-x.d3 i j k + x.d2 i j * x.d1 k + x.d1 i * x.d2 j k - x.d1 i * x.d1 j * x.d1 k) = 0
    rw [Arithmetic.mul_neg, Arithmetic.mul_add, Arithmetic.mul_neg, Arithmetic.mul_assoc]
    omega0

/-- Left inverse `x⁻¹ * x ≈ 1`. -/
theorem MagnusUnit.inv_mul_cancel {n : Nat} (x : MagnusUnit n) :
    MagnusUnit.Eq (MagnusUnit.mul (MagnusUnit.inv x) x) (MagnusUnit.one n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; change -x.d1 i + x.d1 i = 0; omega0
  · intro i j
    change (-x.d2 i j + x.d1 i * x.d1 j) + (-x.d1 i) * x.d1 j + x.d2 i j = 0
    rw [Arithmetic.neg_mul]; omega0
  · intro i j k
    change (-x.d3 i j k + x.d2 i j * x.d1 k + x.d1 i * x.d2 j k - x.d1 i * x.d1 j * x.d1 k) +
        (-x.d2 i j + x.d1 i * x.d1 j) * x.d1 k + (-x.d1 i) * x.d2 j k + x.d3 i j k = 0
    rw [Arithmetic.add_mul, Arithmetic.neg_mul, Arithmetic.neg_mul]
    omega0

/-- Group-level conjugation simplification: `a⁻¹ * ((a * b) * a⁻¹) * a ≈ b`. -/
private theorem conj_cancel_pos {n : Nat} (a b : MagnusUnit n) :
    MagnusUnit.Eq
      (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv a)
        (MagnusUnit.mul (MagnusUnit.mul a b) (MagnusUnit.inv a))) a) b := by
  have h1 := MagnusUnit.mul_assoc (MagnusUnit.inv a) (MagnusUnit.mul a b) (MagnusUnit.inv a)
  have h2 := MagnusUnit.mul_assoc (MagnusUnit.inv a) a b
  have h3 := MagnusUnit.mul_congr (MagnusUnit.inv_mul_cancel a) (MagnusUnit.Eq.refl b)
  have h4 := MagnusUnit.one_mul b
  have hInner : MagnusUnit.Eq
      (MagnusUnit.mul (MagnusUnit.inv a) (MagnusUnit.mul (MagnusUnit.mul a b) (MagnusUnit.inv a)))
      (MagnusUnit.mul b (MagnusUnit.inv a)) :=
    (h1.symm.trans (MagnusUnit.mul_congr (h2.symm.trans (h3.trans h4))
      (MagnusUnit.Eq.refl (MagnusUnit.inv a))))
  have h5 := MagnusUnit.mul_congr hInner (MagnusUnit.Eq.refl a)
  have h6 := MagnusUnit.mul_assoc b (MagnusUnit.inv a) a
  have h7 := MagnusUnit.mul_congr (MagnusUnit.Eq.refl b) (MagnusUnit.inv_mul_cancel a)
  have h8 := MagnusUnit.mul_one b
  exact h5.trans (h6.trans (h7.trans h8))

/-- Group-level reverse conjugation simplification: `(b * ((b⁻¹ * a) * b)) * b⁻¹ ≈ a`. -/
private theorem conj_cancel_neg {n : Nat} (a b : MagnusUnit n) :
    MagnusUnit.Eq
      (MagnusUnit.mul (MagnusUnit.mul b
        (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv b) a) b)) (MagnusUnit.inv b)) a := by
  have h1 := MagnusUnit.mul_assoc b (MagnusUnit.mul (MagnusUnit.inv b) a) b
  have h2 := MagnusUnit.mul_assoc b (MagnusUnit.inv b) a
  have h3 := MagnusUnit.mul_congr (MagnusUnit.mul_inv_cancel b) (MagnusUnit.Eq.refl a)
  have h4 := MagnusUnit.one_mul a
  have hInner : MagnusUnit.Eq
      (MagnusUnit.mul b (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv b) a) b))
      (MagnusUnit.mul a b) :=
    h1.symm.trans (MagnusUnit.mul_congr (h2.symm.trans (h3.trans h4)) (MagnusUnit.Eq.refl b))
  have h5 := MagnusUnit.mul_congr hInner (MagnusUnit.Eq.refl (MagnusUnit.inv b))
  have h6 := MagnusUnit.mul_assoc a b (MagnusUnit.inv b)
  have h7 := MagnusUnit.mul_congr (MagnusUnit.Eq.refl a) (MagnusUnit.mul_inv_cancel b)
  have h8 := MagnusUnit.mul_one a
  exact h5.trans (h6.trans (h7.trans h8))

/-- Inverse of a product `(x * y)⁻¹ ≈ y⁻¹ * x⁻¹`. -/
private theorem inv_mul {n : Nat} (x y : MagnusUnit n) :
    MagnusUnit.Eq (MagnusUnit.inv (MagnusUnit.mul x y))
      (MagnusUnit.mul (MagnusUnit.inv y) (MagnusUnit.inv x)) := by
  have hProd : MagnusUnit.Eq
      (MagnusUnit.mul (MagnusUnit.mul x y) (MagnusUnit.mul (MagnusUnit.inv y) (MagnusUnit.inv x)))
      (MagnusUnit.one n) := by
    have h1 := MagnusUnit.mul_assoc x y (MagnusUnit.mul (MagnusUnit.inv y) (MagnusUnit.inv x))
    have h2 := MagnusUnit.mul_assoc y (MagnusUnit.inv y) (MagnusUnit.inv x)
    have h3 := MagnusUnit.mul_congr (MagnusUnit.mul_inv_cancel y)
      (MagnusUnit.Eq.refl (MagnusUnit.inv x))
    have h4 := MagnusUnit.one_mul (MagnusUnit.inv x)
    have h5 := MagnusUnit.mul_congr (MagnusUnit.Eq.refl x) (h2.symm.trans (h3.trans h4))
    exact h1.trans (h5.trans (MagnusUnit.mul_inv_cancel x))
  have hL := MagnusUnit.mul_congr
    (MagnusUnit.Eq.refl (MagnusUnit.inv (MagnusUnit.mul x y))) hProd
  have hA := MagnusUnit.mul_assoc (MagnusUnit.inv (MagnusUnit.mul x y))
    (MagnusUnit.mul x y) (MagnusUnit.mul (MagnusUnit.inv y) (MagnusUnit.inv x))
  have hC := MagnusUnit.mul_congr (MagnusUnit.inv_mul_cancel (MagnusUnit.mul x y))
    (MagnusUnit.Eq.refl (MagnusUnit.mul (MagnusUnit.inv y) (MagnusUnit.inv x)))
  have hO1 := MagnusUnit.one_mul (MagnusUnit.mul (MagnusUnit.inv y) (MagnusUnit.inv x))
  have hO2 := MagnusUnit.mul_one (MagnusUnit.inv (MagnusUnit.mul x y))
  exact hO2.symm.trans (hL.symm.trans (hA.symm.trans (hC.trans hO1)))

/-- Double inverse `(x⁻¹)⁻¹ ≈ x`. -/
private theorem inv_inv {n : Nat} (x : MagnusUnit n) :
    MagnusUnit.Eq (MagnusUnit.inv (MagnusUnit.inv x)) x := by
  have hL := MagnusUnit.mul_congr
    (MagnusUnit.Eq.refl (MagnusUnit.inv (MagnusUnit.inv x))) (MagnusUnit.inv_mul_cancel x)
  have hA := MagnusUnit.mul_assoc (MagnusUnit.inv (MagnusUnit.inv x)) (MagnusUnit.inv x) x
  have hC := MagnusUnit.mul_congr (MagnusUnit.inv_mul_cancel (MagnusUnit.inv x))
    (MagnusUnit.Eq.refl x)
  have hO1 := MagnusUnit.one_mul x
  have hO2 := MagnusUnit.mul_one (MagnusUnit.inv (MagnusUnit.inv x))
  exact hO2.symm.trans (hL.symm.trans (hA.symm.trans (hC.trans hO1)))

/-- Key Artin braid group identity for positive crossings:
`((a b a⁻¹) (a c a⁻¹)) (a b a⁻¹)⁻¹ ≈ (a (b c b⁻¹)) a⁻¹`. -/
private theorem braid_conj_pos {n : Nat} (a b c : MagnusUnit n) :
    MagnusUnit.Eq
      (MagnusUnit.mul
        (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.mul a b) (MagnusUnit.inv a))
          (MagnusUnit.mul (MagnusUnit.mul a c) (MagnusUnit.inv a)))
        (MagnusUnit.inv (MagnusUnit.mul (MagnusUnit.mul a b) (MagnusUnit.inv a))))
      (MagnusUnit.mul (MagnusUnit.mul a (MagnusUnit.mul (MagnusUnit.mul b c) (MagnusUnit.inv b)))
        (MagnusUnit.inv a)) := by
  -- Step 1: (a b a⁻¹)(a c a⁻¹) ≈ (a (b c)) a⁻¹
  have hPair : MagnusUnit.Eq
      (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.mul a b) (MagnusUnit.inv a))
        (MagnusUnit.mul (MagnusUnit.mul a c) (MagnusUnit.inv a)))
      (MagnusUnit.mul (MagnusUnit.mul a (MagnusUnit.mul b c)) (MagnusUnit.inv a)) := by
    have h1 := MagnusUnit.mul_assoc (MagnusUnit.mul a b) (MagnusUnit.inv a)
      (MagnusUnit.mul (MagnusUnit.mul a c) (MagnusUnit.inv a))
    have h2 := MagnusUnit.mul_assoc (MagnusUnit.inv a) (MagnusUnit.mul a c) (MagnusUnit.inv a)
    have h3 := MagnusUnit.mul_assoc (MagnusUnit.inv a) a c
    have h4 := MagnusUnit.mul_congr (MagnusUnit.inv_mul_cancel a) (MagnusUnit.Eq.refl c)
    have hMid : MagnusUnit.Eq
        (MagnusUnit.mul (MagnusUnit.inv a) (MagnusUnit.mul (MagnusUnit.mul a c) (MagnusUnit.inv a)))
        (MagnusUnit.mul c (MagnusUnit.inv a)) :=
      h2.symm.trans (MagnusUnit.mul_congr (h3.symm.trans (h4.trans (MagnusUnit.one_mul c)))
        (MagnusUnit.Eq.refl (MagnusUnit.inv a)))
    have h5 := h1.trans (MagnusUnit.mul_congr (MagnusUnit.Eq.refl (MagnusUnit.mul a b)) hMid)
    have h6 := (MagnusUnit.mul_assoc (MagnusUnit.mul a b) c (MagnusUnit.inv a)).symm
    have h7 := MagnusUnit.mul_congr (MagnusUnit.mul_assoc a b c)
      (MagnusUnit.Eq.refl (MagnusUnit.inv a))
    exact h5.trans (h6.trans h7)
  -- Step 2: (a b a⁻¹)⁻¹ ≈ (a b⁻¹) a⁻¹
  have hInv : MagnusUnit.Eq
      (MagnusUnit.inv (MagnusUnit.mul (MagnusUnit.mul a b) (MagnusUnit.inv a)))
      (MagnusUnit.mul (MagnusUnit.mul a (MagnusUnit.inv b)) (MagnusUnit.inv a)) := by
    have h1 := inv_mul (MagnusUnit.mul a b) (MagnusUnit.inv a)
    have h2 := MagnusUnit.mul_congr (inv_inv a) (inv_mul a b)
    have h3 := (MagnusUnit.mul_assoc a (MagnusUnit.inv b) (MagnusUnit.inv a)).symm
    exact h1.trans (h2.trans h3)
  -- Step 3: ((a (b c)) a⁻¹) ((a b⁻¹) a⁻¹) ≈ (a ((b c) b⁻¹)) a⁻¹
  have hComb := MagnusUnit.mul_congr hPair hInv
  have h1 := MagnusUnit.mul_assoc (MagnusUnit.mul a (MagnusUnit.mul b c)) (MagnusUnit.inv a)
    (MagnusUnit.mul (MagnusUnit.mul a (MagnusUnit.inv b)) (MagnusUnit.inv a))
  have h2 := MagnusUnit.mul_assoc (MagnusUnit.inv a)
    (MagnusUnit.mul a (MagnusUnit.inv b)) (MagnusUnit.inv a)
  have h3 := MagnusUnit.mul_assoc (MagnusUnit.inv a) a (MagnusUnit.inv b)
  have h4 := MagnusUnit.mul_congr (MagnusUnit.inv_mul_cancel a)
    (MagnusUnit.Eq.refl (MagnusUnit.inv b))
  have hMid : MagnusUnit.Eq
      (MagnusUnit.mul (MagnusUnit.inv a)
        (MagnusUnit.mul (MagnusUnit.mul a (MagnusUnit.inv b)) (MagnusUnit.inv a)))
      (MagnusUnit.mul (MagnusUnit.inv b) (MagnusUnit.inv a)) :=
    h2.symm.trans (MagnusUnit.mul_congr
      (h3.symm.trans (h4.trans (MagnusUnit.one_mul (MagnusUnit.inv b))))
      (MagnusUnit.Eq.refl (MagnusUnit.inv a)))
  have h5 := h1.trans (MagnusUnit.mul_congr
    (MagnusUnit.Eq.refl (MagnusUnit.mul a (MagnusUnit.mul b c))) hMid)
  have h6 := (MagnusUnit.mul_assoc (MagnusUnit.mul a (MagnusUnit.mul b c))
    (MagnusUnit.inv b) (MagnusUnit.inv a)).symm
  have h7 := MagnusUnit.mul_congr
    (MagnusUnit.mul_assoc a (MagnusUnit.mul b c) (MagnusUnit.inv b))
    (MagnusUnit.Eq.refl (MagnusUnit.inv a))
  exact hComb.trans (h5.trans (h6.trans h7))

/-- Key Artin braid group identity for negative crossings:
`(c⁻¹ b c)⁻¹ ((c⁻¹ a c) (c⁻¹ b c)) ≈ c⁻¹ ((b⁻¹ a b) c)`. -/
private theorem braid_conj_neg {n : Nat} (a b c : MagnusUnit n) :
    MagnusUnit.Eq
      (MagnusUnit.mul (MagnusUnit.mul
        (MagnusUnit.inv (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) b) c))
        (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) a) c))
        (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) b) c))
      (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c)
        (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv b) a) b)) c) := by
  have hInv : MagnusUnit.Eq
      (MagnusUnit.inv (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) b) c))
      (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) (MagnusUnit.inv b)) c) := by
    have h1 := inv_mul (MagnusUnit.mul (MagnusUnit.inv c) b) c
    have h2 := MagnusUnit.mul_congr (MagnusUnit.Eq.refl (MagnusUnit.inv c))
      (inv_mul (MagnusUnit.inv c) b)
    have h3 := MagnusUnit.mul_congr (MagnusUnit.Eq.refl (MagnusUnit.inv c))
      (MagnusUnit.mul_congr (MagnusUnit.Eq.refl (MagnusUnit.inv b)) (inv_inv c))
    have h4 := (MagnusUnit.mul_assoc (MagnusUnit.inv c) (MagnusUnit.inv b) c).symm
    exact h1.trans (h2.trans (h3.trans h4))
  -- Helper: ((c⁻¹ x) c) ((c⁻¹ y) c) ≈ (c⁻¹ (x y)) c
  have hConjMul : ∀ x y : MagnusUnit n,
      MagnusUnit.Eq
        (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) x) c)
          (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) y) c))
        (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) (MagnusUnit.mul x y)) c) := by
    intro x y
    have h1 := MagnusUnit.mul_assoc (MagnusUnit.mul (MagnusUnit.inv c) x) c
      (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) y) c)
    have h2 := MagnusUnit.mul_assoc c (MagnusUnit.mul (MagnusUnit.inv c) y) c
    have h3 := MagnusUnit.mul_assoc c (MagnusUnit.inv c) y
    have h4 := MagnusUnit.mul_congr (MagnusUnit.mul_inv_cancel c) (MagnusUnit.Eq.refl y)
    have hMid : MagnusUnit.Eq
        (MagnusUnit.mul c (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) y) c))
        (MagnusUnit.mul y c) :=
      h2.symm.trans (MagnusUnit.mul_congr (h3.symm.trans (h4.trans (MagnusUnit.one_mul y)))
        (MagnusUnit.Eq.refl c))
    have h5 := h1.trans (MagnusUnit.mul_congr
      (MagnusUnit.Eq.refl (MagnusUnit.mul (MagnusUnit.inv c) x)) hMid)
    have h6 := (MagnusUnit.mul_assoc (MagnusUnit.mul (MagnusUnit.inv c) x) y c).symm
    have h7 := MagnusUnit.mul_congr (MagnusUnit.mul_assoc (MagnusUnit.inv c) x y)
      (MagnusUnit.Eq.refl c)
    exact h5.trans (h6.trans h7)
  have hLeft := MagnusUnit.mul_congr hInv
    (MagnusUnit.Eq.refl (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) a) c))
  have hPair := hLeft.trans (hConjMul (MagnusUnit.inv b) a)
  have hAll := MagnusUnit.mul_congr hPair
    (MagnusUnit.Eq.refl (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv c) b) c))
  exact hAll.trans (hConjMul (MagnusUnit.mul (MagnusUnit.inv b) a) b)

/-! ## Artin braid action on `MagnusState n` and full Artin invariance -/

/-- State of the `n` free-group generators in the truncated degree-`≤ 3` Magnus algebra. -/
abbrev MagnusState (n : Nat) := Fin n → MagnusUnit n

/-- Pointwise equality of two `MagnusState n` tuples. -/
@[expose] def MagnusState.Eq {n : Nat} (s₁ s₂ : MagnusState n) : Prop :=
  ∀ k : Fin n, MagnusUnit.Eq (s₁ k) (s₂ k)

/-- Initial identity state `(x_0, ..., x_{n-1})`. -/
@[expose] def magnusInit (n : Nat) : MagnusState n :=
  fun k => MagnusUnit.gen k

/-- Apply a single Artin braid generator `g : Generator n` to a `MagnusState n`,
materializing the updated conjugated entry for linear-time execution. -/
@[expose] def magnusStep {n : Nat} (g : Generator n) (st : MagnusState n) : MagnusState n :=
  let i := g.left
  let j := g.right
  match g.sign with
  | .positive =>
      let newI := MagnusUnit.materialize
        (MagnusUnit.mul (MagnusUnit.mul (st i) (st j)) (MagnusUnit.inv (st i)))
      let newJ := st i
      fun k => if k = i then newI else if k = j then newJ else st k
  | .negative =>
      let newI := st j
      let newJ := MagnusUnit.materialize
        (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st j)) (st i)) (st j))
      fun k => if k = i then newI else if k = j then newJ else st k

/-- Evaluate an entire braid word `w : Word n` in traversal order on a `MagnusState n`. -/
@[expose] def magnusWord {n : Nat} : Word n → MagnusState n → MagnusState n
  | [], st => st
  | g :: rest, st => magnusWord rest (magnusStep g st)

/-- Truncated degree-`≤ 3` Magnus representation of a braid word `w : Word n`. -/
@[expose] def magnusBraid {n : Nat} (w : Word n) : MagnusState n :=
  magnusWord w (magnusInit n)

/-- `magnusStep` preserves pointwise state equality `MagnusState.Eq`. -/
theorem magnusStep_congr {n : Nat} (g : Generator n) {s₁ s₂ : MagnusState n}
    (h : MagnusState.Eq s₁ s₂) :
    MagnusState.Eq (magnusStep g s₁) (magnusStep g s₂) := by
  intro k
  unfold magnusStep
  cases g.sign with
  | positive =>
      dsimp only
      by_cases hi : k = g.left
      · rw [ite_eq_left hi, ite_eq_left hi]
        exact (MagnusUnit.materialize_eq _).trans
          ((MagnusUnit.mul_congr
            (MagnusUnit.mul_congr (h g.left) (h g.right))
            (MagnusUnit.inv_congr (h g.left))).trans
            (MagnusUnit.materialize_eq _).symm)
      · rw [ite_eq_right hi, ite_eq_right hi]
        by_cases hj : k = g.right
        · rw [ite_eq_left hj, ite_eq_left hj]; exact h g.left
        · rw [ite_eq_right hj, ite_eq_right hj]; exact h k
  | negative =>
      dsimp only
      by_cases hi : k = g.left
      · rw [ite_eq_left hi, ite_eq_left hi]; exact h g.right
      · rw [ite_eq_right hi, ite_eq_right hi]
        by_cases hj : k = g.right
        · rw [ite_eq_left hj, ite_eq_left hj]
          exact (MagnusUnit.materialize_eq _).trans
            ((MagnusUnit.mul_congr
              (MagnusUnit.mul_congr (MagnusUnit.inv_congr (h g.right)) (h g.left))
              (h g.right)).trans
              (MagnusUnit.materialize_eq _).symm)
        · rw [ite_eq_right hj, ite_eq_right hj]; exact h k

/-- `magnusWord` preserves pointwise state equality `MagnusState.Eq`. -/
theorem magnusWord_congr {n : Nat} :
    ∀ (w : Word n) {s₁ s₂ : MagnusState n},
      MagnusState.Eq s₁ s₂ → MagnusState.Eq (magnusWord w s₁) (magnusWord w s₂)
  | [], _, _, h => h
  | g :: rest, _, _, h => magnusWord_congr rest (magnusStep_congr g h)

/-- `magnusWord` distributes over word concatenation. -/
theorem magnusWord_append {n : Nat} :
    ∀ (w₁ w₂ : Word n) (st : MagnusState n),
      magnusWord (w₁ ++ w₂) st = magnusWord w₂ (magnusWord w₁ st)
  | [], _, _ => rfl
  | g :: rest, w₂, st => magnusWord_append rest w₂ (magnusStep g st)

/-! ## Pointwise readback lemmas for `magnusStep` -/

private theorem magnusStep_pos_left {n : Nat} (g : Generator n) (hSign : g.sign = .positive)
    (st : MagnusState n) :
    MagnusUnit.Eq (magnusStep g st g.left)
      (MagnusUnit.mul (MagnusUnit.mul (st g.left) (st g.right)) (MagnusUnit.inv (st g.left))) := by
  unfold magnusStep
  rw [hSign]
  dsimp only
  rw [ite_eq_left rfl]
  exact MagnusUnit.materialize_eq _

private theorem magnusStep_pos_right {n : Nat} (g : Generator n) (hSign : g.sign = .positive)
    (st : MagnusState n) :
    magnusStep g st g.right = st g.left := by
  unfold magnusStep
  rw [hSign]
  dsimp only
  have hNe : g.right ≠ g.left := fun h => g.left_ne_right h.symm
  rw [ite_eq_right hNe, ite_eq_left rfl]

private theorem magnusStep_pos_other {n : Nat} (g : Generator n) (hSign : g.sign = .positive)
    (st : MagnusState n) {k : Fin n} (hL : k ≠ g.left) (hR : k ≠ g.right) :
    magnusStep g st k = st k := by
  unfold magnusStep
  rw [hSign]
  dsimp only
  rw [ite_eq_right hL, ite_eq_right hR]

private theorem magnusStep_neg_left {n : Nat} (g : Generator n) (hSign : g.sign = .negative)
    (st : MagnusState n) :
    magnusStep g st g.left = st g.right := by
  unfold magnusStep
  rw [hSign]
  dsimp only
  rw [ite_eq_left rfl]

private theorem magnusStep_neg_right {n : Nat} (g : Generator n) (hSign : g.sign = .negative)
    (st : MagnusState n) :
    MagnusUnit.Eq (magnusStep g st g.right)
      (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st g.right)) (st g.left)) (st g.right)) := by
  unfold magnusStep
  rw [hSign]
  dsimp only
  have hNe : g.right ≠ g.left := fun h => g.left_ne_right h.symm
  rw [ite_eq_right hNe, ite_eq_left rfl]
  exact MagnusUnit.materialize_eq _

private theorem magnusStep_neg_other {n : Nat} (g : Generator n) (hSign : g.sign = .negative)
    (st : MagnusState n) {k : Fin n} (hL : k ≠ g.left) (hR : k ≠ g.right) :
    magnusStep g st k = st k := by
  unfold magnusStep
  rw [hSign]
  dsimp only
  rw [ite_eq_right hL, ite_eq_right hR]

/-- Cancellation law: `magnusStep g.reverse (magnusStep g st) ≈ st`. -/
theorem magnusStep_cancel {n : Nat} (g : Generator n) (st : MagnusState n) :
    MagnusState.Eq (magnusStep g.reverse (magnusStep g st)) st := by
  have hRevL : g.reverse.left = g.left := rfl
  have hRevR : g.reverse.right = g.right := rfl
  intro k
  cases hS : g.sign with
  | positive =>
      have hRS : g.reverse.sign = .negative := by unfold Generator.reverse; rw [hS]; rfl
      by_cases hkL : k = g.left
      · subst hkL
        rw [← hRevL, magnusStep_neg_left g.reverse hRS, hRevR, magnusStep_pos_right g hS]
        exact MagnusUnit.Eq.refl _
      · by_cases hkR : k = g.right
        · subst hkR
          rw [← hRevR]
          have hStep := magnusStep_neg_right g.reverse hRS (magnusStep g st)
          rw [hRevL, hRevR, magnusStep_pos_right g hS] at hStep
          exact hStep.trans
            ((MagnusUnit.mul_congr
              (MagnusUnit.mul_congr (MagnusUnit.Eq.refl _) (magnusStep_pos_left g hS st))
              (MagnusUnit.Eq.refl _)).trans (conj_cancel_pos _ _))
        · rw [magnusStep_neg_other g.reverse hRS _ (by rw [hRevL]; exact hkL) (by rw [hRevR]; exact hkR),
              magnusStep_pos_other g hS _ hkL hkR]
          exact MagnusUnit.Eq.refl _
  | negative =>
      have hRS : g.reverse.sign = .positive := by unfold Generator.reverse; rw [hS]; rfl
      by_cases hkL : k = g.left
      · subst hkL
        rw [← hRevL]
        have hStep := magnusStep_pos_left g.reverse hRS (magnusStep g st)
        rw [hRevL, hRevR, magnusStep_neg_left g hS] at hStep
        exact hStep.trans
          ((MagnusUnit.mul_congr
            (MagnusUnit.mul_congr (MagnusUnit.Eq.refl _) (magnusStep_neg_right g hS st))
            (MagnusUnit.Eq.refl _)).trans (conj_cancel_neg _ _))
      · by_cases hkR : k = g.right
        · subst hkR
          rw [← hRevR, magnusStep_pos_right g.reverse hRS, hRevL, magnusStep_neg_left g hS]
          exact MagnusUnit.Eq.refl _
        · rw [magnusStep_pos_other g.reverse hRS _ (by rw [hRevL]; exact hkL) (by rw [hRevR]; exact hkR),
              magnusStep_neg_other g hS _ hkL hkR]
          exact MagnusUnit.Eq.refl _

/-- Disjoint commutation law: far generators commute on `MagnusState n`. -/
theorem magnusStep_far {n : Nat} (g₁ g₂ : Generator n)
    (hFar : g₁.index.val + 1 < g₂.index.val ∨ g₂.index.val + 1 < g₁.index.val)
    (st : MagnusState n) :
    MagnusState.Eq (magnusStep g₂ (magnusStep g₁ st)) (magnusStep g₁ (magnusStep g₂ st)) := by
  obtain ⟨hLL, hLR, hRL, hRR⟩ := Artin.Generator.disjoint_of_far g₁ g₂ hFar
  have hLL' : g₂.left ≠ g₁.left := fun h => hLL h.symm
  have hLR' : g₂.right ≠ g₁.left := fun h => hLR h.symm
  have hRL' : g₂.left ≠ g₁.right := fun h => hRL h.symm
  have hRR' : g₂.right ≠ g₁.right := fun h => hRR h.symm
  have hOther : ∀ (g : Generator n) (s : MagnusState n) (k : Fin n),
      k ≠ g.left → k ≠ g.right → magnusStep g s k = s k := by
    intro g s k hL hR
    cases hS : g.sign with
    | positive => exact magnusStep_pos_other g hS s hL hR
    | negative => exact magnusStep_neg_other g hS s hL hR
  intro k
  by_cases h1L : k = g₁.left
  · subst h1L
    rw [hOther g₂ _ _ hLL hLR]
    cases hS1 : g₁.sign with
    | positive =>
        have hA := magnusStep_pos_left g₁ hS1 st
        have hB := magnusStep_pos_left g₁ hS1 (magnusStep g₂ st)
        rw [hOther g₂ st g₁.left hLL hLR, hOther g₂ st g₁.right hRL hRR] at hB
        exact hA.trans hB.symm
    | negative =>
        rw [magnusStep_neg_left g₁ hS1, magnusStep_neg_left g₁ hS1,
            hOther g₂ st g₁.right hRL hRR]
        exact MagnusUnit.Eq.refl _
  · by_cases h1R : k = g₁.right
    · subst h1R
      rw [hOther g₂ _ _ hRL hRR]
      cases hS1 : g₁.sign with
      | positive =>
          rw [magnusStep_pos_right g₁ hS1, magnusStep_pos_right g₁ hS1,
              hOther g₂ st g₁.left hLL hLR]
          exact MagnusUnit.Eq.refl _
      | negative =>
          have hA := magnusStep_neg_right g₁ hS1 st
          have hB := magnusStep_neg_right g₁ hS1 (magnusStep g₂ st)
          rw [hOther g₂ st g₁.left hLL hLR, hOther g₂ st g₁.right hRL hRR] at hB
          exact hA.trans hB.symm
    · by_cases h2L : k = g₂.left
      · subst h2L
        rw [hOther g₁ _ _ hLL' hRL']
        cases hS2 : g₂.sign with
        | positive =>
            have hA := magnusStep_pos_left g₂ hS2 (magnusStep g₁ st)
            have hB := magnusStep_pos_left g₂ hS2 st
            rw [hOther g₁ st g₂.left hLL' hRL', hOther g₁ st g₂.right hLR' hRR'] at hA
            exact hA.trans hB.symm
        | negative =>
            rw [magnusStep_neg_left g₂ hS2, magnusStep_neg_left g₂ hS2,
                hOther g₁ st g₂.right hLR' hRR']
            exact MagnusUnit.Eq.refl _
      · by_cases h2R : k = g₂.right
        · subst h2R
          rw [hOther g₁ _ _ hLR' hRR']
          cases hS2 : g₂.sign with
          | positive =>
              rw [magnusStep_pos_right g₂ hS2, magnusStep_pos_right g₂ hS2,
                  hOther g₁ st g₂.left hLL' hRL']
              exact MagnusUnit.Eq.refl _
          | negative =>
              have hA := magnusStep_neg_right g₂ hS2 (magnusStep g₁ st)
              have hB := magnusStep_neg_right g₂ hS2 st
              rw [hOther g₁ st g₂.left hLL' hRL', hOther g₁ st g₂.right hLR' hRR'] at hA
              exact hA.trans hB.symm
        · rw [hOther g₂ _ _ h2L h2R, hOther g₁ _ _ h1L h1R,
              hOther g₁ _ _ h1L h1R, hOther g₂ _ _ h2L h2R]
          exact MagnusUnit.Eq.refl _

/-- Adjacent Artin braid relation: `σ_i σ_{i+1} σ_i ≈ σ_{i+1} σ_i σ_{i+1}` on `MagnusState n`. -/
theorem magnusStep_artin {n : Nat} (idx : Fin (n - 2)) (s : CrossingSign) (st : MagnusState n) :
    MagnusState.Eq
      (magnusStep (Artin.Generator.lower idx s)
        (magnusStep (Artin.Generator.upper idx s)
          (magnusStep (Artin.Generator.lower idx s) st)))
      (magnusStep (Artin.Generator.upper idx s)
        (magnusStep (Artin.Generator.lower idx s)
          (magnusStep (Artin.Generator.upper idx s) st))) := by
  let lo := Artin.Generator.lower idx s
  let hi := Artin.Generator.upper idx s
  have hShared : lo.right = hi.left := Artin.Generator.lower_right_eq_upper_left idx s
  have hLneM : lo.left ≠ hi.left := by rw [← hShared]; exact lo.left_ne_right
  have hMneL : hi.left ≠ lo.left := fun h => hLneM h.symm
  have hLneR : lo.left ≠ hi.right := Artin.Generator.lower_left_ne_upper_right idx s
  have hRneL : hi.right ≠ lo.left := fun h => hLneR h.symm
  have hMneR : hi.left ≠ hi.right := hi.left_ne_right
  have hRneM : hi.right ≠ hi.left := fun h => hMneR h.symm
  have hRneLoR : hi.right ≠ lo.right := by rw [hShared]; exact hRneM
  intro k
  cases s with
  | positive =>
      have hLoS : lo.sign = .positive := rfl
      have hHiS : hi.sign = .positive := rfl
      let sL1 := magnusStep lo st
      let sL2 := magnusStep hi sL1
      let sR1 := magnusStep hi st
      let sR2 := magnusStep lo sR1
      by_cases hkL : k = lo.left
      · subst hkL
        have hLHS := magnusStep_pos_left lo hLoS sL2
        have hsL2L : sL2 lo.left = sL1 lo.left := magnusStep_pos_other hi hHiS sL1 hLneM hLneR
        have hsL1L : MagnusUnit.Eq (sL1 lo.left)
            (MagnusUnit.mul (MagnusUnit.mul (st lo.left) (st hi.left))
              (MagnusUnit.inv (st lo.left))) := by
          have h := magnusStep_pos_left lo hLoS st
          rw [hShared] at h
          exact h
        have hsL2M : MagnusUnit.Eq (sL2 lo.right)
            (MagnusUnit.mul (MagnusUnit.mul (st lo.left) (st hi.right))
              (MagnusUnit.inv (st lo.left))) := by
          rw [hShared]
          have h := magnusStep_pos_left hi hHiS sL1
          have hM : sL1 hi.left = st lo.left := by rw [← hShared]; exact magnusStep_pos_right lo hLoS st
          have hR : sL1 hi.right = st hi.right := magnusStep_pos_other lo hLoS st hRneL hRneLoR
          rw [hM, hR] at h
          exact h
        have hLHS2 : MagnusUnit.Eq (magnusStep lo sL2 lo.left)
            (MagnusUnit.mul
              (MagnusUnit.mul
                (MagnusUnit.mul (MagnusUnit.mul (st lo.left) (st hi.left))
                  (MagnusUnit.inv (st lo.left)))
                (MagnusUnit.mul (MagnusUnit.mul (st lo.left) (st hi.right))
                  (MagnusUnit.inv (st lo.left))))
              (MagnusUnit.inv
                (MagnusUnit.mul (MagnusUnit.mul (st lo.left) (st hi.left))
                  (MagnusUnit.inv (st lo.left))))) := by
          rw [hsL2L] at hLHS
          exact hLHS.trans
            (MagnusUnit.mul_congr
              (MagnusUnit.mul_congr hsL1L hsL2M)
              (MagnusUnit.inv_congr hsL1L))
        have hRHS0 : magnusStep hi sR2 lo.left = sR2 lo.left :=
          magnusStep_pos_other hi hHiS sR2 hLneM hLneR
        have hRHS1 := magnusStep_pos_left lo hLoS sR1
        have hsR1L : sR1 lo.left = st lo.left := magnusStep_pos_other hi hHiS st hLneM hLneR
        have hsR1M : MagnusUnit.Eq (sR1 lo.right)
            (MagnusUnit.mul (MagnusUnit.mul (st hi.left) (st hi.right))
              (MagnusUnit.inv (st hi.left))) := by
          rw [hShared]; exact magnusStep_pos_left hi hHiS st
        rw [hsR1L] at hRHS1
        have hRHS2 : MagnusUnit.Eq (magnusStep hi sR2 lo.left)
            (MagnusUnit.mul
              (MagnusUnit.mul (st lo.left)
                (MagnusUnit.mul (MagnusUnit.mul (st hi.left) (st hi.right))
                  (MagnusUnit.inv (st hi.left))))
              (MagnusUnit.inv (st lo.left))) := by
          rw [hRHS0]
          exact hRHS1.trans
            (MagnusUnit.mul_congr
              (MagnusUnit.mul_congr (MagnusUnit.Eq.refl _) hsR1M)
              (MagnusUnit.Eq.refl _))
        exact hLHS2.trans ((braid_conj_pos (st lo.left) (st hi.left) (st hi.right)).trans hRHS2.symm)
      · by_cases hkM : k = hi.left
        · subst hkM
          have hLHS : magnusStep lo sL2 hi.left = sL1 lo.left := by
            rw [← hShared, magnusStep_pos_right lo hLoS sL2]
            exact magnusStep_pos_other hi hHiS sL1 hLneM hLneR
          have hLHS2 : MagnusUnit.Eq (magnusStep lo sL2 hi.left)
              (MagnusUnit.mul (MagnusUnit.mul (st lo.left) (st hi.left))
                (MagnusUnit.inv (st lo.left))) := by
            rw [hLHS]
            have h := magnusStep_pos_left lo hLoS st
            rw [hShared] at h
            exact h
          have hRHS := magnusStep_pos_left hi hHiS sR2
          have hsR2M : sR2 hi.left = st lo.left := by
            dsimp only [sR2, sR1]
            rw [← hShared, magnusStep_pos_right lo hLoS]
            exact magnusStep_pos_other hi hHiS st hLneM hLneR
          have hsR2R : sR2 hi.right = st hi.left := by
            dsimp only [sR2, sR1]
            rw [magnusStep_pos_other lo hLoS _ hRneL hRneLoR]
            exact magnusStep_pos_right hi hHiS st
          rw [hsR2M, hsR2R] at hRHS
          exact hLHS2.trans hRHS.symm
        · by_cases hkR : k = hi.right
          · subst hkR
            have hLHS : magnusStep lo sL2 hi.right = st lo.left := by
              dsimp only [sL2, sL1]
              rw [magnusStep_pos_other lo hLoS _ hRneL hRneLoR,
                  magnusStep_pos_right hi hHiS, ← hShared,
                  magnusStep_pos_right lo hLoS st]
            have hRHS : magnusStep hi sR2 hi.right = st lo.left := by
              dsimp only [sR2, sR1]
              rw [magnusStep_pos_right hi hHiS, ← hShared,
                  magnusStep_pos_right lo hLoS,
                  magnusStep_pos_other hi hHiS st hLneM hLneR]
            rw [hLHS, hRHS]
            exact MagnusUnit.Eq.refl _
          · have hkLoR : k ≠ lo.right := by rw [hShared]; exact hkM
            change MagnusUnit.Eq (magnusStep lo (magnusStep hi (magnusStep lo st)) k)
              (magnusStep hi (magnusStep lo (magnusStep hi st)) k)
            rw [magnusStep_pos_other lo hLoS _ hkL hkLoR,
                magnusStep_pos_other hi hHiS _ hkM hkR,
                magnusStep_pos_other lo hLoS st hkL hkLoR,
                magnusStep_pos_other hi hHiS _ hkM hkR,
                magnusStep_pos_other lo hLoS _ hkL hkLoR,
                magnusStep_pos_other hi hHiS st hkM hkR]
            exact MagnusUnit.Eq.refl _
  | negative =>
      have hLoS : lo.sign = .negative := rfl
      have hHiS : hi.sign = .negative := rfl
      let sL1 := magnusStep lo st
      let sL2 := magnusStep hi sL1
      let sR1 := magnusStep hi st
      let sR2 := magnusStep lo sR1
      by_cases hkL : k = lo.left
      · subst hkL
        have hLHS : magnusStep lo sL2 lo.left = st hi.right := by
          dsimp only [sL2, sL1]
          rw [magnusStep_neg_left lo hLoS, hShared,
              magnusStep_neg_left hi hHiS,
              magnusStep_neg_other lo hLoS st hRneL hRneLoR]
        have hRHS : magnusStep hi sR2 lo.left = st hi.right := by
          dsimp only [sR2, sR1]
          rw [magnusStep_neg_other hi hHiS _ hLneM hLneR,
              magnusStep_neg_left lo hLoS, hShared,
              magnusStep_neg_left hi hHiS st]
        rw [hLHS, hRHS]
        exact MagnusUnit.Eq.refl _
      · by_cases hkM : k = hi.left
        · subst hkM
          have hLHS : MagnusUnit.Eq (magnusStep lo sL2 hi.left)
              (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st hi.right)) (st hi.left))
                (st hi.right)) := by
            rw [← hShared]
            have h := magnusStep_neg_right lo hLoS sL2
            have hsL2L : sL2 lo.left = st hi.left := by
              dsimp only [sL2, sL1]
              rw [magnusStep_neg_other hi hHiS _ hLneM hLneR,
                  magnusStep_neg_left lo hLoS st, hShared]
            have hsL2M : sL2 lo.right = st hi.right := by
              dsimp only [sL2, sL1]
              rw [hShared, magnusStep_neg_left hi hHiS,
                  magnusStep_neg_other lo hLoS st hRneL hRneLoR]
            rw [hsL2L, hsL2M] at h
            exact h
          have hRHS : MagnusUnit.Eq (magnusStep hi sR2 hi.left)
              (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st hi.right)) (st hi.left))
                (st hi.right)) := by
            dsimp only [sR2, sR1]
            rw [magnusStep_neg_left hi hHiS,
                magnusStep_neg_other lo hLoS _ hRneL hRneLoR]
            exact magnusStep_neg_right hi hHiS st
          exact hLHS.trans hRHS.symm
        · by_cases hkR : k = hi.right
          · subst hkR
            have hLHS0 : magnusStep lo sL2 hi.right = sL2 hi.right :=
              magnusStep_neg_other lo hLoS sL2 hRneL hRneLoR
            have hLHS1 := magnusStep_neg_right hi hHiS sL1
            have hsL1R : sL1 hi.right = st hi.right := magnusStep_neg_other lo hLoS st hRneL hRneLoR
            have hsL1M : MagnusUnit.Eq (sL1 hi.left)
                (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st hi.left)) (st lo.left))
                  (st hi.left)) := by
              rw [← hShared]
              have h := magnusStep_neg_right lo hLoS st
              rw [hShared] at h
              exact h
            rw [hsL1R] at hLHS1
            have hLHS2 : MagnusUnit.Eq (magnusStep lo sL2 hi.right)
                (MagnusUnit.mul
                  (MagnusUnit.mul (MagnusUnit.inv (st hi.right))
                    (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st hi.left)) (st lo.left))
                      (st hi.left)))
                  (st hi.right)) := by
              rw [hLHS0]
              exact hLHS1.trans
                (MagnusUnit.mul_congr
                  (MagnusUnit.mul_congr (MagnusUnit.Eq.refl _) hsL1M)
                  (MagnusUnit.Eq.refl _))
            have hRHS1 := magnusStep_neg_right hi hHiS sR2
            have hsR2R : MagnusUnit.Eq (sR2 hi.right)
                (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st hi.right)) (st hi.left))
                  (st hi.right)) := by
              dsimp only [sR2, sR1]
              rw [magnusStep_neg_other lo hLoS _ hRneL hRneLoR]
              exact magnusStep_neg_right hi hHiS st
            have hsR2M : MagnusUnit.Eq (sR2 hi.left)
                (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st hi.right)) (st lo.left))
                  (st hi.right)) := by
              rw [← hShared]
              have h := magnusStep_neg_right lo hLoS sR1
              have h1 : sR1 lo.left = st lo.left := magnusStep_neg_other hi hHiS st hLneM hLneR
              have h2 : sR1 lo.right = st hi.right := by
                rw [hShared]; exact magnusStep_neg_left hi hHiS st
              rw [h1, h2] at h
              exact h
            have hRHS2 : MagnusUnit.Eq (magnusStep hi sR2 hi.right)
                (MagnusUnit.mul
                  (MagnusUnit.mul
                    (MagnusUnit.inv
                      (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st hi.right)) (st hi.left))
                        (st hi.right)))
                    (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st hi.right)) (st lo.left))
                      (st hi.right)))
                  (MagnusUnit.mul (MagnusUnit.mul (MagnusUnit.inv (st hi.right)) (st hi.left))
                    (st hi.right))) :=
              hRHS1.trans
                (MagnusUnit.mul_congr
                  (MagnusUnit.mul_congr (MagnusUnit.inv_congr hsR2R) hsR2M)
                  hsR2R)
            exact hLHS2.trans
              ((braid_conj_neg (st lo.left) (st hi.left) (st hi.right)).symm.trans hRHS2.symm)
          · have hkLoR : k ≠ lo.right := by rw [hShared]; exact hkM
            change MagnusUnit.Eq (magnusStep lo (magnusStep hi (magnusStep lo st)) k)
              (magnusStep hi (magnusStep lo (magnusStep hi st)) k)
            rw [magnusStep_neg_other lo hLoS _ hkL hkLoR,
                magnusStep_neg_other hi hHiS _ hkM hkR,
                magnusStep_neg_other lo hLoS st hkL hkLoR,
                magnusStep_neg_other hi hHiS _ hkM hkR,
                magnusStep_neg_other lo hLoS _ hkL hkLoR,
                magnusStep_neg_other hi hHiS st hkM hkR]
            exact MagnusUnit.Eq.refl _

/-- **Full Artin invariance of the truncated degree-`≤ 3` Magnus representation**:
Artin-equivalent braid words act identically on `MagnusState n` with zero axioms. -/
theorem magnusWord_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    ∀ st : MagnusState n, MagnusState.Eq (magnusWord w₁ st) (magnusWord w₂ st) := by
  induction hEq with
  | refl _ => intro st k; exact MagnusUnit.Eq.refl _
  | symm _ ih => intro st k; exact (ih st k).symm
  | trans _ _ ih1 ih2 => intro st k; exact (ih1 st k).trans (ih2 st k)
  | step hStep =>
      intro st
      cases hStep with
      | cancel pre suf g =>
          rw [magnusWord_append, magnusWord_append, magnusWord_append]
          change MagnusState.Eq
            (magnusWord suf (magnusStep g.reverse (magnusStep g (magnusWord pre st))))
            (magnusWord suf (magnusWord pre st))
          exact magnusWord_congr suf (magnusStep_cancel g (magnusWord pre st))
      | far pre suf g₁ g₂ hFar =>
          rw [magnusWord_append, magnusWord_append, magnusWord_append, magnusWord_append]
          change MagnusState.Eq
            (magnusWord suf (magnusStep g₂ (magnusStep g₁ (magnusWord pre st))))
            (magnusWord suf (magnusStep g₁ (magnusStep g₂ (magnusWord pre st))))
          exact magnusWord_congr suf (magnusStep_far g₁ g₂ hFar (magnusWord pre st))
      | artin pre suf idx s =>
          rw [magnusWord_append, magnusWord_append, magnusWord_append, magnusWord_append]
          change MagnusState.Eq
            (magnusWord suf (magnusStep (Artin.Generator.lower idx s)
              (magnusStep (Artin.Generator.upper idx s)
                (magnusStep (Artin.Generator.lower idx s) (magnusWord pre st)))))
            (magnusWord suf (magnusStep (Artin.Generator.upper idx s)
              (magnusStep (Artin.Generator.lower idx s)
                (magnusStep (Artin.Generator.upper idx s) (magnusWord pre st)))))
          exact magnusWord_congr suf (magnusStep_artin idx s (magnusWord pre st))

/-- Full Artin invariance of `magnusBraid`. -/
theorem magnusBraid_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    MagnusState.Eq (magnusBraid w₁) (magnusBraid w₂) :=
  magnusWord_artin hEq (magnusInit n)

/-- Degree-1 (abelianization) action of a single braid generator permutes strands by `g.permutation`. -/
private theorem magnusStep_d1 {n : Nat} (g : Generator n) (st : MagnusState n) (k i : Fin n) :
    (magnusStep g st k).d1 i = (st (g.permutation.forward k)).d1 i := by
  cases hs : g.sign with
  | positive =>
      cases decEq k g.left with
      | isTrue hL =>
          subst hL
          rw [Generator.permutation_left g, (magnusStep_pos_left g hs st).1 i]
          change ((st g.left).d1 i + (st g.right).d1 i) + -(st g.left).d1 i = (st g.right).d1 i
          omega0
      | isFalse hL =>
          cases decEq k g.right with
          | isTrue hR =>
              subst hR
              rw [Generator.permutation_right g, magnusStep_pos_right g hs st]
          | isFalse hR =>
              rw [Generator.permutation_other g hL hR, magnusStep_pos_other g hs st hL hR]
  | negative =>
      cases decEq k g.left with
      | isTrue hL =>
          subst hL
          rw [Generator.permutation_left g, magnusStep_neg_left g hs st]
      | isFalse hL =>
          cases decEq k g.right with
          | isTrue hR =>
              subst hR
              rw [Generator.permutation_right g, (magnusStep_neg_right g hs st).1 i]
              change (-(st g.right).d1 i + (st g.left).d1 i) + (st g.right).d1 i = (st g.left).d1 i
              omega0
          | isFalse hR =>
              rw [Generator.permutation_other g hL hR, magnusStep_neg_other g hs st hL hR]

/-- Degree-1 action of a braid word `w` permutes strands by `w.permutation.backward`. -/
private theorem magnusWord_d1 {n : Nat} :
    ∀ (w : Word n) (st : MagnusState n) (k i : Fin n),
      (magnusWord w st k).d1 i = (st (w.permutation.backward k)).d1 i
  | [], _, _, _ => rfl
  | g :: rest, st, k, i => by
      change (magnusWord rest (magnusStep g st) k).d1 i =
        (st (g.permutation.backward ((Word.permutation rest).backward k))).d1 i
      rw [magnusWord_d1 rest (magnusStep g st) k i, magnusStep_d1 g st]
      have hInv : g.permutation.forward ((Word.permutation rest).backward k) =
          g.permutation.backward ((Word.permutation rest).backward k) := by
        let u := (Word.permutation rest).backward k
        change g.permutation.forward u = g.permutation.backward u
        cases decEq u g.left with
        | isTrue huL =>
            rw [huL]
            have hF := Generator.permutation_left g
            have hB : g.permutation.backward g.left = g.right := by
              have := congrArg g.permutation.backward (Generator.permutation_right g)
              rw [g.permutation.backward_forward] at this
              exact this.symm
            exact hF.trans hB.symm
        | isFalse huL =>
            cases decEq u g.right with
            | isTrue huR =>
                rw [huR]
                have hF := Generator.permutation_right g
                have hB : g.permutation.backward g.right = g.left := by
                  have := congrArg g.permutation.backward (Generator.permutation_left g)
                  rw [g.permutation.backward_forward] at this
                  exact this.symm
                exact hF.trans hB.symm
            | isFalse huR =>
                have hF := Generator.permutation_other g huL huR
                have hB : g.permutation.backward u = u := by
                  have := congrArg g.permutation.backward hF
                  rw [g.permutation.backward_forward] at this
                  exact this.symm
                exact hF.trans hB.symm
      rw [hInv]

/-- **Abelianization law of the Magnus representation**: at degree 1, `(magnusBraid w k).d1 i`
is `1` iff `w.permutation.forward i = k` (equivalently `i = w.permutation.backward k`), and `0`
otherwise. -/
theorem magnusBraid_d1 {n : Nat} (w : Word n) (k i : Fin n) :
    (magnusBraid w k).d1 i = if i = w.permutation.backward k then 1 else 0 :=
  magnusWord_d1 w (magnusInit n) k i

/-! ## Milnor pairwise and triple linking invariants -/

/-- Milnor pairwise linking invariant `μ(i, j)` of a braid word `w : Word n`, extracted as the
degree-2 coefficient of `X_i X_j` in `β(x_j)`. For pure braids with `i ≠ j`, this equals the
exact linking number `lk(i, j)`. -/
@[expose] def milnorPair {n : Nat} (w : Word n) (i j : Fin n) : Int :=
  (magnusBraid w j).d2 i j

/-- Milnor triple linking invariant `μ(i, j, k)` of a braid word `w : Word n`, extracted as the
degree-3 coefficient of `X_i X_j X_k` in `β(x_k)`. For pure braids with pairwise linking
numbers `μ(i, j) = μ(i, k) = μ(j, k) = 0` and distinct `i, j, k`, this equals Milnor's exact
integer triple linking number `μ̄(i, j, k)`. -/
@[expose] def milnorTriple {n : Nat} (w : Word n) (i j k : Fin n) : Int :=
  (magnusBraid w k).d3 i j k

/-- Artin invariance of `milnorPair`. -/
theorem milnorPair_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂)
    (i j : Fin n) : milnorPair w₁ i j = milnorPair w₂ i j :=
  (magnusBraid_artin hEq j).2.1 i j

/-- Artin invariance of `milnorTriple`. -/
theorem milnorTriple_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂)
    (i j k : Fin n) : milnorTriple w₁ i j k = milnorTriple w₂ i j k :=
  (magnusBraid_artin hEq k).2.2 i j k

/-! ## Strand deletion for certifying the Brunnian property -/

/-- Delete the strand currently at position `pos : Fin n` as it traverses `w : Word n`,
producing the residual `(n - 1)`-strand braid word obtained by removing that component. -/
@[expose] def deleteStrand {n : Nat} : Fin n → Word n → Word (n - 1)
  | _, [] => []
  | pos, g :: rest =>
      if h1 : pos.val = g.index.val then
        deleteStrand g.right rest
      else if h2 : pos.val = g.index.val + 1 then
        deleteStrand g.left rest
      else if h3 : g.index.val + 1 < pos.val then
        let idx' : Fin (n - 1 - 1) := ⟨g.index.val, by have := pos.isLt; omega0⟩
        ⟨idx', g.sign⟩ :: deleteStrand pos rest
      else
        let idx' : Fin (n - 1 - 1) :=
          ⟨g.index.val - 1, by have := g.index.isLt; have := pos.isLt; omega0⟩
        ⟨idx', g.sign⟩ :: deleteStrand pos rest

/-- Single-generator step of `deleteStrand`: yields `[]` if `pos` enters `g`, or `[g']` otherwise. -/
private def deleteStrandGen {n : Nat} (pos : Fin n) (g : Generator n) : Word (n - 1) :=
  if _ : pos.val = g.index.val then []
  else if _ : pos.val = g.index.val + 1 then []
  else if _ : g.index.val + 1 < pos.val then
    [⟨⟨g.index.val, by have := pos.isLt; omega0⟩, g.sign⟩]
  else
    [⟨⟨g.index.val - 1, by have := g.index.isLt; have := pos.isLt; omega0⟩, g.sign⟩]

private theorem deleteStrand_cons {n : Nat} (pos : Fin n) (g : Generator n) (rest : Word n) :
    deleteStrand pos (g :: rest) =
      deleteStrandGen pos g ++ deleteStrand (g.permutation.forward pos) rest := by
  unfold deleteStrandGen
  change (if h1 : pos.val = g.index.val then deleteStrand g.right rest
    else if h2 : pos.val = g.index.val + 1 then deleteStrand g.left rest
    else if h3 : g.index.val + 1 < pos.val then
      ⟨⟨g.index.val, by have := pos.isLt; omega0⟩, g.sign⟩ :: deleteStrand pos rest
    else
      ⟨⟨g.index.val - 1, by have := g.index.isLt; have := pos.isLt; omega0⟩, g.sign⟩ ::
        deleteStrand pos rest) = _
  cases decEq pos.val g.index.val with
  | isTrue h1 =>
      rw [dite_eq_left h1, dite_eq_left h1]
      have hPos : pos = g.left := Fin.ext h1
      rw [hPos, Generator.permutation_left]; rfl
  | isFalse h1 =>
      rw [dite_eq_right h1, dite_eq_right h1]
      cases decEq pos.val (g.index.val + 1) with
      | isTrue h2 =>
          rw [dite_eq_left h2, dite_eq_left h2]
          have hPos : pos = g.right := Fin.ext h2
          rw [hPos, Generator.permutation_right]; rfl
      | isFalse h2 =>
          rw [dite_eq_right h2, dite_eq_right h2]
          have hNeL : pos ≠ g.left := fun h => h1 (congrArg Fin.val h)
          have hNeR : pos ≠ g.right := fun h => h2 (congrArg Fin.val h)
          rw [Generator.permutation_other g hNeL hNeR]
          clear hNeL hNeR
          cases Nat.decLt (g.index.val + 1) pos.val with
          | isTrue h3 => rw [dite_eq_left h3, dite_eq_left h3]; rfl
          | isFalse h3 => rw [dite_eq_right h3, dite_eq_right h3]; rfl

/-- `deleteStrand` distributes over word concatenation by tracking the deleted strand through
`w₁.permutation.forward`. -/
theorem deleteStrand_append {n : Nat} :
    ∀ (w₁ w₂ : Word n) (pos : Fin n),
      deleteStrand pos (w₁ ++ w₂) =
        deleteStrand pos w₁ ++ deleteStrand (w₁.permutation.forward pos) w₂
  | [], w₂, pos => rfl
  | g :: rest, w₂, pos => by
      change deleteStrand pos (g :: (rest ++ w₂)) = _
      rw [deleteStrand_cons, deleteStrand_cons, deleteStrand_append rest w₂, Append.append_assoc]
      rfl

private theorem deleteStrandGen_left {n : Nat} (g : Generator n) :
    deleteStrandGen g.left g = [] := by
  unfold deleteStrandGen
  exact dite_eq_left (rfl : g.left.val = g.index.val)

private theorem deleteStrandGen_right {n : Nat} (g : Generator n) :
    deleteStrandGen g.right g = [] := by
  unfold deleteStrandGen
  have hNe : g.right.val ≠ g.index.val := by change g.index.val + 1 ≠ g.index.val; omega0
  have hEq : g.right.val = g.index.val + 1 := rfl
  rw [dite_eq_right hNe, dite_eq_left hEq]

private theorem deleteStrandGen_gt {n : Nat} (pos : Fin n) (g : Generator n)
    (hGt : g.index.val + 1 < pos.val) :
    deleteStrandGen pos g = [⟨⟨g.index.val, by have := pos.isLt; omega0⟩, g.sign⟩] := by
  unfold deleteStrandGen
  rw [dite_eq_right (by omega0), dite_eq_right (by omega0), dite_eq_left hGt]

private theorem deleteStrandGen_lt {n : Nat} (pos : Fin n) (g : Generator n)
    (hLt : pos.val < g.index.val) :
    deleteStrandGen pos g =
      [⟨⟨g.index.val - 1, by have := g.index.isLt; have := pos.isLt; omega0⟩, g.sign⟩] := by
  unfold deleteStrandGen
  rw [dite_eq_right (by omega0), dite_eq_right (by omega0), dite_eq_right (by omega0)]

private theorem deleteStrand_cancel {n : Nat} (g : Generator n) (pos : Fin n) :
    Artin.Equivalent (deleteStrand pos [g, g.reverse]) [] := by
  rw [deleteStrand_cons, deleteStrand_cons]
  have hNil : deleteStrand (g.reverse.permutation.forward (g.permutation.forward pos)) [] = [] := rfl
  rw [hNil, Append.append_nil]
  cases decEq pos.val g.index.val with
  | isTrue h1 =>
      have hPos : pos = g.left := Fin.ext h1
      rw [hPos, Generator.permutation_left, deleteStrandGen_left]
      have hR : g.right = g.reverse.right := rfl
      rw [hR, deleteStrandGen_right]; exact Artin.Equivalent.refl []
  | isFalse h1 =>
      cases decEq pos.val (g.index.val + 1) with
      | isTrue h2 =>
          have hPos : pos = g.right := Fin.ext h2
          rw [hPos, Generator.permutation_right, deleteStrandGen_right]
          have hL : g.left = g.reverse.left := rfl
          rw [hL, deleteStrandGen_left]; exact Artin.Equivalent.refl []
      | isFalse h2 =>
          have hNeL : pos ≠ g.left := fun h => h1 (congrArg Fin.val h)
          have hNeR : pos ≠ g.right := fun h => h2 (congrArg Fin.val h)
          rw [Generator.permutation_other g hNeL hNeR]
          clear hNeL hNeR
          cases Nat.decLt (g.index.val + 1) pos.val with
          | isTrue h3 =>
              rw [deleteStrandGen_gt pos g h3, deleteStrandGen_gt pos g.reverse h3]
              let g' : Generator (n - 1) := ⟨⟨g.index.val, by have := pos.isLt; omega0⟩, g.sign⟩
              exact Artin.Equivalent.step (Artin.Rewrite.cancel [] [] g')
          | isFalse h3 =>
              have hLt : pos.val < g.index.val := by omega0
              rw [deleteStrandGen_lt pos g hLt, deleteStrandGen_lt pos g.reverse hLt]
              let g' : Generator (n - 1) :=
                ⟨⟨g.index.val - 1, by have := g.index.isLt; have := pos.isLt; omega0⟩, g.sign⟩
              exact Artin.Equivalent.step (Artin.Rewrite.cancel [] [] g')

private theorem deleteStrand_far {n : Nat} (g₁ g₂ : Generator n)
    (hFar : g₁.index.val + 1 < g₂.index.val ∨ g₂.index.val + 1 < g₁.index.val) (pos : Fin n) :
    Artin.Equivalent (deleteStrand pos [g₁, g₂]) (deleteStrand pos [g₂, g₁]) := by
  have ⟨dLL, dLR, dRL, dRR⟩ := Artin.Generator.disjoint_of_far g₁ g₂ hFar
  rw [deleteStrand_cons, deleteStrand_cons, deleteStrand_cons, deleteStrand_cons]
  have hNil1 : deleteStrand (g₂.permutation.forward (g₁.permutation.forward pos)) [] = [] := rfl
  have hNil2 : deleteStrand (g₁.permutation.forward (g₂.permutation.forward pos)) [] = [] := rfl
  rw [hNil1, hNil2, Append.append_nil, Append.append_nil]
  have hCase1 : pos = g₁.left ∨ pos = g₁.right →
      Artin.Equivalent (deleteStrandGen pos g₁ ++ deleteStrandGen (g₁.permutation.forward pos) g₂)
        (deleteStrandGen pos g₂ ++ deleteStrandGen (g₂.permutation.forward pos) g₁) := by
    intro h1
    have hNe2L : pos ≠ g₂.left := by rcases h1 with rfl | rfl; exact dLL; exact dRL
    have hNe2R : pos ≠ g₂.right := by rcases h1 with rfl | rfl; exact dLR; exact dRR
    have hDel1 : deleteStrandGen pos g₁ = [] := by
      rcases h1 with rfl | rfl
      · exact deleteStrandGen_left g₁
      · exact deleteStrandGen_right g₁
    rw [Generator.permutation_other g₂ hNe2L hNe2R, hDel1, List.nil_append, Append.append_nil]
    rcases hFar with hLt12 | hLt21
    · have hLtP : pos.val < g₂.index.val := by
        rcases h1 with rfl | rfl
        · change g₁.index.val < g₂.index.val; omega0
        · change g₁.index.val + 1 < g₂.index.val; omega0
      have hLtF : (g₁.permutation.forward pos).val < g₂.index.val := by
        rcases h1 with rfl | rfl
        · rw [Generator.permutation_left]; change g₁.index.val + 1 < g₂.index.val; omega0
        · rw [Generator.permutation_right]; change g₁.index.val < g₂.index.val; omega0
      rw [deleteStrandGen_lt _ g₂ hLtF, deleteStrandGen_lt _ g₂ hLtP]
      exact Artin.Equivalent.refl _
    · have hGtP : g₂.index.val + 1 < pos.val := by
        rcases h1 with rfl | rfl
        · change g₂.index.val + 1 < g₁.index.val; omega0
        · change g₂.index.val + 1 < g₁.index.val + 1; omega0
      have hGtF : g₂.index.val + 1 < (g₁.permutation.forward pos).val := by
        rcases h1 with rfl | rfl
        · rw [Generator.permutation_left]; change g₂.index.val + 1 < g₁.index.val + 1; omega0
        · rw [Generator.permutation_right]; change g₂.index.val + 1 < g₁.index.val; omega0
      rw [deleteStrandGen_gt _ g₂ hGtF, deleteStrandGen_gt _ g₂ hGtP]
      exact Artin.Equivalent.refl _
  cases decEq pos g₁.left with
  | isTrue h => exact hCase1 (Or.inl h)
  | isFalse hNe1L =>
      cases decEq pos g₁.right with
      | isTrue h => exact hCase1 (Or.inr h)
      | isFalse hNe1R =>
          have hCase2 : pos = g₂.left ∨ pos = g₂.right →
              Artin.Equivalent
                (deleteStrandGen pos g₁ ++ deleteStrandGen (g₁.permutation.forward pos) g₂)
                (deleteStrandGen pos g₂ ++ deleteStrandGen (g₂.permutation.forward pos) g₁) := by
            intro h2
            have hDel2 : deleteStrandGen pos g₂ = [] := by
              rcases h2 with rfl | rfl
              · exact deleteStrandGen_left g₂
              · exact deleteStrandGen_right g₂
            rw [Generator.permutation_other g₁ hNe1L hNe1R, hDel2, Append.append_nil, List.nil_append]
            rcases hFar with hLt12 | hLt21
            · have hGtP : g₁.index.val + 1 < pos.val := by
                rcases h2 with rfl | rfl
                · change g₁.index.val + 1 < g₂.index.val; omega0
                · change g₁.index.val + 1 < g₂.index.val + 1; omega0
              have hGtF : g₁.index.val + 1 < (g₂.permutation.forward pos).val := by
                rcases h2 with rfl | rfl
                · rw [Generator.permutation_left]; change g₁.index.val + 1 < g₂.index.val + 1; omega0
                · rw [Generator.permutation_right]; change g₁.index.val + 1 < g₂.index.val; omega0
              rw [deleteStrandGen_gt _ g₁ hGtP, deleteStrandGen_gt _ g₁ hGtF]
              exact Artin.Equivalent.refl _
            · have hLtP : pos.val < g₁.index.val := by
                rcases h2 with rfl | rfl
                · change g₂.index.val < g₁.index.val; omega0
                · change g₂.index.val + 1 < g₁.index.val; omega0
              have hLtF : (g₂.permutation.forward pos).val < g₁.index.val := by
                rcases h2 with rfl | rfl
                · rw [Generator.permutation_left]; change g₂.index.val + 1 < g₁.index.val; omega0
                · rw [Generator.permutation_right]; change g₂.index.val < g₁.index.val; omega0
              rw [deleteStrandGen_lt _ g₁ hLtP, deleteStrandGen_lt _ g₁ hLtF]
              exact Artin.Equivalent.refl _
          cases decEq pos g₂.left with
          | isTrue h => exact hCase2 (Or.inl h)
          | isFalse hNe2L =>
              cases decEq pos g₂.right with
              | isTrue h => exact hCase2 (Or.inr h)
              | isFalse hNe2R =>
                  rw [Generator.permutation_other g₁ hNe1L hNe1R, Generator.permutation_other g₂ hNe2L hNe2R]
                  have hV1L : pos.val ≠ g₁.index.val := fun h => hNe1L (Fin.ext h)
                  have hV1R : pos.val ≠ g₁.index.val + 1 := fun h => hNe1R (Fin.ext h)
                  have hV2L : pos.val ≠ g₂.index.val := fun h => hNe2L (Fin.ext h)
                  have hV2R : pos.val ≠ g₂.index.val + 1 := fun h => hNe2R (Fin.ext h)
                  cases Nat.decLt (g₁.index.val + 1) pos.val with
                  | isTrue ha =>
                      cases Nat.decLt (g₂.index.val + 1) pos.val with
                      | isTrue hb =>
                          rw [deleteStrandGen_gt pos g₁ ha, deleteStrandGen_gt pos g₂ hb]
                          let g₁' : Generator (n - 1) :=
                            ⟨⟨g₁.index.val, by have := pos.isLt; omega0⟩, g₁.sign⟩
                          let g₂' : Generator (n - 1) :=
                            ⟨⟨g₂.index.val, by have := pos.isLt; omega0⟩, g₂.sign⟩
                          exact Artin.Equivalent.step (Artin.Rewrite.far [] [] g₁' g₂' hFar)
                      | isFalse hb =>
                          have hbLt : pos.val < g₂.index.val := by omega0
                          rw [deleteStrandGen_gt pos g₁ ha, deleteStrandGen_lt pos g₂ hbLt]
                          let g₁' : Generator (n - 1) :=
                            ⟨⟨g₁.index.val, by have := pos.isLt; omega0⟩, g₁.sign⟩
                          let g₂' : Generator (n - 1) :=
                            ⟨⟨g₂.index.val - 1, by have := g₂.index.isLt; have := pos.isLt; omega0⟩,
                              g₂.sign⟩
                          exact Artin.Equivalent.step (Artin.Rewrite.far [] [] g₁' g₂'
                            (Or.inl (by dsimp only [g₁', g₂']; rcases hFar with _ | _ <;> omega0)))
                  | isFalse ha =>
                      have haLt : pos.val < g₁.index.val := by omega0
                      cases Nat.decLt (g₂.index.val + 1) pos.val with
                      | isTrue hb =>
                          rw [deleteStrandGen_lt pos g₁ haLt, deleteStrandGen_gt pos g₂ hb]
                          let g₁' : Generator (n - 1) :=
                            ⟨⟨g₁.index.val - 1, by have := g₁.index.isLt; have := pos.isLt; omega0⟩,
                              g₁.sign⟩
                          let g₂' : Generator (n - 1) :=
                            ⟨⟨g₂.index.val, by have := pos.isLt; omega0⟩, g₂.sign⟩
                          exact Artin.Equivalent.step (Artin.Rewrite.far [] [] g₁' g₂'
                            (Or.inr (by dsimp only [g₁', g₂']; rcases hFar with _ | _ <;> omega0)))
                      | isFalse hb =>
                          have hbLt : pos.val < g₂.index.val := by omega0
                          rw [deleteStrandGen_lt pos g₁ haLt, deleteStrandGen_lt pos g₂ hbLt]
                          let g₁' : Generator (n - 1) :=
                            ⟨⟨g₁.index.val - 1, by have := g₁.index.isLt; have := pos.isLt; omega0⟩,
                              g₁.sign⟩
                          let g₂' : Generator (n - 1) :=
                            ⟨⟨g₂.index.val - 1, by have := g₂.index.isLt; have := pos.isLt; omega0⟩,
                              g₂.sign⟩
                          have hFar' : g₁'.index.val + 1 < g₂'.index.val ∨
                              g₂'.index.val + 1 < g₁'.index.val := by
                            dsimp only [g₁', g₂']
                            rcases hFar with _ | _
                            · exact Or.inl (by omega0)
                            · exact Or.inr (by omega0)
                          exact Artin.Equivalent.step (Artin.Rewrite.far [] [] g₁' g₂' hFar')

private theorem deleteStrand_artin_step {n : Nat} (idx : Fin (n - 2)) (s : CrossingSign)
    (pos : Fin n) :
    Artin.Equivalent
      (deleteStrand pos
        [Artin.Generator.lower idx s, Artin.Generator.upper idx s, Artin.Generator.lower idx s])
      (deleteStrand pos
        [Artin.Generator.upper idx s, Artin.Generator.lower idx s, Artin.Generator.upper idx s]) := by
  let lo := Artin.Generator.lower idx s
  let hi := Artin.Generator.upper idx s
  have hIdxLt : idx.val < n - 1 - 1 := by have := idx.isLt; omega0
  let midGen : Generator (n - 1) := ⟨⟨idx.val, hIdxLt⟩, s⟩
  have hUnfold : ∀ (a b c : Generator n),
      deleteStrand pos [a, b, c] =
        deleteStrandGen pos a ++
        deleteStrandGen (a.permutation.forward pos) b ++
        deleteStrandGen (b.permutation.forward (a.permutation.forward pos)) c := by
    intro a b c
    rw [deleteStrand_cons, deleteStrand_cons, deleteStrand_cons]
    have hN : deleteStrand
        (c.permutation.forward (b.permutation.forward (a.permutation.forward pos))) [] = [] := rfl
    rw [hN, Append.append_nil, Append.append_assoc]
  rw [hUnfold lo hi lo, hUnfold hi lo hi]
  cases decEq pos.val idx.val with
  | isTrue h0 =>
      have hPos : pos = lo.left := Fin.ext h0
      have hLoF : lo.permutation.forward pos = hi.left := by
        rw [hPos, Generator.permutation_left]; exact Fin.ext rfl
      have hHiLoF : hi.permutation.forward (lo.permutation.forward pos) = hi.right := by
        rw [hLoF, Generator.permutation_left]
      have hHiF : hi.permutation.forward pos = pos :=
        Generator.permutation_other hi
          (fun h => by have hv := congrArg Fin.val h; change pos.val = idx.val + 1 at hv; omega0)
          (fun h => by have hv := congrArg Fin.val h; change pos.val = idx.val + 2 at hv; omega0)
      have hLoHiF : lo.permutation.forward (hi.permutation.forward pos) = hi.left := by
        rw [hHiF]; exact hLoF
      rw [hHiLoF, hLoHiF, hLoF, hHiF]
      have hL1 : deleteStrandGen pos lo = [] := by rw [hPos]; exact deleteStrandGen_left lo
      have hL2 : deleteStrandGen hi.left hi = [] := deleteStrandGen_left hi
      have hL3 : deleteStrandGen hi.right lo = [midGen] :=
        deleteStrandGen_gt hi.right lo (by change idx.val + 1 < idx.val + 2; omega0)
      have hR1 : deleteStrandGen pos hi = [midGen] := by
        rw [deleteStrandGen_lt pos hi (by change pos.val < idx.val + 1; omega0)]
        exact congrArg (fun x => [Generator.mk x s])
          (Fin.ext (by change idx.val + 1 - 1 = idx.val; omega0))
      rw [hL1, hL2, hL3, hR1, List.nil_append, List.nil_append, Append.append_nil, Append.append_nil]
      exact Artin.Equivalent.refl _
  | isFalse h0 =>
      cases decEq pos.val (idx.val + 1) with
      | isTrue h1 =>
          have hPosLo : pos = lo.right := Fin.ext h1
          have hPosHi : pos = hi.left := Fin.ext h1
          have hLoF : lo.permutation.forward pos = lo.left := by rw [hPosLo, Generator.permutation_right]
          have hHiLoF : hi.permutation.forward (lo.permutation.forward pos) = lo.left := by
            rw [hLoF]
            exact Generator.permutation_other hi
              (fun h => by have hv := congrArg Fin.val h; change idx.val = idx.val + 1 at hv; omega0)
              (fun h => by have hv := congrArg Fin.val h; change idx.val = idx.val + 2 at hv; omega0)
          have hHiF : hi.permutation.forward pos = hi.right := by rw [hPosHi, Generator.permutation_left]
          have hLoHiF : lo.permutation.forward (hi.permutation.forward pos) = hi.right := by
            rw [hHiF]
            exact Generator.permutation_other lo
              (fun h => by have hv := congrArg Fin.val h; change idx.val + 2 = idx.val at hv; omega0)
              (fun h => by have hv := congrArg Fin.val h; change idx.val + 2 = idx.val + 1 at hv; omega0)
          rw [hHiLoF, hLoHiF, hLoF, hHiF]
          have hL1 : deleteStrandGen pos lo = [] := by rw [hPosLo]; exact deleteStrandGen_right lo
          have hL2 : deleteStrandGen lo.left hi = [midGen] := by
            rw [deleteStrandGen_lt lo.left hi (by change idx.val < idx.val + 1; omega0)]
            exact congrArg (fun x => [Generator.mk x s])
              (Fin.ext (by change idx.val + 1 - 1 = idx.val; omega0))
          have hL3 : deleteStrandGen lo.left lo = [] := deleteStrandGen_left lo
          have hR1 : deleteStrandGen pos hi = [] := by rw [hPosHi]; exact deleteStrandGen_left hi
          have hR2 : deleteStrandGen hi.right lo = [midGen] :=
            deleteStrandGen_gt hi.right lo (by change idx.val + 1 < idx.val + 2; omega0)
          have hR3 : deleteStrandGen hi.right hi = [] := deleteStrandGen_right hi
          rw [hL1, hL2, hL3, hR1, hR2, hR3]
          exact Artin.Equivalent.refl _
      | isFalse h1 =>
          cases decEq pos.val (idx.val + 2) with
          | isTrue h2 =>
              have hPosHi : pos = hi.right := Fin.ext h2
              have hLoF : lo.permutation.forward pos = pos :=
                Generator.permutation_other lo (fun h => h0 (congrArg Fin.val h)) (fun h => h1 (congrArg Fin.val h))
              have hHiLoF : hi.permutation.forward (lo.permutation.forward pos) = hi.left := by
                rw [hLoF, hPosHi, Generator.permutation_right]
              have hHiF : hi.permutation.forward pos = hi.left := by rw [hPosHi, Generator.permutation_right]
              have hLoHiF : lo.permutation.forward (hi.permutation.forward pos) = lo.left := by
                rw [hHiF]
                have hHL : hi.left = lo.right := Fin.ext rfl
                rw [hHL]; exact Generator.permutation_right lo
              rw [hHiLoF, hLoHiF, hLoF, hHiF]
              have hL1 : deleteStrandGen pos lo = [midGen] :=
                deleteStrandGen_gt pos lo (by change idx.val + 1 < pos.val; omega0)
              have hL2 : deleteStrandGen pos hi = [] := by rw [hPosHi]; exact deleteStrandGen_right hi
              have hL3 : deleteStrandGen hi.left lo = [] := by
                have hHL : hi.left = lo.right := Fin.ext rfl
                rw [hHL]; exact deleteStrandGen_right lo
              have hR3 : deleteStrandGen lo.left hi = [midGen] := by
                rw [deleteStrandGen_lt lo.left hi (by change idx.val < idx.val + 1; omega0)]
                exact congrArg (fun x => [Generator.mk x s])
                  (Fin.ext (by change idx.val + 1 - 1 = idx.val; omega0))
              rw [hL1, hL2, hL3, hR3, List.nil_append, List.nil_append,
                Append.append_nil, Append.append_nil]
              exact Artin.Equivalent.refl _
          | isFalse h2 =>
              have hLoF : lo.permutation.forward pos = pos :=
                Generator.permutation_other lo (fun h => h0 (congrArg Fin.val h)) (fun h => h1 (congrArg Fin.val h))
              have hHiF : hi.permutation.forward pos = pos :=
                Generator.permutation_other hi (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))
              rw [hLoF, hHiF, hLoF]
              cases Nat.decLt (idx.val + 2) pos.val with
              | isTrue hGt =>
                  let idx' : Fin (n - 1 - 2) := ⟨idx.val, by have := pos.isLt; omega0⟩
                  have hL : deleteStrandGen pos lo = [Artin.Generator.lower idx' s] :=
                    deleteStrandGen_gt pos lo (by change idx.val + 1 < pos.val; omega0)
                  have hH : deleteStrandGen pos hi = [Artin.Generator.upper idx' s] :=
                    deleteStrandGen_gt pos hi (by change idx.val + 1 + 1 < pos.val; omega0)
                  rw [hL, hH]
                  exact Artin.Equivalent.step (Artin.Rewrite.artin [] [] idx' s)
              | isFalse hGt =>
                  let idx' : Fin (n - 1 - 2) :=
                    ⟨idx.val - 1, by have := idx.isLt; have := pos.isLt; omega0⟩
                  have hL : deleteStrandGen pos lo = [Artin.Generator.lower idx' s] :=
                    deleteStrandGen_lt pos lo (by change pos.val < idx.val; omega0)
                  have hH : deleteStrandGen pos hi = [Artin.Generator.upper idx' s] := by
                    rw [deleteStrandGen_lt pos hi (by change pos.val < idx.val + 1; omega0)]
                    exact congrArg (fun x => [Generator.mk x s])
                      (Fin.ext (by change idx.val + 1 - 1 = idx.val - 1 + 1; omega0))
                  rw [hL, hH]
                  exact Artin.Equivalent.step (Artin.Rewrite.artin [] [] idx' s)

/-- **Artin invariance of strand deletion**: deleting the strand starting at `pos : Fin n` from
Artin-equivalent braid words yields Artin-equivalent `(n - 1)`-strand braid words. -/
theorem deleteStrand_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂)
    (pos : Fin n) :
    Artin.Equivalent (deleteStrand pos w₁) (deleteStrand pos w₂) := by
  induction hEq generalizing pos with
  | refl _ => exact Artin.Equivalent.refl _
  | symm _ ih => exact Artin.Equivalent.symm (ih pos)
  | trans _ _ ih1 ih2 => exact Artin.Equivalent.trans (ih1 pos) (ih2 pos)
  | step hStep =>
      cases hStep with
      | cancel pre suf g =>
          rw [deleteStrand_append, deleteStrand_append, deleteStrand_append]
          have hPerm : (pre ++ [g, g.reverse]).permutation.forward pos =
              pre.permutation.forward pos := by
            have hEqP := Artin.Equivalent.permutationSame
              (Artin.Equivalent.step (Artin.Rewrite.cancel pre [] g))
            rw [Append.append_nil, Append.append_nil] at hEqP
            exact hEqP pos
          rw [hPerm]
          have hMid := (deleteStrand_cancel g (pre.permutation.forward pos)).append_left
            (deleteStrand pos pre)
          rw [Append.append_nil] at hMid
          exact hMid.append_right (deleteStrand (pre.permutation.forward pos) suf)
      | far pre suf g₁ g₂ hFar =>
          rw [deleteStrand_append, deleteStrand_append, deleteStrand_append, deleteStrand_append]
          have hPerm : (pre ++ [g₁, g₂]).permutation.forward pos =
              (pre ++ [g₂, g₁]).permutation.forward pos := by
            have hEqP := Artin.Equivalent.permutationSame
              (Artin.Equivalent.step (Artin.Rewrite.far pre [] g₁ g₂ hFar))
            rw [Append.append_nil, Append.append_nil] at hEqP
            exact hEqP pos
          rw [hPerm]
          exact ((deleteStrand_far g₁ g₂ hFar (pre.permutation.forward pos)).append_left
            (deleteStrand pos pre)).append_right
            (deleteStrand ((pre ++ [g₂, g₁]).permutation.forward pos) suf)
      | artin pre suf idx s =>
          rw [deleteStrand_append, deleteStrand_append, deleteStrand_append, deleteStrand_append]
          have hPerm : (pre ++ [Artin.Generator.lower idx s, Artin.Generator.upper idx s,
                Artin.Generator.lower idx s]).permutation.forward pos =
              (pre ++ [Artin.Generator.upper idx s, Artin.Generator.lower idx s,
                Artin.Generator.upper idx s]).permutation.forward pos := by
            have hEqP := Artin.Equivalent.permutationSame
              (Artin.Equivalent.step (Artin.Rewrite.artin pre [] idx s))
            rw [Append.append_nil, Append.append_nil] at hEqP
            exact hEqP pos
          rw [hPerm]
          exact ((deleteStrand_artin_step idx s (pre.permutation.forward pos)).append_left
            (deleteStrand pos pre)).append_right
            (deleteStrand ((pre ++ [Artin.Generator.upper idx s, Artin.Generator.lower idx s,
              Artin.Generator.upper idx s]).permutation.forward pos) suf)

end

end Purelib.Topology.Knot.Invariants.Milnor
