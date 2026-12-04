module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Ring.Basic
public import Purelib.Data.Vector.Basic
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Quotient-free finite-rank commutative algebras, tensor products, and pure radical towers

Realizes finite-rank commutative unital `K`-algebras, explicit finite field extensions,
tensor products `A ⊗_K B`, single-stage pure radical extensions `B[U]/(U^p - r)`, and
arbitrary-height pure radical towers over `K` using structural `Vector K d` carriers
with zero `Quot`/`Quotient`, zero `funext`, and zero `Classical.choice`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector (map zipWith)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext vector_eq_at map_apply zipWith_apply)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-! ## Structural vector arithmetic and decidable equality -/

/-- Decidable equality on structural vectors `Vec K n`. -/
def vecDecidableEq {K : Type*} [DecidableEq K] : {n : Nat} → DecidableEq (Vec K n)
  | 0, .nil, .nil => isTrue rfl
  | _ + 1, .cons a as, .cons b bs =>
      match decEq a b with
      | isFalse hNe => isFalse fun h => hNe (congrArg (fun v : Vec K (_ + 1) => v 0) h)
      | isTrue hEq =>
          match vecDecidableEq as bs with
          | isFalse hTail => isFalse fun h => hTail (vector_ext fun i =>
              congrArg (fun v : Vec K (_ + 1) => v i.succ) h)
          | isTrue hTail => isTrue (by subst hEq; subst hTail; rfl)

/-- Zero vector of length `n`. -/
@[expose] def vecZero {K : Type*} [Zero K] (n : Nat) : Vec K n :=
  vectorOfFn fun _ => 0

/-- Coordinatewise addition of two vectors. -/
@[expose] def vecAdd {K : Type*} [Add K] {n : Nat} (x y : Vec K n) : Vec K n :=
  zipWith (· + ·) x y

/-- Coordinatewise negation of a vector. -/
@[expose] def vecNeg {K : Type*} [Neg K] {n : Nat} (x : Vec K n) : Vec K n :=
  map (- ·) x

/-- Coordinatewise subtraction of two vectors. -/
@[expose] def vecSub {K : Type*} [Sub K] {n : Nat} (x y : Vec K n) : Vec K n :=
  zipWith (· - ·) x y

/-- Scalar multiplication of a vector. -/
@[expose] def vecSmul {K : Type*} [Mul K] {n : Nat} (c : K) (x : Vec K n) : Vec K n :=
  map (c * ·) x

/-- Standard basis vector with `1` at `i` and `0` elsewhere. -/
@[expose] def unitVec {K : Type*} [Zero K] [One K] {n : Nat} (i : Fin n) : Vec K n :=
  vectorOfFn fun j => if j = i then 1 else 0

@[simp] theorem vecZero_apply {K : Type*} [Zero K] {n : Nat} (i : Fin n) :
    vecZero (K := K) n i = 0 := vectorOfFn_apply _ i

@[simp] theorem vecAdd_apply {K : Type*} [Add K] {n : Nat} (x y : Vec K n) (i : Fin n) :
    vecAdd x y i = x i + y i := zipWith_apply _ x y i

@[simp] theorem vecNeg_apply {K : Type*} [Neg K] {n : Nat} (x : Vec K n) (i : Fin n) :
    vecNeg x i = -(x i) := map_apply _ x i

@[simp] theorem vecSub_apply {K : Type*} [Sub K] {n : Nat} (x y : Vec K n) (i : Fin n) :
    vecSub x y i = x i - y i := zipWith_apply _ x y i

@[simp] theorem vecSmul_apply {K : Type*} [Mul K] {n : Nat} (c : K) (x : Vec K n) (i : Fin n) :
    vecSmul c x i = c * x i := map_apply _ x i

@[simp] theorem unitVec_apply {K : Type*} [Zero K] [One K] {n : Nat} (i j : Fin n) :
    unitVec (K := K) i j = if j = i then 1 else 0 := vectorOfFn_apply _ j

/-- Entrywise coordinate sum of a finite family of vectors. -/
@[expose] def vecSumFin {K : Type*} [CommRing K] {m n : Nat} (f : Fin m → Vec K n) : Vec K n :=
  vectorOfFn fun j => sumFin fun i => f i j

@[simp] theorem vecSumFin_apply {K : Type*} [CommRing K] {m n : Nat} (f : Fin m → Vec K n) (j : Fin n) :
    vecSumFin f j = sumFin fun i => f i j := vectorOfFn_apply _ j

theorem vec_eq_vecSumFin_unitVec {K : Type*} [CommRing K] {n : Nat} (x : Vec K n) :
    x = vecSumFin fun i : Fin n => vecSmul (x i) (unitVec i) := by
  apply vector_ext
  intro j
  rw [vecSumFin_apply]
  calc
    x j = sumFin fun i : Fin n => if i = j then x i else 0 := (sumFin_ite_eq j (fun i => x i)).symm
    _ = sumFin fun i : Fin n => vecSmul (x i) (unitVec i) j := by
        apply sumFin_congr
        intro i
        rw [vecSmul_apply, unitVec_apply]
        by_cases h : i = j
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
        · have h' : j ≠ i := fun eq => h eq.symm
          rw [ite_eq_right h, ite_eq_right h', mul_zero]

/-! ## Product index encoding `Fin d1 × Fin d2 ↔ Fin (d1 * d2)` -/

/-- Pair index `i * d2 + j` inside `Fin (d1 * d2)`. -/
@[expose] def pairIdx {d1 d2 : Nat} (i : Fin d1) (j : Fin d2) : Fin (d1 * d2) :=
  ⟨i.val * d2 + j.val, by
    have h1 : (i.val + 1) * d2 ≤ d1 * d2 := Nat.mul_le_mul_right d2 i.isLt
    have h2 : i.val * d2 + j.val < i.val * d2 + d2 := Nat.add_lt_add_left j.isLt _
    have h3 : i.val * d2 + d2 = (i.val + 1) * d2 := by rw [Nat.succ_mul]
    exact Nat.lt_of_lt_of_le (h3 ▸ h2) h1⟩

/-- First projection from `Fin (d1 * d2)` into `Fin d1`. -/
@[expose] def fstIdx {d1 d2 : Nat} (idx : Fin (d1 * d2)) : Fin d1 :=
  ⟨idx.val / d2, Purelib.Data.Nat.Division.div_lt_of_lt_mul (Nat.mul_comm d1 d2 ▸ idx.isLt)⟩

/-- Second projection from `Fin (d1 * d2)` into `Fin d2`. -/
@[expose] def sndIdx {d1 d2 : Nat} (idx : Fin (d1 * d2)) : Fin d2 :=
  ⟨idx.val % d2, by
    cases d2 with
    | zero =>
        have hLt : idx.val < d1 * 0 := idx.isLt
        omega0
    | succ d2' =>
        exact Nat.mod_lt idx.val (Nat.zero_lt_succ d2')⟩

theorem fstIdx_pairIdx {d1 d2 : Nat} (i : Fin d1) (j : Fin d2) :
    fstIdx (pairIdx i j) = i := by
  apply Fin.ext
  change (i.val * d2 + j.val) / d2 = i.val
  have hd2 : 0 < d2 := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.mul_comm i.val d2, Purelib.Data.Nat.Division.mul_add_div hd2,
    Purelib.Data.Nat.Division.div_eq_of_lt j.isLt, Nat.add_zero]

theorem sndIdx_pairIdx {d1 d2 : Nat} (i : Fin d1) (j : Fin d2) :
    sndIdx (pairIdx i j) = j := by
  apply Fin.ext
  change (i.val * d2 + j.val) % d2 = j.val
  rw [Nat.mul_comm i.val d2, Purelib.Data.Nat.Remainder.mul_add_mod,
    Purelib.Data.Nat.Remainder.mod_eq_of_lt j.isLt]

theorem pairIdx_fst_snd {d1 d2 : Nat} (idx : Fin (d1 * d2)) :
    pairIdx (fstIdx idx) (sndIdx idx) = idx := by
  apply Fin.ext
  change (idx.val / d2) * d2 + idx.val % d2 = idx.val
  have h := Purelib.Data.Nat.Division.mod_add_div idx.val d2
  rw [Nat.mul_comm d2 (idx.val / d2)] at h
  omega0

/-- Row slice `j ↦ x (pairIdx i j)` of a length-`d1 * d2` vector. -/
@[expose] def rowSlice {K : Type*} {d1 d2 : Nat} (x : Vec K (d1 * d2)) (i : Fin d1) : Vec K d2 :=
  vectorOfFn fun j => x (pairIdx i j)

@[simp] theorem rowSlice_apply {K : Type*} {d1 d2 : Nat} (x : Vec K (d1 * d2)) (i : Fin d1) (j : Fin d2) :
    rowSlice x i j = x (pairIdx i j) := vectorOfFn_apply _ j

/-- Assemble a `d1`-family of `d2`-vectors into a single length-`d1 * d2` vector. -/
@[expose] def unflattenVec {K : Type*} {d1 d2 : Nat} (rows : Fin d1 → Vec K d2) : Vec K (d1 * d2) :=
  vectorOfFn fun idx => rows (fstIdx idx) (sndIdx idx)

@[simp] theorem unflattenVec_pairIdx {K : Type*} {d1 d2 : Nat}
    (rows : Fin d1 → Vec K d2) (i : Fin d1) (j : Fin d2) :
    unflattenVec rows (pairIdx i j) = rows i j := by
  rw [unflattenVec, vectorOfFn_apply, fstIdx_pairIdx, sndIdx_pairIdx]

@[simp] theorem rowSlice_unflattenVec {K : Type*} {d1 d2 : Nat}
    (rows : Fin d1 → Vec K d2) (i : Fin d1) :
    rowSlice (unflattenVec rows) i = rows i := by
  apply vector_ext; intro j
  rw [rowSlice_apply, unflattenVec_pairIdx]

theorem unflattenVec_rowSlice {K : Type*} {d1 d2 : Nat} (x : Vec K (d1 * d2)) :
    unflattenVec (rowSlice x) = x := by
  apply vector_ext; intro idx
  rw [unflattenVec, vectorOfFn_apply, rowSlice_apply, pairIdx_fst_snd]

/-! ## Finite-rank commutative algebras and explicit field extensions -/

set_option genInjectivity false in
/-- An explicit rank-`d` commutative unital `K`-algebra on `Vec K d`. -/
structure FinAlgebra (K : Type*) [CommRing K] (d : Nat) where
  /-- Multiplicative unit vector. -/
  one : Vec K d
  /-- Bilinear associative commutative multiplication on `Vec K d`. -/
  mul : Vec K d → Vec K d → Vec K d
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  /-- Commutativity of multiplication. -/
  mul_comm : ∀ x y, mul x y = mul y x
  /-- Left unit law. -/
  one_mul : ∀ x, mul one x = x
  /-- Left distributivity over vector addition. -/
  mul_add_left : ∀ x y z, mul x (vecAdd y z) = vecAdd (mul x y) (mul x z)
  /-- Left `K`-linearity of multiplication. -/
  mul_smul_left : ∀ (c : K) (x y : Vec K d), mul (vecSmul c x) y = vecSmul c (mul x y)

constructive_injectivity FinAlgebra

set_option genInjectivity false in
/-- Element wrapper for a `FinAlgebra K d`, carrying a canonical `CommRing` structure. -/
structure AlgElem {K : Type*} [CommRing K] {d : Nat} (A : FinAlgebra K d) where
  /-- Underlying coordinate vector in `Vec K d`. -/
  val : Vec K d

constructive_injectivity AlgElem

namespace AlgElem

variable {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d}

/-- Coordinatewise equality identifies two algebra elements. -/
theorem ext {x y : AlgElem A} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; exact congrArg AlgElem.mk (vector_ext h)

/-- Vector equality identifies two algebra elements. -/
theorem ext_val {x y : AlgElem A} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Decidable equality on `AlgElem A`. -/
instance [DecidableEq K] : DecidableEq (AlgElem A) := fun x y =>
  match vecDecidableEq x.val y.val with
  | isTrue h => isTrue (ext_val h)
  | isFalse h => isFalse fun eq => h (congrArg AlgElem.val eq)

instance : Zero (AlgElem A) where zero := ⟨vecZero d⟩
instance : One (AlgElem A) where one := ⟨A.one⟩
instance : Add (AlgElem A) where add x y := ⟨vecAdd x.val y.val⟩
instance : Neg (AlgElem A) where neg x := ⟨vecNeg x.val⟩
instance : Sub (AlgElem A) where sub x y := ⟨vecSub x.val y.val⟩
instance : Mul (AlgElem A) where mul x y := ⟨A.mul x.val y.val⟩

@[simp] theorem zero_val : (0 : AlgElem A).val = vecZero d := rfl
@[simp] theorem one_val : (1 : AlgElem A).val = A.one := rfl
@[simp] theorem add_val (x y : AlgElem A) : (x + y).val = vecAdd x.val y.val := rfl
@[simp] theorem neg_val (x : AlgElem A) : (-x).val = vecNeg x.val := rfl
@[simp] theorem sub_val (x y : AlgElem A) : (x - y).val = vecSub x.val y.val := rfl
@[simp] theorem mul_val (x y : AlgElem A) : (x * y).val = A.mul x.val y.val := rfl

/-- Commutative ring structure on `AlgElem A`. -/
instance instCommRing : CommRing (AlgElem A) :=
  Purelib.Algebra.Ring.commRingOfAxioms
    (fun x y z => ext fun i => by
      simp only [add_val, vecAdd_apply]; ring1)
    (fun x => ext fun i => by
      simp only [add_val, zero_val, vecAdd_apply, vecZero_apply]; ring1)
    (fun x => ext fun i => by
      simp only [add_val, neg_val, zero_val, vecAdd_apply, vecNeg_apply, vecZero_apply]; ring1)
    (fun x y z => ext_val (A.mul_assoc x.val y.val z.val))
    (fun x y => ext_val (A.mul_comm x.val y.val))
    (fun x => ext_val (A.one_mul x.val))
    (fun x y z => ext_val (A.mul_add_left x.val y.val z.val))
    (fun x y => x - y)
    (fun x y => ext fun i => by
      simp only [sub_val, add_val, neg_val, vecSub_apply, vecAdd_apply, vecNeg_apply]; ring1)

/-- Scalar action of `K` on `AlgElem A`. -/
@[expose] def smul (c : K) (x : AlgElem A) : AlgElem A := ⟨vecSmul c x.val⟩

/-- Canonical `K`-algebra embedding `c ↦ c • 1`. -/
@[expose] def scalar (c : K) : AlgElem A := smul c 1

/-- Standard basis element `e_i` of `AlgElem A`. -/
@[expose] def basisVec (i : Fin d) : AlgElem A := ⟨unitVec i⟩

@[simp] theorem smul_val (c : K) (x : AlgElem A) : (smul c x).val = vecSmul c x.val := rfl
@[simp] theorem basisVec_val (i : Fin d) : (basisVec (A := A) i).val = unitVec i := rfl

theorem smul_zero (c : K) : smul c (0 : AlgElem A) = 0 :=
  ext fun i => by rw [smul_val, zero_val, vecSmul_apply, vecZero_apply, mul_zero]

theorem zero_smul (x : AlgElem A) : smul (0 : K) x = 0 :=
  ext fun i => by rw [smul_val, zero_val, vecSmul_apply, vecZero_apply, zero_mul]

theorem one_smul (x : AlgElem A) : smul (1 : K) x = x :=
  ext fun i => by rw [smul_val, vecSmul_apply, one_mul]

theorem smul_add (c : K) (x y : AlgElem A) : smul c (x + y) = smul c x + smul c y :=
  ext fun i => by rw [smul_val, add_val, add_val, smul_val, smul_val, vecSmul_apply, vecAdd_apply,
    vecAdd_apply, vecSmul_apply, vecSmul_apply]; ring1

theorem add_smul (c1 c2 : K) (x : AlgElem A) : smul (c1 + c2) x = smul c1 x + smul c2 x :=
  ext fun i => by rw [smul_val, add_val, smul_val, smul_val, vecSmul_apply, vecAdd_apply,
    vecSmul_apply, vecSmul_apply]; ring1

theorem smul_smul (c1 c2 : K) (x : AlgElem A) : smul c1 (smul c2 x) = smul (c1 * c2) x :=
  ext fun i => by rw [smul_val, smul_val, smul_val, vecSmul_apply, vecSmul_apply, vecSmul_apply]; ring1

theorem smul_mul_left (c : K) (x y : AlgElem A) : smul c x * y = smul c (x * y) :=
  ext_val (A.mul_smul_left c x.val y.val)

theorem smul_mul_right (c : K) (x y : AlgElem A) : x * smul c y = smul c (x * y) := by
  rw [mul_comm, smul_mul_left, mul_comm]

theorem scalar_mul_eq_smul (c : K) (x : AlgElem A) : scalar c * x = smul c x := by
  unfold scalar; rw [smul_mul_left, one_mul]

theorem scalar_zero : scalar (A := A) (0 : K) = 0 := zero_smul 1
theorem scalar_one : scalar (A := A) (1 : K) = 1 := one_smul 1
theorem scalar_add (c1 c2 : K) : scalar (A := A) (c1 + c2) = scalar c1 + scalar c2 := add_smul c1 c2 1
theorem scalar_mul (c1 c2 : K) : scalar (A := A) (c1 * c2) = scalar c1 * scalar c2 := by
  rw [scalar_mul_eq_smul]; unfold scalar; rw [smul_smul]
theorem scalar_neg (c : K) : scalar (A := A) (-c) = -(scalar c) :=
  ext fun i => by unfold scalar; rw [smul_val, neg_val, smul_val, vecSmul_apply, vecNeg_apply, vecSmul_apply]; ring1

theorem scalar_pow (c : K) : (k : Nat) → scalar (A := A) (c ^ k) = (scalar c) ^ k
  | 0 => by rw [pow_zero, pow_zero, scalar_one]
  | k + 1 => by rw [pow_succ, pow_succ, scalar_mul, scalar_pow c k]

/-- Coordinate readback of a finite sum of algebra elements. -/
theorem sumFin_val {m : Nat} (f : Fin m → AlgElem A) (j : Fin d) :
    (sumFin f).val j = sumFin fun i => (f i).val j := by
  induction m with
  | zero =>
      change (0 : AlgElem A).val j = 0
      rw [zero_val, vecZero_apply]
  | succ m ih =>
      rw [sumFin_succ, sumFin_succ, add_val, vecAdd_apply, ih (fun i => f i.succ)]

/-- Every algebra element expands uniquely in the standard basis `{basisVec i}`. -/
theorem eq_sumFin_basisVec (x : AlgElem A) :
    x = sumFin fun i : Fin d => smul (x.val i) (basisVec i) := by
  apply ext
  intro j
  rw [sumFin_val]
  have h := congrArg (fun v : Vec K d => v j) (vec_eq_vecSumFin_unitVec x.val)
  rw [vecSumFin_apply] at h
  exact h

/-- Scalar multiplication distributes over `sumFin`. -/
theorem smul_sumFin {m : Nat} (c : K) (f : Fin m → AlgElem A) :
    smul c (sumFin f) = sumFin fun i => smul c (f i) := by
  rw [← scalar_mul_eq_smul, ← sumFin_mul_left]
  apply sumFin_congr; intro i; rw [scalar_mul_eq_smul]

/-- Evaluate a base-field dense polynomial `p : DensePolynomial K` at `x : AlgElem A`. -/
@[expose] def evalDense (p : DensePolynomial K) (x : AlgElem A) : AlgElem A :=
  p.coeffs.foldl (fun acc c => acc * x + scalar c) 0

end AlgElem

/-! ## Bilinear expansion laws for `FinAlgebra.mul` -/

theorem FinAlgebra.mul_zero_left {K : Type*} [CommRing K] {d : Nat} (A : FinAlgebra K d) (x : Vec K d) :
    A.mul (vecZero d) x = vecZero d :=
  congrArg AlgElem.val (zero_mul (⟨x⟩ : AlgElem A))

theorem FinAlgebra.mul_zero_right {K : Type*} [CommRing K] {d : Nat} (A : FinAlgebra K d) (x : Vec K d) :
    A.mul x (vecZero d) = vecZero d :=
  congrArg AlgElem.val (mul_zero (⟨x⟩ : AlgElem A))

theorem FinAlgebra.mul_add_right {K : Type*} [CommRing K] {d : Nat} (A : FinAlgebra K d) (x y z : Vec K d) :
    A.mul (vecAdd x y) z = vecAdd (A.mul x z) (A.mul y z) :=
  congrArg AlgElem.val (add_mul (⟨x⟩ : AlgElem A) ⟨y⟩ ⟨z⟩)

theorem FinAlgebra.mul_smul_right {K : Type*} [CommRing K] {d : Nat} (A : FinAlgebra K d)
    (c : K) (x y : Vec K d) : A.mul x (vecSmul c y) = vecSmul c (A.mul x y) :=
  congrArg AlgElem.val (AlgElem.smul_mul_right c (⟨x⟩ : AlgElem A) ⟨y⟩)

theorem FinAlgebra.mul_sumFin_left {K : Type*} [CommRing K] {d m : Nat} (A : FinAlgebra K d)
    (f : Fin m → Vec K d) (y : Vec K d) (k : Fin d) :
    A.mul (vecSumFin f) y k = sumFin fun i => A.mul (f i) y k := by
  have hL : (⟨vecSumFin f⟩ : AlgElem A) = sumFin fun i => (⟨f i⟩ : AlgElem A) :=
    AlgElem.ext fun j => by rw [AlgElem.sumFin_val, vecSumFin_apply]
  have hMul : (⟨vecSumFin f⟩ : AlgElem A) * ⟨y⟩ = sumFin fun i => (⟨f i⟩ : AlgElem A) * ⟨y⟩ := by
    rw [hL, ← sumFin_mul_right]
  have hAt := congrArg (fun v : AlgElem A => v.val k) hMul
  rw [AlgElem.sumFin_val] at hAt
  exact hAt

theorem FinAlgebra.mul_sumFin_right {K : Type*} [CommRing K] {d m : Nat} (A : FinAlgebra K d)
    (x : Vec K d) (g : Fin m → Vec K d) (k : Fin d) :
    A.mul x (vecSumFin g) k = sumFin fun i => A.mul x (g i) k := by
  rw [A.mul_comm, A.mul_sumFin_left]
  apply sumFin_congr; intro i; rw [A.mul_comm]

theorem FinAlgebra.mul_expand {K : Type*} [CommRing K] {d : Nat} (A : FinAlgebra K d)
    (x y : Vec K d) (k : Fin d) :
    A.mul x y k = sumFin fun i : Fin d => sumFin fun j : Fin d =>
      x i * y j * A.mul (unitVec i) (unitVec j) k := by
  conv_lhs => rw [vec_eq_vecSumFin_unitVec x, vec_eq_vecSumFin_unitVec y]
  rw [A.mul_sumFin_left]
  apply sumFin_congr; intro i
  rw [A.mul_sumFin_right]
  apply sumFin_congr; intro j
  rw [A.mul_smul_left, A.mul_smul_right, vecSmul_apply, vecSmul_apply]
  ring1

/-! ## Explicit finite field extensions `FinFieldExt K d` -/

set_option genInjectivity false in
/-- An explicit finite-degree field extension of `[ExplicitField K]` on `Vec K d`. -/
structure FinFieldExt (K : Type*) [ExplicitField K] (d : Nat) extends FinAlgebra K d where
  /-- Explicit multiplicative inverse on `Vec K d`. -/
  inv : Vec K d → Vec K d
  /-- Zero maps to zero under inversion. -/
  inv_zero : inv (vecZero d) = vecZero d
  /-- Nonzero elements cancel their inverse to `one`. -/
  mul_inv_cancel : ∀ x, x ≠ vecZero d → mul x (inv x) = one
  /-- The multiplicative unit is nonzero. -/
  one_ne_zero : one ≠ vecZero d

constructive_injectivity FinFieldExt

namespace FinFieldExt

variable {K : Type*} [ExplicitField K] {d : Nat} (F : FinFieldExt K d)

/-- `AlgElem` carrier of a `FinFieldExt`. -/
abbrev Elem := AlgElem F.toFinAlgebra

instance : Inv (AlgElem F.toFinAlgebra) where
  inv x := ⟨F.inv x.val⟩

instance : Div (AlgElem F.toFinAlgebra) where
  div x y := x * y⁻¹

theorem inv_val (x : AlgElem F.toFinAlgebra) : x⁻¹.val = F.inv x.val := rfl

theorem mul_inv_cancel_elem (x : AlgElem F.toFinAlgebra) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  apply AlgElem.ext_val
  exact F.mul_inv_cancel x.val (fun h => hx (AlgElem.ext_val h))

theorem inv_ne_zero_elem {x : AlgElem F.toFinAlgebra} (hx : x ≠ 0) : x⁻¹ ≠ 0 := by
  intro hZ
  have h1 := F.mul_inv_cancel_elem x hx
  rw [hZ, mul_zero] at h1
  exact F.one_ne_zero (congrArg AlgElem.val h1.symm)

theorem mul_ne_zero_elem {x y : AlgElem F.toFinAlgebra} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hZ
  have h := congrArg (fun v => (x⁻¹ * v) * y⁻¹) hZ
  have hL : x⁻¹ * (x * y) * y⁻¹ = 1 := by
    calc x⁻¹ * (x * y) * y⁻¹ = (x * x⁻¹) * (y * y⁻¹) := by ring1
    _ = 1 * 1 := by rw [F.mul_inv_cancel_elem x hx, F.mul_inv_cancel_elem y hy]
    _ = 1 := by ring1
  have hR : x⁻¹ * (0 : AlgElem F.toFinAlgebra) * y⁻¹ = 0 := by ring1
  rw [hL, hR] at h
  exact F.one_ne_zero (congrArg AlgElem.val h)

theorem inv_neg_elem [DecidableEq K] (x : AlgElem F.toFinAlgebra) : (-x)⁻¹ = -(x⁻¹) := by
  by_cases hx : x = 0
  · subst hx
    have hNeg0 : -(0 : AlgElem F.toFinAlgebra) = 0 := by ring1
    rw [hNeg0]
    apply AlgElem.ext_val
    change F.inv (vecZero d) = vecNeg (F.inv (vecZero d))
    rw [F.inv_zero]
    apply vector_ext; intro i; rw [vecNeg_apply, vecZero_apply]; ring1
  · have hNegNe : -x ≠ 0 := fun h => hx (by
      have h' := congrArg (- ·) h
      have h1 : -(-x) = x := by ring1
      have h2 : -(0 : AlgElem F.toFinAlgebra) = 0 := by ring1
      rw [h1, h2] at h'; exact h')
    have hProd : (-x) * (-x)⁻¹ = (-x) * -(x⁻¹) := by
      rw [F.mul_inv_cancel_elem (-x) hNegNe]
      calc (1 : AlgElem F.toFinAlgebra) = x * x⁻¹ := (F.mul_inv_cancel_elem x hx).symm
      _ = (-x) * -(x⁻¹) := by ring1
    have hCancel := congrArg (fun v => (-x)⁻¹ * v) hProd
    have hL : (-x)⁻¹ * ((-x) * (-x)⁻¹) = (-x)⁻¹ := by
      calc (-x)⁻¹ * ((-x) * (-x)⁻¹) = ((-x) * (-x)⁻¹) * (-x)⁻¹ := by ring1
      _ = 1 * (-x)⁻¹ := by rw [F.mul_inv_cancel_elem (-x) hNegNe]
      _ = (-x)⁻¹ := by ring1
    have hR : (-x)⁻¹ * ((-x) * -(x⁻¹)) = -(x⁻¹) := by
      calc (-x)⁻¹ * ((-x) * -(x⁻¹)) = ((-x) * (-x)⁻¹) * -(x⁻¹) := by ring1
      _ = 1 * -(x⁻¹) := by rw [F.mul_inv_cancel_elem (-x) hNegNe]
      _ = -(x⁻¹) := by ring1
    rw [hL, hR] at hCancel
    exact hCancel

/-- Explicit field instance on `AlgElem F.toFinAlgebra`. -/
instance instExplicitField [DecidableEq K] : ExplicitField (AlgElem F.toFinAlgebra) where
  div_eq_mul_inv _ _ := rfl
  mul_inv_cancel := F.mul_inv_cancel_elem
  mul_ne_zero := F.mul_ne_zero_elem
  inv_ne_zero := F.inv_ne_zero_elem
  inv_neg := F.inv_neg_elem

/-- The base-field embedding `scalar : K → AlgElem F.toFinAlgebra` is injective. -/
theorem scalar_injective [DecidableEq K] {a b : K}
    (h : AlgElem.scalar (A := F.toFinAlgebra) a = AlgElem.scalar b) : a = b := by
  have hDiff : AlgElem.scalar (A := F.toFinAlgebra) (a - b) = 0 := by
    have hSub : a - b = a + -b := sub_eq_add_neg a b
    rw [hSub, AlgElem.scalar_add, AlgElem.scalar_neg, h]
    ring1
  by_cases hEq : a - b = 0
  · have hId : a = (a - b) + b := by ring1
    rw [hId, hEq, zero_add]
  · exfalso
    have hMul := congrArg (AlgElem.smul (a - b)⁻¹) hDiff
    rw [AlgElem.smul_zero] at hMul
    unfold AlgElem.scalar at hMul
    rw [AlgElem.smul_smul, mul_comm (a - b)⁻¹, ExplicitField.mul_inv_cancel _ hEq, AlgElem.one_smul] at hMul
    exact F.one_ne_zero (congrArg AlgElem.val hMul)

end FinFieldExt

/-! ## Algebra homomorphisms, embeddings, and isomorphisms -/

set_option genInjectivity false in
/-- A unital `K`-algebra homomorphism between two finite-rank `K`-algebras. -/
structure AlgHom {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) where
  /-- Underlying map on algebra elements. -/
  toFun : AlgElem A → AlgElem B
  /-- Preserves the multiplicative identity. -/
  map_one : toFun 1 = 1
  /-- Preserves addition. -/
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  /-- Preserves multiplication. -/
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y
  /-- Preserves `K`-scalar multiplication. -/
  map_smul : ∀ (c : K) (x : AlgElem A), toFun (AlgElem.smul c x) = AlgElem.smul c (toFun x)

constructive_injectivity AlgHom

namespace AlgHom

variable {K : Type*} [CommRing K] {d1 d2 d3 : Nat}
variable {A : FinAlgebra K d1} {B : FinAlgebra K d2} {C : FinAlgebra K d3}

theorem map_zero (f : AlgHom A B) : f.toFun 0 = 0 := by
  have h := f.map_smul 0 (0 : AlgElem A)
  rw [AlgElem.zero_smul, AlgElem.zero_smul] at h
  exact h

theorem map_neg (f : AlgHom A B) (x : AlgElem A) : f.toFun (-x) = -(f.toFun x) := by
  have h := f.map_add (-x) x
  have h0 : -x + x = 0 := by ring1
  rw [h0, f.map_zero] at h
  calc f.toFun (-x) = (f.toFun (-x) + f.toFun x) + -(f.toFun x) := by ring1
  _ = 0 + -(f.toFun x) := by rw [← h]
  _ = -(f.toFun x) := by ring1

theorem map_sub (f : AlgHom A B) (x y : AlgElem A) : f.toFun (x - y) = f.toFun x - f.toFun y := by
  have h1 : x - y = x + -y := by ring1
  have h2 : f.toFun x - f.toFun y = f.toFun x + -(f.toFun y) := by ring1
  rw [h1, h2, f.map_add, f.map_neg]

theorem map_pow (f : AlgHom A B) (x : AlgElem A) : (k : Nat) → f.toFun (x ^ k) = (f.toFun x) ^ k
  | 0 => by rw [pow_zero, pow_zero, f.map_one]
  | k + 1 => by rw [pow_succ, pow_succ, f.map_mul, f.map_pow x k]

theorem map_scalar (f : AlgHom A B) (c : K) : f.toFun (AlgElem.scalar c) = AlgElem.scalar c := by
  unfold AlgElem.scalar
  rw [f.map_smul, f.map_one]

theorem map_sumFin (f : AlgHom A B) : {m : Nat} → (g : Fin m → AlgElem A) →
    f.toFun (sumFin g) = sumFin fun i => f.toFun (g i)
  | 0, _ => f.map_zero
  | _ + 1, g => by rw [sumFin_succ, sumFin_succ, f.map_add, f.map_sumFin (fun i => g i.succ)]

/-- Algebra homomorphisms commute with evaluation of base-field dense polynomials. -/
theorem map_evalDense (f : AlgHom A B) (p : DensePolynomial K) (x : AlgElem A) :
    f.toFun (AlgElem.evalDense p x) = AlgElem.evalDense p (f.toFun x) := by
  unfold AlgElem.evalDense
  suffices h : ∀ (cs : List K) (acc : AlgElem A),
      f.toFun (cs.foldl (fun a c => a * x + AlgElem.scalar c) acc) =
        cs.foldl (fun a c => a * f.toFun x + AlgElem.scalar c) (f.toFun acc) by
    rw [h p.coeffs 0, f.map_zero]
  intro cs
  induction cs with
  | nil => intro acc; rfl
  | cons c rest ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih, f.map_add, f.map_mul, f.map_scalar]

/-- Identity algebra homomorphism. -/
@[expose] def id (A : FinAlgebra K d1) : AlgHom A A where
  toFun := fun x => x
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

/-- Composition of two algebra homomorphisms. -/
@[expose] def comp (g : AlgHom B C) (f : AlgHom A B) : AlgHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]
  map_smul c x := by rw [f.map_smul, g.map_smul]

end AlgHom

set_option genInjectivity false in
/-- An injective `K`-algebra homomorphism. -/
structure AlgEmbedding {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) extends AlgHom A B where
  /-- Injectivity on algebra elements. -/
  injective : ∀ {x y : AlgElem A}, toFun x = toFun y → x = y

constructive_injectivity AlgEmbedding

/-- Compose two algebra embeddings. -/
@[expose] def AlgEmbedding.comp {K : Type*} [CommRing K] {d1 d2 d3 : Nat}
    {A : FinAlgebra K d1} {B : FinAlgebra K d2} {C : FinAlgebra K d3}
    (g : AlgEmbedding B C) (f : AlgEmbedding A B) : AlgEmbedding A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  injective h := f.injective (g.injective h)

set_option genInjectivity false in
/-- An explicit `K`-algebra isomorphism between two finite-rank `K`-algebras. -/
structure AlgIso {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) where
  /-- Forward algebra homomorphism. -/
  toHom : AlgHom A B
  /-- Inverse algebra homomorphism. -/
  invHom : AlgHom B A
  /-- Left inverse identity. -/
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  /-- Right inverse identity. -/
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

constructive_injectivity AlgIso

namespace AlgIso

variable {K : Type*} [CommRing K] {d1 d2 d3 : Nat}
variable {A : FinAlgebra K d1} {B : FinAlgebra K d2} {C : FinAlgebra K d3}

/-- Identity algebra isomorphism. -/
@[expose] def refl (A : FinAlgebra K d1) : AlgIso A A where
  toHom := AlgHom.id A
  invHom := AlgHom.id A
  left_inv _ := rfl
  right_inv _ := rfl

/-- Symmetric inverse of an algebra isomorphism. -/
@[expose] def symm (e : AlgIso A B) : AlgIso B A where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Transitive composition of two algebra isomorphisms. -/
@[expose] def trans (e1 : AlgIso A B) (e2 : AlgIso B C) : AlgIso A C where
  toHom := e2.toHom.comp e1.toHom
  invHom := e1.invHom.comp e2.invHom
  left_inv x := by change e1.invHom.toFun (e2.invHom.toFun (e2.toHom.toFun (e1.toHom.toFun x))) = x
                   rw [e2.left_inv, e1.left_inv]
  right_inv z := by change e2.toHom.toFun (e1.toHom.toFun (e1.invHom.toFun (e2.invHom.toFun z))) = z
                    rw [e1.right_inv, e2.right_inv]

/-- Underlying injective embedding of an algebra isomorphism. -/
@[expose] def toEmbedding (e : AlgIso A B) : AlgEmbedding A B where
  toAlgHom := e.toHom
  injective h := by
    have h' := congrArg e.invHom.toFun h
    rw [e.left_inv, e.left_inv] at h'
    exact h'

end AlgIso

/-! ## Rank-1 base algebra `baseAlg K` -/

/-- The rank-1 base algebra `K` over itself. -/
@[expose] def baseAlg (K : Type*) [CommRing K] : FinAlgebra K 1 where
  one := vectorOfFn fun _ => 1
  mul x y := vectorOfFn fun _ => x ⟨0, Nat.zero_lt_one⟩ * y ⟨0, Nat.zero_lt_one⟩
  mul_assoc x y z := vector_ext fun _ => by
    rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]; ring1
  mul_comm x y := vector_ext fun _ => by rw [vectorOfFn_apply, vectorOfFn_apply]; ring1
  one_mul x := vector_ext fun i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst hi; rw [vectorOfFn_apply, vectorOfFn_apply, one_mul]
  mul_add_left x y z := vector_ext fun _ => by
    rw [vectorOfFn_apply, vecAdd_apply, vecAdd_apply, vectorOfFn_apply, vectorOfFn_apply]; ring1
  mul_smul_left c x y := vector_ext fun _ => by
    rw [vectorOfFn_apply, vecSmul_apply, vecSmul_apply, vectorOfFn_apply]; ring1

/-! ## Tensor product algebra `tensorAlg A B` -/

/-- Pure tensor `x ⊗ y` as a length-`d1 * d2` vector. -/
@[expose] def tensorVec {K : Type*} [Mul K] {d1 d2 : Nat} (x : Vec K d1) (y : Vec K d2) : Vec K (d1 * d2) :=
  unflattenVec fun i => vecSmul (x i) y

@[simp] theorem tensorVec_pairIdx {K : Type*} [Mul K] {d1 d2 : Nat}
    (x : Vec K d1) (y : Vec K d2) (i : Fin d1) (j : Fin d2) :
    tensorVec x y (pairIdx i j) = x i * y j := by
  rw [tensorVec, unflattenVec_pairIdx, vecSmul_apply]

@[simp] theorem rowSlice_tensorVec {K : Type*} [Mul K] {d1 d2 : Nat}
    (x : Vec K d1) (y : Vec K d2) (i : Fin d1) :
    rowSlice (tensorVec x y) i = vecSmul (x i) y :=
  rowSlice_unflattenVec _ i

/-- Multiplication on the tensor product `A ⊗_K B`. -/
@[expose] def tensorMul {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) (x y : Vec K (d1 * d2)) : Vec K (d1 * d2) :=
  unflattenVec fun k => vectorOfFn fun l =>
    sumFin fun i1 : Fin d1 => sumFin fun i2 : Fin d1 =>
      A.mul (unitVec i1) (unitVec i2) k * B.mul (rowSlice x i1) (rowSlice y i2) l

private theorem tensorMul_pairIdx {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) (x y : Vec K (d1 * d2)) (k : Fin d1) (l : Fin d2) :
    tensorMul A B x y (pairIdx k l) =
      sumFin fun i1 : Fin d1 => sumFin fun i2 : Fin d1 =>
        A.mul (unitVec i1) (unitVec i2) k * B.mul (rowSlice x i1) (rowSlice y i2) l := by
  rw [tensorMul, unflattenVec_pairIdx, vectorOfFn_apply]

private theorem rowSlice_tensorMul {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) (x y : Vec K (d1 * d2)) (k : Fin d1) :
    rowSlice (tensorMul A B x y) k =
      vecSumFin fun i1 : Fin d1 => vecSumFin fun i2 : Fin d1 =>
        vecSmul (A.mul (unitVec i1) (unitVec i2) k) (B.mul (rowSlice x i1) (rowSlice y i2)) := by
  apply vector_ext; intro l
  rw [rowSlice_apply, tensorMul_pairIdx, vecSumFin_apply]
  apply sumFin_congr; intro i1
  rw [vecSumFin_apply]
  apply sumFin_congr; intro i2
  rw [vecSmul_apply]

private theorem triple_basis_assoc {K : Type*} [CommRing K] {d1 : Nat} (A : FinAlgebra K d1)
    (i1 i2 i3 k : Fin d1) :
    sumFin (fun m : Fin d1 => A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m) =
      sumFin (fun m : Fin d1 => A.mul (unitVec i1) (unitVec m) k * A.mul (unitVec i2) (unitVec i3) m) := by
  have h1 : A.mul (A.mul (unitVec i1) (unitVec i2)) (unitVec i3) k =
      sumFin fun m : Fin d1 => A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m := by
    conv_lhs => rw [vec_eq_vecSumFin_unitVec (A.mul (unitVec i1) (unitVec i2))]
    rw [A.mul_sumFin_left]
    apply sumFin_congr; intro m
    rw [A.mul_smul_left, vecSmul_apply, mul_comm]
  have h2 : A.mul (unitVec i1) (A.mul (unitVec i2) (unitVec i3)) k =
      sumFin fun m : Fin d1 => A.mul (unitVec i1) (unitVec m) k * A.mul (unitVec i2) (unitVec i3) m := by
    conv_lhs => rw [vec_eq_vecSumFin_unitVec (A.mul (unitVec i2) (unitVec i3))]
    rw [A.mul_sumFin_right]
    apply sumFin_congr; intro m
    rw [A.mul_smul_right, vecSmul_apply, mul_comm]
  rw [← h1, ← h2, A.mul_assoc]

/-- Tensor product commutative `K`-algebra `A ⊗_K B` on `Vec K (d1 * d2)`. -/
def tensorAlg {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) : FinAlgebra K (d1 * d2) where
  one := tensorVec A.one B.one
  mul := tensorMul A B
  mul_assoc x y z := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    generalize fstIdx idx = k; generalize sndIdx idx = l
    rw [tensorMul_pairIdx, tensorMul_pairIdx]
    have hL :
        sumFin (fun m => sumFin (fun i3 => A.mul (unitVec m) (unitVec i3) k *
          B.mul (rowSlice (tensorMul A B x y) m) (rowSlice z i3) l)) =
        sumFin (fun i1 => sumFin (fun i2 => sumFin (fun i3 =>
          (sumFin fun m => A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m) *
            B.mul (B.mul (rowSlice x i1) (rowSlice y i2)) (rowSlice z i3) l))) := by
      have step1 :
          sumFin (fun m => sumFin (fun i3 => A.mul (unitVec m) (unitVec i3) k *
            B.mul (rowSlice (tensorMul A B x y) m) (rowSlice z i3) l)) =
          sumFin (fun m => sumFin (fun i3 => sumFin (fun i1 => sumFin (fun i2 =>
            (A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m) *
              B.mul (B.mul (rowSlice x i1) (rowSlice y i2)) (rowSlice z i3) l)))) := by
        apply sumFin_congr; intro m; apply sumFin_congr; intro i3
        rw [rowSlice_tensorMul, B.mul_sumFin_left, ← sumFin_mul_left]
        apply sumFin_congr; intro i1
        rw [B.mul_sumFin_left, ← sumFin_mul_left]
        apply sumFin_congr; intro i2
        rw [B.mul_smul_left, vecSmul_apply]; ring1
      rw [step1]
      -- Swap sums `(m, i3, i1, i2)` → `(i1, i2, i3, m)`
      rw [sumFin_swap]
      have s2 : ∀ i3,
          sumFin (fun m => sumFin (fun i1 => sumFin (fun i2 =>
            (A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m) *
              B.mul (B.mul (rowSlice x i1) (rowSlice y i2)) (rowSlice z i3) l))) =
          sumFin (fun i1 => sumFin (fun i2 => sumFin (fun m =>
            (A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m) *
              B.mul (B.mul (rowSlice x i1) (rowSlice y i2)) (rowSlice z i3) l))) := by
        intro i3
        rw [sumFin_swap]
        apply sumFin_congr; intro i1
        rw [sumFin_swap]
      calc
        sumFin (fun i3 => sumFin (fun m => sumFin (fun i1 => sumFin (fun i2 =>
            (A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m) *
              B.mul (B.mul (rowSlice x i1) (rowSlice y i2)) (rowSlice z i3) l))))
            = sumFin (fun i3 => sumFin (fun i1 => sumFin (fun i2 => sumFin (fun m =>
                (A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m) *
                  B.mul (B.mul (rowSlice x i1) (rowSlice y i2)) (rowSlice z i3) l)))) :=
              sumFin_congr s2
        _ = sumFin (fun i1 => sumFin (fun i3 => sumFin (fun i2 => sumFin (fun m =>
                (A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m) *
                  B.mul (B.mul (rowSlice x i1) (rowSlice y i2)) (rowSlice z i3) l)))) := sumFin_swap _
        _ = sumFin (fun i1 => sumFin (fun i2 => sumFin (fun i3 => sumFin (fun m =>
                (A.mul (unitVec m) (unitVec i3) k * A.mul (unitVec i1) (unitVec i2) m) *
                  B.mul (B.mul (rowSlice x i1) (rowSlice y i2)) (rowSlice z i3) l)))) := by
              apply sumFin_congr; intro i1; exact sumFin_swap _
        _ = _ := by
              apply sumFin_congr; intro i1; apply sumFin_congr; intro i2; apply sumFin_congr; intro i3
              rw [sumFin_mul_right]
    have hR :
        sumFin (fun i1 => sumFin (fun m => A.mul (unitVec i1) (unitVec m) k *
          B.mul (rowSlice x i1) (rowSlice (tensorMul A B y z) m) l)) =
        sumFin (fun i1 => sumFin (fun i2 => sumFin (fun i3 =>
          (sumFin fun m => A.mul (unitVec i1) (unitVec m) k * A.mul (unitVec i2) (unitVec i3) m) *
            B.mul (rowSlice x i1) (B.mul (rowSlice y i2) (rowSlice z i3)) l))) := by
      apply sumFin_congr; intro i1
      have step1 :
          sumFin (fun m => A.mul (unitVec i1) (unitVec m) k *
            B.mul (rowSlice x i1) (rowSlice (tensorMul A B y z) m) l) =
          sumFin (fun m => sumFin (fun i2 => sumFin (fun i3 =>
            (A.mul (unitVec i1) (unitVec m) k * A.mul (unitVec i2) (unitVec i3) m) *
              B.mul (rowSlice x i1) (B.mul (rowSlice y i2) (rowSlice z i3)) l))) := by
        apply sumFin_congr; intro m
        rw [rowSlice_tensorMul, B.mul_sumFin_right, ← sumFin_mul_left]
        apply sumFin_congr; intro i2
        rw [B.mul_sumFin_right, ← sumFin_mul_left]
        apply sumFin_congr; intro i3
        rw [B.mul_smul_right, vecSmul_apply]; ring1
      rw [step1, sumFin_swap]
      apply sumFin_congr; intro i2
      rw [sumFin_swap]
      apply sumFin_congr; intro i3
      rw [sumFin_mul_right]
    rw [hL, hR]
    apply sumFin_congr; intro i1; apply sumFin_congr; intro i2; apply sumFin_congr; intro i3
    rw [triple_basis_assoc A i1 i2 i3 k, B.mul_assoc]
  mul_comm x y := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    rw [tensorMul_pairIdx, tensorMul_pairIdx, sumFin_swap]
    apply sumFin_congr; intro i1; apply sumFin_congr; intro i2
    rw [A.mul_comm, B.mul_comm]
  one_mul x := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    generalize fstIdx idx = k; generalize sndIdx idx = l
    rw [tensorMul_pairIdx]
    calc
      sumFin (fun i1 => sumFin (fun i2 =>
          A.mul (unitVec i1) (unitVec i2) k * B.mul (rowSlice (tensorVec A.one B.one) i1) (rowSlice x i2) l))
          = sumFin (fun i1 => sumFin (fun i2 =>
              A.mul (unitVec i1) (unitVec i2) k * (A.one i1 * rowSlice x i2 l))) := by
            apply sumFin_congr; intro i1; apply sumFin_congr; intro i2
            rw [rowSlice_tensorVec, B.mul_smul_left, B.one_mul, vecSmul_apply]
      _ = sumFin (fun i2 =>
            (sumFin fun i1 => A.one i1 * A.mul (unitVec i1) (unitVec i2) k) * rowSlice x i2 l) := by
            rw [sumFin_swap]
            apply sumFin_congr; intro i2
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro i1; ring1
      _ = sumFin (fun i2 => A.mul A.one (unitVec i2) k * rowSlice x i2 l) := by
            apply sumFin_congr; intro i2
            congr 1
            conv_rhs => rw [vec_eq_vecSumFin_unitVec A.one]
            rw [A.mul_sumFin_left]
            apply sumFin_congr; intro i1
            rw [A.mul_smul_left, vecSmul_apply]
      _ = sumFin (fun i2 => if i2 = k then rowSlice x i2 l else 0) := by
            apply sumFin_congr; intro i2
            rw [A.one_mul, unitVec_apply]
            by_cases h : i2 = k
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
            · have h' : k ≠ i2 := fun e => h e.symm
              rw [ite_eq_right h, ite_eq_right h', zero_mul]
      _ = rowSlice x k l := sumFin_ite_eq k (fun i2 => rowSlice x i2 l)
      _ = x (pairIdx k l) := rowSlice_apply x k l
  mul_add_left x y z := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    generalize fstIdx idx = k; generalize sndIdx idx = l
    rw [vecAdd_apply, tensorMul_pairIdx, tensorMul_pairIdx, tensorMul_pairIdx, ← sumFin_add]
    apply sumFin_congr; intro i1
    rw [← sumFin_add]
    apply sumFin_congr; intro i2
    have hRow : rowSlice (vecAdd y z) i2 = vecAdd (rowSlice y i2) (rowSlice z i2) :=
      vector_ext fun j => by rw [rowSlice_apply, vecAdd_apply, vecAdd_apply, rowSlice_apply, rowSlice_apply]
    rw [hRow, B.mul_add_left, vecAdd_apply]; ring1
  mul_smul_left c x y := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    generalize fstIdx idx = k; generalize sndIdx idx = l
    rw [vecSmul_apply, tensorMul_pairIdx, tensorMul_pairIdx, ← sumFin_mul_left]
    apply sumFin_congr; intro i1
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro i2
    have hRow : rowSlice (vecSmul c x) i1 = vecSmul c (rowSlice x i1) :=
      vector_ext fun j => by rw [rowSlice_apply, vecSmul_apply, vecSmul_apply, rowSlice_apply]
    rw [hRow, B.mul_smul_left, vecSmul_apply]; ring1

/-- Pure tensor element `x ⊗ y` in `tensorAlg A B`. -/
@[expose] def tensorPure {K : Type*} [CommRing K] {d1 d2 : Nat}
    {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (x : AlgElem A) (y : AlgElem B) : AlgElem (tensorAlg A B) :=
  ⟨tensorVec x.val y.val⟩

theorem tensorPure_mul {K : Type*} [CommRing K] {d1 d2 : Nat}
    {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (x1 x2 : AlgElem A) (y1 y2 : AlgElem B) :
    tensorPure x1 y1 * tensorPure x2 y2 = tensorPure (x1 * x2) (y1 * y2) := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx]
  generalize fstIdx idx = k; generalize sndIdx idx = l
  change tensorMul A B (tensorVec x1.val y1.val) (tensorVec x2.val y2.val) (pairIdx k l) =
    tensorVec (A.mul x1.val x2.val) (B.mul y1.val y2.val) (pairIdx k l)
  rw [tensorMul_pairIdx, tensorVec_pairIdx, A.mul_expand x1.val x2.val k, ← sumFin_mul_right]
  apply sumFin_congr; intro i1
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro i2
  rw [rowSlice_tensorVec, rowSlice_tensorVec, B.mul_smul_left, B.mul_smul_right,
    vecSmul_apply, vecSmul_apply]
  ring1

/-- Left canonical algebra homomorphism `A → A ⊗_K B` (`x ↦ x ⊗ 1`). -/
@[expose] def tensorInl {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) : AlgHom A (tensorAlg A B) where
  toFun x := tensorPure x 1
  map_one := by unfold tensorPure tensorAlg; rfl
  map_add x y := AlgElem.ext fun idx => by
    rw [← pairIdx_fst_snd idx]
    change tensorVec (vecAdd x.val y.val) B.one _ =
      vecAdd (tensorVec x.val B.one) (tensorVec y.val B.one) _
    rw [vecAdd_apply, tensorVec_pairIdx, tensorVec_pairIdx, tensorVec_pairIdx, vecAdd_apply]; ring1
  map_mul x y := by
    rw [tensorPure_mul, one_mul]
  map_smul c x := AlgElem.ext fun idx => by
    rw [← pairIdx_fst_snd idx]
    change tensorVec (vecSmul c x.val) B.one _ = vecSmul c (tensorVec x.val B.one) _
    rw [vecSmul_apply, tensorVec_pairIdx, tensorVec_pairIdx, vecSmul_apply]; ring1

/-- Right canonical algebra homomorphism `B → A ⊗_K B` (`y ↦ 1 ⊗ y`). -/
@[expose] def tensorInr {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) : AlgHom B (tensorAlg A B) where
  toFun y := tensorPure 1 y
  map_one := by unfold tensorPure tensorAlg; rfl
  map_add y1 y2 := AlgElem.ext fun idx => by
    rw [← pairIdx_fst_snd idx]
    change tensorVec A.one (vecAdd y1.val y2.val) _ =
      vecAdd (tensorVec A.one y1.val) (tensorVec A.one y2.val) _
    rw [vecAdd_apply, tensorVec_pairIdx, tensorVec_pairIdx, tensorVec_pairIdx, vecAdd_apply]; ring1
  map_mul y1 y2 := by
    rw [tensorPure_mul, one_mul]
  map_smul c y := AlgElem.ext fun idx => by
    rw [← pairIdx_fst_snd idx]
    change tensorVec A.one (vecSmul c y.val) _ = vecSmul c (tensorVec A.one y.val) _
    rw [vecSmul_apply, tensorVec_pairIdx, tensorVec_pairIdx, vecSmul_apply]; ring1

/-- If `B.one` has a coordinate equal to `1`, then `tensorInl : A → A ⊗_K B` is injective. -/
theorem tensorInl_injective {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) {j0 : Fin d2} (hB1 : B.one j0 = 1) :
    ∀ {x y : AlgElem A}, (tensorInl A B).toFun x = (tensorInl A B).toFun y → x = y := by
  intro x y hEq
  apply AlgElem.ext; intro i
  have hAt := congrArg (fun v : AlgElem (tensorAlg A B) => v.val (pairIdx i j0)) hEq
  change tensorVec x.val B.one (pairIdx i j0) = tensorVec y.val B.one (pairIdx i j0) at hAt
  rw [tensorVec_pairIdx, tensorVec_pairIdx, hB1, mul_one, mul_one] at hAt
  exact hAt

/-- If `A.one` has a coordinate equal to `1`, then `tensorInr : B → A ⊗_K B` is injective. -/
theorem tensorInr_injective {K : Type*} [CommRing K] {d1 d2 : Nat}
    (A : FinAlgebra K d1) (B : FinAlgebra K d2) {i0 : Fin d1} (hA1 : A.one i0 = 1) :
    ∀ {x y : AlgElem B}, (tensorInr A B).toFun x = (tensorInr A B).toFun y → x = y := by
  intro x y hEq
  apply AlgElem.ext; intro j
  have hAt := congrArg (fun v : AlgElem (tensorAlg A B) => v.val (pairIdx i0 j)) hEq
  change tensorVec A.one x.val (pairIdx i0 j) = tensorVec A.one y.val (pairIdx i0 j) at hAt
  rw [tensorVec_pairIdx, tensorVec_pairIdx, hA1, one_mul, one_mul] at hAt
  exact hAt

/-- Universal bilinear lift `A ⊗_K B → C` from `f : A → C` and `g : B → C`. -/
def tensorLift {K : Type*} [CommRing K] {d1 d2 d3 : Nat}
    {A : FinAlgebra K d1} {B : FinAlgebra K d2} {C : FinAlgebra K d3}
    (f : AlgHom A C) (g : AlgHom B C) : AlgHom (tensorAlg A B) C where
  toFun z := sumFin fun i : Fin d1 => f.toFun (AlgElem.basisVec i) * g.toFun ⟨rowSlice z.val i⟩
  map_one := by
    have hEach : ∀ i : Fin d1,
        f.toFun (AlgElem.basisVec i) * g.toFun ⟨rowSlice (tensorVec A.one B.one) i⟩ =
          f.toFun (AlgElem.smul (A.one i) (AlgElem.basisVec i)) := by
      intro i
      have hR : (⟨rowSlice (tensorVec A.one B.one) i⟩ : AlgElem B) = AlgElem.scalar (A.one i) :=
        AlgElem.ext_val (rowSlice_tensorVec A.one B.one i)
      rw [hR, g.map_scalar, mul_comm, AlgElem.scalar_mul_eq_smul, f.map_smul]
    calc
      sumFin (fun i => f.toFun (AlgElem.basisVec i) * g.toFun ⟨rowSlice (tensorVec A.one B.one) i⟩)
          = sumFin (fun i => f.toFun (AlgElem.smul (A.one i) (AlgElem.basisVec i))) := sumFin_congr hEach
      _ = f.toFun (sumFin fun i => AlgElem.smul (A.one i) (AlgElem.basisVec i)) := (f.map_sumFin _).symm
      _ = f.toFun 1 := congrArg f.toFun (AlgElem.eq_sumFin_basisVec (1 : AlgElem A)).symm
      _ = 1 := f.map_one
  map_add z1 z2 := by
    rw [← sumFin_add]
    apply sumFin_congr; intro i
    have hRow : (⟨rowSlice (vecAdd z1.val z2.val) i⟩ : AlgElem B) =
        ⟨rowSlice z1.val i⟩ + ⟨rowSlice z2.val i⟩ :=
      AlgElem.ext fun j => by rw [AlgElem.add_val, vecAdd_apply, rowSlice_apply, rowSlice_apply,
        rowSlice_apply, vecAdd_apply]
    rw [AlgElem.add_val, hRow, g.map_add, mul_add]
  map_mul z1 z2 := by
    have hL :
        sumFin (fun k => f.toFun (AlgElem.basisVec k) * g.toFun ⟨rowSlice (tensorMul A B z1.val z2.val) k⟩) =
        sumFin (fun i1 => sumFin (fun i2 =>
          (sumFin fun k => AlgElem.smul (A.mul (unitVec i1) (unitVec i2) k) (f.toFun (AlgElem.basisVec k))) *
            (g.toFun ⟨rowSlice z1.val i1⟩ * g.toFun ⟨rowSlice z2.val i2⟩))) := by
      have s1 : ∀ k : Fin d1,
          f.toFun (AlgElem.basisVec k) * g.toFun ⟨rowSlice (tensorMul A B z1.val z2.val) k⟩ =
          sumFin fun i1 => sumFin fun i2 =>
            AlgElem.smul (A.mul (unitVec i1) (unitVec i2) k) (f.toFun (AlgElem.basisVec k)) *
              (g.toFun ⟨rowSlice z1.val i1⟩ * g.toFun ⟨rowSlice z2.val i2⟩) := by
        intro k
        have hRow : (⟨rowSlice (tensorMul A B z1.val z2.val) k⟩ : AlgElem B) =
            sumFin fun i1 => sumFin fun i2 =>
              AlgElem.smul (A.mul (unitVec i1) (unitVec i2) k)
                ((⟨rowSlice z1.val i1⟩ : AlgElem B) * ⟨rowSlice z2.val i2⟩) := by
          apply AlgElem.ext; intro l
          rw [AlgElem.sumFin_val, rowSlice_tensorMul, vecSumFin_apply]
          apply sumFin_congr; intro i1
          rw [AlgElem.sumFin_val, vecSumFin_apply]
          apply sumFin_congr; intro i2
          rw [AlgElem.smul_val, AlgElem.mul_val]
        rw [hRow, g.map_sumFin, ← sumFin_mul_left]
        apply sumFin_congr; intro i1
        rw [g.map_sumFin, ← sumFin_mul_left]
        apply sumFin_congr; intro i2
        rw [g.map_smul, g.map_mul, AlgElem.smul_mul_right, AlgElem.smul_mul_left]
      rw [sumFin_congr s1, sumFin_swap]
      apply sumFin_congr; intro i1
      rw [sumFin_swap]
      apply sumFin_congr; intro i2
      rw [sumFin_mul_right]
    have hBasisMul : ∀ i1 i2 : Fin d1,
        sumFin (fun k => AlgElem.smul (A.mul (unitVec i1) (unitVec i2) k) (f.toFun (AlgElem.basisVec k))) =
          f.toFun (AlgElem.basisVec i1) * f.toFun (AlgElem.basisVec i2) := by
      intro i1 i2
      calc
        sumFin (fun k => AlgElem.smul (A.mul (unitVec i1) (unitVec i2) k) (f.toFun (AlgElem.basisVec k)))
            = sumFin (fun k => f.toFun (AlgElem.smul (A.mul (unitVec i1) (unitVec i2) k) (AlgElem.basisVec k))) :=
              sumFin_congr fun k => (f.map_smul _ _).symm
        _ = f.toFun (sumFin fun k => AlgElem.smul (A.mul (unitVec i1) (unitVec i2) k) (AlgElem.basisVec k)) :=
              (f.map_sumFin _).symm
        _ = f.toFun (AlgElem.basisVec i1 * AlgElem.basisVec i2) :=
              congrArg f.toFun (AlgElem.eq_sumFin_basisVec (AlgElem.basisVec i1 * AlgElem.basisVec i2)).symm
        _ = f.toFun (AlgElem.basisVec i1) * f.toFun (AlgElem.basisVec i2) := f.map_mul _ _
    change sumFin (fun k => f.toFun (AlgElem.basisVec k) * g.toFun ⟨rowSlice (tensorMul A B z1.val z2.val) k⟩) = _
    rw [hL]
    calc
      sumFin (fun i1 => sumFin (fun i2 =>
          (sumFin fun k => AlgElem.smul (A.mul (unitVec i1) (unitVec i2) k) (f.toFun (AlgElem.basisVec k))) *
            (g.toFun ⟨rowSlice z1.val i1⟩ * g.toFun ⟨rowSlice z2.val i2⟩)))
          = sumFin (fun i1 => sumFin (fun i2 =>
              (f.toFun (AlgElem.basisVec i1) * g.toFun ⟨rowSlice z1.val i1⟩) *
              (f.toFun (AlgElem.basisVec i2) * g.toFun ⟨rowSlice z2.val i2⟩))) := by
            apply sumFin_congr; intro i1; apply sumFin_congr; intro i2
            rw [hBasisMul i1 i2]; ring1
      _ = (sumFin fun i1 => f.toFun (AlgElem.basisVec i1) * g.toFun ⟨rowSlice z1.val i1⟩) *
          (sumFin fun i2 => f.toFun (AlgElem.basisVec i2) * g.toFun ⟨rowSlice z2.val i2⟩) := by
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro i1
            rw [sumFin_mul_left]
  map_smul c z := by
    rw [AlgElem.smul_sumFin]
    apply sumFin_congr; intro i
    have hRow : (⟨rowSlice (vecSmul c z.val) i⟩ : AlgElem B) = AlgElem.smul c ⟨rowSlice z.val i⟩ :=
      AlgElem.ext fun j => by rw [AlgElem.smul_val, vecSmul_apply, rowSlice_apply, rowSlice_apply, vecSmul_apply]
    rw [AlgElem.smul_val, hRow, g.map_smul, AlgElem.smul_mul_right]

theorem tensorLift_pure {K : Type*} [CommRing K] {d1 d2 d3 : Nat}
    {A : FinAlgebra K d1} {B : FinAlgebra K d2} {C : FinAlgebra K d3}
    (f : AlgHom A C) (g : AlgHom B C) (x : AlgElem A) (y : AlgElem B) :
    (tensorLift f g).toFun (tensorPure x y) = f.toFun x * g.toFun y := by
  change sumFin (fun i => f.toFun (AlgElem.basisVec i) * g.toFun ⟨rowSlice (tensorVec x.val y.val) i⟩) = _
  have hEach : ∀ i : Fin d1,
      f.toFun (AlgElem.basisVec i) * g.toFun ⟨rowSlice (tensorVec x.val y.val) i⟩ =
        f.toFun (AlgElem.smul (x.val i) (AlgElem.basisVec i)) * g.toFun y := by
    intro i
    have hR : (⟨rowSlice (tensorVec x.val y.val) i⟩ : AlgElem B) = AlgElem.smul (x.val i) y :=
      AlgElem.ext_val (rowSlice_tensorVec x.val y.val i)
    rw [hR, g.map_smul, AlgElem.smul_mul_right, ← AlgElem.smul_mul_left, ← f.map_smul]
  rw [sumFin_congr hEach, sumFin_mul_right, ← f.map_sumFin, ← AlgElem.eq_sumFin_basisVec x]

/-! ## Single-stage pure radical extension `B[U] / (U^p - r)` -/

/-- Slot-`m` product for `B[U] / (U^p - r)`. -/
@[expose] def radicalSlotMul {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (r : AlgElem B)
    (x y : Vec K (p * d)) (m : Fin p) : AlgElem B :=
  sumFin fun a : Fin p => sumFin fun b : Fin p =>
    if a.val + b.val = m.val then (⟨rowSlice x a⟩ : AlgElem B) * ⟨rowSlice y b⟩
    else if a.val + b.val = m.val + p then r * ((⟨rowSlice x a⟩ : AlgElem B) * ⟨rowSlice y b⟩)
    else 0

private theorem radicalStep_mul_assoc_aux {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (r : AlgElem B)
    (x y z : Vec K (p * d)) (m : Fin p) :
    radicalSlotMul B p r (unflattenVec fun k => (radicalSlotMul B p r x y k).val) z m =
      radicalSlotMul B p r x (unflattenVec fun k => (radicalSlotMul B p r y z k).val) m := by
  -- Express both sides as the symmetric triple sum over `(a, b, c) : Fin p × Fin p × Fin p`
  let term3 (a b c : Fin p) : AlgElem B :=
    let prod := ((⟨rowSlice x a⟩ : AlgElem B) * ⟨rowSlice y b⟩) * ⟨rowSlice z c⟩
    if a.val + b.val + c.val = m.val then prod
    else if a.val + b.val + c.val = m.val + p then r * prod
    else if a.val + b.val + c.val = m.val + 2 * p then (r * r) * prod
    else 0
  have hLHS : radicalSlotMul B p r (unflattenVec fun k => (radicalSlotMul B p r x y k).val) z m =
      sumFin fun a : Fin p => sumFin fun b : Fin p => sumFin fun c : Fin p => term3 a b c := by
    change sumFin (fun k : Fin p => sumFin fun c : Fin p =>
      if k.val + c.val = m.val then
        (⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r x y k').val) k⟩ : AlgElem B) * ⟨rowSlice z c⟩
      else if k.val + c.val = m.val + p then
        r * ((⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r x y k').val) k⟩ : AlgElem B) * ⟨rowSlice z c⟩)
      else 0) = _
    let lhsTerm : Fin p → Fin p → Fin p → Fin p → AlgElem B := fun k c a b =>
      let prod := ((⟨rowSlice x a⟩ : AlgElem B) * ⟨rowSlice y b⟩) * ⟨rowSlice z c⟩
      if k.val + c.val = m.val then
        (if a.val + b.val = k.val then prod else if a.val + b.val = k.val + p then r * prod else 0)
      else if k.val + c.val = m.val + p then
        (if a.val + b.val = k.val then r * prod else if a.val + b.val = k.val + p then (r * r) * prod else 0)
      else 0
    have s1 : ∀ k c : Fin p,
        (if k.val + c.val = m.val then
          (⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r x y k').val) k⟩ : AlgElem B) * ⟨rowSlice z c⟩
         else if k.val + c.val = m.val + p then
          r * ((⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r x y k').val) k⟩ : AlgElem B) * ⟨rowSlice z c⟩)
         else 0) =
        sumFin fun a : Fin p => sumFin fun b : Fin p => lhsTerm k c a b := by
      intro k c
      have hSl : (⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r x y k').val) k⟩ : AlgElem B) =
          radicalSlotMul B p r x y k := AlgElem.ext_val (rowSlice_unflattenVec _ k)
      rw [hSl]
      unfold radicalSlotMul
      dsimp only [lhsTerm]
      by_cases h1 : k.val + c.val = m.val
      · rw [ite_eq_left h1, ← sumFin_mul_right]
        apply sumFin_congr; intro a; rw [← sumFin_mul_right]; apply sumFin_congr; intro b
        rw [ite_eq_left h1]
        by_cases h2 : a.val + b.val = k.val
        · rw [ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : a.val + b.val = k.val + p
          · rw [ite_eq_left h3, ite_eq_left h3]; ring1
          · rw [ite_eq_right h3, ite_eq_right h3, zero_mul]
      · rw [ite_eq_right h1]
        by_cases h1' : k.val + c.val = m.val + p
        · rw [ite_eq_left h1', ← sumFin_mul_right, ← sumFin_mul_left]
          apply sumFin_congr; intro a; rw [← sumFin_mul_right, ← sumFin_mul_left]; apply sumFin_congr; intro b
          rw [ite_eq_right h1, ite_eq_left h1']
          by_cases h2 : a.val + b.val = k.val
          · rw [ite_eq_left h2, ite_eq_left h2]
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : a.val + b.val = k.val + p
            · rw [ite_eq_left h3, ite_eq_left h3]; ring1
            · rw [ite_eq_right h3, ite_eq_right h3, zero_mul, mul_zero]
        · rw [ite_eq_right h1']
          symm
          calc
            sumFin (fun a : Fin p => sumFin fun b : Fin p =>
              if k.val + c.val = m.val then _ else if k.val + c.val = m.val + p then _ else (0 : AlgElem B))
                = sumFin (fun _ : Fin p => sumFin fun _ : Fin p => (0 : AlgElem B)) := by
                  apply sumFin_congr; intro a; apply sumFin_congr; intro b
                  rw [ite_eq_right h1, ite_eq_right h1']
            _ = 0 := by rw [sumFin_congr (fun _ => sumFin_zero), sumFin_zero]
    rw [sumFin_congr (fun k => sumFin_congr (fun c => s1 k c))]
    rw [sumFin_swap]
    have hSwap : ∀ c : Fin p,
        sumFin (fun k : Fin p => sumFin fun a : Fin p => sumFin fun b : Fin p => lhsTerm k c a b) =
        sumFin (fun a : Fin p => sumFin fun b : Fin p => term3 a b c) := by
      intro c
      rw [sumFin_swap]
      apply sumFin_congr; intro a
      rw [sumFin_swap]
      apply sumFin_congr; intro b
      let k0 : Fin p := if h : a.val + b.val < p then ⟨a.val + b.val, h⟩ else ⟨a.val + b.val - p, by omega0⟩
      have hk0_eq : ∀ k : Fin p, lhsTerm k c a b = if k = k0 then term3 a b c else 0 := by
        intro k
        dsimp only [lhsTerm]
        by_cases hk : k = k0
        · subst hk; rw [ite_eq_left rfl]
          dsimp only [term3]
          by_cases hab : a.val + b.val < p
          · have hk0Eq : k0 = ⟨a.val + b.val, hab⟩ := dite_eq_left hab
            rw [hk0Eq]; dsimp only
            rw [ite_eq_left rfl]
            by_cases hc1 : a.val + b.val + c.val = m.val
            · rw [ite_eq_left hc1, ite_eq_left hc1]
            · rw [ite_eq_right hc1, ite_eq_right hc1]
              by_cases hc2 : a.val + b.val + c.val = m.val + p
              · rw [ite_eq_left hc2, ite_eq_left hc2, ite_eq_left rfl]
              · have hc3 : a.val + b.val + c.val ≠ m.val + 2 * p := by omega0
                rw [ite_eq_right hc2, ite_eq_right hc2, ite_eq_right hc3]
          · have hk0Eq : k0 = ⟨a.val + b.val - p, by omega0⟩ := dite_eq_right hab
            rw [hk0Eq]; dsimp only
            have hNe1 : a.val + b.val ≠ a.val + b.val - p := by omega0
            have hEq2 : a.val + b.val = a.val + b.val - p + p := by omega0
            have hc1 : a.val + b.val + c.val ≠ m.val := by omega0
            rw [ite_eq_right hc1]
            by_cases hc2 : a.val + b.val - p + c.val = m.val
            · have hc2' : a.val + b.val + c.val = m.val + p := by omega0
              rw [ite_eq_left hc2, ite_eq_left hc2', ite_eq_right hNe1, ite_eq_left hEq2]
            · have hc2' : a.val + b.val + c.val ≠ m.val + p := by omega0
              rw [ite_eq_right hc2, ite_eq_right hc2']
              by_cases hc3 : a.val + b.val - p + c.val = m.val + p
              · have hc3' : a.val + b.val + c.val = m.val + 2 * p := by omega0
                rw [ite_eq_left hc3, ite_eq_left hc3', ite_eq_right hNe1, ite_eq_left hEq2]
              · have hc3' : a.val + b.val + c.val ≠ m.val + 2 * p := by omega0
                rw [ite_eq_right hc3, ite_eq_right hc3']
        · rw [ite_eq_right hk]
          have hNe1 : a.val + b.val ≠ k.val := fun h => hk (Fin.ext (by
            dsimp only [k0]; rw [dite_eq_left (by omega0)]; exact h.symm))
          have hNe2 : a.val + b.val ≠ k.val + p := fun h => hk (Fin.ext (by
            dsimp only [k0]; rw [dite_eq_right (by omega0)]; dsimp only; omega0))
          by_cases h1 : k.val + c.val = m.val
          · rw [ite_eq_left h1, ite_eq_right hNe1, ite_eq_right hNe2]
          · rw [ite_eq_right h1]
            by_cases h2 : k.val + c.val = m.val + p
            · rw [ite_eq_left h2, ite_eq_right hNe1, ite_eq_right hNe2]
            · rw [ite_eq_right h2]
      rw [sumFin_congr hk0_eq, sumFin_ite_eq k0 (fun _ => term3 a b c)]
    rw [sumFin_congr hSwap, sumFin_swap]
    apply sumFin_congr; intro a; exact sumFin_swap _
  have hRHS : radicalSlotMul B p r x (unflattenVec fun k => (radicalSlotMul B p r y z k).val) m =
      sumFin fun a : Fin p => sumFin fun b : Fin p => sumFin fun c : Fin p => term3 a b c := by
    change sumFin (fun a : Fin p => sumFin fun k : Fin p =>
      if a.val + k.val = m.val then
        (⟨rowSlice x a⟩ : AlgElem B) * ⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r y z k').val) k⟩
      else if a.val + k.val = m.val + p then
        r * ((⟨rowSlice x a⟩ : AlgElem B) * ⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r y z k').val) k⟩)
      else 0) = _
    apply sumFin_congr; intro a
    let rhsTerm : Fin p → Fin p → Fin p → AlgElem B := fun k b c =>
      let prod := ((⟨rowSlice x a⟩ : AlgElem B) * ⟨rowSlice y b⟩) * ⟨rowSlice z c⟩
      if a.val + k.val = m.val then
        (if b.val + c.val = k.val then prod else if b.val + c.val = k.val + p then r * prod else 0)
      else if a.val + k.val = m.val + p then
        (if b.val + c.val = k.val then r * prod else if b.val + c.val = k.val + p then (r * r) * prod else 0)
      else 0
    have s1 : ∀ k : Fin p,
        (if a.val + k.val = m.val then
          (⟨rowSlice x a⟩ : AlgElem B) * ⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r y z k').val) k⟩
         else if a.val + k.val = m.val + p then
          r * ((⟨rowSlice x a⟩ : AlgElem B) * ⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r y z k').val) k⟩)
         else 0) =
        sumFin fun b : Fin p => sumFin fun c : Fin p => rhsTerm k b c := by
      intro k
      have hSl : (⟨rowSlice (unflattenVec fun k' => (radicalSlotMul B p r y z k').val) k⟩ : AlgElem B) =
          radicalSlotMul B p r y z k := AlgElem.ext_val (rowSlice_unflattenVec _ k)
      rw [hSl]
      unfold radicalSlotMul
      dsimp only [rhsTerm]
      by_cases h1 : a.val + k.val = m.val
      · rw [ite_eq_left h1, ← sumFin_mul_left]
        apply sumFin_congr; intro b; rw [← sumFin_mul_left]; apply sumFin_congr; intro c
        rw [ite_eq_left h1]
        by_cases h2 : b.val + c.val = k.val
        · rw [ite_eq_left h2, ite_eq_left h2]; ring1
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : b.val + c.val = k.val + p
          · rw [ite_eq_left h3, ite_eq_left h3]; ring1
          · rw [ite_eq_right h3, ite_eq_right h3, mul_zero]
      · rw [ite_eq_right h1]
        by_cases h1' : a.val + k.val = m.val + p
        · rw [ite_eq_left h1', ← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_congr; intro b; rw [← sumFin_mul_left, ← sumFin_mul_left]; apply sumFin_congr; intro c
          rw [ite_eq_right h1, ite_eq_left h1']
          by_cases h2 : b.val + c.val = k.val
          · rw [ite_eq_left h2, ite_eq_left h2]; ring1
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : b.val + c.val = k.val + p
            · rw [ite_eq_left h3, ite_eq_left h3]; ring1
            · rw [ite_eq_right h3, ite_eq_right h3, mul_zero, mul_zero]
        · rw [ite_eq_right h1']
          symm
          calc
            sumFin (fun b : Fin p => sumFin fun c : Fin p =>
              if a.val + k.val = m.val then _ else if a.val + k.val = m.val + p then _ else (0 : AlgElem B))
                = sumFin (fun _ : Fin p => sumFin fun _ : Fin p => (0 : AlgElem B)) := by
                  apply sumFin_congr; intro b; apply sumFin_congr; intro c
                  rw [ite_eq_right h1, ite_eq_right h1']
            _ = 0 := by rw [sumFin_congr (fun _ => sumFin_zero), sumFin_zero]
    rw [sumFin_congr s1, sumFin_swap]
    apply sumFin_congr; intro b
    rw [sumFin_swap]
    apply sumFin_congr; intro c
    let k0 : Fin p := if h : b.val + c.val < p then ⟨b.val + c.val, h⟩ else ⟨b.val + c.val - p, by omega0⟩
    have hk0_eq : ∀ k : Fin p, rhsTerm k b c = if k = k0 then term3 a b c else 0 := by
      intro k
      dsimp only [rhsTerm]
      by_cases hk : k = k0
      · subst hk; rw [ite_eq_left rfl]
        dsimp only [term3]
        by_cases hbc : b.val + c.val < p
        · have hk0Eq : k0 = ⟨b.val + c.val, hbc⟩ := dite_eq_left hbc
          rw [hk0Eq]; dsimp only
          rw [ite_eq_left rfl]
          by_cases ha1 : a.val + (b.val + c.val) = m.val
          · have ha1' : a.val + b.val + c.val = m.val := by omega0
            rw [ite_eq_left ha1, ite_eq_left ha1']
          · have ha1' : a.val + b.val + c.val ≠ m.val := by omega0
            rw [ite_eq_right ha1, ite_eq_right ha1']
            by_cases ha2 : a.val + (b.val + c.val) = m.val + p
            · have ha2' : a.val + b.val + c.val = m.val + p := by omega0
              rw [ite_eq_left ha2, ite_eq_left ha2', ite_eq_left rfl]
            · have ha2' : a.val + b.val + c.val ≠ m.val + p := by omega0
              have ha3' : a.val + b.val + c.val ≠ m.val + 2 * p := by omega0
              rw [ite_eq_right ha2, ite_eq_right ha2', ite_eq_right ha3']
        · have hk0Eq : k0 = ⟨b.val + c.val - p, by omega0⟩ := dite_eq_right hbc
          rw [hk0Eq]; dsimp only
          have hNe1 : b.val + c.val ≠ b.val + c.val - p := by omega0
          have hEq2 : b.val + c.val = b.val + c.val - p + p := by omega0
          have ha1' : a.val + b.val + c.val ≠ m.val := by omega0
          rw [ite_eq_right ha1']
          by_cases ha2 : a.val + (b.val + c.val - p) = m.val
          · have ha2' : a.val + b.val + c.val = m.val + p := by omega0
            rw [ite_eq_left ha2, ite_eq_left ha2', ite_eq_right hNe1, ite_eq_left hEq2]
          · have ha2' : a.val + b.val + c.val ≠ m.val + p := by omega0
            rw [ite_eq_right ha2, ite_eq_right ha2']
            by_cases ha3 : a.val + (b.val + c.val - p) = m.val + p
            · have ha3' : a.val + b.val + c.val = m.val + 2 * p := by omega0
              rw [ite_eq_left ha3, ite_eq_left ha3', ite_eq_right hNe1, ite_eq_left hEq2]
            · have ha3' : a.val + b.val + c.val ≠ m.val + 2 * p := by omega0
              rw [ite_eq_right ha3, ite_eq_right ha3']
      · rw [ite_eq_right hk]
        have hNe1 : b.val + c.val ≠ k.val := fun h => hk (Fin.ext (by
          dsimp only [k0]; rw [dite_eq_left (by omega0)]; exact h.symm))
        have hNe2 : b.val + c.val ≠ k.val + p := fun h => hk (Fin.ext (by
          dsimp only [k0]; rw [dite_eq_right (by omega0)]; dsimp only; omega0))
        by_cases h1 : a.val + k.val = m.val
        · rw [ite_eq_left h1, ite_eq_right hNe1, ite_eq_right hNe2]
        · rw [ite_eq_right h1]
          by_cases h2 : a.val + k.val = m.val + p
          · rw [ite_eq_left h2, ite_eq_right hNe1, ite_eq_right hNe2]
          · rw [ite_eq_right h2]
    rw [sumFin_congr hk0_eq, sumFin_ite_eq k0 (fun _ => term3 a b c)]
  rw [hLHS, hRHS]

/-- Pure radical extension `B[U] / (U^p - r)` realized concretely on `Vec K (p * d)`. -/
def radicalStepAlg {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (hp : 1 ≤ p) (r : AlgElem B) : FinAlgebra K (p * d) where
  one := unflattenVec fun k : Fin p => if k.val = 0 then B.one else vecZero d
  mul x y := unflattenVec fun m => (radicalSlotMul B p r x y m).val
  mul_assoc x y z := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    rw [unflattenVec_pairIdx, unflattenVec_pairIdx]
    exact congrArg (fun e : AlgElem B => e.val (sndIdx idx)) (radicalStep_mul_assoc_aux B p r x y z (fstIdx idx))
  mul_comm x y := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    rw [unflattenVec_pairIdx, unflattenVec_pairIdx]
    apply congrArg (fun e : AlgElem B => e.val (sndIdx idx))
    unfold radicalSlotMul
    rw [sumFin_swap]
    apply sumFin_congr; intro a; apply sumFin_congr; intro b
    rw [Nat.add_comm b.val a.val, mul_comm (⟨rowSlice x b⟩ : AlgElem B)]
  one_mul x := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    rw [unflattenVec_pairIdx]
    have hSlot : radicalSlotMul B p r
        (unflattenVec fun k : Fin p => if k.val = 0 then B.one else vecZero d) x (fstIdx idx) =
        ⟨rowSlice x (fstIdx idx)⟩ := by
      unfold radicalSlotMul
      let oneVec := unflattenVec fun k : Fin p => if k.val = 0 then B.one else vecZero d
      have hZero : ∀ a : Fin p,
          sumFin (fun b : Fin p =>
            if a.val + b.val = (fstIdx idx).val then (⟨rowSlice oneVec a⟩ : AlgElem B) * ⟨rowSlice x b⟩
            else if a.val + b.val = (fstIdx idx).val + p then
              r * ((⟨rowSlice oneVec a⟩ : AlgElem B) * ⟨rowSlice x b⟩)
            else 0) =
          if a = ⟨0, hp⟩ then ⟨rowSlice x (fstIdx idx)⟩ else 0 := by
        intro a
        dsimp only [oneVec]
        rw [rowSlice_unflattenVec]
        by_cases ha : a = ⟨0, hp⟩
        · subst ha; rw [ite_eq_left rfl, ite_eq_left rfl]
          have hB : ∀ b : Fin p,
              (if 0 + b.val = (fstIdx idx).val then (1 : AlgElem B) * ⟨rowSlice x b⟩
               else if 0 + b.val = (fstIdx idx).val + p then r * ((1 : AlgElem B) * ⟨rowSlice x b⟩) else 0) =
              if b = fstIdx idx then ⟨rowSlice x (fstIdx idx)⟩ else 0 := by
            intro b
            have hNotP : 0 + b.val ≠ (fstIdx idx).val + p := by omega0
            by_cases hb : b = fstIdx idx
            · subst hb; rw [ite_eq_left rfl, ite_eq_left (Nat.zero_add _), one_mul]
            · have hNe : 0 + b.val ≠ (fstIdx idx).val := fun h => hb (Fin.ext (by omega0))
              rw [ite_eq_right hb, ite_eq_right hNe, ite_eq_right hNotP]
          exact (sumFin_congr hB).trans (sumFin_ite_eq (fstIdx idx) (fun _ => (⟨rowSlice x (fstIdx idx)⟩ : AlgElem B)))
        · have haVal : a.val ≠ 0 := fun h => ha (Fin.ext h)
          rw [ite_eq_right ha, ite_eq_right haVal]
          calc
            sumFin (fun b : Fin p =>
              if a.val + b.val = (fstIdx idx).val then (0 : AlgElem B) * ⟨rowSlice x b⟩
              else if a.val + b.val = (fstIdx idx).val + p then r * ((0 : AlgElem B) * ⟨rowSlice x b⟩) else 0)
                = sumFin (fun _ : Fin p => (0 : AlgElem B)) := by
                  apply sumFin_congr; intro b
                  by_cases h1 : a.val + b.val = (fstIdx idx).val
                  · rw [ite_eq_left h1, zero_mul]
                  · rw [ite_eq_right h1]
                    by_cases h2 : a.val + b.val = (fstIdx idx).val + p
                    · rw [ite_eq_left h2, zero_mul, mul_zero]
                    · rw [ite_eq_right h2]
            _ = 0 := sumFin_zero
      exact (sumFin_congr hZero).trans (sumFin_ite_eq ⟨0, hp⟩ (fun _ => (⟨rowSlice x (fstIdx idx)⟩ : AlgElem B)))
    rw [hSlot, rowSlice_apply]
  mul_add_left x y z := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    rw [vecAdd_apply, unflattenVec_pairIdx, unflattenVec_pairIdx, unflattenVec_pairIdx]
    have hEq : radicalSlotMul B p r x (vecAdd y z) (fstIdx idx) =
        radicalSlotMul B p r x y (fstIdx idx) + radicalSlotMul B p r x z (fstIdx idx) := by
      unfold radicalSlotMul
      rw [← sumFin_add]
      apply sumFin_congr; intro a
      rw [← sumFin_add]
      apply sumFin_congr; intro b
      have hRow : (⟨rowSlice (vecAdd y z) b⟩ : AlgElem B) = ⟨rowSlice y b⟩ + ⟨rowSlice z b⟩ :=
        AlgElem.ext fun j => by rw [AlgElem.add_val, vecAdd_apply, rowSlice_apply, rowSlice_apply,
          rowSlice_apply, vecAdd_apply]
      rw [hRow]
      by_cases h1 : a.val + b.val = (fstIdx idx).val
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]; ring1
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : a.val + b.val = (fstIdx idx).val + p
        · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]; ring1
        · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2, add_zero]
    have hAt := congrArg (fun e : AlgElem B => e.val (sndIdx idx)) hEq
    rw [AlgElem.add_val, vecAdd_apply] at hAt
    exact hAt
  mul_smul_left c x y := by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    rw [vecSmul_apply, unflattenVec_pairIdx, unflattenVec_pairIdx]
    have hEq : radicalSlotMul B p r (vecSmul c x) y (fstIdx idx) =
        AlgElem.smul c (radicalSlotMul B p r x y (fstIdx idx)) := by
      unfold radicalSlotMul
      rw [AlgElem.smul_sumFin]
      apply sumFin_congr; intro a
      rw [AlgElem.smul_sumFin]
      apply sumFin_congr; intro b
      have hRow : (⟨rowSlice (vecSmul c x) a⟩ : AlgElem B) = AlgElem.smul c ⟨rowSlice x a⟩ :=
        AlgElem.ext fun j => by rw [AlgElem.smul_val, vecSmul_apply, rowSlice_apply, rowSlice_apply, vecSmul_apply]
      rw [hRow]
      by_cases h1 : a.val + b.val = (fstIdx idx).val
      · rw [ite_eq_left h1, ite_eq_left h1, AlgElem.smul_mul_left]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : a.val + b.val = (fstIdx idx).val + p
        · rw [ite_eq_left h2, ite_eq_left h2, AlgElem.smul_mul_left, AlgElem.smul_mul_right]
        · rw [ite_eq_right h2, ite_eq_right h2, AlgElem.smul_zero]
    have hAt := congrArg (fun e : AlgElem B => e.val (sndIdx idx)) hEq
    rw [AlgElem.smul_val, vecSmul_apply] at hAt
    exact hAt

theorem radicalStepAlg_one {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (hp : 1 ≤ p) (r : AlgElem B) :
    (radicalStepAlg B p hp r).one = unflattenVec fun k : Fin p => if k.val = 0 then B.one else vecZero d := by rfl

theorem radicalStepAlg_mul {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (hp : 1 ≤ p) (r : AlgElem B) (x y : Vec K (p * d)) :
    (radicalStepAlg B p hp r).mul x y = unflattenVec fun m => (radicalSlotMul B p r x y m).val := by rfl

/-- Extract the `k`-th `B`-coefficient of an element of `radicalStepAlg B p hp r`. -/
@[expose] def radicalSlot {K : Type*} [CommRing K] {d : Nat}
    {B : FinAlgebra K d} {p : Nat} {hp : 1 ≤ p} {r : AlgElem B}
    (x : AlgElem (radicalStepAlg B p hp r)) (k : Fin p) : AlgElem B :=
  ⟨rowSlice x.val k⟩

/-- Canonical base inclusion `B ↪ B[U]/(U^p - r)` placing `b` at slot `0`. -/
@[expose] def radicalBaseIncl {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (hp : 1 ≤ p) (r : AlgElem B) :
    AlgHom B (radicalStepAlg B p hp r) where
  toFun b := ⟨unflattenVec fun k : Fin p => if k.val = 0 then b.val else vecZero d⟩
  map_one := AlgElem.ext_val (radicalStepAlg_one B p hp r).symm
  map_add b1 b2 := AlgElem.ext fun idx => by
    rw [← pairIdx_fst_snd idx]
    change (unflattenVec fun k : Fin p => if k.val = 0 then (b1 + b2).val else vecZero d)
        (pairIdx (fstIdx idx) (sndIdx idx)) =
      (vecAdd (unflattenVec fun k : Fin p => if k.val = 0 then b1.val else vecZero d)
              (unflattenVec fun k : Fin p => if k.val = 0 then b2.val else vecZero d))
        (pairIdx (fstIdx idx) (sndIdx idx))
    rw [vecAdd_apply, unflattenVec_pairIdx, unflattenVec_pairIdx, unflattenVec_pairIdx]
    by_cases h0 : (fstIdx idx).val = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, AlgElem.add_val, vecAdd_apply]
    · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, vecZero_apply, add_zero]
  map_mul b1 b2 := by
    apply AlgElem.ext; intro idx
    rw [← pairIdx_fst_snd idx]
    change (unflattenVec fun k : Fin p => if k.val = 0 then (b1 * b2).val else vecZero d)
        (pairIdx (fstIdx idx) (sndIdx idx)) =
      ((radicalStepAlg B p hp r).mul
        (unflattenVec fun k : Fin p => if k.val = 0 then b1.val else vecZero d)
        (unflattenVec fun k : Fin p => if k.val = 0 then b2.val else vecZero d))
        (pairIdx (fstIdx idx) (sndIdx idx))
    rw [radicalStepAlg_mul, unflattenVec_pairIdx, unflattenVec_pairIdx]
    have hSlot : radicalSlotMul B p r
        (unflattenVec fun k : Fin p => if k.val = 0 then b1.val else vecZero d)
        (unflattenVec fun k : Fin p => if k.val = 0 then b2.val else vecZero d) (fstIdx idx) =
        if (fstIdx idx).val = 0 then b1 * b2 else 0 := by
      unfold radicalSlotMul
      have hA : ∀ a : Fin p,
          sumFin (fun b : Fin p =>
            if a.val + b.val = (fstIdx idx).val then
              (⟨rowSlice (unflattenVec fun k : Fin p => if k.val = 0 then b1.val else vecZero d) a⟩ : AlgElem B) *
                ⟨rowSlice (unflattenVec fun k : Fin p => if k.val = 0 then b2.val else vecZero d) b⟩
            else if a.val + b.val = (fstIdx idx).val + p then
              r * ((⟨rowSlice (unflattenVec fun k : Fin p => if k.val = 0 then b1.val else vecZero d) a⟩ : AlgElem B) *
                ⟨rowSlice (unflattenVec fun k : Fin p => if k.val = 0 then b2.val else vecZero d) b⟩)
            else 0) =
          if a = ⟨0, hp⟩ then (if (fstIdx idx).val = 0 then b1 * b2 else 0) else 0 := by
        intro a
        rw [rowSlice_unflattenVec]
        by_cases ha : a = ⟨0, hp⟩
        · subst ha; rw [ite_eq_left rfl, ite_eq_left rfl]
          have hB : ∀ b : Fin p,
              (if 0 + b.val = (fstIdx idx).val then
                b1 * ⟨rowSlice (unflattenVec fun k : Fin p => if k.val = 0 then b2.val else vecZero d) b⟩
               else if 0 + b.val = (fstIdx idx).val + p then
                r * (b1 * ⟨rowSlice (unflattenVec fun k : Fin p => if k.val = 0 then b2.val else vecZero d) b⟩)
               else 0) =
              if b = ⟨0, hp⟩ then (if (fstIdx idx).val = 0 then b1 * b2 else 0) else 0 := by
            intro b
            rw [rowSlice_unflattenVec]
            by_cases hb : b = ⟨0, hp⟩
            · subst hb; rw [ite_eq_left rfl, ite_eq_left rfl]
              dsimp only
              have hNotP : (0 : Nat) + 0 ≠ (fstIdx idx).val + p := by omega0
              by_cases hm : (fstIdx idx).val = 0
              · rw [ite_eq_left hm, ite_eq_left hm.symm]
              · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.symm), ite_eq_right hNotP]
            · have hbVal : b.val ≠ 0 := fun h => hb (Fin.ext h)
              rw [ite_eq_right hb, ite_eq_right hbVal]
              by_cases h1 : 0 + b.val = (fstIdx idx).val
              · rw [ite_eq_left h1]; exact mul_zero b1
              · rw [ite_eq_right h1]
                by_cases h2 : 0 + b.val = (fstIdx idx).val + p
                · rw [ite_eq_left h2]
                  change r * (b1 * (0 : AlgElem B)) = 0
                  rw [mul_zero, mul_zero]
                · rw [ite_eq_right h2]
          rw [sumFin_congr hB, sumFin_ite_eq ⟨0, hp⟩ _]
        · have haVal : a.val ≠ 0 := fun h => ha (Fin.ext h)
          rw [ite_eq_right ha, ite_eq_right haVal]
          calc
            sumFin (fun b : Fin p =>
              if a.val + b.val = (fstIdx idx).val then (0 : AlgElem B) * _
              else if a.val + b.val = (fstIdx idx).val + p then r * ((0 : AlgElem B) * _) else 0)
                = sumFin (fun _ : Fin p => (0 : AlgElem B)) := by
                  apply sumFin_congr; intro b
                  by_cases h1 : a.val + b.val = (fstIdx idx).val
                  · rw [ite_eq_left h1, zero_mul]
                  · rw [ite_eq_right h1]
                    by_cases h2 : a.val + b.val = (fstIdx idx).val + p
                    · rw [ite_eq_left h2, zero_mul, mul_zero]
                    · rw [ite_eq_right h2]
            _ = 0 := sumFin_zero
      rw [sumFin_congr hA, sumFin_ite_eq ⟨0, hp⟩ _]
    rw [hSlot]
    by_cases h0 : (fstIdx idx).val = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]; rfl
  map_smul c b := AlgElem.ext fun idx => by
    rw [← pairIdx_fst_snd idx]
    change (unflattenVec fun k : Fin p => if k.val = 0 then (AlgElem.smul c b).val else vecZero d)
        (pairIdx (fstIdx idx) (sndIdx idx)) =
      (vecSmul c (unflattenVec fun k : Fin p => if k.val = 0 then b.val else vecZero d))
        (pairIdx (fstIdx idx) (sndIdx idx))
    rw [vecSmul_apply, unflattenVec_pairIdx, unflattenVec_pairIdx]
    by_cases h0 : (fstIdx idx).val = 0
    · rw [ite_eq_left h0, ite_eq_left h0, AlgElem.smul_val, vecSmul_apply]
    · rw [ite_eq_right h0, ite_eq_right h0, vecZero_apply, mul_zero]

theorem radicalBaseIncl_injective {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (hp : 1 ≤ p) (r : AlgElem B) :
    ∀ {x y : AlgElem B}, (radicalBaseIncl B p hp r).toFun x = (radicalBaseIncl B p hp r).toFun y → x = y := by
  intro x y hEq
  apply AlgElem.ext; intro j
  have hAt := congrArg (fun v : AlgElem (radicalStepAlg B p hp r) => v.val (pairIdx ⟨0, hp⟩ j)) hEq
  change (unflattenVec fun k : Fin p => if k.val = 0 then x.val else vecZero d) (pairIdx ⟨0, hp⟩ j) =
    (unflattenVec fun k : Fin p => if k.val = 0 then y.val else vecZero d) (pairIdx ⟨0, hp⟩ j) at hAt
  rw [unflattenVec_pairIdx, unflattenVec_pairIdx, ite_eq_left rfl, ite_eq_left rfl] at hAt
  exact hAt

/-- The formal radical generator `U` of `B[U]/(U^p - r)` for `2 ≤ p`. -/
@[expose] def radicalGen {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (hp : 2 ≤ p) (r : AlgElem B) :
    AlgElem (radicalStepAlg B p (Nat.le_trans (Nat.le_succ 1) hp) r) :=
  ⟨unflattenVec fun k : Fin p => if k.val = 1 then B.one else vecZero d⟩

/-- Multiplying an element of `B[U]/(U^p - r)` by a single-slot monomial `b * U^t` (`t < p`). -/
theorem radicalGen_pow_lt {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (hp : 2 ≤ p) (r : AlgElem B) :
    (k : Nat) → (hk : k < p) →
      (radicalGen B p hp r) ^ k =
        ⟨unflattenVec fun m : Fin p => if m.val = k then B.one else vecZero d⟩
  | 0, _ => by rw [pow_zero]; exact AlgElem.ext_val (radicalStepAlg_one B p (Nat.le_trans (Nat.le_succ 1) hp) r)
  | k + 1, hk => by
      have ih := radicalGen_pow_lt B p hp r k (Nat.lt_of_succ_lt hk)
      rw [pow_succ, ih]
      apply AlgElem.ext; intro idx
      rw [← pairIdx_fst_snd idx, AlgElem.mul_val, radicalStepAlg_mul]
      change (unflattenVec fun m => (radicalSlotMul B p r
        (unflattenVec fun m' : Fin p => if m'.val = k then B.one else vecZero d)
        (unflattenVec fun m' : Fin p => if m'.val = 1 then B.one else vecZero d) m).val)
          (pairIdx (fstIdx idx) (sndIdx idx)) =
        (unflattenVec fun m : Fin p => if m.val = k + 1 then B.one else vecZero d) (pairIdx (fstIdx idx) (sndIdx idx))
      rw [unflattenVec_pairIdx, unflattenVec_pairIdx]
      have hSlot : radicalSlotMul B p r
          (unflattenVec fun m : Fin p => if m.val = k then B.one else vecZero d)
          (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) (fstIdx idx) =
          if (fstIdx idx).val = k + 1 then 1 else 0 := by
        unfold radicalSlotMul
        have hA : ∀ a : Fin p,
            sumFin (fun b : Fin p =>
              if a.val + b.val = (fstIdx idx).val then
                (⟨rowSlice (unflattenVec fun m : Fin p => if m.val = k then B.one else vecZero d) a⟩ : AlgElem B) *
                  ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩
              else if a.val + b.val = (fstIdx idx).val + p then
                r * ((⟨rowSlice (unflattenVec fun m : Fin p => if m.val = k then B.one else vecZero d) a⟩ : AlgElem B) *
                  ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩)
              else 0) =
            if a = ⟨k, Nat.lt_of_succ_lt hk⟩ then (if (fstIdx idx).val = k + 1 then 1 else 0) else 0 := by
          intro a
          rw [rowSlice_unflattenVec]
          by_cases ha : a = ⟨k, Nat.lt_of_succ_lt hk⟩
          · subst ha; rw [ite_eq_left rfl, ite_eq_left rfl]
            have hB : ∀ b : Fin p,
                (if k + b.val = (fstIdx idx).val then
                  (1 : AlgElem B) *
                    ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩
                 else if k + b.val = (fstIdx idx).val + p then
                  r * ((1 : AlgElem B) *
                    ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩)
                 else 0) =
                if b = ⟨1, hp⟩ then (if (fstIdx idx).val = k + 1 then 1 else 0) else 0 := by
              intro b
              rw [rowSlice_unflattenVec]
              by_cases hb : b = ⟨1, hp⟩
              · subst hb; rw [ite_eq_left rfl, ite_eq_left rfl]
                have hNotP : k + 1 ≠ (fstIdx idx).val + p := by omega0
                by_cases hm : (fstIdx idx).val = k + 1
                · rw [ite_eq_left hm, ite_eq_left hm.symm, one_mul]; rfl
                · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.symm), ite_eq_right hNotP]
              · have hbVal : b.val ≠ 1 := fun h => hb (Fin.ext h)
                rw [ite_eq_right hb, ite_eq_right hbVal]
                by_cases h1 : k + b.val = (fstIdx idx).val
                · rw [ite_eq_left h1]; exact mul_zero (1 : AlgElem B)
                · rw [ite_eq_right h1]
                  by_cases h2 : k + b.val = (fstIdx idx).val + p
                  · rw [ite_eq_left h2]
                    change r * ((1 : AlgElem B) * (0 : AlgElem B)) = 0
                    rw [mul_zero, mul_zero]
                  · rw [ite_eq_right h2]
            change sumFin (fun b : Fin p =>
              if k + b.val = (fstIdx idx).val then
                (1 : AlgElem B) *
                  ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩
              else if k + b.val = (fstIdx idx).val + p then
                r * ((1 : AlgElem B) *
                  ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩)
              else 0) = _
            rw [sumFin_congr hB, sumFin_ite_eq ⟨1, hp⟩ _]
          · have haVal : a.val ≠ k := fun h => ha (Fin.ext h)
            rw [ite_eq_right ha, ite_eq_right haVal]
            calc
              sumFin (fun b : Fin p =>
                if a.val + b.val = (fstIdx idx).val then (0 : AlgElem B) * _
                else if a.val + b.val = (fstIdx idx).val + p then r * ((0 : AlgElem B) * _) else 0)
                  = sumFin (fun _ : Fin p => (0 : AlgElem B)) := by
                    apply sumFin_congr; intro b
                    by_cases h1 : a.val + b.val = (fstIdx idx).val
                    · rw [ite_eq_left h1, zero_mul]
                    · rw [ite_eq_right h1]
                      by_cases h2 : a.val + b.val = (fstIdx idx).val + p
                      · rw [ite_eq_left h2, zero_mul, mul_zero]
                      · rw [ite_eq_right h2]
              _ = 0 := sumFin_zero
        rw [sumFin_congr hA, sumFin_ite_eq ⟨k, Nat.lt_of_succ_lt hk⟩ _]
      rw [hSlot]
      by_cases hm : (fstIdx idx).val = k + 1
      · rw [ite_eq_left hm, ite_eq_left hm]; rfl
      · rw [ite_eq_right hm, ite_eq_right hm]; rfl

/-- Fundamental defining relation `U ^ p = r` in `radicalStepAlg B p hp r`. -/
theorem radicalGen_pow_eq {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (hp : 2 ≤ p) (r : AlgElem B) :
    (radicalGen B p hp r) ^ p = (radicalBaseIncl B p (Nat.le_trans (Nat.le_succ 1) hp) r).toFun r := by
  have hpPred : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp)
  have hPrev := radicalGen_pow_lt B p hp r (p - 1) (by omega0)
  have hPowSplit : (radicalGen B p hp r) ^ p = (radicalGen B p hp r) ^ (p - 1) * radicalGen B p hp r := by
    calc (radicalGen B p hp r) ^ p = (radicalGen B p hp r) ^ (p - 1 + 1) := congrArg _ hpPred.symm
    _ = (radicalGen B p hp r) ^ (p - 1) * radicalGen B p hp r := pow_succ _ _
  rw [hPowSplit, hPrev]
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx, AlgElem.mul_val, radicalStepAlg_mul]
  change (unflattenVec fun m => (radicalSlotMul B p r
    (unflattenVec fun m' : Fin p => if m'.val = p - 1 then B.one else vecZero d)
    (unflattenVec fun m' : Fin p => if m'.val = 1 then B.one else vecZero d) m).val)
      (pairIdx (fstIdx idx) (sndIdx idx)) =
    (unflattenVec fun m : Fin p => if m.val = 0 then r.val else vecZero d) (pairIdx (fstIdx idx) (sndIdx idx))
  rw [unflattenVec_pairIdx, unflattenVec_pairIdx]
  have hSlot : radicalSlotMul B p r
      (unflattenVec fun m : Fin p => if m.val = p - 1 then B.one else vecZero d)
      (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) (fstIdx idx) =
      if (fstIdx idx).val = 0 then r else 0 := by
    unfold radicalSlotMul
    have hA : ∀ a : Fin p,
        sumFin (fun b : Fin p =>
          if a.val + b.val = (fstIdx idx).val then
            (⟨rowSlice (unflattenVec fun m : Fin p => if m.val = p - 1 then B.one else vecZero d) a⟩ : AlgElem B) *
              ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩
          else if a.val + b.val = (fstIdx idx).val + p then
            r * ((⟨rowSlice (unflattenVec fun m : Fin p => if m.val = p - 1 then B.one else vecZero d) a⟩ : AlgElem B) *
              ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩)
          else 0) =
        if a = ⟨p - 1, by omega0⟩ then (if (fstIdx idx).val = 0 then r else 0) else 0 := by
      intro a
      rw [rowSlice_unflattenVec]
      by_cases ha : a = ⟨p - 1, by omega0⟩
      · subst ha; rw [ite_eq_left rfl, ite_eq_left rfl]
        have hB : ∀ b : Fin p,
            (if p - 1 + b.val = (fstIdx idx).val then
              (1 : AlgElem B) *
                ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩
             else if p - 1 + b.val = (fstIdx idx).val + p then
              r * ((1 : AlgElem B) *
                ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩)
             else 0) =
            if b = ⟨1, hp⟩ then (if (fstIdx idx).val = 0 then r else 0) else 0 := by
          intro b
          rw [rowSlice_unflattenVec]
          by_cases hb : b = ⟨1, hp⟩
          · subst hb; rw [ite_eq_left rfl, ite_eq_left rfl]
            have hNotLt : p - 1 + 1 ≠ (fstIdx idx).val := by omega0
            rw [ite_eq_right hNotLt]
            by_cases hm : (fstIdx idx).val = 0
            · have hEqP : p - 1 + 1 = (fstIdx idx).val + p := by omega0
              rw [ite_eq_left hm, ite_eq_left hEqP, one_mul]
              change r * (1 : AlgElem B) = r
              exact mul_one r
            · have hNeP : p - 1 + 1 ≠ (fstIdx idx).val + p := by omega0
              rw [ite_eq_right hm, ite_eq_right hNeP]
          · have hbVal : b.val ≠ 1 := fun h => hb (Fin.ext h)
            rw [ite_eq_right hb, ite_eq_right hbVal]
            by_cases h1 : p - 1 + b.val = (fstIdx idx).val
            · rw [ite_eq_left h1]; exact mul_zero (1 : AlgElem B)
            · rw [ite_eq_right h1]
              by_cases h2 : p - 1 + b.val = (fstIdx idx).val + p
              · rw [ite_eq_left h2]
                change r * ((1 : AlgElem B) * (0 : AlgElem B)) = 0
                rw [mul_zero, mul_zero]
              · rw [ite_eq_right h2]
        change sumFin (fun b : Fin p =>
          if p - 1 + b.val = (fstIdx idx).val then
            (1 : AlgElem B) *
              ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩
          else if p - 1 + b.val = (fstIdx idx).val + p then
            r * ((1 : AlgElem B) *
              ⟨rowSlice (unflattenVec fun m : Fin p => if m.val = 1 then B.one else vecZero d) b⟩)
          else 0) = _
        rw [sumFin_congr hB, sumFin_ite_eq ⟨1, hp⟩ _]
      · have haVal : a.val ≠ p - 1 := fun h => ha (Fin.ext h)
        rw [ite_eq_right ha, ite_eq_right haVal]
        calc
          sumFin (fun b : Fin p =>
            if a.val + b.val = (fstIdx idx).val then (0 : AlgElem B) * _
            else if a.val + b.val = (fstIdx idx).val + p then r * ((0 : AlgElem B) * _) else 0)
              = sumFin (fun _ : Fin p => (0 : AlgElem B)) := by
                apply sumFin_congr; intro b
                by_cases h1 : a.val + b.val = (fstIdx idx).val
                · rw [ite_eq_left h1, zero_mul]
                · rw [ite_eq_right h1]
                  by_cases h2 : a.val + b.val = (fstIdx idx).val + p
                  · rw [ite_eq_left h2, zero_mul, mul_zero]
                  · rw [ite_eq_right h2]
          _ = 0 := sumFin_zero
    rw [sumFin_congr hA, sumFin_ite_eq ⟨p - 1, by omega0⟩ _]
  rw [hSlot]
  by_cases hm : (fstIdx idx).val = 0
  · rw [ite_eq_left hm, ite_eq_left hm]
  · rw [ite_eq_right hm, ite_eq_right hm]; rfl

/-- Monomial expansion: `x = ∑_{k < p} baseIncl (slot x k) * U^k` in `B[U]/(U^p - r)`. -/
theorem radicalStep_eq_sumFin {K : Type*} [CommRing K] {d : Nat}
    (B : FinAlgebra K d) (p : Nat) (hp : 2 ≤ p) (r : AlgElem B)
    (x : AlgElem (radicalStepAlg B p (Nat.le_trans (Nat.le_succ 1) hp) r)) :
    x = sumFin fun k : Fin p =>
      (radicalBaseIncl B p (Nat.le_trans (Nat.le_succ 1) hp) r).toFun (radicalSlot x k) *
        (radicalGen B p hp r) ^ k.val := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp
  have hTerm : ∀ (k : Fin p) (m : Fin p),
      radicalSlot ((radicalBaseIncl B p hp1 r).toFun (radicalSlot x k) * (radicalGen B p hp r) ^ k.val) m =
        if m = k then radicalSlot x k else 0 := by
    intro k m
    rw [radicalGen_pow_lt B p hp r k.val k.isLt]
    apply AlgElem.ext_val
    unfold radicalSlot
    rw [AlgElem.mul_val, radicalStepAlg_mul]
    change rowSlice (unflattenVec fun m' => (radicalSlotMul B p r
      (unflattenVec fun a : Fin p => if a.val = 0 then (radicalSlot x k).val else vecZero d)
      (unflattenVec fun b : Fin p => if b.val = k.val then B.one else vecZero d) m').val) m = _
    rw [rowSlice_unflattenVec]
    apply congrArg AlgElem.val
    unfold radicalSlotMul
    let vecA := unflattenVec fun a' : Fin p => if a'.val = 0 then (radicalSlot x k).val else vecZero d
    let vecB := unflattenVec fun b' : Fin p => if b'.val = k.val then B.one else vecZero d
    have hA : ∀ a : Fin p,
        sumFin (fun b : Fin p =>
          if a.val + b.val = m.val then
            (⟨rowSlice vecA a⟩ : AlgElem B) * ⟨rowSlice vecB b⟩
          else if a.val + b.val = m.val + p then
            r * ((⟨rowSlice vecA a⟩ : AlgElem B) * ⟨rowSlice vecB b⟩)
          else 0) =
        if a = ⟨0, hp1⟩ then (if m = k then radicalSlot x k else 0) else 0 := by
      intro a
      dsimp only [vecA]
      rw [rowSlice_unflattenVec]
      by_cases ha : a = ⟨0, hp1⟩
      · subst ha; rw [ite_eq_left rfl, ite_eq_left rfl]
        have hB : ∀ b : Fin p,
            (if 0 + b.val = m.val then radicalSlot x k * ⟨rowSlice vecB b⟩
             else if 0 + b.val = m.val + p then r * (radicalSlot x k * ⟨rowSlice vecB b⟩)
             else 0) =
            if b = k then (if m = k then radicalSlot x k else 0) else 0 := by
          intro b
          dsimp only [vecB]
          rw [rowSlice_unflattenVec]
          by_cases hb : b = k
          · subst hb; rw [ite_eq_left rfl, ite_eq_left rfl]
            have hNotP : 0 + b.val ≠ m.val + p := by omega0
            by_cases hm : m = b
            · subst hm; rw [ite_eq_left rfl, ite_eq_left (Nat.zero_add _)]
              change radicalSlot x m * (1 : AlgElem B) = radicalSlot x m
              exact mul_one _
            · have hNe : 0 + b.val ≠ m.val := fun h => hm (Fin.ext (by omega0))
              rw [ite_eq_right hm, ite_eq_right hNe, ite_eq_right hNotP]
          · have hbVal : b.val ≠ k.val := fun h => hb (Fin.ext h)
            rw [ite_eq_right hb, ite_eq_right hbVal]
            by_cases h1 : 0 + b.val = m.val
            · rw [ite_eq_left h1]; exact mul_zero (radicalSlot x k)
            · rw [ite_eq_right h1]
              by_cases h2 : 0 + b.val = m.val + p
              · rw [ite_eq_left h2]
                change r * (radicalSlot x k * (0 : AlgElem B)) = 0
                rw [mul_zero, mul_zero]
              · rw [ite_eq_right h2]
        rw [sumFin_congr hB, sumFin_ite_eq k _]
      · have haVal : a.val ≠ 0 := fun h => ha (Fin.ext h)
        rw [ite_eq_right ha, ite_eq_right haVal]
        calc
          sumFin (fun b : Fin p =>
            if a.val + b.val = m.val then (0 : AlgElem B) * _
            else if a.val + b.val = m.val + p then r * ((0 : AlgElem B) * _) else 0)
              = sumFin (fun _ : Fin p => (0 : AlgElem B)) := by
                apply sumFin_congr; intro b
                by_cases h1 : a.val + b.val = m.val
                · rw [ite_eq_left h1, zero_mul]
                · rw [ite_eq_right h1]
                  by_cases h2 : a.val + b.val = m.val + p
                  · rw [ite_eq_left h2, zero_mul, mul_zero]
                  · rw [ite_eq_right h2]
          _ = 0 := sumFin_zero
    exact (sumFin_congr hA).trans (sumFin_ite_eq ⟨0, hp1⟩ _)
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx, AlgElem.sumFin_val]
  have hAt : ∀ k : Fin p,
      ((radicalBaseIncl B p hp1 r).toFun (radicalSlot x k) * (radicalGen B p hp r) ^ k.val).val
        (pairIdx (fstIdx idx) (sndIdx idx)) =
      if k = fstIdx idx then x.val (pairIdx (fstIdx idx) (sndIdx idx)) else 0 := by
    intro k
    have h := congrArg (fun e : AlgElem B => e.val (sndIdx idx)) (hTerm k (fstIdx idx))
    have hL : (radicalSlot ((radicalBaseIncl B p hp1 r).toFun (radicalSlot x k) * (radicalGen B p hp r) ^ k.val)
        (fstIdx idx)).val (sndIdx idx) =
        ((radicalBaseIncl B p hp1 r).toFun (radicalSlot x k) * (radicalGen B p hp r) ^ k.val).val
          (pairIdx (fstIdx idx) (sndIdx idx)) := rowSlice_apply _ _ _
    rw [hL] at h
    rw [h]
    by_cases hk : k = fstIdx idx
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl]; exact rowSlice_apply _ _ _
    · have hk' : fstIdx idx ≠ k := fun e => hk e.symm
      rw [ite_eq_right hk, ite_eq_right hk', AlgElem.zero_val, vecZero_apply]
  rw [sumFin_congr hAt, sumFin_ite_eq (fstIdx idx) (fun _ => x.val (pairIdx (fstIdx idx) (sndIdx idx)))]

/-- Universal algebra homomorphism `B[U]/(U^p - r) → C` sending `B` via `φ` and `U ↦ u` (`u^p = φ r`). -/
def radicalStepLift {K : Type*} [CommRing K] {d dC : Nat}
    {B : FinAlgebra K d} {C : FinAlgebra K dC} {p : Nat} (hp : 2 ≤ p) {r : AlgElem B}
    (φ : AlgHom B C) (u : AlgElem C) (hu : u ^ p = φ.toFun r) :
    AlgHom (radicalStepAlg B p (Nat.le_trans (Nat.le_succ 1) hp) r) C where
  toFun x := sumFin fun k : Fin p => φ.toFun (radicalSlot x k) * u ^ k.val
  map_one := by
    have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp
    have hEach : ∀ k : Fin p,
        φ.toFun (radicalSlot (1 : AlgElem (radicalStepAlg B p hp1 r)) k) * u ^ k.val =
          if k = ⟨0, hp1⟩ then 1 else 0 := by
      intro k
      have hSl : radicalSlot (1 : AlgElem (radicalStepAlg B p hp1 r)) k =
          if k.val = 0 then 1 else 0 := by
        apply AlgElem.ext_val
        unfold radicalSlot
        rw [AlgElem.one_val, radicalStepAlg_one, rowSlice_unflattenVec]
        by_cases h0 : k.val = 0
        · rw [ite_eq_left h0, ite_eq_left h0]; rfl
        · rw [ite_eq_right h0, ite_eq_right h0]; rfl
      rw [hSl]
      by_cases hk : k = ⟨0, hp1⟩
      · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, φ.map_one, pow_zero, mul_one]
      · have hkVal : k.val ≠ 0 := fun h => hk (Fin.ext h)
        rw [ite_eq_right hk, ite_eq_right hkVal, φ.map_zero, zero_mul]
    rw [sumFin_congr hEach, sumFin_ite_eq ⟨0, hp1⟩ (fun _ => (1 : AlgElem C))]
  map_add x y := by
    rw [← sumFin_add]
    apply sumFin_congr; intro k
    have hSl : radicalSlot (x + y) k = radicalSlot x k + radicalSlot y k :=
      AlgElem.ext fun j => by
        unfold radicalSlot
        rw [AlgElem.add_val, AlgElem.add_val, vecAdd_apply, rowSlice_apply, rowSlice_apply,
          rowSlice_apply, vecAdd_apply]
    rw [hSl, φ.map_add, add_mul]
  map_mul x y := by
    have hEach : ∀ m : Fin p,
        φ.toFun (radicalSlot (x * y) m) * u ^ m.val =
          sumFin fun a : Fin p => sumFin fun b : Fin p =>
            if a.val + b.val = m.val then φ.toFun (radicalSlot x a) * φ.toFun (radicalSlot y b) * u ^ m.val
            else if a.val + b.val = m.val + p then
              φ.toFun r * (φ.toFun (radicalSlot x a) * φ.toFun (radicalSlot y b)) * u ^ m.val
            else 0 := by
      intro m
      have hSl : radicalSlot (x * y) m = radicalSlotMul B p r x.val y.val m := by
        apply AlgElem.ext_val
        unfold radicalSlot
        rw [AlgElem.mul_val, radicalStepAlg_mul, rowSlice_unflattenVec]
      rw [hSl]; unfold radicalSlotMul
      rw [φ.map_sumFin, ← sumFin_mul_right]
      apply sumFin_congr; intro a
      rw [φ.map_sumFin, ← sumFin_mul_right]
      apply sumFin_congr; intro b
      by_cases h1 : a.val + b.val = m.val
      · rw [ite_eq_left h1, ite_eq_left h1, φ.map_mul]; rfl
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : a.val + b.val = m.val + p
        · rw [ite_eq_left h2, ite_eq_left h2, φ.map_mul, φ.map_mul]; rfl
        · rw [ite_eq_right h2, ite_eq_right h2, φ.map_zero, zero_mul]
    rw [sumFin_congr hEach, sumFin_swap]
    have hInner : ∀ a : Fin p,
        sumFin (fun m : Fin p => sumFin fun b : Fin p =>
          if a.val + b.val = m.val then φ.toFun (radicalSlot x a) * φ.toFun (radicalSlot y b) * u ^ m.val
          else if a.val + b.val = m.val + p then
            φ.toFun r * (φ.toFun (radicalSlot x a) * φ.toFun (radicalSlot y b)) * u ^ m.val
          else 0) =
        sumFin fun b : Fin p => (φ.toFun (radicalSlot x a) * u ^ a.val) * (φ.toFun (radicalSlot y b) * u ^ b.val) := by
      intro a
      rw [sumFin_swap]
      apply sumFin_congr; intro b
      let m0 : Fin p := if h : a.val + b.val < p then ⟨a.val + b.val, h⟩ else ⟨a.val + b.val - p, by omega0⟩
      have hm0 : ∀ m : Fin p,
          (if a.val + b.val = m.val then φ.toFun (radicalSlot x a) * φ.toFun (radicalSlot y b) * u ^ m.val
           else if a.val + b.val = m.val + p then
             φ.toFun r * (φ.toFun (radicalSlot x a) * φ.toFun (radicalSlot y b)) * u ^ m.val
           else 0) =
          if m = m0 then (φ.toFun (radicalSlot x a) * u ^ a.val) * (φ.toFun (radicalSlot y b) * u ^ b.val) else 0 := by
        intro m
        by_cases hm : m = m0
        · subst hm; rw [ite_eq_left rfl]
          by_cases hab : a.val + b.val < p
          · have hm0Val : m0.val = a.val + b.val := by dsimp only [m0]; rw [dite_eq_left hab]
            rw [hm0Val, ite_eq_left rfl, pow_add]; ring1
          · have hm0Val : m0.val = a.val + b.val - p := by dsimp only [m0]; rw [dite_eq_right hab]
            rw [hm0Val]
            have hNe : a.val + b.val ≠ a.val + b.val - p := by omega0
            have hEq : a.val + b.val = a.val + b.val - p + p := by omega0
            rw [ite_eq_right hNe, ite_eq_left hEq, ← hu]
            have hPow : u ^ (a.val + b.val - p) * u ^ p = u ^ a.val * u ^ b.val := by
              rw [← pow_add, ← hEq, pow_add]
            calc
              u ^ p * (φ.toFun (radicalSlot x a) * φ.toFun (radicalSlot y b)) * u ^ (a.val + b.val - p)
                  = φ.toFun (radicalSlot x a) * φ.toFun (radicalSlot y b) *
                      (u ^ (a.val + b.val - p) * u ^ p) := by ring1
              _ = φ.toFun (radicalSlot x a) * φ.toFun (radicalSlot y b) * (u ^ a.val * u ^ b.val) := by rw [hPow]
              _ = (φ.toFun (radicalSlot x a) * u ^ a.val) * (φ.toFun (radicalSlot y b) * u ^ b.val) := by ring1
        · rw [ite_eq_right hm]
          have hNe1 : a.val + b.val ≠ m.val := fun h => hm (Fin.ext (by
            dsimp only [m0]; rw [dite_eq_left (by omega0)]; exact h.symm))
          have hNe2 : a.val + b.val ≠ m.val + p := fun h => hm (Fin.ext (by
            dsimp only [m0]; rw [dite_eq_right (by omega0)]; dsimp only; omega0))
          rw [ite_eq_right hNe1, ite_eq_right hNe2]
      rw [sumFin_congr hm0, sumFin_ite_eq m0 _]
    rw [sumFin_congr hInner]
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro a
    rw [sumFin_mul_left]
  map_smul c x := by
    rw [AlgElem.smul_sumFin]
    apply sumFin_congr; intro k
    have hSl : radicalSlot (AlgElem.smul c x) k = AlgElem.smul c (radicalSlot x k) :=
      AlgElem.ext fun j => by
        unfold radicalSlot
        rw [AlgElem.smul_val, AlgElem.smul_val, vecSmul_apply, rowSlice_apply, rowSlice_apply, vecSmul_apply]
    rw [hSl, φ.map_smul, AlgElem.smul_mul_left]

theorem radicalStepLift_baseIncl {K : Type*} [CommRing K] {d dC : Nat}
    {B : FinAlgebra K d} {C : FinAlgebra K dC} {p : Nat} (hp : 2 ≤ p) {r : AlgElem B}
    (φ : AlgHom B C) (u : AlgElem C) (hu : u ^ p = φ.toFun r) (b : AlgElem B) :
    (radicalStepLift hp φ u hu).toFun ((radicalBaseIncl B p (Nat.le_trans (Nat.le_succ 1) hp) r).toFun b) =
      φ.toFun b := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp
  change sumFin (fun k : Fin p => φ.toFun (radicalSlot ((radicalBaseIncl B p hp1 r).toFun b) k) * u ^ k.val) = φ.toFun b
  have hEach : ∀ k : Fin p,
      φ.toFun (radicalSlot ((radicalBaseIncl B p hp1 r).toFun b) k) * u ^ k.val =
        if k = ⟨0, hp1⟩ then φ.toFun b else 0 := by
    intro k
    have hSl : radicalSlot ((radicalBaseIncl B p hp1 r).toFun b) k = if k.val = 0 then b else 0 := by
      apply AlgElem.ext_val
      have hR : (radicalSlot ((radicalBaseIncl B p hp1 r).toFun b) k).val =
          if k.val = 0 then b.val else vecZero d := by
        unfold radicalSlot radicalBaseIncl; dsimp only; exact rowSlice_unflattenVec _ k
      rw [hR]
      by_cases h0 : k.val = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0]; rfl
    rw [hSl]
    by_cases hk : k = ⟨0, hp1⟩
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, pow_zero, mul_one]
    · have hkVal : k.val ≠ 0 := fun h => hk (Fin.ext h)
      rw [ite_eq_right hk, ite_eq_right hkVal, φ.map_zero, zero_mul]
  rw [sumFin_congr hEach, sumFin_ite_eq ⟨0, hp1⟩ _]

theorem radicalStepLift_gen {K : Type*} [CommRing K] {d dC : Nat}
    {B : FinAlgebra K d} {C : FinAlgebra K dC} {p : Nat} (hp : 2 ≤ p) {r : AlgElem B}
    (φ : AlgHom B C) (u : AlgElem C) (hu : u ^ p = φ.toFun r) :
    (radicalStepLift hp φ u hu).toFun (radicalGen B p hp r) = u := by
  change sumFin (fun k : Fin p => φ.toFun (radicalSlot (radicalGen B p hp r) k) * u ^ k.val) = u
  have hEach : ∀ k : Fin p,
      φ.toFun (radicalSlot (radicalGen B p hp r) k) * u ^ k.val =
        if k = ⟨1, hp⟩ then u else 0 := by
    intro k
    have hSl : radicalSlot (radicalGen B p hp r) k = if k.val = 1 then 1 else 0 := by
      apply AlgElem.ext_val
      unfold radicalSlot radicalGen
      dsimp only
      rw [rowSlice_unflattenVec]
      by_cases h1 : k.val = 1
      · rw [ite_eq_left h1, ite_eq_left h1]; rfl
      · rw [ite_eq_right h1, ite_eq_right h1]; rfl
    rw [hSl]
    by_cases hk : k = ⟨1, hp⟩
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, φ.map_one, pow_one, one_mul]
    · have hkVal : k.val ≠ 1 := fun h => hk (Fin.ext h)
      rw [ite_eq_right hk, ite_eq_right hkVal, φ.map_zero, zero_mul]
  rw [sumFin_congr hEach, sumFin_ite_eq ⟨1, hp⟩ _]

/-! ## Arbitrary-height pure radical towers and tower stacking -/

attribute [local irreducible] tensorAlg radicalStepAlg

set_option genInjectivity false in
/-- A denominator-free sequential pure radical tower over `K` of height `h` and rank `rank`,
realizing the explicit finite-rank `K`-algebra `A : FinAlgebra K rank`. -/
inductive PureRadicalTower (K : Type*) [CommRing K] :
    (h rank : Nat) → FinAlgebra K rank → Type _ where
  /-- Base tower of height `0` and rank `1` (`baseAlg K`). -/
  | nil : PureRadicalTower K 0 1 (baseAlg K)
  /-- Adjoin one pure radical `u ^ deg = radicand` (`2 ≤ deg`) on top of `base`. -/
  | snoc {h rank : Nat} {A : FinAlgebra K rank} (base : PureRadicalTower K h rank A)
      (deg : Nat) (hDeg : 2 ≤ deg) (radicand : AlgElem A) :
      PureRadicalTower K (h + 1) (deg * rank)
        (radicalStepAlg A deg (Nat.le_trans (Nat.le_succ 1) hDeg) radicand)

namespace PureRadicalTower

variable {K : Type*} [CommRing K]

/-- Every pure radical tower has strictly positive rank. -/
theorem rank_pos : {h rank : Nat} → {A : FinAlgebra K rank} → PureRadicalTower K h rank A → 0 < rank
  | 0, 1, _, .nil => Nat.zero_lt_one
  | _ + 1, _, _, .snoc base deg hDeg _ =>
      Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hDeg) (rank_pos base)

/-- The `0`-th coordinate of `A.one` is always `1` for any pure radical tower algebra `A`. -/
theorem one_zero_eq_one : {h rank : Nat} → {A : FinAlgebra K rank} → (T : PureRadicalTower K h rank A) →
    A.one ⟨0, rank_pos T⟩ = 1
  | 0, 1, _, .nil => by unfold baseAlg; dsimp only; exact vectorOfFn_apply _ _
  | _ + 1, _, _, .snoc base deg hDeg radicand => by
      have hp1 : 1 ≤ deg := Nat.le_trans (by decide) hDeg
      have hIdx : (⟨0, rank_pos (.snoc base deg hDeg radicand)⟩ : Fin (deg * _)) =
          pairIdx ⟨0, hp1⟩ ⟨0, rank_pos base⟩ := Fin.ext (by change 0 = 0 * _ + 0; omega0)
      rw [hIdx, radicalStepAlg_one, unflattenVec_pairIdx, ite_eq_left rfl]
      exact one_zero_eq_one base

/-- Predicate asserting that every radical step degree `deg` in a `PureRadicalTower` satisfies `P`. -/
@[expose] def AllSteps (P : Nat → Prop) : {h rank : Nat} → {A : FinAlgebra K rank} →
    PureRadicalTower K h rank A → Prop
  | 0, 1, _, .nil => True
  | _ + 1, _, _, .snoc base deg _ _ => P deg ∧ AllSteps P base

/-- Predicate asserting that a `PureRadicalTower` consists exclusively of quadratic (`deg = 2`) steps. -/
abbrev IsQuadratic {h rank : Nat} {A : FinAlgebra K rank}
    (T : PureRadicalTower K h rank A) : Prop :=
  AllSteps (fun d => d = 2) T

/-- A quadratic pure radical tower of height `h` has rank `2 ^ h`. -/
theorem rank_eq_two_pow_of_isQuadratic : {h rank : Nat} → {A : FinAlgebra K rank} →
    (T : PureRadicalTower K h rank A) → T.IsQuadratic → rank = 2 ^ h
  | 0, 1, _, .nil, _ => rfl
  | h + 1, _, _, .snoc base deg _ _, hQuad => by
      have hDeg : deg = 2 := hQuad.1
      have hBase : base.IsQuadratic := hQuad.2
      rw [hDeg, rank_eq_two_pow_of_isQuadratic base hBase, pow_succ, Nat.mul_comm]

/-- Transport a radical step across an algebra isomorphism `e : AlgIso B1 B2`. -/
def radicalStepIso {d1 d2 : Nat} {B1 : FinAlgebra K d1} {B2 : FinAlgebra K d2}
    (e : AlgIso B1 B2) (p : Nat) (hp : 2 ≤ p) (r1 : AlgElem B1) :
    AlgIso (radicalStepAlg B1 p (Nat.le_trans (Nat.le_succ 1) hp) r1)
           (radicalStepAlg B2 p (Nat.le_trans (Nat.le_succ 1) hp) (e.toHom.toFun r1)) := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp
  let fwdBase : AlgHom B1 (radicalStepAlg B2 p hp1 (e.toHom.toFun r1)) :=
    (radicalBaseIncl B2 p hp1 (e.toHom.toFun r1)).comp e.toHom
  have hFwdPow : (radicalGen B2 p hp (e.toHom.toFun r1)) ^ p = fwdBase.toFun r1 :=
    radicalGen_pow_eq B2 p hp (e.toHom.toFun r1)
  let fwd := radicalStepLift hp fwdBase (radicalGen B2 p hp (e.toHom.toFun r1)) hFwdPow
  let bwdBase : AlgHom B2 (radicalStepAlg B1 p hp1 r1) :=
    (radicalBaseIncl B1 p hp1 r1).comp e.invHom
  have hBwdPow : (radicalGen B1 p hp r1) ^ p = bwdBase.toFun (e.toHom.toFun r1) := by
    change (radicalGen B1 p hp r1) ^ p =
      (radicalBaseIncl B1 p hp1 r1).toFun (e.invHom.toFun (e.toHom.toFun r1))
    rw [e.left_inv, radicalGen_pow_eq]
  let bwd := radicalStepLift hp bwdBase (radicalGen B1 p hp r1) hBwdPow
  refine ⟨fwd, bwd, ?_, ?_⟩
  · intro x
    rw [radicalStep_eq_sumFin B1 p hp r1 x, fwd.map_sumFin, bwd.map_sumFin]
    apply sumFin_congr; intro k
    rw [fwd.map_mul, fwd.map_pow, bwd.map_mul, bwd.map_pow]
    have hBase : bwd.toFun (fwd.toFun ((radicalBaseIncl B1 p hp1 r1).toFun (radicalSlot x k))) =
        (radicalBaseIncl B1 p hp1 r1).toFun (radicalSlot x k) := by
      have h1 :=
        radicalStepLift_baseIncl hp fwdBase (radicalGen B2 p hp (e.toHom.toFun r1)) hFwdPow (radicalSlot x k)
      change bwd.toFun ((radicalStepLift hp fwdBase _ hFwdPow).toFun
        ((radicalBaseIncl B1 p hp1 r1).toFun (radicalSlot x k))) = _
      rw [h1]
      have h2 :=
        radicalStepLift_baseIncl hp bwdBase (radicalGen B1 p hp r1) hBwdPow (e.toHom.toFun (radicalSlot x k))
      change (radicalStepLift hp bwdBase _ hBwdPow).toFun
        ((radicalBaseIncl B2 p hp1 _).toFun (e.toHom.toFun (radicalSlot x k))) = _
      rw [h2]
      change (radicalBaseIncl B1 p hp1 r1).toFun (e.invHom.toFun (e.toHom.toFun (radicalSlot x k))) = _
      rw [e.left_inv]
    have hGen : bwd.toFun (fwd.toFun (radicalGen B1 p hp r1)) = radicalGen B1 p hp r1 := by
      have h1 := radicalStepLift_gen hp fwdBase (radicalGen B2 p hp (e.toHom.toFun r1)) hFwdPow
      have h2 := radicalStepLift_gen hp bwdBase (radicalGen B1 p hp r1) hBwdPow
      change (radicalStepLift hp bwdBase _ hBwdPow).toFun
        ((radicalStepLift hp fwdBase _ hFwdPow).toFun (radicalGen B1 p hp r1)) = _
      rw [h1, h2]
    rw [hBase, hGen]
  · intro y
    rw [radicalStep_eq_sumFin B2 p hp (e.toHom.toFun r1) y, bwd.map_sumFin, fwd.map_sumFin]
    apply sumFin_congr; intro k
    rw [bwd.map_mul, bwd.map_pow, fwd.map_mul, fwd.map_pow]
    have hBase : fwd.toFun (bwd.toFun ((radicalBaseIncl B2 p hp1 (e.toHom.toFun r1)).toFun (radicalSlot y k))) =
        (radicalBaseIncl B2 p hp1 (e.toHom.toFun r1)).toFun (radicalSlot y k) := by
      have h1 := radicalStepLift_baseIncl hp bwdBase (radicalGen B1 p hp r1) hBwdPow (radicalSlot y k)
      change fwd.toFun ((radicalStepLift hp bwdBase _ hBwdPow).toFun
        ((radicalBaseIncl B2 p hp1 _).toFun (radicalSlot y k))) = _
      rw [h1]
      have h2 := radicalStepLift_baseIncl hp fwdBase (radicalGen B2 p hp (e.toHom.toFun r1))
        hFwdPow (e.invHom.toFun (radicalSlot y k))
      change (radicalStepLift hp fwdBase _ hFwdPow).toFun
        ((radicalBaseIncl B1 p hp1 r1).toFun (e.invHom.toFun (radicalSlot y k))) = _
      rw [h2]
      change (radicalBaseIncl B2 p hp1 _).toFun (e.toHom.toFun (e.invHom.toFun (radicalSlot y k))) = _
      rw [e.right_inv]
    have hGen : fwd.toFun (bwd.toFun (radicalGen B2 p hp (e.toHom.toFun r1))) =
        radicalGen B2 p hp (e.toHom.toFun r1) := by
      have h1 := radicalStepLift_gen hp bwdBase (radicalGen B1 p hp r1) hBwdPow
      have h2 := radicalStepLift_gen hp fwdBase (radicalGen B2 p hp (e.toHom.toFun r1)) hFwdPow
      change (radicalStepLift hp fwdBase _ hFwdPow).toFun
        ((radicalStepLift hp bwdBase _ hBwdPow).toFun (radicalGen B2 p hp _)) = _
      rw [h1, h2]
    rw [hBase, hGen]

/-- Exact isomorphism `(A ⊗_K B)[U]/(U^p - (1 ⊗ r)) ≃ A ⊗_K (B[U]/(U^p - r))`. -/
def tensorRadicalStepIso {dA dB : Nat} (A : FinAlgebra K dA) (B : FinAlgebra K dB)
    (p : Nat) (hp : 2 ≤ p) (r : AlgElem B) :
    AlgIso (radicalStepAlg (tensorAlg A B) p (Nat.le_trans (Nat.le_succ 1) hp) ((tensorInr A B).toFun r))
           (tensorAlg A (radicalStepAlg B p (Nat.le_trans (Nat.le_succ 1) hp) r)) := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp
  let Br := radicalStepAlg B p hp1 r
  let AB := tensorAlg A B
  let uR : AlgElem (tensorAlg A Br) := (tensorInr A Br).toFun (radicalGen B p hp r)
  let baseToR : AlgHom AB (tensorAlg A Br) :=
    tensorLift (tensorInl A Br) ((tensorInr A Br).comp (radicalBaseIncl B p hp1 r))
  have huR : uR ^ p = baseToR.toFun ((tensorInr A B).toFun r) := by
    dsimp only [uR, baseToR]
    rw [← (tensorInr A Br).map_pow, radicalGen_pow_eq B p hp r]
    change (tensorInr A Br).toFun ((radicalBaseIncl B p hp1 r).toFun r) =
      (tensorLift (tensorInl A Br) ((tensorInr A Br).comp (radicalBaseIncl B p hp1 r))).toFun (tensorPure 1 r)
    rw [tensorLift_pure, (tensorInl A Br).map_one, one_mul]; rfl
  let fwd := radicalStepLift hp baseToR uR huR
  let ABr := radicalStepAlg AB p hp1 ((tensorInr A B).toFun r)
  let bwdA : AlgHom A ABr := (radicalBaseIncl AB p hp1 _).comp (tensorInl A B)
  let bwdBBase : AlgHom B ABr := (radicalBaseIncl AB p hp1 _).comp (tensorInr A B)
  have hBwdBPow : (radicalGen AB p hp ((tensorInr A B).toFun r)) ^ p = bwdBBase.toFun r :=
    radicalGen_pow_eq AB p hp ((tensorInr A B).toFun r)
  let bwdB : AlgHom Br ABr := radicalStepLift hp bwdBBase (radicalGen AB p hp _) hBwdBPow
  let bwd := tensorLift bwdA bwdB
  refine ⟨fwd, bwd, ?_, ?_⟩
  · intro x
    rw [radicalStep_eq_sumFin AB p hp _ x, fwd.map_sumFin, bwd.map_sumFin]
    apply sumFin_congr; intro k
    rw [fwd.map_mul, fwd.map_pow, bwd.map_mul, bwd.map_pow]
    have hGen : bwd.toFun (fwd.toFun (radicalGen AB p hp _)) = radicalGen AB p hp _ := by
      have h1 := radicalStepLift_gen hp baseToR uR huR
      have h2 := radicalStepLift_gen hp bwdBBase (radicalGen AB p hp _) hBwdBPow
      change (tensorLift bwdA bwdB).toFun ((radicalStepLift hp baseToR uR huR).toFun (radicalGen AB p hp _)) = _
      rw [h1]
      change (tensorLift bwdA bwdB).toFun (tensorPure 1 (radicalGen B p hp r)) = _
      rw [tensorLift_pure, bwdA.map_one, one_mul]
      exact h2
    have hBase : ∀ ab : AlgElem AB,
        bwd.toFun (fwd.toFun ((radicalBaseIncl AB p hp1 _).toFun ab)) =
          (radicalBaseIncl AB p hp1 _).toFun ab := by
      intro ab
      have h1 := radicalStepLift_baseIncl hp baseToR uR huR ab
      change bwd.toFun ((radicalStepLift hp baseToR uR huR).toFun ((radicalBaseIncl AB p hp1 _).toFun ab)) = _
      rw [h1]
      change bwd.toFun (sumFin fun i : Fin dA =>
        (tensorInl A Br).toFun (AlgElem.basisVec i) *
          (tensorInr A Br).toFun ((radicalBaseIncl B p hp1 r).toFun ⟨rowSlice ab.val i⟩)) = _
      rw [bwd.map_sumFin]
      have hPure : ∀ i : Fin dA,
          bwd.toFun ((tensorInl A Br).toFun (AlgElem.basisVec i) *
            (tensorInr A Br).toFun ((radicalBaseIncl B p hp1 r).toFun ⟨rowSlice ab.val i⟩)) =
            (radicalBaseIncl AB p hp1 _).toFun (tensorPure (AlgElem.basisVec i) ⟨rowSlice ab.val i⟩) := by
        intro i
        rw [bwd.map_mul]
        have hL1 : bwd.toFun ((tensorInl A Br).toFun (AlgElem.basisVec i)) = bwdA.toFun (AlgElem.basisVec i) := by
          change (tensorLift bwdA bwdB).toFun (tensorPure (AlgElem.basisVec i) 1) = _
          rw [tensorLift_pure, bwdB.map_one, mul_one]
        have hR1 : bwd.toFun ((tensorInr A Br).toFun ((radicalBaseIncl B p hp1 r).toFun ⟨rowSlice ab.val i⟩)) =
            (radicalBaseIncl AB p hp1 _).toFun ((tensorInr A B).toFun ⟨rowSlice ab.val i⟩) := by
          change (tensorLift bwdA bwdB).toFun (tensorPure 1 ((radicalBaseIncl B p hp1 r).toFun _)) = _
          rw [tensorLift_pure, bwdA.map_one, one_mul]
          exact radicalStepLift_baseIncl hp bwdBBase (radicalGen AB p hp _) hBwdBPow ⟨rowSlice ab.val i⟩
        rw [hL1, hR1]
        change (radicalBaseIncl AB p hp1 _).toFun (tensorPure (AlgElem.basisVec i) 1) *
          (radicalBaseIncl AB p hp1 _).toFun (tensorPure 1 ⟨rowSlice ab.val i⟩) = _
        rw [← (radicalBaseIncl AB p hp1 _).map_mul, tensorPure_mul, mul_one, one_mul]
      rw [sumFin_congr hPure, ← (radicalBaseIncl AB p hp1 _).map_sumFin]
      congr 1
      apply AlgElem.ext; intro idx
      rw [← pairIdx_fst_snd idx, AlgElem.sumFin_val]
      have hAt : ∀ i : Fin dA,
          (tensorPure (AlgElem.basisVec (A := A) i) (⟨rowSlice ab.val i⟩ : AlgElem B)).val
            (pairIdx (fstIdx idx) (sndIdx idx)) =
          if i = fstIdx idx then ab.val (pairIdx (fstIdx idx) (sndIdx idx)) else 0 := by
        intro i
        unfold tensorPure
        rw [tensorVec_pairIdx, AlgElem.basisVec_val, unitVec_apply, rowSlice_apply]
        by_cases hi : i = fstIdx idx
        · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
        · have hi' : fstIdx idx ≠ i := fun e => hi e.symm
          rw [ite_eq_right hi, ite_eq_right hi', zero_mul]
      rw [sumFin_congr hAt, sumFin_ite_eq (fstIdx idx) _]
    rw [hBase, hGen]
  · intro y
    have hY : y = sumFin fun i : Fin dA =>
        tensorPure (AlgElem.basisVec i) (⟨rowSlice y.val i⟩ : AlgElem Br) := by
      apply AlgElem.ext; intro idx
      rw [← pairIdx_fst_snd idx, AlgElem.sumFin_val]
      have hAt : ∀ i : Fin dA,
          (tensorPure (AlgElem.basisVec (A := A) i) (⟨rowSlice y.val i⟩ : AlgElem Br)).val
            (pairIdx (fstIdx idx) (sndIdx idx)) =
          if i = fstIdx idx then y.val (pairIdx (fstIdx idx) (sndIdx idx)) else 0 := by
        intro i
        unfold tensorPure
        rw [tensorVec_pairIdx, AlgElem.basisVec_val, unitVec_apply, rowSlice_apply]
        by_cases hi : i = fstIdx idx
        · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
        · have hi' : fstIdx idx ≠ i := fun e => hi e.symm
          rw [ite_eq_right hi, ite_eq_right hi', zero_mul]
      rw [sumFin_congr hAt, sumFin_ite_eq (fstIdx idx) _]
    calc
      fwd.toFun (bwd.toFun y)
          = fwd.toFun (bwd.toFun (sumFin fun i : Fin dA =>
              tensorPure (AlgElem.basisVec i) (⟨rowSlice y.val i⟩ : AlgElem Br))) := by rw [← hY]
      _ = sumFin fun i : Fin dA =>
            fwd.toFun (bwd.toFun (tensorPure (AlgElem.basisVec i) (⟨rowSlice y.val i⟩ : AlgElem Br))) := by
            rw [bwd.map_sumFin, fwd.map_sumFin]
      _ = sumFin fun i : Fin dA =>
            tensorPure (AlgElem.basisVec i) (⟨rowSlice y.val i⟩ : AlgElem Br) := by
            apply sumFin_congr; intro i
            change fwd.toFun ((tensorLift bwdA bwdB).toFun (tensorPure (AlgElem.basisVec i) _)) = _
            rw [tensorLift_pure, fwd.map_mul]
            have hA : fwd.toFun (bwdA.toFun (AlgElem.basisVec i)) = (tensorInl A Br).toFun (AlgElem.basisVec i) := by
              have h1 := radicalStepLift_baseIncl hp baseToR uR huR (tensorPure (AlgElem.basisVec i) 1)
              change (radicalStepLift hp baseToR uR huR).toFun
                ((radicalBaseIncl AB p hp1 _).toFun (tensorPure (AlgElem.basisVec i) 1)) = _
              rw [h1]
              change (tensorLift (tensorInl A Br) ((tensorInr A Br).comp (radicalBaseIncl B p hp1 r))).toFun
                (tensorPure (AlgElem.basisVec i) 1) = _
              rw [tensorLift_pure]
              have hOne : ((tensorInr A Br).comp (radicalBaseIncl B p hp1 r)).toFun 1 = 1 :=
                ((tensorInr A Br).comp (radicalBaseIncl B p hp1 r)).map_one
              rw [hOne, mul_one]
            have hB : ∀ z : AlgElem Br, fwd.toFun (bwdB.toFun z) = (tensorInr A Br).toFun z := by
              intro z
              rw [radicalStep_eq_sumFin B p hp r z, bwdB.map_sumFin, fwd.map_sumFin, (tensorInr A Br).map_sumFin]
              apply sumFin_congr; intro k
              rw [bwdB.map_mul, bwdB.map_pow, fwd.map_mul, fwd.map_pow,
                (tensorInr A Br).map_mul, (tensorInr A Br).map_pow]
              have hBk : fwd.toFun (bwdB.toFun ((radicalBaseIncl B p hp1 r).toFun (radicalSlot z k))) =
                  (tensorInr A Br).toFun ((radicalBaseIncl B p hp1 r).toFun (radicalSlot z k)) := by
                have h1 := radicalStepLift_baseIncl hp bwdBBase (radicalGen AB p hp _) hBwdBPow (radicalSlot z k)
                change fwd.toFun ((radicalStepLift hp bwdBBase _ hBwdBPow).toFun
                  ((radicalBaseIncl B p hp1 r).toFun (radicalSlot z k))) = _
                rw [h1]
                have h2 := radicalStepLift_baseIncl hp baseToR uR huR (tensorPure 1 (radicalSlot z k))
                change (radicalStepLift hp baseToR uR huR).toFun
                  ((radicalBaseIncl AB p hp1 _).toFun (tensorPure 1 (radicalSlot z k))) = _
                rw [h2]
                change (tensorLift (tensorInl A Br) ((tensorInr A Br).comp (radicalBaseIncl B p hp1 r))).toFun
                  (tensorPure 1 (radicalSlot z k)) = _
                rw [tensorLift_pure, (tensorInl A Br).map_one, one_mul]; rfl
              have hGk : fwd.toFun (bwdB.toFun (radicalGen B p hp r)) =
                  (tensorInr A Br).toFun (radicalGen B p hp r) := by
                have h1 := radicalStepLift_gen hp bwdBBase (radicalGen AB p hp _) hBwdBPow
                have h2 := radicalStepLift_gen hp baseToR uR huR
                change (radicalStepLift hp baseToR uR huR).toFun
                  ((radicalStepLift hp bwdBBase _ hBwdBPow).toFun (radicalGen B p hp r)) = _
                rw [h1, h2]
              rw [hBk, hGk]
            rw [hA, hB]
            change tensorPure (AlgElem.basisVec i) 1 * tensorPure 1 ⟨rowSlice y.val i⟩ = _
            rw [tensorPure_mul, mul_one, one_mul]
      _ = y := hY.symm

/-- Tensoring with the rank-1 base algebra `baseAlg K` is canonical identity `A ≃ A ⊗_K K`. -/
def tensorBaseRightIso {d : Nat} (A : FinAlgebra K d) :
    AlgIso A (tensorAlg A (baseAlg K)) where
  toHom := tensorInl A (baseAlg K)
  invHom := tensorLift (AlgHom.id A) {
    toFun c := AlgElem.scalar (c.val 0)
    map_one := by
      change AlgElem.scalar ((vectorOfFn fun _ : Fin 1 => (1 : K)) 0) = 1
      rw [vectorOfFn_apply, AlgElem.scalar_one]
    map_add c1 c2 := by
      rw [AlgElem.add_val, vecAdd_apply, AlgElem.scalar_add]
    map_mul c1 c2 := by
      change AlgElem.scalar ((vectorOfFn fun _ : Fin 1 => c1.val 0 * c2.val 0) 0) = _
      rw [vectorOfFn_apply, AlgElem.scalar_mul]
    map_smul s c := by
      rw [AlgElem.smul_val, vecSmul_apply, AlgElem.scalar_mul, AlgElem.scalar_mul_eq_smul]
  }
  left_inv x := by
    change (tensorLift _ _).toFun (tensorPure x 1) = x
    rw [tensorLift_pure]
    change x * AlgElem.scalar ((vectorOfFn fun _ : Fin 1 => (1 : K)) 0) = x
    rw [vectorOfFn_apply, AlgElem.scalar_one, mul_one]
  right_inv z := by
    change tensorPure ((tensorLift _ _).toFun z) 1 = z
    apply AlgElem.ext; intro idx
    rw [← pairIdx_fst_snd idx]
    have hj : sndIdx idx = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (sndIdx idx).isLt))
    rw [hj]
    unfold tensorPure
    rw [tensorVec_pairIdx]
    change ((sumFin fun i : Fin d =>
      AlgElem.basisVec (A := A) i * AlgElem.scalar (rowSlice z.val i 0)).val (fstIdx idx)) *
      (vectorOfFn fun _ : Fin 1 => (1 : K)) 0 = z.val (pairIdx (fstIdx idx) 0)
    rw [vectorOfFn_apply, mul_one, AlgElem.sumFin_val]
    have hAt : ∀ i : Fin d,
        (AlgElem.basisVec (A := A) i * AlgElem.scalar (rowSlice z.val i 0)).val (fstIdx idx) =
          if i = fstIdx idx then z.val (pairIdx (fstIdx idx) 0) else 0 := by
      intro i
      rw [mul_comm, AlgElem.scalar_mul_eq_smul, AlgElem.smul_val, vecSmul_apply,
        AlgElem.basisVec_val, unitVec_apply, rowSlice_apply]
      by_cases hi : i = fstIdx idx
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · have hi' : fstIdx idx ≠ i := fun e => hi e.symm
        rw [ite_eq_right hi, ite_eq_right hi', mul_zero]
    rw [sumFin_congr hAt, sumFin_ite_eq (fstIdx idx) _]

/-- Stack tower `T2` on top of `T1`, yielding a pure radical tower whose algebra is
isomorphic to `A1 ⊗_K A2`. -/
def stack {h1 r1 : Nat} {A1 : FinAlgebra K r1} (T1 : PureRadicalTower K h1 r1 A1) :
    {h2 r2 : Nat} → {A2 : FinAlgebra K r2} → PureRadicalTower K h2 r2 A2 →
      Σ (r : Nat) (A : FinAlgebra K r), PureRadicalTower K (h1 + h2) r A × AlgIso A (tensorAlg A1 A2)
  | 0, 1, _, .nil =>
      ⟨r1, A1, T1, tensorBaseRightIso A1⟩
  | _ + 1, _, _, .snoc base2 deg hDeg rad2 => by
      obtain ⟨rPrev, Aprev, Tprev, isoPrev⟩ := stack T1 base2
      let radInPrev : AlgElem Aprev := isoPrev.invHom.toFun ((tensorInr A1 _).toFun rad2)
      let Tnew := PureRadicalTower.snoc Tprev deg hDeg radInPrev
      have hRadEq : isoPrev.toHom.toFun radInPrev = (tensorInr A1 _).toFun rad2 :=
        isoPrev.right_inv _
      let iso1 := radicalStepIso isoPrev deg hDeg radInPrev
      have hStepIso : AlgIso (radicalStepAlg Aprev deg (Nat.le_trans (Nat.le_succ 1) hDeg) radInPrev)
          (tensorAlg A1 (radicalStepAlg _ deg (Nat.le_trans (Nat.le_succ 1) hDeg) rad2)) := by
        have iso1' : AlgIso (radicalStepAlg Aprev deg (Nat.le_trans (Nat.le_succ 1) hDeg) radInPrev)
            (radicalStepAlg (tensorAlg A1 _) deg (Nat.le_trans (Nat.le_succ 1) hDeg)
              ((tensorInr A1 _).toFun rad2)) := by
          rw [← hRadEq]; exact iso1
        exact iso1'.trans (tensorRadicalStepIso A1 _ deg hDeg rad2)
      exact ⟨deg * rPrev, _, Tnew, hStepIso⟩

/-- Push forward every coordinate of a vector along a function `φ : K1 → K2`. -/
@[expose] def mapVec {K1 K2 : Type*} {d : Nat} (φ : K1 → K2) (x : Vec K1 d) : Vec K2 d :=
  vectorOfFn fun i => φ (x i)

theorem mapVec_apply {K1 K2 : Type*} {d : Nat} (φ : K1 → K2) (x : Vec K1 d) (i : Fin d) :
    mapVec φ x i = φ (x i) :=
  vectorOfFn_apply _ i

theorem mapVec_zero {K1 K2 : Type*} [CommRing K1] [CommRing K2] {d : Nat}
    (φ : K1 → K2) (h0 : φ 0 = 0) :
    mapVec φ (vecZero (K := K1) d) = vecZero (K := K2) d := by
  apply vector_ext; intro i
  rw [mapVec_apply, vecZero_apply, vecZero_apply, h0]

theorem mapVec_add {K1 K2 : Type*} [CommRing K1] [CommRing K2] {d : Nat}
    (φ : K1 → K2) (hAdd : ∀ a b, φ (a + b) = φ a + φ b) (x y : Vec K1 d) :
    mapVec φ (vecAdd x y) = vecAdd (mapVec φ x) (mapVec φ y) := by
  apply vector_ext; intro i
  rw [mapVec_apply, vecAdd_apply, vecAdd_apply, mapVec_apply, mapVec_apply, hAdd]

theorem mapVec_rowSlice {K1 K2 : Type*} {p d : Nat} (φ : K1 → K2) (x : Vec K1 (p * d)) (k : Fin p) :
    rowSlice (mapVec φ x) k = mapVec φ (rowSlice x k) := by
  apply vector_ext; intro j
  rw [rowSlice_apply, mapVec_apply, mapVec_apply, rowSlice_apply]

theorem mapVec_unflattenVec {K1 K2 : Type*} {p d : Nat} (φ : K1 → K2) (f : Fin p → Vec K1 d) :
    mapVec φ (unflattenVec f) = unflattenVec (fun k => mapVec φ (f k)) := by
  apply vector_ext; intro idx
  rw [← pairIdx_fst_snd idx, mapVec_apply, unflattenVec_pairIdx, unflattenVec_pairIdx, mapVec_apply]

/-- Base-change a `PureRadicalTower` from `K1` to `K2` along a ring homomorphism `φ : K1 → K2`,
preserving height, rank, and all coordinate-wise ring operations (`0`, `1`, `+`, `*`). -/
def mapScalars {K1 K2 : Type*} [CommRing K1] [CommRing K2] (φ : K1 → K2) :
    {h r : Nat} → {A : FinAlgebra K1 r} → PureRadicalTower K1 h r A →
      Σ (A' : FinAlgebra K2 r), PureRadicalTower K2 h r A'
  | 0, 1, _, .nil => ⟨baseAlg K2, .nil⟩
  | _ + 1, _, _, .snoc base deg hDeg rad =>
      let prev := mapScalars φ base
      let rad' : AlgElem prev.1 := ⟨mapVec φ rad.val⟩
      ⟨radicalStepAlg prev.1 deg (Nat.le_trans (Nat.le_succ 1) hDeg) rad',
        .snoc prev.2 deg hDeg rad'⟩

theorem mapScalars_one {K1 K2 : Type*} [CommRing K1] [CommRing K2]
    (φ : K1 → K2) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    {h r : Nat} → {A : FinAlgebra K1 r} → (T : PureRadicalTower K1 h r A) →
      mapVec φ A.one = (mapScalars φ T).1.one
  | 0, 1, _, .nil => by
      apply vector_ext; intro i
      unfold mapScalars baseAlg; dsimp only
      rw [mapVec_apply, vectorOfFn_apply, vectorOfFn_apply, h1]
  | _ + 1, _, _, .snoc base deg hDeg rad => by
      have ih := mapScalars_one φ h0 h1 base
      change mapVec φ (radicalStepAlg _ deg (Nat.le_trans (Nat.le_succ 1) hDeg) rad).one =
        (radicalStepAlg (mapScalars φ base).1 deg (Nat.le_trans (Nat.le_succ 1) hDeg) ⟨mapVec φ rad.val⟩).one
      rw [radicalStepAlg_one, radicalStepAlg_one, mapVec_unflattenVec]
      apply vector_ext; intro idx
      rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, unflattenVec_pairIdx]
      by_cases hk : (fstIdx idx).val = 0
      · rw [ite_eq_left hk, ite_eq_left hk, ih]
      · rw [ite_eq_right hk, ite_eq_right hk, mapVec_zero φ h0]

theorem mapScalars_mul {K1 K2 : Type*} [CommRing K1] [CommRing K2]
    (φ : K1 → K2) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hAdd : ∀ a b, φ (a + b) = φ a + φ b) (hMul : ∀ a b, φ (a * b) = φ a * φ b) :
    {h r : Nat} → {A : FinAlgebra K1 r} → (T : PureRadicalTower K1 h r A) →
      ∀ (x y : Vec K1 r), mapVec φ (A.mul x y) = (mapScalars φ T).1.mul (mapVec φ x) (mapVec φ y)
  | 0, 1, _, .nil, x, y => by
      apply vector_ext; intro i
      unfold mapScalars baseAlg; dsimp only
      rw [mapVec_apply, vectorOfFn_apply, vectorOfFn_apply, mapVec_apply, mapVec_apply, hMul]
  | _ + 1, _, _, .snoc (A := B) base deg hDeg rad, x, y => by
      have ih := mapScalars_mul φ h0 h1 hAdd hMul base
      change mapVec φ ((radicalStepAlg B deg (Nat.le_trans (Nat.le_succ 1) hDeg) rad).mul x y) =
        (radicalStepAlg (mapScalars φ base).1 deg (Nat.le_trans (Nat.le_succ 1) hDeg) ⟨mapVec φ rad.val⟩).mul
          (mapVec φ x) (mapVec φ y)
      rw [radicalStepAlg_mul, radicalStepAlg_mul, mapVec_unflattenVec]
      apply vector_ext; intro idx
      rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, unflattenVec_pairIdx]
      let m := fstIdx idx
      suffices hSlot : mapVec φ (radicalSlotMul B deg rad x y m).val =
          (radicalSlotMul (mapScalars φ base).1 deg ⟨mapVec φ rad.val⟩ (mapVec φ x) (mapVec φ y) m).val by
        exact congrArg (fun v => v (sndIdx idx)) hSlot
      have hSumVec : ∀ {n : Nat} (f : Fin n → AlgElem B) (g : Fin n → AlgElem (mapScalars φ base).1),
          (∀ i, mapVec φ (f i).val = (g i).val) →
          mapVec φ (sumFin f).val = (sumFin g).val := by
        intro n
        induction n with
        | zero =>
            intro _ _ _
            change mapVec φ (vecZero _) = vecZero _
            exact mapVec_zero φ h0
        | succ n ihn =>
            intro f g hfg
            rw [sumFin_succ, sumFin_succ, AlgElem.add_val, AlgElem.add_val,
              mapVec_add φ hAdd, hfg 0, ihn (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)]
      unfold radicalSlotMul
      apply hSumVec; intro a
      apply hSumVec; intro b
      by_cases h1Eq : a.val + b.val = m.val
      · rw [ite_eq_left h1Eq, ite_eq_left h1Eq]
        change mapVec φ (B.mul (rowSlice x a) (rowSlice y b)) =
          (mapScalars φ base).1.mul (rowSlice (mapVec φ x) a) (rowSlice (mapVec φ y) b)
        rw [ih, mapVec_rowSlice, mapVec_rowSlice]
      · rw [ite_eq_right h1Eq, ite_eq_right h1Eq]
        by_cases h2Eq : a.val + b.val = m.val + deg
        · rw [ite_eq_left h2Eq, ite_eq_left h2Eq]
          change mapVec φ (B.mul rad.val (B.mul (rowSlice x a) (rowSlice y b))) =
            (mapScalars φ base).1.mul (mapVec φ rad.val)
              ((mapScalars φ base).1.mul (rowSlice (mapVec φ x) a) (rowSlice (mapVec φ y) b))
          rw [ih, ih, mapVec_rowSlice, mapVec_rowSlice]
        · rw [ite_eq_right h2Eq, ite_eq_right h2Eq]
          change mapVec φ (vecZero _) = vecZero _
          exact mapVec_zero φ h0

/-- Coordinate-wise element lift `AlgElem A → AlgElem (mapScalars φ T).1`. -/
@[expose] def mapScalarsElem {K1 K2 : Type*} [CommRing K1] [CommRing K2]
    (φ : K1 → K2) {h r : Nat} {A : FinAlgebra K1 r} (T : PureRadicalTower K1 h r A)
    (x : AlgElem A) : AlgElem (mapScalars φ T).1 :=
  ⟨mapVec φ x.val⟩

theorem mapScalarsElem_zero {K1 K2 : Type*} [CommRing K1] [CommRing K2]
    (φ : K1 → K2) (h0 : φ 0 = 0) {h r : Nat} {A : FinAlgebra K1 r}
    (T : PureRadicalTower K1 h r A) :
    mapScalarsElem φ T 0 = 0 :=
  AlgElem.ext_val (mapVec_zero φ h0)

theorem mapScalarsElem_one {K1 K2 : Type*} [CommRing K1] [CommRing K2]
    (φ : K1 → K2) (h0 : φ 0 = 0) (h1 : φ 1 = 1) {h r : Nat} {A : FinAlgebra K1 r}
    (T : PureRadicalTower K1 h r A) :
    mapScalarsElem φ T 1 = 1 :=
  AlgElem.ext_val (mapScalars_one φ h0 h1 T)

theorem mapScalarsElem_add {K1 K2 : Type*} [CommRing K1] [CommRing K2]
    (φ : K1 → K2) (hAdd : ∀ a b, φ (a + b) = φ a + φ b) {h r : Nat} {A : FinAlgebra K1 r}
    (T : PureRadicalTower K1 h r A) (x y : AlgElem A) :
    mapScalarsElem φ T (x + y) = mapScalarsElem φ T x + mapScalarsElem φ T y :=
  AlgElem.ext_val (mapVec_add φ hAdd x.val y.val)

theorem mapScalarsElem_mul {K1 K2 : Type*} [CommRing K1] [CommRing K2]
    (φ : K1 → K2) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hAdd : ∀ a b, φ (a + b) = φ a + φ b) (hMul : ∀ a b, φ (a * b) = φ a * φ b)
    {h r : Nat} {A : FinAlgebra K1 r} (T : PureRadicalTower K1 h r A) (x y : AlgElem A) :
    mapScalarsElem φ T (x * y) = mapScalarsElem φ T x * mapScalarsElem φ T y :=
  AlgElem.ext_val (mapScalars_mul φ h0 h1 hAdd hMul T x.val y.val)

theorem mapScalarsElem_pow {K1 K2 : Type*} [CommRing K1] [CommRing K2]
    (φ : K1 → K2) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hAdd : ∀ a b, φ (a + b) = φ a + φ b) (hMul : ∀ a b, φ (a * b) = φ a * φ b)
    {h r : Nat} {A : FinAlgebra K1 r} (T : PureRadicalTower K1 h r A) (x : AlgElem A) (k : Nat) :
    mapScalarsElem φ T (x ^ k) = (mapScalarsElem φ T x) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact mapScalarsElem_one φ h0 h1 T
  | succ k ih => rw [pow_succ, pow_succ, mapScalarsElem_mul φ h0 h1 hAdd hMul T, ih]

theorem mapScalarsElem_sumFin {K1 K2 : Type*} [CommRing K1] [CommRing K2]
    (φ : K1 → K2) (h0 : φ 0 = 0) (hAdd : ∀ a b, φ (a + b) = φ a + φ b)
    {h r n : Nat} {A : FinAlgebra K1 r} (T : PureRadicalTower K1 h r A) (f : Fin n → AlgElem A) :
    mapScalarsElem φ T (sumFin f) = sumFin (fun i => mapScalarsElem φ T (f i)) := by
  induction n with
  | zero => exact mapScalarsElem_zero φ h0 T
  | succ n ih => rw [sumFin_succ, sumFin_succ, mapScalarsElem_add φ hAdd T, ih]

end PureRadicalTower

/-- Identity algebra embedding on any finite-rank algebra `A`. -/
@[expose] def AlgEmbedding.id {K : Type*} [CommRing K] {d : Nat} (A : FinAlgebra K d) :
    AlgEmbedding A A where
  toAlgHom := AlgHom.id A
  injective h := h

/-! ## Section 11: Transitive field extension towers (`towerFieldExt`) -/

/-- Flatten a relative finite field extension `E` of degree `dE` over `F` (degree `dF` over `K`)
into a single `FinFieldExt K (dE * dF)` on `Vec K (dE * dF)`. -/
def towerFieldExt {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    (F : FinFieldExt K dF) (E : FinFieldExt (AlgElem F.toFinAlgebra) dE) :
    FinFieldExt K (dE * dF) :=
  let toE (x : Vec K (dE * dF)) : Vec (AlgElem F.toFinAlgebra) dE :=
    vectorOfFn fun i => ⟨rowSlice x i⟩
  let fromE (u : Vec (AlgElem F.toFinAlgebra) dE) : Vec K (dE * dF) :=
    unflattenVec fun i => (u i).val
  have hFromTo : ∀ x, fromE (toE x) = x := fun x => by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    change unflattenVec (fun i => ((vectorOfFn fun j => (⟨rowSlice x j⟩ : AlgElem F.toFinAlgebra)) i).val)
        (pairIdx (fstIdx idx) (sndIdx idx)) = x (pairIdx (fstIdx idx) (sndIdx idx))
    rw [unflattenVec_pairIdx, vectorOfFn_apply, rowSlice_apply]
  have hToFrom : ∀ u, toE (fromE u) = u := fun u => by
    apply vector_ext; intro i
    change (vectorOfFn fun k => (⟨rowSlice (unflattenVec fun m => (u m).val) k⟩ : AlgElem F.toFinAlgebra)) i = u i
    rw [vectorOfFn_apply]
    apply AlgElem.ext_val; apply vector_ext; intro j
    rw [rowSlice_apply, unflattenVec_pairIdx]
  have hToZero : toE (vecZero (dE * dF)) = vecZero dE := by
    apply vector_ext; intro i
    change (vectorOfFn fun k => (⟨rowSlice (vecZero (dE * dF)) k⟩ : AlgElem F.toFinAlgebra)) i = vecZero dE i
    rw [vectorOfFn_apply, vecZero_apply]
    apply AlgElem.ext_val; apply vector_ext; intro j
    rw [rowSlice_apply, vecZero_apply, AlgElem.zero_val, vecZero_apply]
  have hToAdd : ∀ x y, toE (vecAdd x y) = vecAdd (toE x) (toE y) := fun x y => by
    apply vector_ext; intro i
    change (vectorOfFn fun k => (⟨rowSlice (vecAdd x y) k⟩ : AlgElem F.toFinAlgebra)) i =
      vecAdd (toE x) (toE y) i
    rw [vectorOfFn_apply, vecAdd_apply]
    dsimp only [toE]; rw [vectorOfFn_apply, vectorOfFn_apply]
    apply AlgElem.ext_val; apply vector_ext; intro j
    rw [rowSlice_apply, vecAdd_apply, AlgElem.add_val, vecAdd_apply, rowSlice_apply, rowSlice_apply]
  have hToSmul : ∀ (c : K) x, toE (vecSmul c x) = vecSmul (AlgElem.scalar c) (toE x) := fun c x => by
    apply vector_ext; intro i
    change (vectorOfFn fun k => (⟨rowSlice (vecSmul c x) k⟩ : AlgElem F.toFinAlgebra)) i =
      vecSmul (AlgElem.scalar c) (toE x) i
    rw [vectorOfFn_apply, vecSmul_apply]
    dsimp only [toE]; rw [vectorOfFn_apply]
    rw [AlgElem.scalar_mul_eq_smul]
    apply AlgElem.ext_val; apply vector_ext; intro j
    rw [rowSlice_apply, vecSmul_apply, AlgElem.smul_val, vecSmul_apply, rowSlice_apply]
  { one := fromE E.one
    mul := fun x y => fromE (E.mul (toE x) (toE y))
    mul_assoc := fun x y z => by rw [hToFrom, hToFrom, E.mul_assoc]
    mul_comm := fun x y => by rw [E.mul_comm]
    one_mul := fun x => by rw [hToFrom, E.one_mul, hFromTo]
    mul_add_left := fun x y z => by
      rw [hToAdd, E.mul_add_left, ← hFromTo (vecAdd _ _), hToAdd, hToFrom, hToFrom]
    mul_smul_left := fun c x y => by
      rw [hToSmul, E.mul_smul_left, ← hFromTo (vecSmul c _), hToSmul, hToFrom]
    inv := fun x => fromE (E.inv (toE x))
    inv_zero := by rw [hToZero, E.inv_zero, ← hToZero, hFromTo]
    mul_inv_cancel := fun x hx => by
      rw [hToFrom]
      have hxE : toE x ≠ vecZero dE := fun h0 => hx (by rw [← hFromTo x, h0, ← hToZero, hFromTo])
      rw [E.mul_inv_cancel (toE x) hxE]
    one_ne_zero := fun h0 => E.one_ne_zero (by
      have h1 := congrArg toE h0; rw [hToFrom, hToZero] at h1; exact h1) }

/-- Pack an element of the relative extension `E` over `F` into `towerFieldExt F E`. -/
@[expose] def toTowerElem {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (u : AlgElem E.toFinAlgebra) : AlgElem (towerFieldExt F E).toFinAlgebra :=
  ⟨unflattenVec fun i => (u.val i).val⟩

/-- Unpack an element of `towerFieldExt F E` back into `E`. -/
@[expose] def fromTowerElem {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (x : AlgElem (towerFieldExt F E).toFinAlgebra) : AlgElem E.toFinAlgebra :=
  ⟨vectorOfFn fun i => ⟨rowSlice x.val i⟩⟩

theorem fromTowerElem_toTowerElem {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (u : AlgElem E.toFinAlgebra) : fromTowerElem (toTowerElem u) = u := by
  apply AlgElem.ext_val; apply vector_ext; intro i
  unfold fromTowerElem toTowerElem; rw [vectorOfFn_apply]
  apply AlgElem.ext_val; apply vector_ext; intro j
  rw [rowSlice_apply, unflattenVec_pairIdx]

theorem toTowerElem_fromTowerElem {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (x : AlgElem (towerFieldExt F E).toFinAlgebra) : toTowerElem (fromTowerElem x) = x := by
  apply AlgElem.ext_val; apply vector_ext; intro idx
  rw [← pairIdx_fst_snd idx]
  unfold toTowerElem fromTowerElem
  rw [unflattenVec_pairIdx, vectorOfFn_apply, rowSlice_apply]

theorem toTowerElem_zero {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} :
    toTowerElem (0 : AlgElem E.toFinAlgebra) = (0 : AlgElem (towerFieldExt F E).toFinAlgebra) := by
  apply AlgElem.ext_val; apply vector_ext; intro idx
  rw [← pairIdx_fst_snd idx]
  unfold toTowerElem
  change unflattenVec (fun i => ((vecZero (K := AlgElem F.toFinAlgebra) dE) i).val) (pairIdx _ _) =
    vecZero (dE * dF) _
  rw [unflattenVec_pairIdx, vecZero_apply, vecZero_apply, AlgElem.zero_val, vecZero_apply]

theorem toTowerElem_one {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} :
    toTowerElem (1 : AlgElem E.toFinAlgebra) = (1 : AlgElem (towerFieldExt F E).toFinAlgebra) := by
  rfl

theorem toTowerElem_add {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (u v : AlgElem E.toFinAlgebra) :
    toTowerElem (u + v) = toTowerElem u + toTowerElem v := by
  apply AlgElem.ext_val; apply vector_ext; intro idx
  rw [← pairIdx_fst_snd idx, AlgElem.add_val, vecAdd_apply]
  unfold toTowerElem
  rw [unflattenVec_pairIdx, unflattenVec_pairIdx, unflattenVec_pairIdx,
    AlgElem.add_val, vecAdd_apply, AlgElem.add_val, vecAdd_apply]

theorem toTowerElem_mul {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (u v : AlgElem E.toFinAlgebra) :
    toTowerElem (u * v) = toTowerElem u * toTowerElem v := by
  apply AlgElem.ext_val
  change unflattenVec (fun i => ((E.mul u.val v.val) i).val) =
    unflattenVec (fun i => ((E.mul (fromTowerElem (toTowerElem u)).val
      (fromTowerElem (toTowerElem v)).val) i).val)
  rw [fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]

theorem toTowerElem_pow {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (u : AlgElem E.toFinAlgebra) (k : Nat) :
    toTowerElem (u ^ k) = (toTowerElem u) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact toTowerElem_one
  | succ k ih => rw [pow_succ, pow_succ, toTowerElem_mul, ih]

theorem toTowerElem_sumFin {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE n : Nat}
    {F : FinFieldExt K dF} {E : FinFieldExt (AlgElem F.toFinAlgebra) dE}
    (f : Fin n → AlgElem E.toFinAlgebra) :
    toTowerElem (sumFin f) = sumFin (fun i => toTowerElem (f i)) := by
  induction n with
  | zero => exact toTowerElem_zero
  | succ n ih => rw [sumFin_succ, sumFin_succ, toTowerElem_add, ih]

/-- Canonical `K`-algebra inclusion `F ↪ towerFieldExt F E`. -/
def towerIncl {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    (F : FinFieldExt K dF) (E : FinFieldExt (AlgElem F.toFinAlgebra) dE) :
    AlgHom F.toFinAlgebra (towerFieldExt F E).toFinAlgebra where
  toFun c := toTowerElem (AlgElem.scalar (A := E.toFinAlgebra) c)
  map_one := by rw [AlgElem.scalar_one]; exact toTowerElem_one
  map_add a b := by rw [AlgElem.scalar_add, toTowerElem_add]
  map_mul a b := by rw [AlgElem.scalar_mul, toTowerElem_mul]
  map_smul q a := by
    apply AlgElem.ext_val; apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx, AlgElem.smul_val, vecSmul_apply]
    unfold toTowerElem
    rw [unflattenVec_pairIdx, unflattenVec_pairIdx]
    have hSc : AlgElem.scalar (A := E.toFinAlgebra) (AlgElem.smul q a) =
        AlgElem.smul (AlgElem.scalar q) (AlgElem.scalar (A := E.toFinAlgebra) a) := by
      rw [← AlgElem.scalar_mul_eq_smul (A := F.toFinAlgebra), AlgElem.scalar_mul,
        AlgElem.scalar_mul_eq_smul]
    rw [hSc, AlgElem.smul_val, vecSmul_apply]
    have hSm := AlgElem.scalar_mul_eq_smul (A := F.toFinAlgebra) q
      ((AlgElem.scalar (A := E.toFinAlgebra) a).val (fstIdx idx))
    exact (congrArg (fun v : AlgElem F.toFinAlgebra => v.val (sndIdx idx)) hSm).trans
      (by rw [AlgElem.smul_val, vecSmul_apply])

/-- Readback equation for `towerIncl`. -/
theorem towerIncl_apply {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    (F : FinFieldExt K dF) (E : FinFieldExt (AlgElem F.toFinAlgebra) dE)
    (c : AlgElem F.toFinAlgebra) :
    (towerIncl F E).toFun c = toTowerElem (AlgElem.scalar (A := E.toFinAlgebra) c) := by
  rfl

/-- Canonical `K`-algebra embedding `F ↪ towerFieldExt F E` (injectivity from `E.scalar_injective`). -/
def towerInclEmbedding {K : Type*} [ExplicitField K] [DecidableEq K] {dF dE : Nat}
    (F : FinFieldExt K dF) (E : FinFieldExt (AlgElem F.toFinAlgebra) dE) :
    AlgEmbedding F.toFinAlgebra (towerFieldExt F E).toFinAlgebra where
  toAlgHom := towerIncl F E
  injective hEq := by
    have h1 := congrArg fromTowerElem hEq
    change fromTowerElem (toTowerElem (AlgElem.scalar (A := E.toFinAlgebra) _)) =
      fromTowerElem (toTowerElem (AlgElem.scalar (A := E.toFinAlgebra) _)) at h1
    rw [fromTowerElem_toTowerElem, fromTowerElem_toTowerElem] at h1
    exact E.scalar_injective h1

end Purelib.Algebra.Galois
