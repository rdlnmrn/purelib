module

public import Purelib.Data.List.OfFn.Basic
public import Purelib.Polynomial.Laurent.Integer
import Purelib.Tactic.QuotientFreeOmega

/-!
# Canonical square matrices over `LaurentInt`

Defines canonical `m × m` square matrices `Mat m` over univariate integral Laurent polynomials
`LaurentInt = ℤ[t, t⁻¹]` with exact cofactor determinant `Mat.det`, matrix arithmetic,
triangular and block-lower determinant formulas, and full determinant multiplicativity
`Mat.det_mul`.
-/

namespace Purelib.Polynomial.Laurent.IntegerMatrix

open Purelib.Data.List.OfFn.Basic
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer

public section

/-! ## Canonical square matrices over `LaurentInt` -/

/-- Structural zero-axiom extensionality for `List α`. -/
private theorem list_ext {α : Type} : ∀ {xs ys : List α},
    xs.length = ys.length →
    (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), xs[i]'h1 = ys[i]'h2) →
    xs = ys
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by cases h
  | [], _ :: _, h, _ => by cases h
  | x :: xs, y :: ys, hLen, hGet => by
      have hHead : x = y := hGet 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hTail : xs = ys := list_ext (Nat.succ.inj hLen)
        (fun i h1 h2 => hGet (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      rw [hHead, hTail]

/-- Proof-irrelevant-free index congruence for `List.getElem` across equal lists. -/
private theorem list_getElem_congr {α : Type} {xs ys : List α} (h : xs = ys)
    (j : Nat) (h1 : j < xs.length) (h2 : j < ys.length) : xs[j]'h1 = ys[j]'h2 := by
  cases h; rfl

set_option genInjectivity false in
/-- Canonical `m × m` square matrix over `LaurentInt`, stored as `m` rows of length `m`. -/
structure Mat (m : Nat) where
  /-- Row list of length `m`, each row having length `m`. -/
  rows : List (List LaurentInt)
  /-- Exact row count `m`. -/
  rowLen : rows.length = m
  /-- Every row has exact length `m`. -/
  colLen : ∀ (i : Nat) (h : i < rows.length), (rows[i]'h).length = m

namespace Mat

/-- Entry `(i, j)` of an `m × m` matrix over `LaurentInt`. -/
@[expose] def get {m : Nat} (A : Mat m) (i j : Fin m) : LaurentInt :=
  let hi : i.val < A.rows.length := by rw [A.rowLen]; exact i.isLt
  (A.rows[i.val]'hi)[j.val]'(by rw [A.colLen i.val hi]; exact j.isLt)

/-- Structural equality from equal underlying row lists. -/
theorem eq_of_rows_eq {m : Nat} {A B : Mat m} (h : A.rows = B.rows) : A = B := by
  cases A; cases B; cases h; rfl

/-- Zero-axiom pointwise extensionality for `Mat m`. -/
theorem ext {m : Nat} {A B : Mat m} (h : ∀ i j : Fin m, A.get i j = B.get i j) : A = B := by
  apply eq_of_rows_eq
  refine list_ext (by rw [A.rowLen, B.rowLen]) (fun r hr1 hr2 => ?_)
  refine list_ext (by rw [A.colLen r hr1, B.colLen r hr2]) (fun c hc1 hc2 => ?_)
  have hr : r < m := by rw [← A.rowLen]; exact hr1
  have hc : c < m := by rw [← A.colLen r hr1]; exact hc1
  exact h ⟨r, hr⟩ ⟨c, hc⟩

/-- Build an `m × m` matrix from a function `Fin m → Fin m → LaurentInt`. -/
@[expose] def ofFn {m : Nat} (f : Fin m → Fin m → LaurentInt) : Mat m where
  rows := List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin m => f i j))
  rowLen := length_ofFn
  colLen := fun i hi => by
    have hi' : i < m := by
      rw [← length_ofFn (function := fun r : Fin m => List.ofFn (fun c : Fin m => f r c))]
      exact hi
    rw [getElem_ofFn (fun r : Fin m => List.ofFn (fun c : Fin m => f r c)) ⟨i, hi'⟩ hi]
    exact length_ofFn

/-- Pointwise evaluation formula for `Mat.ofFn`. -/
theorem get_ofFn {m : Nat} (f : Fin m → Fin m → LaurentInt) (i j : Fin m) :
    (ofFn f).get i j = f i j := by
  unfold get ofFn
  have hi : i.val < (List.ofFn (fun r : Fin m => List.ofFn (fun c : Fin m => f r c))).length := by
    rw [length_ofFn]; exact i.isLt
  have hRow : (List.ofFn (fun r : Fin m => List.ofFn (fun c : Fin m => f r c)))[i.val]'hi =
      List.ofFn (fun c : Fin m => f i c) :=
    getElem_ofFn (fun r : Fin m => List.ofFn (fun c : Fin m => f r c)) i hi
  exact (list_getElem_congr hRow j.val _ (by rw [length_ofFn]; exact j.isLt)).trans
    (getElem_ofFn (fun c : Fin m => f i c) j (by rw [length_ofFn]; exact j.isLt))

/-- Identity `m × m` matrix over `LaurentInt`. -/
@[expose] def id (m : Nat) : Mat m :=
  ofFn (fun i j => if i.val = j.val then one else zero)

/-- Pointwise subtraction `A - B` of `m × m` matrices. -/
@[expose] def sub {m : Nat} (A B : Mat m) : Mat m :=
  ofFn (fun i j => Integer.sub (A.get i j) (B.get i j))

/-- Pointwise addition `A + B` of `m × m` matrices. -/
@[expose] def add {m : Nat} (A B : Mat m) : Mat m :=
  ofFn (fun i j => Integer.add (A.get i j) (B.get i j))

/-- Transpose `Aᵀ` of an `m × m` matrix. -/
@[expose] def transpose {m : Nat} (A : Mat m) : Mat m :=
  ofFn (fun i j => A.get j i)

/-- Finite sum `∑_{k < n} f k` in `LaurentInt`. -/
@[expose] def sumFin : (n : Nat) → (Fin n → LaurentInt) → LaurentInt
  | 0, _ => zero
  | k + 1, f => Integer.add (f ⟨0, Nat.zero_lt_succ k⟩) (sumFin k (fun j => f j.succ))

/-- Matrix multiplication `A · B` of `m × m` matrices over `LaurentInt`. -/
@[expose] def mul {m : Nat} (A B : Mat m) : Mat m :=
  ofFn (fun i j => sumFin m (fun k => Integer.mul (A.get i k) (B.get k j)))

/-- Delete row `0` and column `col` from an `(m + 1) × (m + 1)` matrix. -/
@[expose] def minor0 {m : Nat} (A : Mat (m + 1)) (col : Fin (m + 1)) : Mat m :=
  ofFn (fun i j =>
    A.get i.succ (if h : j.val < col.val then ⟨j.val, Nat.lt_trans h col.isLt⟩ else j.succ))

/-- Exact cofactor determinant `det : Mat m → LaurentInt`, expanding along row `0`. -/
@[expose] def det : {m : Nat} → Mat m → LaurentInt
  | 0, _ => one
  | m + 1, A =>
      sumFin (m + 1) (fun j =>
        let entry := A.get ⟨0, Nat.zero_lt_succ m⟩ j
        if entry = zero then zero
        else
          let term := Integer.mul entry (det (minor0 A j))
          if j.val % 2 = 0 then term else neg term)

/-- Safe row lookup returning `0` when index `r` is out of range `0 ≤ r < m`. -/
@[expose] def getOpt {m : Nat} (A : Mat m) (r : Int) (c : Fin m) : LaurentInt :=
  if _ : 0 ≤ r then
    if h2 : r.toNat < m then A.get ⟨r.toNat, h2⟩ c else zero
  else zero

/-- `getOpt` at a valid `Fin m` index `r` equals `A.get r c`. -/
theorem getOpt_fin {m : Nat} (A : Mat m) (r c : Fin m) :
    A.getOpt (r.val : Int) c = A.get r c := by
  unfold getOpt
  have h1 : (0 : Int) ≤ (r.val : Int) := Int.natCast_nonneg r.val
  have hToNat : ((r.val : Int)).toNat = r.val := rfl
  have h2 : ((r.val : Int)).toNat < m := r.isLt
  rw [dite_eq_left h1, dite_eq_left h2]
  exact congrArg (fun x => A.get x c) (Fin.ext hToNat)

/-- Entry evaluation of `Mat.id`. -/
theorem get_id {m : Nat} (i j : Fin m) :
    (Mat.id m).get i j = if i.val = j.val then one else zero :=
  get_ofFn _ i j

end Mat

/-! ## Matrix ring and determinant multiplicativity (`Mat.det_mul`) -/

namespace Mat

/-- Congruence for finite sums over `Fin n` in `LaurentInt`. -/
theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → LaurentInt},
    (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      change Integer.add (f ⟨0, Nat.zero_lt_succ k⟩) (sumFin k (fun j => f j.succ)) =
        Integer.add (g ⟨0, Nat.zero_lt_succ k⟩) (sumFin k (fun j => g j.succ))
      rw [h ⟨0, Nat.zero_lt_succ k⟩, sumFin_congr (fun j => h j.succ)]

/-- Finite sum of zeros in `LaurentInt` is zero. -/
theorem sumFin_zero : ∀ n : Nat, sumFin n (fun _ => zero) = zero
  | 0 => rfl
  | k + 1 => by
      change Integer.add zero (sumFin k (fun _ => zero)) = zero
      rw [sumFin_zero k, Integer.zero_add]

/-- Finite sum in `LaurentInt` distributes over pointwise addition. -/
theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → LaurentInt),
    sumFin n (fun i => Integer.add (f i) (g i)) = Integer.add (sumFin n f) (sumFin n g)
  | 0, _, _ => (Integer.zero_add zero).symm
  | k + 1, f, g => by
      change Integer.add (Integer.add (f ⟨0, Nat.zero_lt_succ k⟩) (g ⟨0, Nat.zero_lt_succ k⟩))
          (sumFin k (fun j => Integer.add (f j.succ) (g j.succ))) =
        Integer.add (Integer.add (f ⟨0, Nat.zero_lt_succ k⟩) (sumFin k (fun j => f j.succ)))
          (Integer.add (g ⟨0, Nat.zero_lt_succ k⟩) (sumFin k (fun j => g j.succ)))
      rw [sumFin_add (fun j => f j.succ) (fun j => g j.succ)]
      refine Integer.ext (fun e => by
        rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
            Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]; omega0)

/-- Finite sum in `LaurentInt` commutes with negation. -/
theorem sumFin_neg : ∀ {n : Nat} (f : Fin n → LaurentInt),
    sumFin n (fun i => neg (f i)) = neg (sumFin n f)
  | 0, _ => rfl
  | k + 1, f => by
      change Integer.add (neg (f ⟨0, Nat.zero_lt_succ k⟩)) (sumFin k (fun j => neg (f j.succ))) =
        neg (Integer.add (f ⟨0, Nat.zero_lt_succ k⟩) (sumFin k (fun j => f j.succ)))
      rw [sumFin_neg (fun j => f j.succ), Integer.neg_add]

/-- Left scalar multiplication pulls out of `sumFin` in `LaurentInt`. -/
theorem sumFin_mul_left : ∀ {n : Nat} (s : LaurentInt) (f : Fin n → LaurentInt),
    sumFin n (fun i => Integer.mul s (f i)) = Integer.mul s (sumFin n f)
  | 0, s, _ => (Integer.mul_zero s).symm
  | k + 1, s, f => by
      change Integer.add (Integer.mul s (f ⟨0, Nat.zero_lt_succ k⟩))
          (sumFin k (fun j => Integer.mul s (f j.succ))) =
        Integer.mul s (Integer.add (f ⟨0, Nat.zero_lt_succ k⟩) (sumFin k (fun j => f j.succ)))
      rw [sumFin_mul_left s (fun j => f j.succ), Integer.mul_add]

/-- Right scalar multiplication pulls out of `sumFin` in `LaurentInt`. -/
theorem sumFin_mul_right {n : Nat} (f : Fin n → LaurentInt) (s : LaurentInt) :
    sumFin n (fun i => Integer.mul (f i) s) = Integer.mul (sumFin n f) s := by
  have h1 : sumFin n (fun i => Integer.mul (f i) s) = sumFin n (fun i => Integer.mul s (f i)) :=
    sumFin_congr (fun i => Integer.mul_comm (f i) s)
  rw [h1, sumFin_mul_left, Integer.mul_comm]

/-- Fubini swap of nested finite sums in `LaurentInt`. -/
theorem sumFin_swap : ∀ {m n : Nat} (f : Fin m → Fin n → LaurentInt),
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => (sumFin_zero n).symm
  | k + 1, n, f => by
      change Integer.add (sumFin n (fun j => f ⟨0, Nat.zero_lt_succ k⟩ j))
          (sumFin k (fun i => sumFin n (fun j => f i.succ j))) =
        sumFin n (fun j => Integer.add (f ⟨0, Nat.zero_lt_succ k⟩ j)
          (sumFin k (fun i => f i.succ j)))
      rw [sumFin_swap (fun i j => f i.succ j), sumFin_add]

/-- A finite sum supported on a single index equals its value at that index. -/
theorem sumFin_single_fn : ∀ {n : Nat} (i : Fin n) (f : Fin n → LaurentInt),
    (∀ k : Fin n, k.val ≠ i.val → f k = zero) → sumFin n f = f i
  | 0, i, _, _ => False.elim (Nat.not_lt_zero i.val i.isLt)
  | k + 1, i, f, hZero => by
      change Integer.add (f ⟨0, Nat.zero_lt_succ k⟩) (sumFin k (fun j => f j.succ)) = f i
      by_cases hi : i.val = 0
      · have hI : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi
        rw [hI]
        have hTail : sumFin k (fun j => f j.succ) = zero :=
          (sumFin_congr (fun j => hZero j.succ (by change j.val + 1 ≠ i.val; omega0))).trans
            (sumFin_zero k)
        rw [hTail, Integer.add_zero]
      · have hHead : f ⟨0, Nat.zero_lt_succ k⟩ = zero := hZero ⟨0, Nat.zero_lt_succ k⟩ (by change 0 ≠ i.val; omega0)
        let i' : Fin k := ⟨i.val - 1, by have := i.isLt; omega0⟩
        have hI : i = i'.succ := Fin.ext (by change i.val = i.val - 1 + 1; omega0)
        rw [hHead, Integer.zero_add, hI]
        exact sumFin_single_fn i' (fun j => f j.succ) (fun j hj =>
          hZero j.succ (by change j.val + 1 ≠ i.val; change j.val ≠ i.val - 1 at hj; omega0))

/-- Splitting off the last term of `sumFin (m + 1)`. -/
theorem sumFin_split_last : ∀ {m : Nat} (f : Fin (m + 1) → LaurentInt),
    sumFin (m + 1) f = Integer.add (sumFin m (fun j => f j.castSucc)) (f (Fin.last m))
  | 0, f => by
      change Integer.add (f ⟨0, Nat.zero_lt_succ 0⟩) zero =
        Integer.add zero (f ⟨0, Nat.zero_lt_succ 0⟩)
      rw [Integer.add_zero, Integer.zero_add]
  | k + 1, f => by
      change Integer.add (f ⟨0, Nat.zero_lt_succ (k + 1)⟩) (sumFin (k + 1) (fun j => f j.succ)) =
        Integer.add (Integer.add (f ⟨0, Nat.zero_lt_succ (k + 1)⟩)
            (sumFin k (fun j => f j.succ.castSucc)))
          (f (Fin.last (k + 1)))
      rw [sumFin_split_last (fun j => f j.succ), Integer.add_assoc]
      rfl

/-- Right identity for matrix multiplication: `A · I = A`. -/
theorem mul_id {m : Nat} (A : Mat m) : mul A (Mat.id m) = A := by
  apply ext; intro i j
  unfold mul; rw [get_ofFn]
  have hS := sumFin_single_fn j (fun k => Integer.mul (A.get i k) ((Mat.id m).get k j)) (fun k hk => by
    rw [get_id, ite_eq_right hk, Integer.mul_zero])
  rw [hS, get_id, ite_eq_left rfl, Integer.mul_one]

/-- Left identity for matrix multiplication: `I · A = A`. -/
theorem id_mul {m : Nat} (A : Mat m) : mul (Mat.id m) A = A := by
  apply ext; intro i j
  unfold mul; rw [get_ofFn]
  have hS := sumFin_single_fn i (fun k => Integer.mul ((Mat.id m).get i k) (A.get k j)) (fun k hk => by
    rw [get_id, ite_eq_right hk.symm, Integer.zero_mul])
  rw [hS, get_id, ite_eq_left rfl, Integer.one_mul]

/-- Associativity of matrix multiplication: `(A · B) · C = A · (B · C)`. -/
theorem mul_assoc {m : Nat} (A B C : Mat m) : mul (mul A B) C = mul A (mul B C) := by
  apply ext; intro i j
  unfold mul; rw [get_ofFn, get_ofFn]
  have hL : sumFin m (fun k => Integer.mul ((ofFn fun r c => sumFin m fun l =>
        Integer.mul (A.get r l) (B.get l c)).get i k) (C.get k j)) =
      sumFin m (fun k => sumFin m (fun l => Integer.mul (Integer.mul (A.get i l) (B.get l k)) (C.get k j))) :=
    sumFin_congr (fun k => by rw [get_ofFn, ← sumFin_mul_right])
  have hR : sumFin m (fun l => Integer.mul (A.get i l) ((ofFn fun r c => sumFin m fun k =>
        Integer.mul (B.get r k) (C.get k c)).get l j)) =
      sumFin m (fun l => sumFin m (fun k => Integer.mul (A.get i l) (Integer.mul (B.get l k) (C.get k j)))) :=
    sumFin_congr (fun l => by rw [get_ofFn, ← sumFin_mul_left])
  rw [hL, hR, sumFin_swap]
  exact sumFin_congr (fun l => sumFin_congr (fun k => Integer.mul_assoc _ _ _))

/-- Left distributivity of matrix multiplication over subtraction. -/
theorem mul_sub {m : Nat} (A B C : Mat m) : mul A (sub B C) = sub (mul A B) (mul A C) := by
  apply ext; intro i j
  unfold mul sub; rw [get_ofFn, get_ofFn, get_ofFn, get_ofFn, Integer.sub_eq_add_neg, ← sumFin_neg, ← sumFin_add]
  exact sumFin_congr (fun k => by
    rw [get_ofFn, Integer.sub_eq_add_neg, Integer.mul_add, Integer.mul_neg])

/-- Right distributivity of matrix multiplication over subtraction. -/
theorem sub_mul {m : Nat} (A B C : Mat m) : mul (sub A B) C = sub (mul A C) (mul B C) := by
  apply ext; intro i j
  unfold mul sub; rw [get_ofFn, get_ofFn, get_ofFn, get_ofFn, Integer.sub_eq_add_neg, ← sumFin_neg, ← sumFin_add]
  exact sumFin_congr (fun k => by
    rw [get_ofFn, Integer.sub_eq_add_neg, Integer.add_mul, Integer.neg_mul])

private def signNat (k : Nat) (x : LaurentInt) : LaurentInt :=
  if k % 2 = 0 then x else neg x

private theorem signNat_zero (k : Nat) : signNat k zero = zero := by
  unfold signNat
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; rfl

private theorem signNat_add (k : Nat) (x y : LaurentInt) :
    signNat k (Integer.add x y) = Integer.add (signNat k x) (signNat k y) := by
  unfold signNat
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, Integer.neg_add]

private theorem signNat_neg (k : Nat) (x : LaurentInt) :
    signNat k (neg x) = neg (signNat k x) := by
  unfold signNat
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem signNat_mul_left (k : Nat) (s x : LaurentInt) :
    signNat k (Integer.mul s x) = Integer.mul s (signNat k x) := by
  unfold signNat
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Integer.mul_neg]

private theorem signNat_mul_right (k : Nat) (x s : LaurentInt) :
    signNat k (Integer.mul x s) = Integer.mul (signNat k x) s := by
  unfold signNat
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Integer.neg_mul]

private theorem signNat_succ (k : Nat) (x : LaurentInt) :
    signNat (k + 1) x = neg (signNat k x) := by
  unfold signNat
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega0
    rw [ite_eq_left h, ite_eq_right h1]
  · have h1 : (k + 1) % 2 = 0 := by omega0
    rw [ite_eq_right h, ite_eq_left h1, Integer.neg_neg]

private theorem det_succ_eq {m : Nat} (A : Mat (m + 1)) :
    det A = sumFin (m + 1) (fun j =>
      signNat j.val (Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ j) (det (minor0 A j)))) := by
  change sumFin (m + 1) (fun j =>
      let entry := A.get ⟨0, Nat.zero_lt_succ m⟩ j
      if entry = zero then zero
      else signNat j.val (Integer.mul entry (det (minor0 A j)))) = _
  refine sumFin_congr (fun j => ?_)
  dsimp only
  by_cases h : A.get ⟨0, Nat.zero_lt_succ m⟩ j = zero
  · rw [ite_eq_left h, h, Integer.zero_mul, signNat_zero]
  · rw [ite_eq_right h]

/-- Determinant of a matrix with an all-zero column vanishes. -/
theorem det_zero_col : ∀ {m : Nat} (A : Mat m) (c : Fin m),
    (∀ r : Fin m, A.get r c = zero) → det A = zero
  | 0, _, c, _ => False.elim (Nat.not_lt_zero c.val c.isLt)
  | m + 1, A, c, hZero => by
      rw [det_succ_eq]
      refine (sumFin_congr (fun j => ?_)).trans (sumFin_zero (m + 1))
      by_cases hj : j.val = c.val
      · have hJ : j = c := Fin.ext hj
        rw [hJ, hZero ⟨0, Nat.zero_lt_succ m⟩, Integer.zero_mul, signNat_zero]
      · let c' : Fin m := if hLt : c.val < j.val then ⟨c.val, by have := j.isLt; omega0⟩
            else ⟨c.val - 1, by have := c.isLt; omega0⟩
        have hCol : ∀ r : Fin m, (minor0 A j).get r c' = zero := fun r => by
          unfold minor0; rw [get_ofFn]
          by_cases hLt : c.val < j.val
          · have hc' : c'.val = c.val := by dsimp only [c']; rw [dite_eq_left hLt]
            have hCmp : c'.val < j.val := by omega0
            rw [dite_eq_left hCmp]
            have hEq : (⟨c'.val, Nat.lt_trans hCmp j.isLt⟩ : Fin (m + 1)) = c := Fin.ext hc'
            rw [hEq]; exact hZero r.succ
          · have hc' : c'.val = c.val - 1 := by dsimp only [c']; rw [dite_eq_right hLt]
            have hCmp : ¬(c'.val < j.val) := by omega0
            rw [dite_eq_right hCmp]
            have hEq : c'.succ = c := Fin.ext (by change c'.val + 1 = c.val; omega0)
            rw [hEq]; exact hZero r.succ
        rw [det_zero_col (minor0 A j) c' hCol, Integer.mul_zero, signNat_zero]

/-- Determinant of the `m × m` identity matrix is `1`. -/
theorem det_id : ∀ m : Nat, det (Mat.id m) = one
  | 0 => rfl
  | m + 1 => by
      rw [det_succ_eq]
      have hSingle := sumFin_single_fn ⟨0, Nat.zero_lt_succ m⟩
        (fun j => signNat j.val (Integer.mul ((Mat.id (m + 1)).get ⟨0, Nat.zero_lt_succ m⟩ j)
          (det (minor0 (Mat.id (m + 1)) j))))
        (fun j hj => by
          rw [get_id, ite_eq_right hj.symm, Integer.zero_mul, signNat_zero])
      rw [hSingle, get_id, ite_eq_left rfl, Integer.one_mul]
      have hMin : minor0 (Mat.id (m + 1)) ⟨0, Nat.zero_lt_succ m⟩ = Mat.id m := by
        apply ext; intro r c
        unfold minor0; rw [get_ofFn, dite_eq_right (Nat.not_lt_zero c.val), get_id, get_id]
        by_cases h : r.val = c.val
        · have h1 : r.succ.val = c.succ.val := by change r.val + 1 = c.val + 1; omega0
          rw [ite_eq_left h, ite_eq_left h1]
        · have h1 : r.succ.val ≠ c.succ.val := by change r.val + 1 ≠ c.val + 1; omega0
          rw [ite_eq_right h, ite_eq_right h1]
      rw [hMin, det_id m]; rfl

/-- Product of diagonal entries of an `m × m` matrix. -/
@[expose] def diagProd : {m : Nat} → Mat m → LaurentInt
  | 0, _ => one
  | m + 1, A => Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
      (diagProd (minor0 A ⟨0, Nat.zero_lt_succ m⟩))

/-- Determinant of an upper-triangular matrix equals the product of its diagonal entries. -/
theorem det_upperTriangular : ∀ {m : Nat} (A : Mat m),
    (∀ i j : Fin m, j.val < i.val → A.get i j = zero) → det A = diagProd A
  | 0, _, _ => rfl
  | m + 1, A, hUpper => by
      rw [det_succ_eq]
      have hSingle := sumFin_single_fn ⟨0, Nat.zero_lt_succ m⟩
        (fun j => signNat j.val (Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ j) (det (minor0 A j))))
        (fun j hj => by
          have hjPos : (0 : Nat) < j.val := by change j.val ≠ 0 at hj; omega0
          have hZeroCol : ∀ r : Fin m, (minor0 A j).get r ⟨0, by have := j.isLt; omega0⟩ = zero := fun r => by
            unfold minor0; rw [get_ofFn, dite_eq_left hjPos]
            exact hUpper r.succ ⟨0, Nat.zero_lt_succ m⟩ (Nat.zero_lt_succ r.val)
          rw [det_zero_col (minor0 A j) ⟨0, by have := j.isLt; omega0⟩ hZeroCol, Integer.mul_zero, signNat_zero])
      rw [hSingle]
      change Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
          (det (minor0 A ⟨0, Nat.zero_lt_succ m⟩)) =
        Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
          (diagProd (minor0 A ⟨0, Nat.zero_lt_succ m⟩))
      rw [det_upperTriangular (minor0 A ⟨0, Nat.zero_lt_succ m⟩) (fun i j hij => by
        unfold minor0; rw [get_ofFn, dite_eq_right (Nat.not_lt_zero j.val)]
        exact hUpper i.succ j.succ (Nat.succ_lt_succ hij))]

/-- Determinant of a lower-triangular matrix equals the product of its diagonal entries. -/
theorem det_lowerTriangular : ∀ {m : Nat} (A : Mat m),
    (∀ i j : Fin m, i.val < j.val → A.get i j = zero) → det A = diagProd A
  | 0, _, _ => rfl
  | m + 1, A, hLower => by
      rw [det_succ_eq]
      have hSingle := sumFin_single_fn ⟨0, Nat.zero_lt_succ m⟩
        (fun j => signNat j.val (Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ j) (det (minor0 A j))))
        (fun j hj => by
          have hjPos : (0 : Nat) < j.val := by change j.val ≠ 0 at hj; omega0
          rw [hLower ⟨0, Nat.zero_lt_succ m⟩ j hjPos, Integer.zero_mul, signNat_zero])
      rw [hSingle]
      change Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
          (det (minor0 A ⟨0, Nat.zero_lt_succ m⟩)) =
        Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
          (diagProd (minor0 A ⟨0, Nat.zero_lt_succ m⟩))
      rw [det_lowerTriangular (minor0 A ⟨0, Nat.zero_lt_succ m⟩) (fun i j hij => by
        unfold minor0; rw [get_ofFn, dite_eq_right (Nat.not_lt_zero j.val)]
        exact hLower i.succ j.succ (Nat.succ_lt_succ hij))]

/-- Top-left `m × m` submatrix of an `(m + 1) × (m + 1)` matrix. -/
@[expose] def topLeft {m : Nat} (A : Mat (m + 1)) : Mat m :=
  ofFn (fun i j => A.get i.castSucc j.castSucc)

/-- Block-lower-triangular determinant: if column `m` of `A : Mat (m + 1)` vanishes in rows
`0 .. m - 1`, then `det A = det (topLeft A) · A_{m, m}`. -/
theorem det_blockLower : ∀ {m : Nat} (A : Mat (m + 1)),
    (∀ r : Fin m, A.get r.castSucc (Fin.last m) = zero) →
    det A = Integer.mul (det (topLeft A)) (A.get (Fin.last m) (Fin.last m))
  | 0, A, _ => by
      rw [det_succ_eq]
      change Integer.add (signNat 0 (Integer.mul (A.get ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩) one)) zero =
        Integer.mul one (A.get ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)
      rw [Integer.add_zero, Integer.mul_one, Integer.one_mul]; rfl
  | m + 1, A, hZero => by
      rw [det_succ_eq, sumFin_split_last]
      have h0Eq : A.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ (Fin.last (m + 1)) = zero :=
        hZero ⟨0, Nat.zero_lt_succ m⟩
      have hLast : signNat (Fin.last (m + 1)).val
          (Integer.mul (A.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ (Fin.last (m + 1)))
            (det (minor0 A (Fin.last (m + 1))))) = zero := by
        rw [h0Eq, Integer.zero_mul, signNat_zero]
      rw [hLast, Integer.add_zero, det_succ_eq, ← sumFin_mul_right]
      refine sumFin_congr (fun j => ?_)
      have hMinZero : ∀ r : Fin m, (minor0 A j.castSucc).get r.castSucc (Fin.last m) = zero := fun r => by
        unfold minor0; rw [get_ofFn]
        have hNotLt : ¬((Fin.last m).val < j.castSucc.val) := by
          change ¬(m < j.val); have := j.isLt; omega0
        rw [dite_eq_right hNotLt]
        exact hZero r.succ
      have hIH := det_blockLower (minor0 A j.castSucc) hMinZero
      have hTop : topLeft (minor0 A j.castSucc) = minor0 (topLeft A) j := by
        apply ext; intro r c
        unfold topLeft minor0; rw [get_ofFn, get_ofFn, get_ofFn, get_ofFn]
        by_cases hLt : c.val < j.val
        · have hLt' : c.castSucc.val < j.castSucc.val := hLt
          rw [dite_eq_left hLt', dite_eq_left hLt]; rfl
        · have hLt' : ¬(c.castSucc.val < j.castSucc.val) := hLt
          rw [dite_eq_right hLt', dite_eq_right hLt]; rfl
      have hCorner : (minor0 A j.castSucc).get (Fin.last m) (Fin.last m) =
          A.get (Fin.last (m + 1)) (Fin.last (m + 1)) := by
        unfold minor0; rw [get_ofFn]
        have hNotLt : ¬((Fin.last m).val < j.castSucc.val) := by
          change ¬(m < j.val); have := j.isLt; omega0
        rw [dite_eq_right hNotLt]; rfl
      rw [hIH, hTop, hCorner, ← Integer.mul_assoc, ← signNat_mul_right]
      unfold topLeft; rw [get_ofFn]; rfl

/-- Replace row `r` of `A` by row vector `u`. -/
private def setRow {m : Nat} (A : Mat m) (r : Fin m) (u : Fin m → LaurentInt) : Mat m :=
  ofFn (fun i j => if i.val = r.val then u j else A.get i j)

private theorem setRow_get_eq {m : Nat} (A : Mat m) (r : Fin m) (u : Fin m → LaurentInt) (j : Fin m) :
    (setRow A r u).get r j = u j := by
  unfold setRow; rw [get_ofFn, ite_eq_left rfl]

private theorem setRow_get_ne {m : Nat} (A : Mat m) (r i : Fin m) (h : i.val ≠ r.val)
    (u : Fin m → LaurentInt) (j : Fin m) :
    (setRow A r u).get i j = A.get i j := by
  unfold setRow; rw [get_ofFn, ite_eq_right h]

private theorem setRow_self {m : Nat} (A : Mat m) (r : Fin m) :
    setRow A r (fun j => A.get r j) = A := by
  apply ext; intro i j; unfold setRow; rw [get_ofFn]
  by_cases h : i.val = r.val
  · have hEq : i = r := Fin.ext h; rw [ite_eq_left h, hEq]
  · rw [ite_eq_right h]

private theorem setRow_congr {m : Nat} (A : Mat m) (r : Fin m) {u v : Fin m → LaurentInt}
    (h : ∀ c : Fin m, u c = v c) : setRow A r u = setRow A r v := by
  apply ext; intro i j; unfold setRow; rw [get_ofFn, get_ofFn]
  by_cases hi : i.val = r.val
  · rw [ite_eq_left hi, ite_eq_left hi, h j]
  · rw [ite_eq_right hi, ite_eq_right hi]

private def RowLinear {m : Nat} (F : Mat m → LaurentInt) : Prop :=
  (∀ (A : Mat m) (r : Fin m) (u v : Fin m → LaurentInt),
    F (setRow A r (fun c => Integer.add (u c) (v c))) =
      Integer.add (F (setRow A r u)) (F (setRow A r v))) ∧
  (∀ (A : Mat m) (r : Fin m) (s : LaurentInt) (u : Fin m → LaurentInt),
    F (setRow A r (fun c => Integer.mul s (u c))) = Integer.mul s (F (setRow A r u)))

private def RowAlternating {m : Nat} (F : Mat m → LaurentInt) : Prop :=
  ∀ (A : Mat m) (r₁ r₂ : Fin m), r₁.val ≠ r₂.val →
    (∀ c : Fin m, A.get r₁ c = A.get r₂ c) → F A = zero

/-- Swap rows `r₁` and `r₂` of an `m × m` matrix. -/
private def swapRows {m : Nat} (A : Mat m) (r₁ r₂ : Fin m) : Mat m :=
  ofFn (fun i j =>
    if i.val = r₁.val then A.get r₂ j
    else if i.val = r₂.val then A.get r₁ j
    else A.get i j)

private theorem rowLinear_rowAlternating_swap {m : Nat} {F : Mat m → LaurentInt}
    (hLin : RowLinear F) (hAlt : RowAlternating F)
    (A : Mat m) (r₁ r₂ : Fin m) (hNe : r₁.val ≠ r₂.val) :
    F (swapRows A r₁ r₂) = neg (F A) := by
  let u := fun c => A.get r₁ c
  let v := fun c => A.get r₂ c
  let w := fun c => Integer.add (u c) (v c)
  let B := setRow (setRow A r₁ w) r₂ w
  have hB0 : F B = zero := hAlt B r₁ r₂ hNe (fun c => by
    rw [setRow_get_ne _ r₂ r₁ hNe, setRow_get_eq, setRow_get_eq])
  have hExp : F B =
      Integer.add (Integer.add (F (setRow (setRow A r₁ u) r₂ u))
        (F (setRow (setRow A r₁ u) r₂ v)))
        (Integer.add (F (setRow (setRow A r₁ v) r₂ u))
          (F (setRow (setRow A r₁ v) r₂ v))) := by
    dsimp only [B, w]
    rw [hLin.1 (setRow A r₁ (fun c => Integer.add (u c) (v c))) r₂ u v]
    have hSwap : ∀ x : Fin m → LaurentInt,
        setRow (setRow A r₁ (fun c => Integer.add (u c) (v c))) r₂ x =
          setRow (setRow A r₂ x) r₁ (fun c => Integer.add (u c) (v c)) := fun x => by
      apply ext; intro i j
      by_cases h2 : i.val = r₂.val
      · have h1 : i.val ≠ r₁.val := by omega0
        have hi : i = r₂ := Fin.ext h2
        rw [hi, setRow_get_eq, setRow_get_ne _ r₁ r₂ hNe.symm, setRow_get_eq]
      · rw [setRow_get_ne _ r₂ i h2]
        by_cases h1 : i.val = r₁.val
        · have hi : i = r₁ := Fin.ext h1
          rw [hi, setRow_get_eq, setRow_get_eq]
        · rw [setRow_get_ne _ r₁ i h1, setRow_get_ne _ r₁ i h1, setRow_get_ne _ r₂ i h2]
    have hSwap2 : ∀ x y : Fin m → LaurentInt,
        setRow (setRow A r₂ y) r₁ x = setRow (setRow A r₁ x) r₂ y := fun x y => by
      apply ext; intro i j
      by_cases h2 : i.val = r₂.val
      · have hi : i = r₂ := Fin.ext h2
        rw [hi, setRow_get_ne _ r₁ r₂ hNe.symm, setRow_get_eq, setRow_get_eq]
      · rw [setRow_get_ne _ r₂ i h2]
        by_cases h1 : i.val = r₁.val
        · have hi : i = r₁ := Fin.ext h1
          rw [hi, setRow_get_eq, setRow_get_eq]
        · rw [setRow_get_ne _ r₁ i h1, setRow_get_ne _ r₂ i h2, setRow_get_ne _ r₁ i h1]
    rw [hSwap u, hSwap v, hLin.1 _ r₁ u v, hLin.1 _ r₁ u v,
        hSwap2 u u, hSwap2 v u, hSwap2 u v, hSwap2 v v]
    refine Integer.ext (fun e => by
      rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
          Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]; omega0)
  have hUU : F (setRow (setRow A r₁ u) r₂ u) = zero :=
    hAlt _ r₁ r₂ hNe (fun c => by rw [setRow_get_ne _ r₂ r₁ hNe, setRow_get_eq, setRow_get_eq])
  have hVV : F (setRow (setRow A r₁ v) r₂ v) = zero :=
    hAlt _ r₁ r₂ hNe (fun c => by rw [setRow_get_ne _ r₂ r₁ hNe, setRow_get_eq, setRow_get_eq])
  have hUV : setRow (setRow A r₁ u) r₂ v = A := by
    rw [setRow_self A r₁, setRow_self A r₂]
  have hVU : setRow (setRow A r₁ v) r₂ u = swapRows A r₁ r₂ := by
    apply ext; intro i j; unfold swapRows; rw [get_ofFn]
    by_cases h1 : i.val = r₁.val
    · have hi : i = r₁ := Fin.ext h1
      rw [ite_eq_left h1, hi, setRow_get_ne _ r₂ r₁ hNe, setRow_get_eq]
    · rw [ite_eq_right h1]
      by_cases h2 : i.val = r₂.val
      · have hi : i = r₂ := Fin.ext h2
        rw [ite_eq_left h2, hi, setRow_get_eq]
      · rw [ite_eq_right h2, setRow_get_ne _ r₂ i h2, setRow_get_ne _ r₁ i h1]
  rw [hB0, hUU, hVV, hUV, hVU, Integer.zero_add, Integer.add_zero] at hExp
  refine Integer.ext (fun e => ?_)
  have he := congrArg (fun p => Integer.coeff p e) hExp
  rw [Integer.coeff_zero, Integer.coeff_add] at he
  rw [Integer.coeff_neg]; omega0

private theorem rowLinear_rowAlternating_addMul {m : Nat} {F : Mat m → LaurentInt}
    (hLin : RowLinear F) (hAlt : RowAlternating F)
    (A : Mat m) (r₁ r₂ : Fin m) (hNe : r₁.val ≠ r₂.val) (s : LaurentInt) :
    F (setRow A r₂ (fun c => Integer.add (A.get r₂ c) (Integer.mul s (A.get r₁ c)))) = F A := by
  rw [hLin.1, hLin.2, setRow_self]
  have hZero : F (setRow A r₂ (fun c => A.get r₁ c)) = zero :=
    hAlt _ r₁ r₂ hNe (fun c => by rw [setRow_get_ne _ r₂ r₁ hNe, setRow_get_eq])
  rw [hZero, Integer.mul_zero, Integer.add_zero]

private theorem rowLinear_det : ∀ m : Nat, RowLinear (@det m)
  | 0 => ⟨fun _ r _ _ => False.elim (Nat.not_lt_zero r.val r.isLt),
          fun _ r _ _ => False.elim (Nat.not_lt_zero r.val r.isLt)⟩
  | m + 1 => by
      have ih := rowLinear_det m
      refine ⟨fun A r u v => ?_, fun A r s u => ?_⟩
      · by_cases hr : r.val = 0
        · have hR : r = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hr; subst hR
          rw [det_succ_eq, det_succ_eq, det_succ_eq, ← sumFin_add]
          refine sumFin_congr (fun j => ?_)
          have hMin : ∀ w : Fin (m + 1) → LaurentInt, minor0 (setRow A ⟨0, Nat.zero_lt_succ m⟩ w) j = minor0 A j :=
            fun w => by
              apply ext; intro a b; unfold minor0; rw [get_ofFn, get_ofFn]
              exact setRow_get_ne A ⟨0, Nat.zero_lt_succ m⟩ a.succ (Nat.succ_ne_zero a.val) w _
          rw [setRow_get_eq, setRow_get_eq, setRow_get_eq, hMin, hMin, hMin, Integer.add_mul, signNat_add]
        · let r' : Fin m := ⟨r.val - 1, by have := r.isLt; omega0⟩
          have hR : r = r'.succ := Fin.ext (by change r.val = r.val - 1 + 1; omega0)
          rw [hR, det_succ_eq, det_succ_eq, det_succ_eq, ← sumFin_add]
          refine sumFin_congr (fun j => ?_)
          rw [setRow_get_ne A r'.succ ⟨0, Nat.zero_lt_succ m⟩ (by change 0 ≠ r'.val + 1; omega0),
              setRow_get_ne A r'.succ ⟨0, Nat.zero_lt_succ m⟩ (by change 0 ≠ r'.val + 1; omega0),
              setRow_get_ne A r'.succ ⟨0, Nat.zero_lt_succ m⟩ (by change 0 ≠ r'.val + 1; omega0)]
          let restrict (w : Fin (m + 1) → LaurentInt) : Fin m → LaurentInt := fun b =>
            w (if h : b.val < j.val then ⟨b.val, Nat.lt_trans h j.isLt⟩ else b.succ)
          have hMin : ∀ w, minor0 (setRow A r'.succ w) j = setRow (minor0 A j) r' (restrict w) := fun w => by
            apply ext; intro a b; unfold minor0 setRow; rw [get_ofFn, get_ofFn, get_ofFn, get_ofFn]
            by_cases ha : a.val = r'.val
            · have ha' : a.succ.val = r'.succ.val := by change a.val + 1 = r'.val + 1; omega0
              rw [ite_eq_left ha, ite_eq_left ha']
            · have ha' : a.succ.val ≠ r'.succ.val := by change a.val + 1 ≠ r'.val + 1; omega0
              rw [ite_eq_right ha, ite_eq_right ha']
          rw [hMin, hMin, hMin]
          change signNat j.val (Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ j)
              (det (setRow (minor0 A j) r' (fun b => Integer.add (restrict u b) (restrict v b))))) = _
          rw [ih.1 (minor0 A j) r' (restrict u) (restrict v), Integer.mul_add, signNat_add]
      · by_cases hr : r.val = 0
        · have hR : r = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hr; subst hR
          rw [det_succ_eq, det_succ_eq, ← sumFin_mul_left]
          refine sumFin_congr (fun j => ?_)
          have hMin : ∀ w : Fin (m + 1) → LaurentInt, minor0 (setRow A ⟨0, Nat.zero_lt_succ m⟩ w) j = minor0 A j :=
            fun w => by
              apply ext; intro a b; unfold minor0; rw [get_ofFn, get_ofFn]
              exact setRow_get_ne A ⟨0, Nat.zero_lt_succ m⟩ a.succ (Nat.succ_ne_zero a.val) w _
          rw [setRow_get_eq, setRow_get_eq, hMin, hMin, Integer.mul_assoc, signNat_mul_left]
        · let r' : Fin m := ⟨r.val - 1, by have := r.isLt; omega0⟩
          have hR : r = r'.succ := Fin.ext (by change r.val = r.val - 1 + 1; omega0)
          rw [hR, det_succ_eq, det_succ_eq, ← sumFin_mul_left]
          refine sumFin_congr (fun j => ?_)
          rw [setRow_get_ne A r'.succ ⟨0, Nat.zero_lt_succ m⟩ (by change 0 ≠ r'.val + 1; omega0),
              setRow_get_ne A r'.succ ⟨0, Nat.zero_lt_succ m⟩ (by change 0 ≠ r'.val + 1; omega0)]
          let restrict (w : Fin (m + 1) → LaurentInt) : Fin m → LaurentInt := fun b =>
            w (if h : b.val < j.val then ⟨b.val, Nat.lt_trans h j.isLt⟩ else b.succ)
          have hMin : ∀ w, minor0 (setRow A r'.succ w) j = setRow (minor0 A j) r' (restrict w) := fun w => by
            apply ext; intro a b; unfold minor0 setRow; rw [get_ofFn, get_ofFn, get_ofFn, get_ofFn]
            by_cases ha : a.val = r'.val
            · have ha' : a.succ.val = r'.succ.val := by change a.val + 1 = r'.val + 1; omega0
              rw [ite_eq_left ha, ite_eq_left ha']
            · have ha' : a.succ.val ≠ r'.succ.val := by change a.val + 1 ≠ r'.val + 1; omega0
              rw [ite_eq_right ha, ite_eq_right ha']
          rw [hMin, hMin]
          change signNat j.val (Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ j)
              (det (setRow (minor0 A j) r' (fun b => Integer.mul s (restrict u b))))) = _
          rw [ih.2 (minor0 A j) r' s (restrict u), ← Integer.mul_assoc,
              Integer.mul_comm (A.get ⟨0, Nat.zero_lt_succ m⟩ j) s, Integer.mul_assoc, signNat_mul_left]

private def skipCol {m : Nat} (j : Fin (m + 1)) (l : Fin m) : Fin (m + 1) :=
  if h : l.val < j.val then ⟨l.val, Nat.lt_trans h j.isLt⟩ else l.succ

private theorem minor0_minor0_comm {m : Nat} (A : Mat (m + 2)) (a b : Fin (m + 1))
    (hLe : a.val ≤ b.val) :
    minor0 (minor0 A b.succ) a = minor0 (minor0 A a.castSucc) b := by
  apply ext; intro r c
  unfold minor0; rw [get_ofFn, get_ofFn, get_ofFn, get_ofFn]
  have hCol :
      (if h1 : (if h2 : c.val < a.val then ⟨c.val, Nat.lt_trans h2 a.isLt⟩ else c.succ).val < b.succ.val then
        ⟨(if h2 : c.val < a.val then ⟨c.val, Nat.lt_trans h2 a.isLt⟩ else c.succ).val,
          Nat.lt_trans h1 b.succ.isLt⟩
      else (if h2 : c.val < a.val then ⟨c.val, Nat.lt_trans h2 a.isLt⟩ else c.succ).succ) =
      (if h1 : (if h2 : c.val < b.val then ⟨c.val, Nat.lt_trans h2 b.isLt⟩ else c.succ).val < a.castSucc.val then
        ⟨(if h2 : c.val < b.val then ⟨c.val, Nat.lt_trans h2 b.isLt⟩ else c.succ).val,
          Nat.lt_trans h1 a.castSucc.isLt⟩
      else (if h2 : c.val < b.val then ⟨c.val, Nat.lt_trans h2 b.isLt⟩ else c.succ).succ) := by
    by_cases hca : c.val < a.val
    · have hcb : c.val < b.val := Nat.lt_of_lt_of_le hca hLe
      have hcb' : c.val < b.succ.val := by change c.val < b.val + 1; omega0
      have hca' : c.val < a.castSucc.val := hca
      rw [dite_eq_left hca, dite_eq_left hcb, dite_eq_left hcb', dite_eq_left hca']
    · rw [dite_eq_right hca]
      by_cases hcb : c.val < b.val
      · have hcsb : c.succ.val < b.succ.val := by change c.val + 1 < b.val + 1; omega0
        have hca' : ¬(c.val < a.castSucc.val) := hca
        rw [dite_eq_left hcsb, dite_eq_left hcb, dite_eq_right hca']
        exact Fin.ext rfl
      · have hcsb : ¬(c.succ.val < b.succ.val) := by change ¬(c.val + 1 < b.val + 1); omega0
        have hcsa : ¬(c.succ.val < a.castSucc.val) := by change ¬(c.val + 1 < a.val); omega0
        rw [dite_eq_right hcsb, dite_eq_right hcb, dite_eq_right hcsa]
  exact congrArg (A.get r.succ.succ) hCol

private theorem det_eq_zero_of_row0_eq_row1 {m : Nat} (A : Mat (m + 2))
    (hEq : ∀ c : Fin (m + 2), A.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ c =
      A.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ c) :
    det A = zero := by
  let T (j : Fin (m + 2)) (l : Fin (m + 1)) : LaurentInt :=
    signNat j.val (signNat l.val (Integer.mul (A.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ j)
      (Integer.mul (A.get ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ (skipCol j l))
        (det (minor0 (minor0 A j) l)))))
  have hExpand : det A = sumFin (m + 2) (fun j => sumFin (m + 1) (fun l => T j l)) := by
    rw [det_succ_eq]
    refine sumFin_congr (fun j => ?_)
    rw [det_succ_eq (minor0 A j), ← sumFin_mul_left, ← sumFin_congr (fun l => by
      rw [← signNat_mul_left])]
    have hSignSum : ∀ (k : Nat) (f : Fin (m + 1) → LaurentInt),
        signNat k (sumFin (m + 1) f) = sumFin (m + 1) (fun l => signNat k (f l)) := fun k f => by
      unfold signNat
      by_cases hk : k % 2 = 0
      · rw [ite_eq_left hk]; exact (sumFin_congr (fun _ => ite_eq_left hk)).symm
      · rw [ite_eq_right hk, ← sumFin_neg]; exact (sumFin_congr (fun _ => ite_eq_right hk)).symm
    rw [hSignSum]
    refine sumFin_congr (fun l => ?_)
    change signNat j.val (signNat l.val (Integer.mul (A.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ j)
        (Integer.mul ((minor0 A j).get ⟨0, Nat.zero_lt_succ m⟩ l) (det (minor0 (minor0 A j) l))))) = _
    unfold minor0; rw [get_ofFn]; rfl
  let U : LaurentInt := sumFin (m + 2) (fun j => sumFin (m + 1) (fun l => if j.val ≤ l.val then T j l else zero))
  let L : LaurentInt := sumFin (m + 2) (fun j => sumFin (m + 1) (fun l => if l.val < j.val then T j l else zero))
  have hSplit : det A = Integer.add U L := by
    rw [hExpand]
    dsimp only [U, L]
    rw [← sumFin_add]
    refine sumFin_congr (fun j => ?_)
    rw [← sumFin_add]
    refine sumFin_congr (fun l => ?_)
    by_cases h : j.val ≤ l.val
    · have hNot : ¬(l.val < j.val) := by omega0
      rw [ite_eq_left h, ite_eq_right hNot, Integer.add_zero]
    · have hLt : l.val < j.val := by omega0
      rw [ite_eq_right h, ite_eq_left hLt, Integer.zero_add]
  have hU : U = sumFin (m + 1) (fun a => sumFin (m + 1) (fun b =>
      if a.val ≤ b.val then T a.castSucc b else zero)) := by
    dsimp only [U]
    rw [sumFin_split_last]
    have hLast : sumFin (m + 1) (fun l => if (Fin.last (m + 1)).val ≤ l.val then T (Fin.last (m + 1)) l else zero) =
        zero :=
      (sumFin_congr (fun l => by
        have hN : ¬((Fin.last (m + 1)).val ≤ l.val) := by have := l.isLt; change ¬(m + 1 ≤ l.val); omega0
        rw [ite_eq_right hN])).trans (sumFin_zero (m + 1))
    rw [hLast, Integer.add_zero]
    exact sumFin_congr (fun a => sumFin_congr (fun b => rfl))
  have hL : L = sumFin (m + 1) (fun a => sumFin (m + 1) (fun b =>
      if a.val ≤ b.val then T b.succ a else zero)) := by
    dsimp only [L]
    change Integer.add (sumFin (m + 1) (fun l => if l.val < 0 then T ⟨0, Nat.zero_lt_succ (m + 1)⟩ l else zero))
        (sumFin (m + 1) (fun b => sumFin (m + 1) (fun a => if a.val < b.succ.val then T b.succ a else zero))) = _
    have hZero0 : sumFin (m + 1) (fun l => if l.val < 0 then T ⟨0, Nat.zero_lt_succ (m + 1)⟩ l else zero) = zero :=
      (sumFin_congr (fun l => ite_eq_right (Nat.not_lt_zero l.val))).trans (sumFin_zero (m + 1))
    rw [hZero0, Integer.zero_add, sumFin_swap]
    refine sumFin_congr (fun a => sumFin_congr (fun b => ?_))
    by_cases h : a.val ≤ b.val
    · have hLt : a.val < b.succ.val := by change a.val < b.val + 1; omega0
      rw [ite_eq_left h, ite_eq_left hLt]
    · have hLt : ¬(a.val < b.succ.val) := by change ¬(a.val < b.val + 1); omega0
      rw [ite_eq_right h, ite_eq_right hLt]
  have hCancel : ∀ (a b : Fin (m + 1)), a.val ≤ b.val → T b.succ a = neg (T a.castSucc b) := fun a b hLe => by
    dsimp only [T]
    have hSk1 : skipCol b.succ a = a.castSucc := by
      unfold skipCol; rw [dite_eq_left (by change a.val < b.val + 1; omega0)]; exact Fin.ext rfl
    have hSk2 : skipCol a.castSucc b = b.succ := by
      unfold skipCol; rw [dite_eq_right (by change ¬(b.val < a.val); omega0)]
    rw [hSk1, hSk2, minor0_minor0_comm A a b hLe,
        ← hEq a.castSucc, ← hEq b.succ,
        ← Integer.mul_assoc, ← Integer.mul_assoc,
        Integer.mul_comm (A.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ b.succ)
          (A.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ a.castSucc)]
    have hBS : b.succ.val = b.val + 1 := rfl
    have hAC : a.castSucc.val = a.val := rfl
    have hSwapSign : ∀ (p q : Nat) (x : LaurentInt), signNat p (signNat q x) = signNat q (signNat p x) :=
      fun p q x => by
        unfold signNat
        by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
        · rw [ite_eq_left hp, ite_eq_left hq, ite_eq_left hq, ite_eq_left hp]
        · rw [ite_eq_left hp, ite_eq_right hq, ite_eq_right hq, ite_eq_left hp]
        · rw [ite_eq_right hp, ite_eq_left hq, ite_eq_left hq, ite_eq_right hp]
        · rw [ite_eq_right hp, ite_eq_right hq, ite_eq_right hq, ite_eq_right hp]
    rw [hBS, hAC, signNat_succ b.val, hSwapSign b.val a.val]
  have hLNeg : L = neg U := by
    rw [hL, hU, ← sumFin_neg]
    refine sumFin_congr (fun a => ?_)
    rw [← sumFin_neg]
    refine sumFin_congr (fun b => ?_)
    by_cases h : a.val ≤ b.val
    · rw [ite_eq_left h, ite_eq_left h, hCancel a b h]
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  rw [hSplit, hLNeg, Integer.add_neg]

private theorem rowAlternating_det : ∀ m : Nat, RowAlternating (@det m)
  | 0 => fun _ r₁ _ _ _ => False.elim (Nat.not_lt_zero r₁.val r₁.isLt)
  | 1 => fun _ r₁ r₂ hNe _ => False.elim (by have := r₁.isLt; have := r₂.isLt; omega0)
  | m + 2 => fun A r₁ r₂ hNe hEq => by
      have ih := rowAlternating_det (m + 1)
      have hLin := rowLinear_det (m + 1)
      have hZeroOfRow0 : ∀ (r : Fin (m + 2)), r.val ≠ 0 →
          (∀ c : Fin (m + 2), A.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ c = A.get r c) → det A = zero := fun r hr0 hEq0 => by
        by_cases h2 : r.val = 1
        · have hr2 : r = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ := Fin.ext h2; subst hr2
          exact det_eq_zero_of_row0_eq_row1 A hEq0
        · let r2' : Fin (m + 1) := ⟨r.val - 1, by have := r.isLt; omega0⟩
          have hr2 : r = r2'.succ := Fin.ext (by change r.val = r.val - 1 + 1; omega0)
          have hr2Pos : r2'.val ≠ 0 := by change r.val - 1 ≠ 0; omega0
          let r1Idx : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
          let A' := swapRows A r1Idx r
          have hDetSwap : det A' = neg (det A) := by
            rw [det_succ_eq A', det_succ_eq A, ← sumFin_neg]
            refine sumFin_congr (fun j => ?_)
            have hRow0 : A'.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ j = A.get ⟨0, Nat.zero_lt_succ (m + 1)⟩ j := by
              unfold A' swapRows; rw [get_ofFn, ite_eq_right (by change 0 ≠ 1; omega0), ite_eq_right hr0.symm]
            have hMin : minor0 A' j = swapRows (minor0 A j) ⟨0, Nat.zero_lt_succ m⟩ r2' := by
              apply ext; intro a b; unfold A' minor0 swapRows; rw [get_ofFn, get_ofFn, get_ofFn]
              by_cases ha0 : a.val = 0
              · have ha1 : a.succ.val = 1 := by change a.val + 1 = 1; omega0
                rw [ite_eq_left ha0, ite_eq_left ha1, hr2, get_ofFn]
              · have ha1 : a.succ.val ≠ 1 := by change a.val + 1 ≠ 1; omega0
                rw [ite_eq_right ha0, ite_eq_right ha1]
                by_cases har : a.val = r2'.val
                · have har' : a.succ.val = r.val := by
                    change a.val + 1 = r.val; change a.val = r.val - 1 at har; omega0
                  rw [ite_eq_left har, ite_eq_left har', get_ofFn]; rfl
                · have har' : a.succ.val ≠ r.val := by
                    change a.val + 1 ≠ r.val; change a.val ≠ r.val - 1 at har; omega0
                  rw [ite_eq_right har, ite_eq_right har', get_ofFn]
            rw [hRow0, hMin, rowLinear_rowAlternating_swap hLin ih (minor0 A j) ⟨0, Nat.zero_lt_succ m⟩ r2' hr2Pos.symm,
                Integer.mul_neg, signNat_neg]
          have hA'Zero : det A' = zero := det_eq_zero_of_row0_eq_row1 A' (fun c => by
            unfold A' swapRows; rw [get_ofFn, get_ofFn,
                ite_eq_right (by change 0 ≠ 1; omega0), ite_eq_right hr0.symm,
                ite_eq_left rfl]
            exact hEq0 c)
          rw [hA'Zero] at hDetSwap
          have hNeg0 : neg (det A) = zero := hDetSwap.symm
          rw [← Integer.neg_neg (det A), hNeg0]; rfl
      by_cases h1 : r₁.val = 0
      · have hr1 : r₁ = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext h1; subst hr1
        exact hZeroOfRow0 r₂ hNe.symm hEq
      · by_cases h2 : r₂.val = 0
        · have hr2 : r₂ = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext h2; subst hr2
          exact hZeroOfRow0 r₁ h1 (fun c => (hEq c).symm)
        · let r1' : Fin (m + 1) := ⟨r₁.val - 1, by have := r₁.isLt; omega0⟩
          let r2' : Fin (m + 1) := ⟨r₂.val - 1, by have := r₂.isLt; omega0⟩
          have hr1 : r₁ = r1'.succ := Fin.ext (by change r₁.val = r₁.val - 1 + 1; omega0)
          have hr2 : r₂ = r2'.succ := Fin.ext (by change r₂.val = r₂.val - 1 + 1; omega0)
          have hNe' : r1'.val ≠ r2'.val := by change r₁.val - 1 ≠ r₂.val - 1; omega0
          rw [det_succ_eq]
          refine (sumFin_congr (fun j => ?_)).trans (sumFin_zero (m + 2))
          have hZeroMin : det (minor0 A j) = zero := ih (minor0 A j) r1' r2' hNe' (fun c => by
            unfold minor0; rw [get_ofFn, get_ofFn, ← hr1, ← hr2]; exact hEq _)
          rw [hZeroMin, Integer.mul_zero, signNat_zero]

/-- Embed an `m × m` matrix `M` into `(m + 1) × (m + 1)` with standard basis row `e_j` in row `0`
and column `j` zeroed below row `0`. -/
private def embedRow0 {m : Nat} (j : Fin (m + 1)) (M : Mat m) : Mat (m + 1) :=
  ofFn (fun r c =>
    if hr : r.val = 0 then
      if c.val = j.val then one else zero
    else
      let r' : Fin m := ⟨r.val - 1, by have := r.isLt; omega0⟩
      if hLt : c.val < j.val then M.get r' ⟨c.val, by have := j.isLt; omega0⟩
      else if hc : c.val = j.val then zero
      else M.get r' ⟨c.val - 1, by have := c.isLt; omega0⟩)

private theorem embedRow0_id_shift {m : Nat} {F : Mat (m + 1) → LaurentInt}
    (hLin : RowLinear F) (hAlt : RowAlternating F) :
    ∀ (k : Nat) (hk : k < m + 1),
      F (embedRow0 ⟨k, hk⟩ (Mat.id m)) = signNat k (F (Mat.id (m + 1)))
  | 0, hk => by
      have hEq : embedRow0 ⟨0, hk⟩ (Mat.id m) = Mat.id (m + 1) := by
        apply ext; intro r c; unfold embedRow0; rw [get_ofFn, get_id]
        by_cases hr : r.val = 0
        · rw [dite_eq_left hr]
          by_cases hc : c.val = 0
          · rw [ite_eq_left hc, ite_eq_left (by omega0 : r.val = c.val)]
          · rw [ite_eq_right hc, ite_eq_right (by omega0 : r.val ≠ c.val)]
        · rw [dite_eq_right hr, dite_eq_right (Nat.not_lt_zero c.val)]
          by_cases hc : c.val = 0
          · rw [dite_eq_left hc, ite_eq_right (by omega0 : r.val ≠ c.val)]
          · rw [dite_eq_right hc, get_id]
            by_cases heq : r.val - 1 = c.val - 1
            · rw [ite_eq_left heq, ite_eq_left (by omega0 : r.val = c.val)]
            · rw [ite_eq_right heq, ite_eq_right (by omega0 : r.val ≠ c.val)]
      rw [hEq]; rfl
  | k + 1, hk => by
      have hkPrev : k < m + 1 := Nat.lt_of_succ_lt hk
      let A := embedRow0 ⟨k + 1, hk⟩ (Mat.id m)
      -- Swap row 0 (which is e_{k+1}) and row k+1 (which is e_k)... wait:
      -- In embedRow0 (k+1) I: row 0 = e_{k+1}, row r (1 ≤ r ≤ k+1) = e_{r-1}, row r (r > k+1) = e_r!
      -- In embedRow0 k I: row 0 = e_k, row r (1 ≤ r ≤ k) = e_{r-1}, row k+1 = e_{k+1}, row r (r > k+1) = e_r!
      -- So swapping row 0 and row (k + 1) turns embedRow0 (k + 1) I directly into embedRow0 k I!!
      have hSwap : swapRows (embedRow0 ⟨k + 1, hk⟩ (Mat.id m)) ⟨0, Nat.zero_lt_succ m⟩ ⟨k + 1, hk⟩ =
          embedRow0 ⟨k, hkPrev⟩ (Mat.id m) := by
        apply ext; intro r c; unfold swapRows embedRow0; rw [get_ofFn]
        by_cases hr0 : r.val = 0
        · rw [ite_eq_left hr0, get_ofFn, get_ofFn, dite_eq_right (Nat.succ_ne_zero k), dite_eq_left hr0]
          by_cases hck : c.val < k + 1
          · rw [dite_eq_left hck, get_id]
            by_cases hEq : k = c.val
            · rw [ite_eq_left (by change k + 1 - 1 = c.val; omega0), ite_eq_left hEq.symm]
            · rw [ite_eq_right (by change k + 1 - 1 ≠ c.val; omega0), ite_eq_right (Ne.symm hEq)]
          · rw [dite_eq_right hck]
            have hcNe : c.val ≠ k := by omega0
            rw [ite_eq_right hcNe]
            by_cases hck1 : c.val = k + 1
            · rw [dite_eq_left hck1]
            · rw [dite_eq_right hck1, get_id, ite_eq_right (by change k + 1 - 1 ≠ c.val - 1; omega0)]
        · rw [ite_eq_right hr0]
          by_cases hrk : r.val = k + 1
          · rw [ite_eq_left hrk, get_ofFn, get_ofFn, dite_eq_left rfl, dite_eq_right hr0]
            by_cases hck : c.val < k
            · rw [dite_eq_left hck, ite_eq_right (by omega0 : c.val ≠ k + 1), get_id,
                  ite_eq_right (by change r.val - 1 ≠ c.val; omega0)]
            · rw [dite_eq_right hck]
              by_cases hck0 : c.val = k
              · rw [dite_eq_left hck0, ite_eq_right (by omega0 : c.val ≠ k + 1)]
              · rw [dite_eq_right hck0, get_id]
                by_cases hck1 : c.val = k + 1
                · rw [ite_eq_left hck1, ite_eq_left (by change r.val - 1 = c.val - 1; omega0)]
                · rw [ite_eq_right hck1, ite_eq_right (by change r.val - 1 ≠ c.val - 1; omega0)]
          · rw [ite_eq_right hrk, get_ofFn, get_ofFn, dite_eq_right hr0, dite_eq_right hr0]
            by_cases hck : c.val < k
            · have hck1 : c.val < k + 1 := Nat.lt_succ_of_lt hck
              rw [dite_eq_left hck, dite_eq_left hck1]
            · rw [dite_eq_right hck]
              by_cases hck0 : c.val = k
              · have hck1 : c.val < k + 1 := by omega0
                rw [dite_eq_left hck0, dite_eq_left hck1, get_id,
                    ite_eq_right (by change r.val - 1 ≠ c.val; omega0)]
              · rw [dite_eq_right hck0]
                by_cases hck1 : c.val = k + 1
                · have hNotLt : ¬(c.val < k + 1) := by omega0
                  rw [dite_eq_right hNotLt, dite_eq_left hck1, get_id,
                      ite_eq_right (by change r.val - 1 ≠ c.val - 1; omega0)]
                · have hNotLt : ¬(c.val < k + 1) := by omega0
                  rw [dite_eq_right hNotLt, dite_eq_right hck1]
      have hNeg := rowLinear_rowAlternating_swap hLin hAlt (embedRow0 ⟨k + 1, hk⟩ (Mat.id m))
        ⟨0, Nat.zero_lt_succ m⟩ ⟨k + 1, hk⟩ (by change 0 ≠ k + 1; omega0)
      rw [hSwap, embedRow0_id_shift hLin hAlt k hkPrev] at hNeg
      rw [signNat_succ, hNeg, Integer.neg_neg]

private theorem rowLinear_rowAlternating_zeroCol {m : Nat} {F : Mat (m + 1) → LaurentInt}
    (hLin : RowLinear F) (hAlt : RowAlternating F) (j : Fin (m + 1)) :
    ∀ (rem : Nat) (_hrem : rem ≤ m) (A : Mat (m + 1)),
      (∀ c : Fin (m + 1), A.get ⟨0, Nat.zero_lt_succ m⟩ c = if c.val = j.val then one else zero) →
      (∀ r : Fin m, r.val < m - rem → A.get r.succ j = zero) →
      F A = F (embedRow0 j (minor0 A j))
  | 0, _, A, hRow0, hCleared => by
      have hEq : A = embedRow0 j (minor0 A j) := by
        apply ext; intro r c; unfold embedRow0; rw [get_ofFn]
        by_cases hr : r.val = 0
        · have hR : r = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hr
          rw [dite_eq_left hr, hR]; exact hRow0 c
        · rw [dite_eq_right hr]
          let r' : Fin m := ⟨r.val - 1, by have := r.isLt; omega0⟩
          have hR : r = r'.succ := Fin.ext (by change r.val = r.val - 1 + 1; omega0)
          by_cases hLt : c.val < j.val
          · rw [dite_eq_left hLt]; unfold minor0; rw [get_ofFn, dite_eq_left hLt, ← hR]
          · rw [dite_eq_right hLt]
            by_cases hc : c.val = j.val
            · have hC : c = j := Fin.ext hc
              rw [dite_eq_left hc, hR, hC]; exact hCleared r' (by have := r'.isLt; omega0)
            · rw [dite_eq_right hc]; unfold minor0; rw [get_ofFn]
              have hNot : ¬(c.val - 1 < j.val) := by omega0
              rw [dite_eq_right hNot, ← hR]
              exact congrArg (A.get r) (Fin.ext (by change c.val = c.val - 1 + 1; omega0))
      exact congrArg F hEq
  | rem + 1, hrem, A, hRow0, hCleared => by
      let k := m - (rem + 1)
      have hkLt : k < m := by omega0
      let rk : Fin m := ⟨k, hkLt⟩
      let s := neg (A.get rk.succ j)
      let A' := setRow A rk.succ (fun c => Integer.add (A.get rk.succ c)
        (Integer.mul s (A.get ⟨0, Nat.zero_lt_succ m⟩ c)))
      have hStep : F A' = F A :=
        rowLinear_rowAlternating_addMul hLin hAlt A ⟨0, Nat.zero_lt_succ m⟩ rk.succ
          (by change 0 ≠ k + 1; omega0) s
      have hRow0' : ∀ c : Fin (m + 1), A'.get ⟨0, Nat.zero_lt_succ m⟩ c =
          if c.val = j.val then one else zero := fun c => by
        rw [setRow_get_ne A rk.succ ⟨0, Nat.zero_lt_succ m⟩ (by change 0 ≠ k + 1; omega0)]
        exact hRow0 c
      have hCleared' : ∀ r : Fin m, r.val < m - rem → A'.get r.succ j = zero := fun r hr => by
        by_cases hEq : r.val = k
        · have hR : r = rk := Fin.ext hEq
          rw [hR, setRow_get_eq, hRow0 j, ite_eq_left rfl, Integer.mul_one]
          exact Integer.add_neg (A.get rk.succ j)
        · rw [setRow_get_ne A rk.succ r.succ (by change r.val + 1 ≠ k + 1; omega0)]
          exact hCleared r (by omega0)
      have hMinEq : minor0 A' j = minor0 A j := by
        apply ext; intro r c; unfold minor0; rw [get_ofFn, get_ofFn]
        by_cases hEq : r.val = k
        · have hR : r = rk := Fin.ext hEq
          rw [hR, setRow_get_eq]
          have hColNe :
              (if h : c.val < j.val then (⟨c.val, Nat.lt_trans h j.isLt⟩ : Fin (m + 1)) else c.succ).val ≠
                j.val := by
            by_cases hLt : c.val < j.val
            · rw [dite_eq_left hLt]; change c.val ≠ j.val; omega0
            · rw [dite_eq_right hLt]; change c.val + 1 ≠ j.val; omega0
          rw [hRow0, ite_eq_right hColNe, Integer.mul_zero, Integer.add_zero]
        · rw [setRow_get_ne A rk.succ r.succ (by change r.val + 1 ≠ k + 1; omega0)]
      have hRec := rowLinear_rowAlternating_zeroCol hLin hAlt j rem (Nat.le_of_succ_le hrem) A' hRow0' hCleared'
      rw [← hStep, hRec, hMinEq]

/-- Uniqueness of alternating row-multilinear forms on `Mat m`: every such `F` satisfies
`F A = det A · F (Mat.id m)`. -/
private theorem alt_multilin_eq_det_mul : ∀ {m : Nat} (F : Mat m → LaurentInt),
    RowLinear F → RowAlternating F → ∀ A : Mat m, F A = Integer.mul (det A) (F (Mat.id m))
  | 0, F, _, _, A => by
      have hA : A = Mat.id 0 := ext (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
      rw [hA, det_id, Integer.one_mul]
  | m + 1, F, hLin, hAlt, A => by
      let basis (j : Fin (m + 1)) : Fin (m + 1) → LaurentInt := fun c => if c.val = j.val then one else zero
      have hExpandRow0 : ∀ (k : Nat) (hk : k ≤ m + 1) (u : Fin (m + 1) → LaurentInt),
          (∀ c : Fin (m + 1), k ≤ c.val → u c = zero) →
          F (setRow A ⟨0, Nat.zero_lt_succ m⟩ u) =
            sumFin (m + 1) (fun j =>
              if j.val < k then Integer.mul (u j) (F (setRow A ⟨0, Nat.zero_lt_succ m⟩ (basis j)))
              else zero) := by
        intro k
        induction k with
        | zero =>
            intro _ u hu
            have hZeroU : F (setRow A ⟨0, Nat.zero_lt_succ m⟩ (fun c => Integer.mul zero (u c))) =
                Integer.mul zero (F (setRow A ⟨0, Nat.zero_lt_succ m⟩ u)) :=
              hLin.2 A ⟨0, Nat.zero_lt_succ m⟩ zero u
            have hEqZ : setRow A ⟨0, Nat.zero_lt_succ m⟩ (fun c => Integer.mul zero (u c)) =
                setRow A ⟨0, Nat.zero_lt_succ m⟩ u :=
              setRow_congr A ⟨0, Nat.zero_lt_succ m⟩ (fun c => by
                rw [Integer.zero_mul, hu c (Nat.zero_le c.val)])
            rw [hEqZ, Integer.zero_mul] at hZeroU
            rw [hZeroU]
            exact ((sumFin_congr (fun j => ite_eq_right (Nat.not_lt_zero j.val))).trans
              (sumFin_zero (m + 1))).symm
        | succ k ih =>
            intro hk u hu
            let jk : Fin (m + 1) := ⟨k, hk⟩
            let u' : Fin (m + 1) → LaurentInt := fun c => if c.val = k then zero else u c
            have hSplit : setRow A ⟨0, Nat.zero_lt_succ m⟩ u =
                setRow A ⟨0, Nat.zero_lt_succ m⟩
                  (fun c => Integer.add (u' c) (Integer.mul (u jk) (basis jk c))) :=
              setRow_congr A ⟨0, Nat.zero_lt_succ m⟩ (fun c => by
                dsimp only [u', basis]
                by_cases hc : c.val = k
                · have hC : c = jk := Fin.ext hc
                  rw [ite_eq_left hc, ite_eq_left hc, Integer.mul_one, Integer.zero_add, hC]
                · rw [ite_eq_right hc, ite_eq_right hc, Integer.mul_zero, Integer.add_zero])
            rw [hSplit, hLin.1, hLin.2, ih (Nat.le_of_succ_le hk) u' (fun c hc => by
              dsimp only [u']
              by_cases hck : c.val = k
              · rw [ite_eq_left hck]
              · rw [ite_eq_right hck]; exact hu c (by omega0))]
            have hSingle : Integer.mul (u jk) (F (setRow A ⟨0, Nat.zero_lt_succ m⟩ (basis jk))) =
                sumFin (m + 1) (fun j =>
                  if j.val = k then Integer.mul (u j) (F (setRow A ⟨0, Nat.zero_lt_succ m⟩ (basis j)))
                  else zero) := by
              rw [sumFin_single_fn jk (fun j =>
                  if j.val = k then Integer.mul (u j) (F (setRow A ⟨0, Nat.zero_lt_succ m⟩ (basis j)))
                  else zero) (fun j hj => ite_eq_right hj)]
              rw [ite_eq_left rfl]
            rw [hSingle, ← sumFin_add]
            refine sumFin_congr (fun j => ?_)
            by_cases hLt : j.val < k
            · have hLt1 : j.val < k + 1 := Nat.lt_succ_of_lt hLt
              have hNe : j.val ≠ k := by omega0
              rw [ite_eq_left hLt, ite_eq_right hNe, ite_eq_left hLt1, Integer.add_zero]
              dsimp only [u']; rw [ite_eq_right hNe]
            · by_cases hEq : j.val = k
              · have hLt1 : j.val < k + 1 := by omega0
                rw [ite_eq_right hLt, ite_eq_left hEq, ite_eq_left hLt1, Integer.zero_add]
              · have hNot1 : ¬(j.val < k + 1) := by omega0
                rw [ite_eq_right hLt, ite_eq_right hEq, ite_eq_right hNot1, Integer.add_zero]
      have hFull := hExpandRow0 (m + 1) (Nat.le_refl _) (fun c => A.get ⟨0, Nat.zero_lt_succ m⟩ c)
        (fun c hc => False.elim (by have := c.isLt; omega0))
      rw [setRow_self] at hFull
      rw [hFull, det_succ_eq, ← sumFin_mul_right]
      refine sumFin_congr (fun j => ?_)
      rw [ite_eq_left j.isLt]
      have hZeroCol := rowLinear_rowAlternating_zeroCol hLin hAlt j m (Nat.le_refl m)
        (setRow A ⟨0, Nat.zero_lt_succ m⟩ (basis j))
        (fun c => setRow_get_eq A ⟨0, Nat.zero_lt_succ m⟩ (basis j) c)
        (fun r hr => False.elim (by omega0))
      have hMinA : minor0 (setRow A ⟨0, Nat.zero_lt_succ m⟩ (basis j)) j = minor0 A j := by
        apply ext; intro a b; unfold minor0; rw [get_ofFn, get_ofFn]
        exact setRow_get_ne A ⟨0, Nat.zero_lt_succ m⟩ a.succ (Nat.succ_ne_zero a.val) (basis j) _
      rw [hMinA] at hZeroCol
      let Gj : Mat m → LaurentInt := fun M => F (embedRow0 j M)
      have hGjLin : RowLinear Gj := by
        let lift (w : Fin m → LaurentInt) : Fin (m + 1) → LaurentInt := fun c =>
          if hLt : c.val < j.val then w ⟨c.val, by have := j.isLt; omega0⟩
          else if hc : c.val = j.val then zero
          else w ⟨c.val - 1, by have := c.isLt; omega0⟩
        have hEmb : ∀ (M : Mat m) (r : Fin m) (w : Fin m → LaurentInt),
            embedRow0 j (setRow M r w) = setRow (embedRow0 j M) r.succ (lift w) := fun M r w => by
          apply ext; intro a b; unfold embedRow0 setRow; rw [get_ofFn, get_ofFn]
          by_cases ha0 : a.val = 0
          · have hNe : a.val ≠ r.succ.val := by change a.val ≠ r.val + 1; omega0
            rw [dite_eq_left ha0, ite_eq_right hNe, get_ofFn, dite_eq_left ha0]
          · rw [dite_eq_right ha0]
            by_cases har : a.val = r.succ.val
            · have har' : a.val - 1 = r.val := by change a.val = r.val + 1 at har; omega0
              rw [ite_eq_left har]; dsimp only [lift]
              by_cases hLt : b.val < j.val
              · rw [dite_eq_left hLt, dite_eq_left hLt, get_ofFn, ite_eq_left har']
              · rw [dite_eq_right hLt, dite_eq_right hLt]
                by_cases hEq : b.val = j.val
                · rw [dite_eq_left hEq, dite_eq_left hEq]
                · rw [dite_eq_right hEq, dite_eq_right hEq, get_ofFn, ite_eq_left har']
            · have har' : a.val - 1 ≠ r.val := by change a.val ≠ r.val + 1 at har; omega0
              rw [ite_eq_right har, get_ofFn, dite_eq_right ha0]
              by_cases hLt : b.val < j.val
              · rw [dite_eq_left hLt, dite_eq_left hLt, get_ofFn, ite_eq_right har']
              · rw [dite_eq_right hLt, dite_eq_right hLt]
                by_cases hEq : b.val = j.val
                · rw [dite_eq_left hEq, dite_eq_left hEq]
                · rw [dite_eq_right hEq, dite_eq_right hEq, get_ofFn, ite_eq_right har']
        refine ⟨fun M r u v => ?_, fun M r s u => ?_⟩
        · dsimp only [Gj]; rw [hEmb, hEmb, hEmb]
          have hLiftAdd : setRow (embedRow0 j M) r.succ (lift (fun c => Integer.add (u c) (v c))) =
              setRow (embedRow0 j M) r.succ (fun c => Integer.add (lift u c) (lift v c)) :=
            setRow_congr _ _ (fun c => by
              dsimp only [lift]
              by_cases hLt : c.val < j.val
              · rw [dite_eq_left hLt, dite_eq_left hLt, dite_eq_left hLt]
              · rw [dite_eq_right hLt, dite_eq_right hLt, dite_eq_right hLt]
                by_cases hEq : c.val = j.val
                · rw [dite_eq_left hEq, dite_eq_left hEq, dite_eq_left hEq, Integer.zero_add]
                · rw [dite_eq_right hEq, dite_eq_right hEq, dite_eq_right hEq])
          rw [hLiftAdd, hLin.1]
        · dsimp only [Gj]; rw [hEmb, hEmb]
          have hLiftMul : setRow (embedRow0 j M) r.succ (lift (fun c => Integer.mul s (u c))) =
              setRow (embedRow0 j M) r.succ (fun c => Integer.mul s (lift u c)) :=
            setRow_congr _ _ (fun c => by
              dsimp only [lift]
              by_cases hLt : c.val < j.val
              · rw [dite_eq_left hLt, dite_eq_left hLt]
              · rw [dite_eq_right hLt, dite_eq_right hLt]
                by_cases hEq : c.val = j.val
                · rw [dite_eq_left hEq, dite_eq_left hEq, Integer.mul_zero]
                · rw [dite_eq_right hEq, dite_eq_right hEq])
          rw [hLiftMul, hLin.2]
      have hGjAlt : RowAlternating Gj := fun M r₁ r₂ hNe hEq =>
        hAlt (embedRow0 j M) r₁.succ r₂.succ (by change r₁.val + 1 ≠ r₂.val + 1; omega0) (fun c => by
          have hr1 : r₁.succ.val ≠ 0 := Nat.succ_ne_zero r₁.val
          have hr2 : r₂.succ.val ≠ 0 := Nat.succ_ne_zero r₂.val
          unfold embedRow0; rw [get_ofFn, get_ofFn, dite_eq_right hr1, dite_eq_right hr2]
          by_cases hLt : c.val < j.val
          · rw [dite_eq_left hLt, dite_eq_left hLt]; exact hEq _
          · rw [dite_eq_right hLt, dite_eq_right hLt]
            by_cases hc : c.val = j.val
            · rw [dite_eq_left hc, dite_eq_left hc]
            · rw [dite_eq_right hc, dite_eq_right hc]; exact hEq _)
      have hIH := alt_multilin_eq_det_mul Gj hGjLin hGjAlt (minor0 A j)
      have hIdShift := embedRow0_id_shift hLin hAlt j.val j.isLt
      rw [hZeroCol]
      change Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ j) (Gj (minor0 A j)) = _
      rw [hIH]
      change Integer.mul (A.get ⟨0, Nat.zero_lt_succ m⟩ j)
          (Integer.mul (det (minor0 A j)) (F (embedRow0 j (Mat.id m)))) = _
      rw [hIdShift, ← signNat_mul_left, ← signNat_mul_left, ← Integer.mul_assoc, ← signNat_mul_right]

/-- Multiplicativity of the cofactor determinant over `LaurentInt`:
`det (A · B) = det A · det B` for all `m × m` matrices `A, B`. -/
theorem det_mul {m : Nat} (A B : Mat m) :
    det (mul A B) = Integer.mul (det A) (det B) := by
  let F : Mat m → LaurentInt := fun X => det (mul X B)
  have hLin : RowLinear F := by
    have hDetLin := rowLinear_det m
    refine ⟨fun X r u v => ?_, fun X r s u => ?_⟩
    · have hMulRow : ∀ w : Fin m → LaurentInt,
          mul (setRow X r w) B = setRow (mul X B) r (fun c => sumFin m (fun k => Integer.mul (w k) (B.get k c))) :=
        fun w => by
          apply ext; intro i j; unfold mul setRow; rw [get_ofFn, get_ofFn]
          by_cases hi : i.val = r.val
          · rw [ite_eq_left hi]
            exact sumFin_congr (fun k => by rw [get_ofFn, ite_eq_left hi])
          · rw [ite_eq_right hi, get_ofFn]
            exact sumFin_congr (fun k => by rw [get_ofFn, ite_eq_right hi])
      dsimp only [F]; rw [hMulRow, hMulRow, hMulRow]
      have hAddRow :
          setRow (mul X B) r (fun c => sumFin m (fun k => Integer.mul (Integer.add (u k) (v k)) (B.get k c))) =
          setRow (mul X B) r (fun c => Integer.add (sumFin m (fun k => Integer.mul (u k) (B.get k c)))
            (sumFin m (fun k => Integer.mul (v k) (B.get k c)))) :=
        setRow_congr _ _ (fun c => by
          rw [← sumFin_add]; exact sumFin_congr (fun k => Integer.add_mul (u k) (v k) (B.get k c)))
      rw [hAddRow, hDetLin.1]
    · have hMulRow : ∀ w : Fin m → LaurentInt,
          mul (setRow X r w) B = setRow (mul X B) r (fun c => sumFin m (fun k => Integer.mul (w k) (B.get k c))) :=
        fun w => by
          apply ext; intro i j; unfold mul setRow; rw [get_ofFn, get_ofFn]
          by_cases hi : i.val = r.val
          · rw [ite_eq_left hi]
            exact sumFin_congr (fun k => by rw [get_ofFn, ite_eq_left hi])
          · rw [ite_eq_right hi, get_ofFn]
            exact sumFin_congr (fun k => by rw [get_ofFn, ite_eq_right hi])
      dsimp only [F]; rw [hMulRow, hMulRow]
      have hMulS : setRow (mul X B) r (fun c => sumFin m (fun k => Integer.mul (Integer.mul s (u k)) (B.get k c))) =
          setRow (mul X B) r (fun c => Integer.mul s (sumFin m (fun k => Integer.mul (u k) (B.get k c)))) :=
        setRow_congr _ _ (fun c => by
          rw [← sumFin_mul_left]; exact sumFin_congr (fun k => Integer.mul_assoc s (u k) (B.get k c)))
      rw [hMulS, hDetLin.2]
  have hAlt : RowAlternating F := fun X r₁ r₂ hNe hEq =>
    rowAlternating_det m (mul X B) r₁ r₂ hNe (fun c => by
      unfold mul; rw [get_ofFn, get_ofFn]
      exact sumFin_congr (fun k => by rw [hEq k]))
  have hRes := alt_multilin_eq_det_mul F hLin hAlt A
  dsimp only [F] at hRes
  rw [id_mul] at hRes
  exact hRes

end Mat

end

end Purelib.Polynomial.Laurent.IntegerMatrix
