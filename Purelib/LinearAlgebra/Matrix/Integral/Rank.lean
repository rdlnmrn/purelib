module

import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.All
import Purelib.Data.List.Range.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.GCD.Scalar
public import Purelib.LinearAlgebra.Matrix.Integral.Kernel
import Purelib.Tactic.QuotientFreeOmega

/-!
# Fraction-free exact rational matrix rank over `ℤ`

Implements rectangular integer matrix multiplication `matMulRect`, zero-matrix check `matIsZero`,
and structurally recursive fraction-free Gaussian elimination `matRank` (with row GCD reduction)
computing the exact rational rank of any integer matrix without division or field constructions.
Proves row/column rank bounds (`matRank_le_length`, `matRank_le_cols`) and the exact rank-nullity
complex inequality `matRank_add_le_of_mul_zero`: if `A · B = 0`, then `matRank A + matRank B ≤ m`.
-/

namespace Purelib.LinearAlgebra.Matrix.Integral.Rank

open Purelib.Data.Int
open Purelib.Data.List
open Purelib.LinearAlgebra.Matrix.Integral.Kernel

public section

/-- Dot product of a row of `A` against column `colIdx` of `B`, structurally recursive on `rowA`. -/
@[expose] def dotRowCol (colIdx : Nat) : List Int → List (List Int) → Int
  | [], _ => 0
  | a :: ra, rowsB =>
      match rowsB with
      | [] => 0
      | rowB :: rb =>
          let b := match rowB[colIdx]? with | some v => v | none => 0
          a * b + dotRowCol colIdx ra rb

/-- Multiply two rectangular integer matrices `A` (`r × m`) and `B` (`m × c`). -/
@[expose] def matMulRect (A B : List (List Int)) : List (List Int) :=
  let nCols := match B with | [] => 0 | row :: _ => row.length
  A.map (fun rowA => (List.range nCols).map (fun colIdx => dotRowCol colIdx rowA B))

/-- Check whether every entry of a rectangular integer matrix is `0`. -/
@[expose] def matIsZero (M : List (List Int)) : Bool :=
  M.all (fun row => row.all (fun x => decide (x = 0)))

/-- GCD of absolute values of a row of integers. -/
@[expose] def rowGcd : List Int → Nat
  | [] => 0
  | x :: rest => Nat.gcd x.natAbs (rowGcd rest)

/-- Divide a row by its positive content GCD (`truncDivNat`) to prevent coefficient growth. -/
@[expose] def reduceRow (row : List Int) : List Int :=
  let g := rowGcd row
  if g ≤ 1 then row else row.map (fun x => truncDivNat x g)

/-- Find the first column index `col` with a nonzero entry in `row`. -/
@[expose] def firstNonzeroCol (col : Nat) : List Int → Option (Nat × Int)
  | [] => none
  | x :: rest => if x ≠ 0 then some (col, x) else firstNonzeroCol (col + 1) rest

/-- Read entry at index `col` of an integer row (default `0`). -/
@[expose] def getIntAt : Nat → List Int → Int
  | _, [] => 0
  | 0, x :: _ => x
  | k + 1, _ :: rest => getIntAt k rest

/-- Entrywise linear combination `piv · row - entry · pivRow`, structurally recursive on `pivRow`. -/
@[expose] def combineRow (piv entry : Int) : List Int → List Int → List Int
  | [], _ => []
  | p :: ps, row =>
      match row with
      | [] => []
      | r :: rs => (piv * r - entry * p) :: combineRow piv entry ps rs

/-- Fraction-free row elimination: `row ↦ piv · row - entry · pivRow`, followed by GCD reduction. -/
@[expose] def elimRow (piv entry : Int) (pivRow row : List Int) : List Int :=
  if entry = 0 then row else reduceRow (combineRow piv entry pivRow row)

/-- Fuel-bounded exact rational rank helper, structurally recursive on `fuel`. -/
@[expose] def matRankAux : Nat → List (List Int) → Nat
  | 0, _ => 0
  | fuel + 1, rows =>
      match rows with
      | [] => 0
      | row :: rest =>
          match firstNonzeroCol 0 row with
          | none => matRankAux fuel rest
          | some (col, piv) =>
              let nextRest := rest.map (fun r => elimRow piv (getIntAt col r) row r)
              1 + matRankAux fuel nextRest

/-- Exact rational rank of an integer matrix via structurally recursive fraction-free
Gaussian elimination (no division, no fractions, zero axioms). -/
@[expose] def matRank (M : List (List Int)) : Nat :=
  matRankAux M.length M

private theorem mem_range_iff_rk (n k : Nat) : k ∈ List.range n ↔ k < n :=
  Range.Basic.mem_range

private theorem list_append_length_kh {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => by
      change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
      rw [list_append_length_kh xs ys]; omega0

private theorem list_append_nil_kh {α : Type} : ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (list_append_nil_kh xs)

private theorem mem_append_left_kh {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs → x ∈ xs ++ ys
  | [], _, h => by cases h
  | _ :: _, _, h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ hIn => exact List.mem_cons_of_mem _ (mem_append_left_kh hIn)

private theorem mem_append_right_kh {α : Type} {x : α} :
    ∀ (xs : List α) {ys : List α}, x ∈ ys → x ∈ xs ++ ys
  | [], _, h => h
  | _ :: rest, _, h => List.mem_cons_of_mem _ (mem_append_right_kh rest h)

private theorem mem_append_elim_kh {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
      cases h with
      | head => exact Or.inl List.mem_cons_self
      | tail _ hIn =>
          match mem_append_elim_kh hIn with
          | Or.inl hL => exact Or.inl (List.mem_cons_of_mem _ hL)
          | Or.inr hR => exact Or.inr hR

private theorem mem_flatMap_elim {α β : Type} {f : α → List β} {y : β} :
    ∀ {xs : List α}, y ∈ xs.flatMap f → ∃ x ∈ xs, y ∈ f x
  | [], h => by cases h
  | x :: rest, h => by
      change y ∈ f x ++ rest.flatMap f at h
      cases mem_append_elim_kh h with
      | inl hIn => exact ⟨x, List.mem_cons_self, hIn⟩
      | inr hIn =>
          rcases mem_flatMap_elim hIn with ⟨a, ha, hya⟩
          exact ⟨a, List.mem_cons_of_mem x ha, hya⟩

private theorem list_getElem_mem_kh {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), xs[i]'hi ∈ xs
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: rest, i + 1, hi => List.mem_cons_of_mem _ (list_getElem_mem_kh rest i (Nat.lt_of_succ_lt_succ hi))

private theorem list_mem_iff_exists_getElem {α : Type} {x : α} :
    ∀ {xs : List α}, x ∈ xs → ∃ (i : Nat) (hi : i < xs.length), xs[i]'hi = x
  | [], h => by cases h
  | _ :: _, h => by
      cases h with
      | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      | tail _ hIn =>
          rcases list_mem_iff_exists_getElem hIn with ⟨i, hi, hEq⟩
          exact ⟨i + 1, Nat.succ_lt_succ hi, hEq⟩

private theorem list_getElem_idx_congr {α : Type} {xs : List α} {i j : Nat}
    (hEq : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  subst hEq; rfl

private theorem list_getElem_append_left {α : Type} :
    ∀ (xs ys : List α) (i : Nat) (h1 : i < (xs ++ ys).length) (h2 : i < xs.length),
      (xs ++ ys)[i]'h1 = xs[i]'h2
  | [], _, _, _, h2 => False.elim (Nat.not_lt_zero _ h2)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: rest, ys, i + 1, h1, h2 =>
      list_getElem_append_left rest ys i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem list_getElem_append_right {α : Type} :
    ∀ (xs ys : List α) (j : Nat) (h1 : xs.length + j < (xs ++ ys).length) (h2 : j < ys.length),
      (xs ++ ys)[xs.length + j]'h1 = ys[j]'h2
  | [], ys, j, h1, h2 => list_getElem_idx_congr (Nat.zero_add j) h1 h2
  | _ :: rest, ys, j, h1, h2 => by
      have hEq : (rest.length + 1) + j = (rest.length + j) + 1 := by omega0
      have h1' : (rest.length + j) + 1 < (rest ++ ys).length + 1 := hEq ▸ h1
      exact (list_getElem_idx_congr hEq h1 h1').trans
        (list_getElem_append_right rest ys j (Nat.lt_of_succ_lt_succ h1') h2)

private theorem list_getElem_eq_congr {α : Type} {xs ys : List α} (h : xs = ys)
    (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length) : xs[i]'h1 = ys[i]'h2 := by
  cases h; rfl

private theorem range_getElem_rk : ∀ (n i : Nat) (hi : i < (List.range n).length),
    (List.range n)[i]'hi = i
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, i, hi => by
      have hiN : i < n + 1 := by rw [Range.Basic.length_range] at hi; exact hi
      have hApp : List.range (n + 1) = List.range n ++ [n] := Range.Basic.range_succ n
      have hiApp : i < (List.range n ++ [n]).length := hApp ▸ hi
      have hCongr : (List.range (n + 1))[i]'hi = (List.range n ++ [n])[i]'hiApp :=
        list_getElem_eq_congr hApp i hi hiApp
      rw [hCongr]
      cases Nat.decLt i n with
      | isTrue hLt =>
          have hiL : i < (List.range n).length := by rw [Range.Basic.length_range]; exact hLt
          exact (list_getElem_append_left (List.range n) [n] i hiApp hiL).trans
            (range_getElem_rk n i hiL)
      | isFalse hGe =>
          have hEq : i = n := by omega0
          subst hEq
          have hLen : (List.range i).length + 0 = i := by rw [Range.Basic.length_range]; omega0
          have hiR : (List.range i).length + 0 < (List.range i ++ [i]).length := hLen.symm ▸ hiApp
          exact (list_getElem_idx_congr hLen.symm hiApp hiR).trans
            (list_getElem_append_right (List.range i) [i] 0 hiR (Nat.zero_lt_succ 0))

private theorem list_contains_nat_eq_true :
    ∀ {xs : List Nat} {x : Nat}, xs.contains x = true → x ∈ xs
  | [], _, h => by cases h
  | y :: rest, x, h => by
      change (match (x == y) with | true => true | false => rest.contains x) = true at h
      cases hEq : (x == y) with
      | true =>
          have hxy : x = y := of_decide_eq_true hEq
          rw [hxy]; exact List.mem_cons_self
      | false =>
          rw [hEq] at h
          exact List.mem_cons_of_mem y (list_contains_nat_eq_true h)

private theorem list_contains_nat_of_mem :
    ∀ {xs : List Nat} {x : Nat}, x ∈ xs → xs.contains x = true
  | [], _, h => by cases h
  | y :: rest, x, h => by
      change (match (x == y) with | true => true | false => rest.contains x) = true
      cases h with
      | head =>
          have hEq : (y == y) = true := decide_eq_true rfl
          rw [hEq]
      | tail _ hIn =>
          cases (x == y) with
          | true => rfl
          | false => exact list_contains_nat_of_mem hIn

private theorem list_contains_nat_eq_false {xs : List Nat} {x : Nat} (h : x ∉ xs) :
    xs.contains x = false := by
  cases hC : xs.contains x with
  | false => rfl
  | true => exact False.elim (h (list_contains_nat_eq_true hC))

private theorem foldl_add_int_shift {α : Type} (f : α → Int) :
    ∀ (xs : List α) (init : Int),
      xs.foldl (fun s x => s + f x) init = init + xs.foldl (fun s x => s + f x) 0
  | [], init => (Int.add_zero init).symm
  | x :: rest, init => by
      change rest.foldl (fun s y => s + f y) (init + f x) =
        init + rest.foldl (fun s y => s + f y) (0 + f x)
      rw [foldl_add_int_shift f rest (init + f x),
          foldl_add_int_shift f rest (0 + f x), Arithmetic.zero_add, Arithmetic.add_assoc]

private theorem foldl_add_int_cons {α : Type} (f : α → Int) (x : α) (xs : List α) :
    (x :: xs).foldl (fun s y => s + f y) 0 = f x + xs.foldl (fun s y => s + f y) 0 := by
  change xs.foldl (fun s y => s + f y) (0 + f x) = _
  rw [Arithmetic.zero_add]
  exact foldl_add_int_shift f xs (f x)

private theorem foldl_add_int_append {α : Type} (f : α → Int) :
    ∀ (xs ys : List α),
      (xs ++ ys).foldl (fun s x => s + f x) 0 =
        xs.foldl (fun s x => s + f x) 0 + ys.foldl (fun s x => s + f x) 0
  | [], ys => (Arithmetic.zero_add _).symm
  | x :: rest, ys => by
      change (x :: (rest ++ ys)).foldl (fun s y => s + f y) 0 = _
      rw [foldl_add_int_cons f x (rest ++ ys), foldl_add_int_cons f x rest,
          foldl_add_int_append f rest ys, Arithmetic.add_assoc]

private theorem foldl_add_int_map {α β : Type} (g : α → β) (f : β → Int) :
    ∀ (xs : List α) (init : Int),
      (xs.map g).foldl (fun s y => s + f y) init = xs.foldl (fun s x => s + f (g x)) init
  | [], _ => rfl
  | x :: rest, init => foldl_add_int_map g f rest (init + f (g x))

private theorem foldl_add_int_congr {α : Type} (f g : α → Int) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) →
      xs.foldl (fun s x => s + f x) 0 = xs.foldl (fun s x => s + g x) 0
  | [], _ => rfl
  | x :: rest, h => by
      rw [foldl_add_int_cons f x rest, foldl_add_int_cons g x rest,
          h x List.mem_cons_self,
          foldl_add_int_congr f g rest (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem foldl_add_int_zero {α : Type} (f : α → Int) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = 0) → xs.foldl (fun s x => s + f x) 0 = 0
  | [], _ => rfl
  | x :: rest, h => by
      rw [foldl_add_int_cons f x rest, h x List.mem_cons_self,
          foldl_add_int_zero f rest (fun y hy => h y (List.mem_cons_of_mem x hy))]
      rfl

private theorem foldl_add_int_mul_left {α : Type} (c : Int) (f : α → Int) :
    ∀ (xs : List α),
      c * xs.foldl (fun s x => s + f x) 0 = xs.foldl (fun s x => s + c * f x) 0
  | [] => Int.mul_zero c
  | x :: rest => by
      rw [foldl_add_int_cons f x rest, foldl_add_int_cons (fun y => c * f y) x rest,
          Arithmetic.mul_add, foldl_add_int_mul_left c f rest]

private theorem foldl_natRange_ite_eq_of_lt (f : Nat → Int) :
    ∀ (n k : Nat), k < n →
      (List.range n).foldl (fun s m => s + if m = k then f m else 0) 0 = f k
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, k, h => by
      rw [Range.Basic.range_succ, foldl_add_int_append]
      change (List.range n).foldl (fun s m => s + if m = k then f m else 0) 0 +
        (0 + if n = k then f n else 0) = f k
      cases Nat.decLt k n with
      | isTrue hLt =>
          have hNe : n ≠ k := fun hEq => Nat.lt_irrefl n (hEq ▸ hLt)
          rw [ite_eq_right hNe, foldl_natRange_ite_eq_of_lt f n k hLt]
          omega0
      | isFalse hGe =>
          have hEq : n = k := by omega0
          subst hEq
          have hZero : (List.range n).foldl (fun s m => s + if m = n then f m else 0) 0 = 0 := by
            refine foldl_add_int_zero _ (List.range n) (fun m hm => ?_)
            have hMLt : m < n := (mem_range_iff_rk n m).mp hm
            exact ite_eq_right (fun (hEq : m = n) => Nat.lt_irrefl n (hEq ▸ hMLt))
          rw [hZero, ite_eq_left rfl]
          omega0

private theorem list_map_length_kh {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (list_map_length_kh f rest)

private theorem mem_map_intro_kh {α β : Type} {f : α → β} {a : α} :
    ∀ {xs : List α}, a ∈ xs → f a ∈ xs.map f
  | [], h => by cases h
  | _ :: _, h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ hIn => exact List.mem_cons_of_mem _ (mem_map_intro_kh hIn)

private theorem mem_map_elim_kh {α β : Type} {f : α → β} {b : β} :
    ∀ {xs : List α}, b ∈ xs.map f → ∃ a ∈ xs, f a = b
  | [], h => by cases h
  | x :: _, h => by
      cases h with
      | head => exact ⟨x, List.mem_cons_self, rfl⟩
      | tail _ hIn =>
          rcases mem_map_elim_kh hIn with ⟨a, ha, hEq⟩
          exact ⟨a, List.mem_cons_of_mem x ha, hEq⟩

private theorem getIntAt_nil : ∀ j : Nat, getIntAt j [] = 0
  | 0 => rfl
  | _ + 1 => rfl

private theorem int_mul_tdiv_of_dvd {d : Nat} (_hPos : 0 < d) (x : Int) (hDvd : d ∣ x.natAbs) :
    (d : Int) * truncDivNat x d = x :=
  Kernel.mul_truncDivNat_of_dvd hDvd

private theorem rowGcd_dvd_mem :
    ∀ (row : List Int) (x : Int), x ∈ row → rowGcd row ∣ x.natAbs
  | [], _, h => by cases h
  | y :: rest, x, h => by
      change Nat.gcd y.natAbs (rowGcd rest) ∣ x.natAbs
      have hBoth := Data.Nat.GCD.Scalar.gcd_dvd (rowGcd rest) y.natAbs
      cases h with
      | head => exact hBoth.2
      | tail _ hIn => exact Data.Nat.Divisibility.trans hBoth.1 (rowGcd_dvd_mem rest x hIn)

private theorem getIntAt_map (f : Int → Int) (hf0 : f 0 = 0) :
    ∀ (row : List Int) (j : Nat), getIntAt j (row.map f) = f (getIntAt j row)
  | [], j => by change getIntAt j [] = f (getIntAt j []); rw [getIntAt_nil j, hf0]
  | _ :: _, 0 => rfl
  | _ :: rest, j + 1 => getIntAt_map f hf0 rest j

private theorem getIntAt_mem_or_zero :
    ∀ (row : List Int) (j : Nat), getIntAt j row ∈ row ∨ getIntAt j row = 0
  | [], j => Or.inr (getIntAt_nil j)
  | _ :: _, 0 => Or.inl List.mem_cons_self
  | x :: rest, j + 1 =>
      match getIntAt_mem_or_zero rest j with
      | Or.inl hIn => Or.inl (List.mem_cons_of_mem x hIn)
      | Or.inr hZ => Or.inr hZ

private theorem getIntAt_eq_zero_of_ge :
    ∀ (row : List Int) (j : Nat), row.length ≤ j → getIntAt j row = 0
  | [], j, _ => getIntAt_nil j
  | _ :: _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: rest, j + 1, h => getIntAt_eq_zero_of_ge rest j (Nat.le_of_succ_le_succ h)

private theorem reduceRow_length (row : List Int) : (reduceRow row).length = row.length := by
  unfold reduceRow
  dsimp only
  by_cases h : rowGcd row ≤ 1
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact list_map_length_kh _ row

private theorem reduceRow_scaled (row : List Int) :
    ∃ g : Int, g ≠ 0 ∧ ∀ j, g * getIntAt j (reduceRow row) = getIntAt j row := by
  unfold reduceRow
  dsimp only
  by_cases h : rowGcd row ≤ 1
  · rw [ite_eq_left h]
    exact ⟨1, by decide, fun j => Int.one_mul _⟩
  · rw [ite_eq_right h]
    have hPos : 0 < rowGcd row := by omega0
    have hNe : (rowGcd row : Int) ≠ 0 := by omega0
    refine ⟨(rowGcd row : Int), hNe, fun j => ?_⟩
    have htdiv0 : truncDivNat 0 (rowGcd row) = 0 :=
      Kernel.truncDivNat_zero (rowGcd row)
    rw [getIntAt_map _ htdiv0 row j]
    rcases getIntAt_mem_or_zero row j with hIn | hZ
    · exact int_mul_tdiv_of_dvd hPos _ (rowGcd_dvd_mem row _ hIn)
    · rw [hZ, htdiv0, Int.mul_zero]

private theorem combineRow_length (piv entry : Int) :
    ∀ (p r : List Int), p.length = r.length → (combineRow piv entry p r).length = p.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], h => False.elim (Nat.noConfusion h)
  | _ :: ps, _ :: rs, h => by
      change (combineRow piv entry ps rs).length + 1 = ps.length + 1
      rw [combineRow_length piv entry ps rs (Nat.succ.inj h)]

private theorem getIntAt_combineRow (piv entry : Int) :
    ∀ (p r : List Int) (j : Nat), p.length = r.length →
      getIntAt j (combineRow piv entry p r) = piv * getIntAt j r - entry * getIntAt j p
  | [], [], j, _ => by
      change getIntAt j [] = piv * getIntAt j [] - entry * getIntAt j []
      rw [getIntAt_nil j, Int.mul_zero, Int.mul_zero]; rfl
  | [], _ :: _, _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], _, h => False.elim (Nat.noConfusion h)
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: ps, _ :: rs, j + 1, h => getIntAt_combineRow piv entry ps rs j (Nat.succ.inj h)

private theorem elimRow_length (piv entry : Int) (p r : List Int) (hLen : p.length = r.length) :
    (elimRow piv entry p r).length = r.length := by
  unfold elimRow
  by_cases h : entry = 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, reduceRow_length, combineRow_length piv entry p r hLen, hLen]

private theorem firstNonzeroCol_some :
    ∀ (row : List Int) (off col : Nat) (piv : Int),
      firstNonzeroCol off row = some (col, piv) →
        off ≤ col ∧ col < off + row.length ∧ getIntAt (col - off) row = piv ∧ piv ≠ 0
  | [], _, _, _, h => by cases h
  | x :: rest, off, col, piv, h => by
      change (if x ≠ 0 then some (off, x) else firstNonzeroCol (off + 1) rest) = some (col, piv) at h
      by_cases hx : x ≠ 0
      · rw [ite_eq_left hx] at h
        cases h
        refine ⟨Nat.le_refl _, ?_, ?_, hx⟩
        · change off < off + (rest.length + 1); omega0
        · rw [Nat.sub_self]; rfl
      · rw [ite_eq_right hx] at h
        rcases firstNonzeroCol_some rest (off + 1) col piv h with ⟨hGe, hLt, hGet, hNe⟩
        refine ⟨by omega0, ?_, ?_, hNe⟩
        · change col < off + (rest.length + 1); omega0
        · have hSub : col - off = (col - (off + 1)) + 1 := by omega0
          rw [hSub]; exact hGet

/-! ### Rational row span and echelon witnesses for `matRankAux` -/

private def linCombAt : List Int → List (List Int) → Nat → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | c :: cs, r :: rs, j => c * getIntAt j r + linCombAt cs rs j

private def getRow (U : List (List Int)) (k : Nat) : List Int :=
  match U[k]? with
  | some r => r
  | none => []

private def InRatSpan (U : List (List Int)) (q : List Int) : Prop :=
  ∃ (d : Int) (cs : List Int), d ≠ 0 ∧ cs.length = U.length ∧
    ∀ j, d * getIntAt j q = linCombAt cs U j

private def scaleCoeffs (a : Int) (cs : List Int) : List Int :=
  cs.map (fun c => a * c)

private def subCoeffs : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a - b) :: subCoeffs as bs

private def addCoeffs : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

private def zeroCoeffs : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zeroCoeffs n

private def unitCoeffs : Nat → Nat → List Int
  | 0, _ => []
  | n + 1, 0 => 1 :: zeroCoeffs n
  | n + 1, k + 1 => 0 :: unitCoeffs n k

private theorem scaleCoeffs_length (a : Int) (cs : List Int) :
    (scaleCoeffs a cs).length = cs.length := list_map_length_kh _ cs

private theorem subCoeffs_length :
    ∀ (xs ys : List Int), xs.length = ys.length → (subCoeffs xs ys).length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], h => False.elim (Nat.noConfusion h)
  | _ :: xs, _ :: ys, h => by
      change (subCoeffs xs ys).length + 1 = xs.length + 1
      rw [subCoeffs_length xs ys (Nat.succ.inj h)]

private theorem addCoeffs_length :
    ∀ (xs ys : List Int), xs.length = ys.length → (addCoeffs xs ys).length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], h => False.elim (Nat.noConfusion h)
  | _ :: xs, _ :: ys, h => by
      change (addCoeffs xs ys).length + 1 = xs.length + 1
      rw [addCoeffs_length xs ys (Nat.succ.inj h)]

private theorem zeroCoeffs_length : ∀ n : Nat, (zeroCoeffs n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (zeroCoeffs_length n)

private theorem unitCoeffs_length : ∀ (n k : Nat), (unitCoeffs n k).length = n
  | 0, _ => rfl
  | n + 1, 0 => congrArg (· + 1) (zeroCoeffs_length n)
  | n + 1, k + 1 => congrArg (· + 1) (unitCoeffs_length n k)

private theorem linCombAt_zeroCoeffs :
    ∀ (U : List (List Int)) (j : Nat), linCombAt (zeroCoeffs U.length) U j = 0
  | [], _ => rfl
  | _ :: rest, j => by
      change (0 : Int) * getIntAt j _ + linCombAt (zeroCoeffs rest.length) rest j = 0
      rw [Arithmetic.zero_mul, linCombAt_zeroCoeffs rest j]; rfl

private theorem linCombAt_scaleCoeffs (a : Int) :
    ∀ (cs : List Int) (U : List (List Int)) (j : Nat),
      linCombAt (scaleCoeffs a cs) U j = a * linCombAt cs U j
  | [], _, _ => (Int.mul_zero a).symm
  | _ :: _, [], _ => (Int.mul_zero a).symm
  | c :: cs, r :: rs, j => by
      change (a * c) * getIntAt j r + linCombAt (scaleCoeffs a cs) rs j =
        a * (c * getIntAt j r + linCombAt cs rs j)
      rw [linCombAt_scaleCoeffs a cs rs j, Arithmetic.mul_add, Arithmetic.mul_assoc]

private theorem linCombAt_subCoeffs :
    ∀ (xs ys : List Int) (U : List (List Int)) (j : Nat),
      xs.length = U.length → ys.length = U.length →
      linCombAt (subCoeffs xs ys) U j = linCombAt xs U j - linCombAt ys U j
  | [], [], [], _, _, _ => rfl
  | x :: xs, y :: ys, r :: rs, j, hx, hy => by
      change (x - y) * getIntAt j r + linCombAt (subCoeffs xs ys) rs j =
        (x * getIntAt j r + linCombAt xs rs j) - (y * getIntAt j r + linCombAt ys rs j)
      rw [linCombAt_subCoeffs xs ys rs j (Nat.succ.inj hx) (Nat.succ.inj hy), Arithmetic.sub_mul]
      omega0
  | [], _, _ :: _, _, hx, _ => False.elim (Nat.noConfusion hx)
  | _, [], _ :: _, _, _, hy => False.elim (Nat.noConfusion hy)
  | _ :: _, _, [], _, hx, _ => False.elim (Nat.noConfusion hx)

private theorem linCombAt_addCoeffs :
    ∀ (xs ys : List Int) (U : List (List Int)) (j : Nat),
      xs.length = U.length → ys.length = U.length →
      linCombAt (addCoeffs xs ys) U j = linCombAt xs U j + linCombAt ys U j
  | [], [], [], _, _, _ => rfl
  | x :: xs, y :: ys, r :: rs, j, hx, hy => by
      change (x + y) * getIntAt j r + linCombAt (addCoeffs xs ys) rs j =
        (x * getIntAt j r + linCombAt xs rs j) + (y * getIntAt j r + linCombAt ys rs j)
      rw [linCombAt_addCoeffs xs ys rs j (Nat.succ.inj hx) (Nat.succ.inj hy), Arithmetic.add_mul]
      omega0
  | [], _, _ :: _, _, hx, _ => False.elim (Nat.noConfusion hx)
  | _, [], _ :: _, _, _, hy => False.elim (Nat.noConfusion hy)
  | _ :: _, _, [], _, hx, _ => False.elim (Nat.noConfusion hx)

private theorem linCombAt_zero_of_all_zero :
    ∀ (cs : List Int) (U : List (List Int)) (c : Nat),
      (∀ u ∈ U, getIntAt c u = 0) → linCombAt cs U c = 0
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k :: cs, u :: us, c, hZ => by
      change k * getIntAt c u + linCombAt cs us c = 0
      rw [hZ u List.mem_cons_self, Int.mul_zero,
          linCombAt_zero_of_all_zero cs us c (fun v hv => hZ v (List.mem_cons_of_mem u hv))]
      rfl

private theorem inRatSpan_zero_col {U : List (List Int)} {q : List Int} (h : InRatSpan U q)
    (c : Nat) (hZ : ∀ u ∈ U, getIntAt c u = 0) : getIntAt c q = 0 := by
  rcases h with ⟨d, cs, hd, _, hEq⟩
  have h0 : d * getIntAt c q = 0 := (hEq c).trans (linCombAt_zero_of_all_zero cs U c hZ)
  rcases Arithmetic.eq_zero_of_mul_eq_zero h0 with hD | hQ
  · exact False.elim (hd hD)
  · exact hQ

private theorem inRatSpan_mem :
    ∀ {U : List (List Int)} {q : List Int}, q ∈ U → InRatSpan U q
  | [], _, h => by cases h
  | u :: rest, q, h => by
      cases h with
      | head =>
          refine ⟨1, 1 :: zeroCoeffs rest.length, by decide,
            congrArg (· + 1) (zeroCoeffs_length rest.length), fun j => ?_⟩
          change 1 * getIntAt j u = 1 * getIntAt j u + linCombAt (zeroCoeffs rest.length) rest j
          rw [linCombAt_zeroCoeffs rest j, Int.add_zero]
      | tail _ hIn =>
          rcases inRatSpan_mem hIn with ⟨d, cs, hd, hLen, hEq⟩
          refine ⟨d, 0 :: cs, hd, congrArg (· + 1) hLen, fun j => ?_⟩
          change d * getIntAt j q = 0 * getIntAt j u + linCombAt cs rest j
          rw [Arithmetic.zero_mul, Arithmetic.zero_add, hEq j]

private theorem inRatSpan_elimRow (piv entry : Int) {U : List (List Int) × List Int × List Int}
    (hp : InRatSpan U.1 U.2.1) (hr : InRatSpan U.1 U.2.2) (hLen : U.2.1.length = U.2.2.length) :
    InRatSpan U.1 (elimRow piv entry U.2.1 U.2.2) := by
  unfold elimRow
  by_cases hE : entry = 0
  · rw [ite_eq_left hE]; exact hr
  · rw [ite_eq_right hE]
    rcases reduceRow_scaled (combineRow piv entry U.2.1 U.2.2) with ⟨g, hg, hRed⟩
    rcases hp with ⟨dp, csp, hdp, hLenP, hEqP⟩
    rcases hr with ⟨dr, csr, hdr, hLenR, hEqR⟩
    let d := (dp * dr) * g
    let cs := subCoeffs (scaleCoeffs (piv * dp) csr) (scaleCoeffs (entry * dr) csp)
    have hd : d ≠ 0 := Arithmetic.mul_ne_zero (Arithmetic.mul_ne_zero hdp hdr) hg
    have hLen1 : (scaleCoeffs (piv * dp) csr).length = U.1.length :=
      (scaleCoeffs_length _ csr).trans hLenR
    have hLen2 : (scaleCoeffs (entry * dr) csp).length = U.1.length :=
      (scaleCoeffs_length _ csp).trans hLenP
    refine ⟨d, cs, hd, (subCoeffs_length _ _ (hLen1.trans hLen2.symm)).trans hLen1, fun j => ?_⟩
    change (dp * dr) * g * getIntAt j (reduceRow (combineRow piv entry U.2.1 U.2.2)) = _
    rw [Arithmetic.mul_assoc, hRed j, getIntAt_combineRow piv entry U.2.1 U.2.2 j hLen,
        linCombAt_subCoeffs _ _ U.1 j hLen1 hLen2,
        linCombAt_scaleCoeffs, linCombAt_scaleCoeffs, ← hEqR j, ← hEqP j, Arithmetic.mul_sub]
    have hT1 : (dp * dr) * (piv * getIntAt j U.2.2) = (piv * dp) * (dr * getIntAt j U.2.2) := by
      rw [Arithmetic.mul_comm dp dr, Arithmetic.mul_assoc,
          ← Arithmetic.mul_assoc dp piv, Arithmetic.mul_comm dp piv,
          ← Arithmetic.mul_assoc dr (piv * dp), Arithmetic.mul_comm dr (piv * dp),
          Arithmetic.mul_assoc]
    have hT2 : (dp * dr) * (entry * getIntAt j U.2.1) = (entry * dr) * (dp * getIntAt j U.2.1) := by
      rw [Arithmetic.mul_assoc, ← Arithmetic.mul_assoc dr entry,
          Arithmetic.mul_comm dr entry, ← Arithmetic.mul_assoc dp (entry * dr),
          Arithmetic.mul_comm dp (entry * dr), Arithmetic.mul_assoc]
    rw [hT1, hT2]

private theorem inRatSpan_linComb_aux (U : List (List Int)) :
    ∀ (cs : List Int) (V : List (List Int)),
      (∀ v ∈ V, InRatSpan U v) →
      ∃ (d : Int) (ds : List Int), d ≠ 0 ∧ ds.length = U.length ∧
        ∀ j, d * linCombAt cs V j = linCombAt ds U j
  | [], _, _ =>
      ⟨1, zeroCoeffs U.length, by decide, zeroCoeffs_length U.length, fun j => by
        change 1 * (0 : Int) = linCombAt (zeroCoeffs U.length) U j
        rw [Int.mul_zero, linCombAt_zeroCoeffs U j]⟩
  | _ :: _, [], _ =>
      ⟨1, zeroCoeffs U.length, by decide, zeroCoeffs_length U.length, fun j => by
        change 1 * (0 : Int) = linCombAt (zeroCoeffs U.length) U j
        rw [Int.mul_zero, linCombAt_zeroCoeffs U j]⟩
  | c :: cs, v :: vs, hV => by
      rcases hV v List.mem_cons_self with ⟨d1, ds1, hd1, hLen1, hEq1⟩
      rcases inRatSpan_linComb_aux U cs vs (fun w hw => hV w (List.mem_cons_of_mem v hw)) with
        ⟨d2, ds2, hd2, hLen2, hEq2⟩
      let d := d1 * d2
      let ds := addCoeffs (scaleCoeffs (d2 * c) ds1) (scaleCoeffs d1 ds2)
      have hL1 : (scaleCoeffs (d2 * c) ds1).length = U.length := (scaleCoeffs_length _ ds1).trans hLen1
      have hL2 : (scaleCoeffs d1 ds2).length = U.length := (scaleCoeffs_length _ ds2).trans hLen2
      refine ⟨d, ds, Arithmetic.mul_ne_zero hd1 hd2,
        (addCoeffs_length _ _ (hL1.trans hL2.symm)).trans hL1, fun j => ?_⟩
      change (d1 * d2) * (c * getIntAt j v + linCombAt cs vs j) = _
      rw [Arithmetic.mul_add, linCombAt_addCoeffs _ _ U j hL1 hL2,
          linCombAt_scaleCoeffs, linCombAt_scaleCoeffs, ← hEq1 j, ← hEq2 j]
      have hT1 : (d1 * d2) * (c * getIntAt j v) = (d2 * c) * (d1 * getIntAt j v) := by
        rw [Arithmetic.mul_comm d1 d2, Arithmetic.mul_assoc,
            ← Arithmetic.mul_assoc d1 c, Arithmetic.mul_comm d1 c,
            ← Arithmetic.mul_assoc d2 (c * d1), ← Arithmetic.mul_assoc d2 c d1,
            Arithmetic.mul_assoc (d2 * c) d1 (getIntAt j v)]
      have hT2 : (d1 * d2) * linCombAt cs vs j = d1 * (d2 * linCombAt cs vs j) :=
        Arithmetic.mul_assoc d1 d2 _
      rw [hT1, hT2]

private theorem inRatSpan_trans {U V : List (List Int)} {q : List Int}
    (h1 : InRatSpan V q) (h2 : ∀ v ∈ V, InRatSpan U v) : InRatSpan U q := by
  rcases h1 with ⟨d1, cs, hd1, _, hEq1⟩
  rcases inRatSpan_linComb_aux U cs V h2 with ⟨d2, ds, hd2, hLen, hEq2⟩
  refine ⟨d2 * d1, ds, Arithmetic.mul_ne_zero hd2 hd1, hLen, fun j => ?_⟩
  rw [Arithmetic.mul_assoc, hEq1 j, hEq2 j]

private def IsEchelon : List (List Int × Nat) → Prop
  | [] => True
  | (p, c) :: rest => getIntAt c p ≠ 0 ∧ (∀ q ∈ rest, getIntAt c q.1 = 0) ∧ IsEchelon rest

private theorem matRankAux_echelon :
    ∀ (fuel n : Nat) (M : List (List Int)),
      (∀ r ∈ M, r.length = n) →
      ∃ P : List (List Int × Nat),
        P.length = matRankAux fuel M ∧
        IsEchelon P ∧
        (∀ pc ∈ P, pc.1.length = n ∧ pc.2 < n ∧ InRatSpan M pc.1)
  | 0, _, _, _ => ⟨[], rfl, trivial, fun _ h => by cases h⟩
  | fuel + 1, n, [], _ => ⟨[], rfl, trivial, fun _ h => by cases h⟩
  | fuel + 1, n, row :: rest, hCols => by
      have hRowLen : row.length = n := hCols row List.mem_cons_self
      have hRestLen : ∀ r ∈ rest, r.length = n := fun r hr => hCols r (List.mem_cons_of_mem row hr)
      change ∃ P : List (List Int × Nat), P.length = (match firstNonzeroCol 0 row with
        | none => matRankAux fuel rest
        | some (col, piv) =>
            1 + matRankAux fuel (rest.map (fun r => elimRow piv (getIntAt col r) row r))) ∧ _
      cases hFind : firstNonzeroCol 0 row with
      | none =>
          rcases matRankAux_echelon fuel n rest hRestLen with ⟨P, hLen, hEch, hAll⟩
          refine ⟨P, hLen, hEch, fun pc hpc => ?_⟩
          rcases hAll pc hpc with ⟨hL, hC, hSp⟩
          exact ⟨hL, hC, inRatSpan_trans hSp (fun r hr => inRatSpan_mem (List.mem_cons_of_mem row hr))⟩
      | some cp =>
          rcases cp with ⟨col, piv⟩
          rcases firstNonzeroCol_some row 0 col piv hFind with ⟨_, hColLt, hGetPiv, hPivNe⟩
          have hColLtN : col < n := by rw [Nat.zero_add, hRowLen] at hColLt; exact hColLt
          have hPivEq : getIntAt col row = piv := by rw [Nat.sub_zero] at hGetPiv; exact hGetPiv
          let nextRest := rest.map (fun r => elimRow piv (getIntAt col r) row r)
          have hNextCols : ∀ r' ∈ nextRest, r'.length = n := by
            intro r' hr'
            rcases mem_map_elim_kh hr' with ⟨r, hr, hEq⟩
            rw [← hEq, elimRow_length piv _ row r (hRowLen.trans (hRestLen r hr).symm), hRestLen r hr]
          have hNextZeroCol : ∀ r' ∈ nextRest, getIntAt col r' = 0 := by
            intro r' hr'
            rcases mem_map_elim_kh hr' with ⟨r, hr, hEq⟩
            rw [← hEq]
            unfold elimRow
            by_cases hE : getIntAt col r = 0
            · rw [ite_eq_left hE]; exact hE
            · rw [ite_eq_right hE]
              rcases reduceRow_scaled (combineRow piv (getIntAt col r) row r) with ⟨g, hg, hRed⟩
              have hComb0 : getIntAt col (combineRow piv (getIntAt col r) row r) = 0 := by
                rw [getIntAt_combineRow piv _ row r col (hRowLen.trans (hRestLen r hr).symm), hPivEq,
                    Arithmetic.mul_comm (getIntAt col r) piv]
                omega0
              have hG0 : g * getIntAt col (reduceRow (combineRow piv (getIntAt col r) row r)) = 0 :=
                (hRed col).trans hComb0
              rcases Arithmetic.eq_zero_of_mul_eq_zero hG0 with hGz | hRz
              · exact False.elim (hg hGz)
              · exact hRz
          have hNextSpan : ∀ r' ∈ nextRest, InRatSpan (row :: rest) r' := by
            intro r' hr'
            rcases mem_map_elim_kh hr' with ⟨r, hr, hEq⟩
            rw [← hEq]
            exact inRatSpan_elimRow piv (getIntAt col r) (U := (row :: rest, row, r))
              (inRatSpan_mem List.mem_cons_self)
              (inRatSpan_mem (List.mem_cons_of_mem row hr))
              (hRowLen.trans (hRestLen r hr).symm)
          rcases matRankAux_echelon fuel n nextRest hNextCols with ⟨P, hLen, hEch, hAll⟩
          refine ⟨(row, col) :: P, ?_, ?_, ?_⟩
          · change P.length + 1 = 1 + matRankAux fuel nextRest
            rw [hLen]; exact Nat.add_comm _ 1
          · refine ⟨hPivEq.symm ▸ hPivNe, fun q hq => ?_, hEch⟩
            exact inRatSpan_zero_col (hAll q hq).2.2 col hNextZeroCol
          · intro pc hpc
            cases hpc with
            | head => exact ⟨hRowLen, hColLtN, inRatSpan_mem List.mem_cons_self⟩
            | tail _ hIn =>
                rcases hAll pc hIn with ⟨hL, hC, hSp⟩
                exact ⟨hL, hC, inRatSpan_trans hSp hNextSpan⟩

private theorem matRankAux_le_length : ∀ (fuel : Nat) (M : List (List Int)), matRankAux fuel M ≤ M.length
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | fuel + 1, row :: rest => by
      change (match firstNonzeroCol 0 row with
        | none => matRankAux fuel rest
        | some (col, piv) =>
            1 + matRankAux fuel (rest.map (fun r => elimRow piv (getIntAt col r) row r))) ≤
        rest.length + 1
      cases firstNonzeroCol 0 row with
      | none => exact Nat.le_trans (matRankAux_le_length fuel rest) (Nat.le_succ _)
      | some cp =>
          rcases cp with ⟨col, piv⟩
          change 1 + matRankAux fuel (rest.map (fun r => elimRow piv (getIntAt col r) row r)) ≤ rest.length + 1
          have hLe := matRankAux_le_length fuel (rest.map (fun r => elimRow piv (getIntAt col r) row r))
          rw [list_map_length_kh] at hLe
          rw [Nat.add_comm 1]
          exact Nat.succ_le_succ hLe

/-- Fraction-free rank is bounded by the row count: `matRank M ≤ M.length`. -/
theorem matRank_le_length (M : List (List Int)) : matRank M ≤ M.length :=
  matRankAux_le_length M.length M

/-! ### Non-pivot complement span for `A * B = 0` -/

private def nonPivotIndices (m : Nat) (avoid : List Nat) : List Nat :=
  (List.range m).flatMap (fun k => if avoid.contains k then [] else [k])

private def nonPivotRows (B : List (List Int)) (m : Nat) (avoid : List Nat) : List (List Int) :=
  (nonPivotIndices m avoid).map (getRow B)

private theorem nonPivotRows_length (B : List (List Int)) (m : Nat) (avoid : List Nat) :
    (nonPivotRows B m avoid).length = (nonPivotIndices m avoid).length :=
  list_map_length_kh _ _

private theorem mem_nonPivotIndices_of_not_mem (m : Nat) (avoid : List Nat) {k : Nat}
    (hk : k < m) (hNot : k ∉ avoid) : k ∈ nonPivotIndices m avoid := by
  unfold nonPivotIndices
  have hIn : k ∈ List.range m := (mem_range_iff_rk m k).mpr hk
  have hF : avoid.contains k = false := list_contains_nat_eq_false hNot
  have hAux : ∀ {xs : List Nat}, k ∈ xs →
      k ∈ xs.flatMap (fun x => if avoid.contains x then [] else [x]) := by
    intro xs hMem
    induction xs with
    | nil => cases hMem
    | cons x rest ih =>
        cases hMem with
        | head =>
            change k ∈ (if avoid.contains k = true then [] else [k]) ++ _
            rw [hF, ite_eq_right (by decide : false ≠ true)]
            exact List.mem_cons_self
        | tail _ hT => exact mem_append_right_kh _ (ih hT)
  exact hAux hIn

private theorem getRow_mem_nonPivotRows (B : List (List Int)) (m : Nat) (avoid : List Nat) {k : Nat}
    (hk : k < m) (hNot : k ∉ avoid) : getRow B k ∈ nonPivotRows B m avoid :=
  mem_map_intro_kh (mem_nonPivotIndices_of_not_mem m avoid hk hNot)

private theorem nonPivotIndices_cons_length (m c : Nat) (avoid : List Nat)
    (hc : c < m) (hNot : c ∉ avoid) :
    (nonPivotIndices m (c :: avoid)).length + 1 = (nonPivotIndices m avoid).length := by
  unfold nonPivotIndices
  suffices hGen : ∀ (xs : List Nat),
      c ∈ xs → (∀ i j (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi = xs[j]'hj → i = j) →
      (xs.flatMap (fun k => if (c :: avoid).contains k then [] else [k])).length + 1 =
        (xs.flatMap (fun k => if avoid.contains k then [] else [k])).length by
    refine hGen (List.range m) ((mem_range_iff_rk m c).mpr hc) (fun i j hi hj hEq => ?_)
    rw [range_getElem_rk m i hi, range_getElem_rk m j hj] at hEq
    exact hEq
  intro xs
  induction xs with
  | nil => intro hIn; cases hIn
  | cons x rest ih =>
      intro hIn hInj
      have hRestInj : ∀ i j (hi : i < rest.length) (hj : j < rest.length),
          rest[i]'hi = rest[j]'hj → i = j := fun i j hi hj hEq =>
        Nat.succ.inj (hInj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hEq)
      cases hIn with
      | head =>
          have hCNotRest : c ∉ rest := by
            intro hMem
            rcases list_mem_iff_exists_getElem hMem with ⟨j, hj, hEq⟩
            have h0 := hInj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) hEq.symm
            exact Nat.noConfusion h0
          have hEqRest : rest.flatMap (fun k => if (c :: avoid).contains k then [] else [k]) =
              rest.flatMap (fun k => if avoid.contains k then [] else [k]) := by
            have hAux : ∀ {ys : List Nat}, c ∉ ys →
                ys.flatMap (fun k => if (c :: avoid).contains k then [] else [k]) =
                  ys.flatMap (fun k => if avoid.contains k then [] else [k]) := by
              intro ys hN
              induction ys with
              | nil => rfl
              | cons y ys' ih2 =>
                  have hNe : y ≠ c := fun h => hN (h ▸ List.mem_cons_self)
                  have hC : (c :: avoid).contains y = avoid.contains y := by
                    change (match (y == c) with | true => true | false => avoid.contains y) = _
                    have hB : (y == c) = false := decide_eq_false hNe
                    rw [hB]
                  change (if (c :: avoid).contains y = true then [] else [y]) ++
                      ys'.flatMap (fun k => if (c :: avoid).contains k then [] else [k]) =
                    (if avoid.contains y = true then [] else [y]) ++
                      ys'.flatMap (fun k => if avoid.contains k then [] else [k])
                  rw [hC, ih2 (fun hm => hN (List.mem_cons_of_mem y hm))]
            exact hAux hCNotRest
          have hC1 : (c :: avoid).contains c = true := list_contains_nat_of_mem List.mem_cons_self
          have hC2 : avoid.contains c = false := list_contains_nat_eq_false hNot
          change ((if (c :: avoid).contains c = true then [] else [c]) ++
            rest.flatMap (fun k => if (c :: avoid).contains k then [] else [k])).length + 1 =
            ((if avoid.contains c = true then [] else [c]) ++
            rest.flatMap (fun k => if avoid.contains k then [] else [k])).length
          rw [hC1, hC2, ite_eq_left rfl, ite_eq_right (by decide : false ≠ true), hEqRest]
          rfl
      | tail _ hInRest =>
          have hXNe : x ≠ c := by
            intro hEq
            rcases list_mem_iff_exists_getElem hInRest with ⟨j, hj, hjEq⟩
            have h0 := hInj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (hEq.trans hjEq.symm)
            exact Nat.noConfusion h0
          have hC : (c :: avoid).contains x = avoid.contains x := by
            change (match (x == c) with | true => true | false => avoid.contains x) = _
            have hB : (x == c) = false := decide_eq_false hXNe
            rw [hB]
          change ((if (c :: avoid).contains x = true then [] else [x]) ++
            rest.flatMap (fun k => if (c :: avoid).contains k then [] else [k])).length + 1 =
            ((if avoid.contains x = true then [] else [x]) ++
            rest.flatMap (fun k => if avoid.contains k then [] else [k])).length
          rw [hC, list_append_length_kh, list_append_length_kh]
          have hRec := ih hInRest hRestInj
          omega0

private theorem nonPivotIndices_nil_length (m : Nat) :
    (nonPivotIndices m []).length = m := by
  unfold nonPivotIndices
  have hAux : ∀ xs : List Nat,
      (xs.flatMap (fun k => if ([].contains k) then [] else [k])).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
        change (x :: rest.flatMap (fun k => if ([].contains k) then [] else [k])).length = rest.length + 1
        exact congrArg (· + 1) ih
  rw [hAux (List.range m), Range.Basic.length_range]

private theorem nonPivotIndices_echelon_length (m : Nat) :
    ∀ (P : List (List Int × Nat)),
      IsEchelon P → (∀ pc ∈ P, pc.2 < m) →
      (nonPivotIndices m (P.map Prod.snd)).length + P.length = m
  | [], _, _ => by
      change (nonPivotIndices m []).length + 0 = m
      rw [Nat.add_zero]; exact nonPivotIndices_nil_length m
  | (p, c) :: rest, hEch, hLt => by
      rcases hEch with ⟨hpNe, hRest0, hRestEch⟩
      have hcNot : c ∉ rest.map Prod.snd := by
        intro hMem
        rcases mem_map_elim_kh hMem with ⟨q, hq, hqEq⟩
        have hZero := hRest0 q hq
        have hQNe : getIntAt q.2 q.1 ≠ 0 := by
          have hAux : ∀ {Q : List (List Int × Nat)}, IsEchelon Q → ∀ u ∈ Q, getIntAt u.2 u.1 ≠ 0 := by
            intro Q hE u hu
            induction Q with
            | nil => cases hu
            | cons hd tl ihQ =>
                cases hu with
                | head => exact hE.1
                | tail _ hIn => exact ihQ hE.2.2 hIn
          exact hAux hRestEch q hq
        rw [hqEq] at hQNe
        exact hQNe hZero
      have hStep := nonPivotIndices_cons_length m c (rest.map Prod.snd) (hLt (p, c) List.mem_cons_self) hcNot
      have hRec := nonPivotIndices_echelon_length m rest hRestEch
        (fun pc hpc => hLt pc (List.mem_cons_of_mem _ hpc))
      change (nonPivotIndices m (c :: rest.map Prod.snd)).length + (rest.length + 1) = m
      omega0

private theorem linCombAt_getRow_sum :
    ∀ (p : List Int) (B : List (List Int)) (j : Nat),
      p.length = B.length →
      linCombAt p B j =
        (List.range B.length).foldl (fun s k => s + getIntAt k p * getIntAt j (getRow B k)) 0
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], _, h => False.elim (Nat.noConfusion h)
  | a :: ps, r :: rs, j, hLen => by
      have hNatRangeCons : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (fun x => x + 1) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
            conv => lhs; rw [Range.Basic.range_succ, ih]
            conv => rhs; rw [Range.Basic.range_succ]
            have hMapApp : ∀ (xs ys : List Nat) (g : Nat → Nat),
                (xs ++ ys).map g = xs.map g ++ ys.map g := by
              intro xs ys g
              induction xs with
              | nil => rfl
              | cons z zs ih2 =>
                  change g z :: (zs ++ ys).map g = g z :: (zs.map g ++ ys.map g)
                  rw [ih2]
            rw [hMapApp]; rfl
      change a * getIntAt j r + linCombAt ps rs j =
        (List.range (rs.length + 1)).foldl _ 0
      rw [hNatRangeCons rs.length, foldl_add_int_cons, foldl_add_int_map,
          linCombAt_getRow_sum ps rs j (Nat.succ.inj hLen)]
      rfl

private theorem inRatSpan_of_foldl_eq (U : List (List Int)) (B : List (List Int)) (q : List Int)
    (a : Int) (ha : a ≠ 0) (p : List Int) (ks : List Nat)
    (hAll : ∀ k ∈ ks, getIntAt k p = 0 ∨ InRatSpan U (getRow B k))
    (hEq : ∀ j, a * getIntAt j q =
      -(ks.foldl (fun s k => s + getIntAt k p * getIntAt j (getRow B k)) 0)) :
    InRatSpan U q := by
  have hFoldSpan :
      ∀ (ys : List Nat), (∀ k ∈ ys, getIntAt k p = 0 ∨ InRatSpan U (getRow B k)) →
        ∃ (d : Int) (ds : List Int), d ≠ 0 ∧ ds.length = U.length ∧
          ∀ j, d * ys.foldl (fun s k => s + getIntAt k p * getIntAt j (getRow B k)) 0 =
            linCombAt ds U j := by
    intro ys
    induction ys with
    | nil =>
        intro _
        refine ⟨1, zeroCoeffs U.length, by decide, zeroCoeffs_length U.length, fun j => ?_⟩
        change 1 * (0 : Int) = linCombAt (zeroCoeffs U.length) U j
        rw [Int.mul_zero, linCombAt_zeroCoeffs U j]
    | cons k rest ih =>
        intro hY
        rcases ih (fun k' hk' => hY k' (List.mem_cons_of_mem k hk')) with ⟨d2, ds2, hd2, hLen2, hEq2⟩
        rcases hY k List.mem_cons_self with hP0 | hSpanK
        · refine ⟨d2, ds2, hd2, hLen2, fun j => ?_⟩
          rw [foldl_add_int_cons, hP0, Arithmetic.zero_mul, Arithmetic.zero_add, hEq2 j]
        · rcases hSpanK with ⟨d1, ds1, hd1, hLen1, hEq1⟩
          let d := d1 * d2
          let ds := addCoeffs (scaleCoeffs (d2 * getIntAt k p) ds1) (scaleCoeffs d1 ds2)
          have hL1 : (scaleCoeffs (d2 * getIntAt k p) ds1).length = U.length :=
            (scaleCoeffs_length _ ds1).trans hLen1
          have hL2 : (scaleCoeffs d1 ds2).length = U.length := (scaleCoeffs_length _ ds2).trans hLen2
          refine ⟨d, ds, Arithmetic.mul_ne_zero hd1 hd2,
            (addCoeffs_length _ _ (hL1.trans hL2.symm)).trans hL1, fun j => ?_⟩
          rw [foldl_add_int_cons, Arithmetic.mul_add,
              linCombAt_addCoeffs _ _ U j hL1 hL2, linCombAt_scaleCoeffs, linCombAt_scaleCoeffs,
              ← hEq1 j, ← hEq2 j]
          have hT1 : (d1 * d2) * (getIntAt k p * getIntAt j (getRow B k)) =
              (d2 * getIntAt k p) * (d1 * getIntAt j (getRow B k)) := by
            rw [Arithmetic.mul_comm d1 d2, Arithmetic.mul_assoc,
                ← Arithmetic.mul_assoc d1 (getIntAt k p),
                Arithmetic.mul_comm d1 (getIntAt k p),
                ← Arithmetic.mul_assoc d2, ← Arithmetic.mul_assoc d2 (getIntAt k p) d1,
                Arithmetic.mul_assoc (d2 * getIntAt k p) d1]
          have hT2 : (d1 * d2) * rest.foldl (fun s k => s + getIntAt k p * getIntAt j (getRow B k)) 0 =
              d1 * (d2 * rest.foldl (fun s k => s + getIntAt k p * getIntAt j (getRow B k)) 0) :=
            Arithmetic.mul_assoc d1 d2 _
          rw [hT1, hT2]
  rcases hFoldSpan ks hAll with ⟨d, ds, hd, hLen, hDEq⟩
  refine ⟨d * a, scaleCoeffs (-1) ds, Arithmetic.mul_ne_zero hd ha,
    (scaleCoeffs_length _ ds).trans hLen, fun j => ?_⟩
  rw [Arithmetic.mul_assoc, hEq j, Arithmetic.mul_neg, hDEq j, linCombAt_scaleCoeffs]
  have hNeg1 : (-1 : Int) * linCombAt ds U j + linCombAt ds U j = 0 := by
    have h2 := (Arithmetic.add_mul (-1) 1 (linCombAt ds U j)).symm
    rw [Int.one_mul] at h2; rw [h2]; exact Arithmetic.zero_mul _
  omega0

private theorem inRatSpan_of_subset {U V : List (List Int)} {q : List Int}
    (hSub : ∀ u ∈ U, u ∈ V) (hIn : InRatSpan U q) : InRatSpan V q :=
  inRatSpan_trans hIn (fun u hu => inRatSpan_mem (hSub u hu))

private theorem pivot_rows_inRatSpan_complement (B : List (List Int)) (m : Nat) (hRowsB : B.length = m) :
    ∀ (P : List (List Int × Nat)) (avoid : List Nat),
      IsEchelon P →
      (∀ pc ∈ P, pc.1.length = m ∧ pc.2 < m) →
      (∀ pc ∈ P, ∀ a ∈ avoid, getIntAt a pc.1 = 0) →
      (∀ pc ∈ P, ∀ j, linCombAt pc.1 B j = 0) →
      ∀ k, k < m → k ∉ avoid → InRatSpan (nonPivotRows B m (avoid ++ P.map Prod.snd)) (getRow B k)
  | [], avoid, _, _, _, _, k, hk, hNot => by
      change InRatSpan (nonPivotRows B m (avoid ++ [])) (getRow B k)
      rw [list_append_nil_kh avoid]
      exact inRatSpan_mem (getRow_mem_nonPivotRows B m avoid hk hNot)
  | (p, c) :: rest, avoid, hEch, hLen, hAvoid, hOrth, k, hk, hNot => by
      rcases hEch with ⟨hpNe, hRest0, hRestEch⟩
      let avoid' := c :: avoid
      have hRestAvoid : ∀ pc ∈ rest, ∀ a ∈ avoid', getIntAt a pc.1 = 0 := by
        intro pc hpc a ha
        change a ∈ c :: avoid at ha
        cases ha with
        | head => exact hRest0 pc hpc
        | tail _ hIn => exact hAvoid pc (List.mem_cons_of_mem _ hpc) a hIn
      have hIH := pivot_rows_inRatSpan_complement B m hRowsB rest avoid' hRestEch
        (fun pc hpc => hLen pc (List.mem_cons_of_mem _ hpc))
        hRestAvoid
        (fun pc hpc => hOrth pc (List.mem_cons_of_mem _ hpc))
      have hSub : ∀ u ∈ nonPivotRows B m (avoid' ++ rest.map Prod.snd),
          u ∈ nonPivotRows B m (avoid ++ ((p, c) :: rest).map Prod.snd) := by
        intro u hu
        rcases mem_map_elim_kh hu with ⟨idx, hIdx, hUEq⟩
        rw [← hUEq]
        unfold nonPivotIndices at hIdx
        rcases mem_flatMap_elim hIdx with ⟨idx', hIdx', hInSingle⟩
        have hLt : idx' < m := (mem_range_iff_rk m idx').mp hIdx'
        have hNotIn : idx' ∉ avoid' ++ rest.map Prod.snd := by
          intro hMem
          have hT := list_contains_nat_of_mem hMem
          rw [hT, ite_eq_left rfl] at hInSingle
          cases hInSingle
        have hEqIdx : idx = idx' := by
          rw [list_contains_nat_eq_false hNotIn, ite_eq_right (by decide : false ≠ true)] at hInSingle
          cases hInSingle with
          | head => rfl
          | tail _ h => cases h
        rw [hEqIdx]
        refine getRow_mem_nonPivotRows B m _ hLt (fun hMem => hNotIn ?_)
        rcases mem_append_elim_kh hMem with hA | hR
        · exact mem_append_left_kh (List.mem_cons_of_mem c hA)
        · cases hR with
          | head => exact mem_append_left_kh List.mem_cons_self
          | tail _ hRest => exact mem_append_right_kh _ hRest
      cases decEq k c with
      | isFalse hNe =>
          have hNot' : k ∉ avoid' := fun hM => by
            change k ∈ c :: avoid at hM
            cases hM with
            | head => exact hNe rfl
            | tail _ hIn => exact hNot hIn
          exact inRatSpan_of_subset hSub (hIH k hk hNot')
      | isTrue hEqC =>
          rw [hEqC]
          let U := nonPivotRows B m (avoid ++ ((p, c) :: rest).map Prod.snd)
          let otherKs := (List.range m).flatMap (fun i => if i = c then [] else [i])
          have hAllOther : ∀ i ∈ otherKs, getIntAt i p = 0 ∨ InRatSpan U (getRow B i) := by
            intro i hi
            rcases mem_flatMap_elim hi with ⟨i', hi', hSingle⟩
            have hILt : i' < m := (mem_range_iff_rk m i').mp hi'
            by_cases hIC : i' = c
            · rw [ite_eq_left hIC] at hSingle; cases hSingle
            · rw [ite_eq_right hIC] at hSingle
              cases hSingle with
              | head =>
                  cases hInAv : avoid.contains i with
                  | true =>
                      exact Or.inl (hAvoid (p, c) List.mem_cons_self i (list_contains_nat_eq_true hInAv))
                  | false =>
                      have hNotAv : i ∉ avoid := fun hM => by
                        rw [list_contains_nat_of_mem hM] at hInAv; cases hInAv
                      have hNot' : i ∉ avoid' := fun hM => by
                        change i ∈ c :: avoid at hM
                        cases hM with
                        | head => exact hIC rfl
                        | tail _ hIn => exact hNotAv hIn
                      exact Or.inr (inRatSpan_of_subset hSub (hIH i hILt hNot'))
              | tail _ h => cases h
          have hSplitSum : ∀ j,
              getIntAt c p * getIntAt j (getRow B c) +
                otherKs.foldl (fun s i => s + getIntAt i p * getIntAt j (getRow B i)) 0 =
              (List.range m).foldl (fun s i => s + getIntAt i p * getIntAt j (getRow B i)) 0 := by
            intro j
            let f : Nat → Int := fun i => getIntAt i p * getIntAt j (getRow B i)
            have hAdd :
                (List.range m).foldl (fun s i => s + (if i = c then f i else 0)) 0 +
                (List.range m).foldl (fun s i => s + (if i = c then 0 else f i)) 0 =
                (List.range m).foldl (fun s i => s + f i) 0 := by
              have hAux : ∀ xs : List Nat,
                  xs.foldl (fun s i => s + (if i = c then f i else 0)) 0 +
                  xs.foldl (fun s i => s + (if i = c then 0 else f i)) 0 =
                  xs.foldl (fun s i => s + f i) 0 := by
                intro xs
                induction xs with
                | nil => rfl
                | cons x xs' ih =>
                    rw [foldl_add_int_cons _ x xs', foldl_add_int_cons _ x xs',
                        foldl_add_int_cons f x xs', ← ih]
                    by_cases hxc : x = c
                    · rw [ite_eq_left hxc, ite_eq_left hxc]; omega0
                    · rw [ite_eq_right hxc, ite_eq_right hxc]; omega0
              exact hAux (List.range m)
            have hLeft : (List.range m).foldl (fun s i => s + (if i = c then f i else 0)) 0 = f c :=
              foldl_natRange_ite_eq_of_lt f m c (hLen (p, c) List.mem_cons_self).2
            have hRight : otherKs.foldl (fun s i => s + f i) 0 =
                (List.range m).foldl (fun s i => s + (if i = c then 0 else f i)) 0 := by
              have hAux : ∀ xs : List Nat,
                  (xs.flatMap (fun i => if i = c then [] else [i])).foldl (fun s i => s + f i) 0 =
                  xs.foldl (fun s i => s + (if i = c then 0 else f i)) 0 := by
                intro xs
                induction xs with
                | nil => rfl
                | cons x xs' ih =>
                    change ((if x = c then [] else [x]) ++
                      xs'.flatMap (fun i => if i = c then [] else [i])).foldl (fun s i => s + f i) 0 = _
                    rw [foldl_add_int_append, foldl_add_int_cons _ x xs', ih]
                    by_cases hxc : x = c
                    · rw [ite_eq_left hxc, ite_eq_left hxc]; rfl
                    · rw [ite_eq_right hxc, ite_eq_right hxc]
                      change (0 + f x) + _ = f x + _
                      rw [Arithmetic.zero_add]
              exact hAux (List.range m)
            change f c + otherKs.foldl (fun s i => s + f i) 0 = (List.range m).foldl (fun s i => s + f i) 0
            rw [hRight, ← hLeft]
            exact hAdd
          refine inRatSpan_of_foldl_eq U B (getRow B c) (getIntAt c p) hpNe p otherKs hAllOther (fun j => ?_)
          have hP0 : (List.range m).foldl (fun s i => s + getIntAt i p * getIntAt j (getRow B i)) 0 = 0 := by
            have hLenEq : p.length = B.length := (hLen (p, c) List.mem_cons_self).1.trans hRowsB.symm
            have hL := linCombAt_getRow_sum p B j hLenEq
            rw [hRowsB] at hL
            rw [← hL]
            exact hOrth (p, c) List.mem_cons_self j
          have hSp := hSplitSum j
          rw [hP0] at hSp
          omega0

/-! ### Constructive integer linear dependence (`r < m`) and `matRank_add_le_of_mul_zero` -/


private theorem linCombAt_eq_sumFinInt :
    ∀ (cs : List Int) (U : List (List Int)) (j : Nat) (hLen : cs.length = U.length),
      linCombAt cs U j =
        sumFinInt (fun i : Fin U.length =>
          cs[i.val]'(hLen.symm ▸ i.isLt) * getIntAt j (U[i.val]'i.isLt))
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], _, h => False.elim (Nat.noConfusion h)
  | c :: cs, u :: us, j, hLen => by
      change c * getIntAt j u + linCombAt cs us j =
        c * getIntAt j u + sumFinInt (fun i : Fin us.length =>
          cs[i.val]'((Nat.succ.inj hLen).symm ▸ i.isLt) * getIntAt j (us[i.val]'i.isLt))
      rw [linCombAt_eq_sumFinInt cs us j (Nat.succ.inj hLen)]

private theorem echelon_linIndep :
    ∀ (P : List (List Int × Nat)), IsEchelon P →
      ∀ (w : Fin P.length → Int),
        (∀ j, sumFinInt (fun i : Fin P.length => w i * getIntAt j (P[i.val]'i.isLt).1) = 0) →
        ∀ i : Fin P.length, w i = 0
  | [], _, _, _, i => Fin.elim0 i
  | (p, c) :: rest, hEch, w, hSum, i => by
      rcases hEch with ⟨hpNe, hRest0, hRestEch⟩
      have hw0 : w ⟨0, Nat.zero_lt_succ rest.length⟩ = 0 := by
        have hC := hSum c
        change w ⟨0, Nat.zero_lt_succ rest.length⟩ * getIntAt c p +
          sumFinInt (fun k : Fin rest.length => w k.succ * getIntAt c (rest[k.val]'k.isLt).1) = 0 at hC
        have hTail0 : sumFinInt (fun k : Fin rest.length =>
            w k.succ * getIntAt c (rest[k.val]'k.isLt).1) = 0 :=
          (sumFinInt_congr (fun k => by
            rw [hRest0 _ (list_getElem_mem_kh rest k.val k.isLt), Int.mul_zero])).trans sumFinInt_zero
        rw [hTail0, Int.add_zero] at hC
        rcases Arithmetic.eq_zero_of_mul_eq_zero hC with hW | hP
        · exact hW
        · exact False.elim (hpNe hP)
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => exact hw0
      | succ k =>
          have hSubSum : ∀ j,
              sumFinInt (fun t : Fin rest.length => w t.succ * getIntAt j (rest[t.val]'t.isLt).1) = 0 := by
            intro j
            have hJ := hSum j
            change w ⟨0, Nat.zero_lt_succ rest.length⟩ * getIntAt j p +
              sumFinInt (fun t : Fin rest.length => w t.succ * getIntAt j (rest[t.val]'t.isLt).1) = 0 at hJ
            rw [hw0, Arithmetic.zero_mul, Arithmetic.zero_add] at hJ
            exact hJ
          exact echelon_linIndep rest hRestEch (fun t => w t.succ) hSubSum ⟨k, Nat.lt_of_succ_lt_succ hiv⟩

private theorem echelon_length_le_span (U : List (List Int)) (P : List (List Int × Nat))
    (hEch : IsEchelon P) (hInU : ∀ pc ∈ P, InRatSpan U pc.1) :
    P.length ≤ U.length := by
  cases Nat.decLe P.length U.length with
  | isTrue h => exact h
  | isFalse hGt =>
      have hLt : U.length < P.length := by omega0
      have hWitness : ∀ (k : Nat) (hk : k ≤ P.length),
          ∃ (ds : Fin k → Int) (Cs : Fin k → Fin U.length → Int),
            (∀ i : Fin k, ds i ≠ 0) ∧
            (∀ (i : Fin k) (j : Nat),
              ds i * getIntAt j (P[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).1 =
                sumFinInt (fun u : Fin U.length => Cs i u * getIntAt j (U[u.val]'u.isLt))) := by
        intro k
        induction k with
        | zero =>
            intro _
            exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
              fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        | succ k ih =>
            intro hk
            rcases ih (Nat.le_of_succ_le hk) with ⟨ds, Cs, hds, hEqs⟩
            rcases hInU (P[k]'hk) (list_getElem_mem_kh P k hk) with ⟨dk, csk, hdk, hLenK, hEqK⟩
            let ds' : Fin (k + 1) → Int := fun i =>
              if h : i.val < k then ds ⟨i.val, h⟩ else dk
            let Cs' : Fin (k + 1) → Fin U.length → Int := fun i u =>
              if h : i.val < k then Cs ⟨i.val, h⟩ u else csk[u.val]'(hLenK.symm ▸ u.isLt)
            refine ⟨ds', Cs', fun i => ?_, fun i j => ?_⟩
            · dsimp only [ds']
              by_cases hi : i.val < k
              · rw [dite_eq_left hi]; exact hds ⟨i.val, hi⟩
              · rw [dite_eq_right hi]; exact hdk
            · dsimp only [ds', Cs']
              by_cases hi : i.val < k
              · rw [dite_eq_left hi]
                have hSumEq : sumFinInt (fun u : Fin U.length =>
                    (if h : i.val < k then Cs ⟨i.val, h⟩ u else csk[u.val]'(hLenK.symm ▸ u.isLt)) *
                      getIntAt j (U[u.val]'u.isLt)) =
                    sumFinInt (fun u : Fin U.length => Cs ⟨i.val, hi⟩ u * getIntAt j (U[u.val]'u.isLt)) :=
                  sumFinInt_congr (fun u => by rw [dite_eq_left hi])
                rw [hSumEq]
                exact hEqs ⟨i.val, hi⟩ j
              · rw [dite_eq_right hi]
                have hiEq : i.val = k := by have := i.isLt; omega0
                have hSumEq : sumFinInt (fun u : Fin U.length =>
                    (if h : i.val < k then Cs ⟨i.val, h⟩ u else csk[u.val]'(hLenK.symm ▸ u.isLt)) *
                      getIntAt j (U[u.val]'u.isLt)) =
                    sumFinInt (fun u : Fin U.length =>
                      csk[u.val]'(hLenK.symm ▸ u.isLt) * getIntAt j (U[u.val]'u.isLt)) :=
                  sumFinInt_congr (fun u => by rw [dite_eq_right hi])
                rw [hSumEq, ← linCombAt_eq_sumFinInt csk U j hLenK]
                have hP : P[i.val]'(Nat.lt_of_lt_of_le i.isLt hk) = P[k]'hk :=
                  list_getElem_idx_congr hiEq _ _
                rw [hP]; exact hEqK j
      rcases hWitness P.length (Nat.le_refl _) with ⟨ds, Cs, hds, hEqs⟩
      rcases exists_nontrivial_kernel_of_lt (fun u i => Cs i u) hLt with ⟨w, ⟨i0, hi0⟩, hKer⟩
      have hLinZero : ∀ j,
          sumFinInt (fun i : Fin P.length => (w i * ds i) * getIntAt j (P[i.val]'i.isLt).1) = 0 := by
        intro j
        have hStep1 : sumFinInt (fun i : Fin P.length => (w i * ds i) * getIntAt j (P[i.val]'i.isLt).1) =
            sumFinInt (fun i : Fin P.length =>
              sumFinInt (fun u : Fin U.length => (w i * Cs i u) * getIntAt j (U[u.val]'u.isLt))) := by
          refine sumFinInt_congr (fun i => ?_)
          rw [Arithmetic.mul_assoc, hEqs i j, ← sumFinInt_mul_left]
          exact sumFinInt_congr (fun u => (Arithmetic.mul_assoc _ _ _).symm)
        rw [hStep1, sumFinInt_swap]
        refine (sumFinInt_congr (fun u => ?_)).trans sumFinInt_zero
        rw [sumFinInt_mul_right]
        have hComm : sumFinInt (fun i : Fin P.length => w i * Cs i u) =
            sumFinInt (fun i : Fin P.length => Cs i u * w i) :=
          sumFinInt_congr (fun i => Arithmetic.mul_comm _ _)
        rw [hComm, hKer u, Arithmetic.zero_mul]
      have hZeroI0 := echelon_linIndep P hEch (fun i => w i * ds i) hLinZero i0
      exact False.elim (Arithmetic.mul_ne_zero hi0 (hds i0) hZeroI0)

private theorem getElem?_eq_some_getIntAt :
    ∀ (row : List Int) (j : Nat),
      (match row[j]? with | some v => v | none => 0) = getIntAt j row
  | [], j => by
      rw [getIntAt_nil j]
      cases j <;> rfl
  | _ :: _, 0 => rfl
  | _ :: rest, j + 1 => getElem?_eq_some_getIntAt rest j

private theorem dotRowCol_eq_linCombAt (colIdx : Nat) :
    ∀ (rowA : List Int) (B : List (List Int)),
      dotRowCol colIdx rowA B = linCombAt rowA B colIdx
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: ra, rowB :: rb => by
      change a * (match rowB[colIdx]? with | some v => v | none => 0) + dotRowCol colIdx ra rb =
        a * getIntAt colIdx rowB + linCombAt ra rb colIdx
      rw [getElem?_eq_some_getIntAt rowB colIdx, dotRowCol_eq_linCombAt colIdx ra rb]

private theorem matIsZero_mul_linCombAt (A B : List (List Int)) (c : Nat)
    (hColsB : ∀ row ∈ B, row.length = c)
    (hZero : matIsZero (matMulRect A B) = true) :
    ∀ rowA ∈ A, ∀ j, linCombAt rowA B j = 0 := by
  intro rowA hRowA j
  cases B with
  | nil => cases rowA <;> rfl
  | cons b0 bs =>
      have hb0Len : b0.length = c := hColsB b0 List.mem_cons_self
      cases Nat.decLt j c with
      | isFalse hGe =>
          refine linCombAt_zero_of_all_zero rowA (b0 :: bs) j (fun rowB hB => ?_)
          exact getIntAt_eq_zero_of_ge rowB j (by rw [hColsB rowB hB]; omega0)
      | isTrue hLt =>
          unfold matIsZero matMulRect at hZero
          have hRowIn : (List.range b0.length).map (fun colIdx => dotRowCol colIdx rowA (b0 :: bs)) ∈
              A.map (fun r => (List.range b0.length).map (fun colIdx => dotRowCol colIdx r (b0 :: bs))) :=
            mem_map_intro_kh hRowA
          have hRowAll := Purelib.Data.List.All.all_eq_true.mp hZero _ hRowIn
          have hJIn : j ∈ List.range b0.length := (mem_range_iff_rk b0.length j).mpr (hb0Len.symm ▸ hLt)
          have hEntryIn : dotRowCol j rowA (b0 :: bs) ∈
              (List.range b0.length).map (fun colIdx => dotRowCol colIdx rowA (b0 :: bs)) :=
            mem_map_intro_kh hJIn
          have hDec := Purelib.Data.List.All.all_eq_true.mp hRowAll _ hEntryIn
          rw [← dotRowCol_eq_linCombAt j rowA (b0 :: bs)]
          exact of_decide_eq_true hDec

/-- **Fraction-free rank-nullity inequality for zero matrix products**: if `A` (`r × m`) and
`B` (`m × c`) are integer matrices with uniform row lengths (`∀ row ∈ A, row.length = m`,
`B.length = m`, `∀ row ∈ B, row.length = c`) and `A · B = 0`, then `matRank A + matRank B ≤ m`. -/
theorem matRank_add_le_of_mul_zero (A B : List (List Int)) (m c : Nat)
    (hColsA : ∀ row ∈ A, row.length = m)
    (hRowsB : B.length = m)
    (hColsB : ∀ row ∈ B, row.length = c)
    (hZero : matIsZero (matMulRect A B) = true) :
    matRank A + matRank B ≤ m := by
  unfold matRank
  rcases matRankAux_echelon A.length m A hColsA with ⟨PA, hLenA, hEchA, hAllA⟩
  rcases matRankAux_echelon B.length c B hColsB with ⟨PB, hLenB, hEchB, hAllB⟩
  rw [← hLenA, ← hLenB]
  have hOrthA : ∀ rowA ∈ A, ∀ j, linCombAt rowA B j = 0 :=
    matIsZero_mul_linCombAt A B c hColsB hZero
  have hOrthPA : ∀ pc ∈ PA, ∀ j, linCombAt pc.1 B j = 0 := by
    intro pc hpc j
    rcases (hAllA pc hpc).2.2 with ⟨d, cs, hd, _, hDEq⟩
    have hDZero : d * linCombAt pc.1 B j = 0 := by
      have hSum : d * linCombAt pc.1 B j =
          (List.range m).foldl (fun s k => s + linCombAt cs A k * getIntAt j (getRow B k)) 0 := by
        have hLenEq : pc.1.length = B.length := (hAllA pc hpc).1.trans hRowsB.symm
        rw [linCombAt_getRow_sum pc.1 B j hLenEq, hRowsB, foldl_add_int_mul_left]
        refine foldl_add_int_congr _ _ (List.range m) (fun k _ => ?_)
        rw [← Arithmetic.mul_assoc, hDEq k]
      rw [hSum]
      have hSwapA :
          (List.range m).foldl (fun s k => s + linCombAt cs A k * getIntAt j (getRow B k)) 0 =
          0 := by
        have hInd : ∀ (xs : List Int) (As : List (List Int)),
            (∀ r ∈ As, r.length = m ∧ linCombAt r B j = 0) →
            (List.range m).foldl (fun s k => s + linCombAt xs As k * getIntAt j (getRow B k)) 0 = 0 := by
          intro xs
          induction xs with
          | nil =>
              intro As _
              exact foldl_add_int_zero _ (List.range m) (fun k _ => Arithmetic.zero_mul _)
          | cons x xs' ih =>
              intro As hAs
              cases As with
              | nil =>
                  exact foldl_add_int_zero _ (List.range m) (fun k _ => Arithmetic.zero_mul _)
              | cons r rs =>
                  have hR := hAs r List.mem_cons_self
                  have hDist :
                      (List.range m).foldl (fun s k =>
                        s + (x * getIntAt k r + linCombAt xs' rs k) * getIntAt j (getRow B k)) 0 =
                      x * (List.range m).foldl (fun s k => s + getIntAt k r * getIntAt j (getRow B k)) 0 +
                      (List.range m).foldl (fun s k => s + linCombAt xs' rs k * getIntAt j (getRow B k)) 0 := by
                    rw [foldl_add_int_mul_left]
                    have hAddF : ∀ (ys : List Nat) (f1 f2 : Nat → Int),
                        ys.foldl (fun s k => s + (f1 k + f2 k)) 0 =
                        ys.foldl (fun s k => s + f1 k) 0 + ys.foldl (fun s k => s + f2 k) 0 := by
                      intro ys f1 f2
                      induction ys with
                      | nil => rfl
                      | cons y ys' ih2 =>
                          rw [foldl_add_int_cons _ y ys', foldl_add_int_cons f1 y ys',
                              foldl_add_int_cons f2 y ys', ih2]; omega0
                    rw [← hAddF]
                    refine foldl_add_int_congr _ _ (List.range m) (fun k _ => ?_)
                    rw [Arithmetic.add_mul, Arithmetic.mul_assoc]
                  change (List.range m).foldl (fun s k =>
                    s + (x * getIntAt k r + linCombAt xs' rs k) * getIntAt j (getRow B k)) 0 = 0
                  rw [hDist]
                  have hRL : (List.range m).foldl (fun s k => s + getIntAt k r * getIntAt j (getRow B k)) 0 = 0 := by
                    have hEq := linCombAt_getRow_sum r B j (hR.1.trans hRowsB.symm)
                    rw [hRowsB] at hEq; rw [← hEq]; exact hR.2
                  rw [hRL, Int.mul_zero, Arithmetic.zero_add]
                  exact ih rs (fun r' hr' => hAs r' (List.mem_cons_of_mem r hr'))
        exact hInd cs A (fun r hr => ⟨hColsA r hr, hOrthA r hr j⟩)
      exact hSwapA
    rcases Arithmetic.eq_zero_of_mul_eq_zero hDZero with hDz | hLz
    · exact False.elim (hd hDz)
    · exact hLz
  let U := nonPivotRows B m (PA.map Prod.snd)
  have hBInU : ∀ r ∈ B, InRatSpan U r := by
    intro r hr
    rcases list_mem_iff_exists_getElem hr with ⟨k, hk, hEq⟩
    have hkM : k < m := hRowsB ▸ hk
    have hGet : getRow B k = r := by
      unfold getRow
      have hOpt : ∀ (xs : List (List Int)) (idx : Nat) (hi : idx < xs.length),
          xs[idx]? = some (xs[idx]'hi) := by
        intro xs
        induction xs with
        | nil => intro _ hi; exact False.elim (Nat.not_lt_zero _ hi)
        | cons _ tl ih =>
            intro idx hi
            cases idx with
            | zero => rfl
            | succ idx' => exact ih idx' (Nat.lt_of_succ_lt_succ hi)
      rw [hOpt B k hk, hEq]
    rw [← hGet]
    exact pivot_rows_inRatSpan_complement B m hRowsB PA [] hEchA
      (fun pc hpc => ⟨(hAllA pc hpc).1, (hAllA pc hpc).2.1⟩)
      (fun _ _ _ h => by cases h) hOrthPA k hkM (fun h => by cases h)
  have hPBInU : ∀ pc ∈ PB, InRatSpan U pc.1 := fun pc hpc =>
    inRatSpan_trans (hAllB pc hpc).2.2 hBInU
  have hPBLeU : PB.length ≤ U.length := echelon_length_le_span U PB hEchB hPBInU
  have hULen : U.length + PA.length = m := by
    rw [nonPivotRows_length]
    exact nonPivotIndices_echelon_length m PA hEchA (fun pc hpc => (hAllA pc hpc).2.1)
  omega0

/-- Fraction-free rank is bounded by the column count when all rows have length `m`. -/
theorem matRank_le_cols (M : List (List Int)) (m : Nat)
    (hCols : ∀ row ∈ M, row.length = m) : matRank M ≤ m := by
  unfold matRank
  rcases matRankAux_echelon M.length m M hCols with ⟨P, hLen, hEch, hAll⟩
  rw [← hLen]
  have hULen := nonPivotIndices_echelon_length m P hEch (fun pc hpc => (hAll pc hpc).2.1)
  omega0


end

end Purelib.LinearAlgebra.Matrix.Integral.Rank
