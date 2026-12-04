module

public import Purelib.LinearAlgebra.Matrix.Integral.Rank
import Purelib.LinearAlgebra.Matrix.Integral.Kernel
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Fraction-free Bareiss integer matrix determinant

Computes the exact integer determinant `intMatDet` of any square `k × k` integer matrix
`List (List Int)` via structurally recursive fraction-free Bareiss elimination (reusing
`Rank.getIntAt` and `Kernel.ediv_one`), together with exact identity-matrix determinant
verification `bareissDetAux_idMat`.
-/

namespace Purelib.LinearAlgebra.Matrix.Integral.Bareiss

open Purelib.LinearAlgebra.Matrix.Integral.Kernel
open Purelib.LinearAlgebra.Matrix.Integral.Rank

public section

/-- Bareiss elimination of one sub-row `row` against pivot row `pivRow` with pivot `piv` and
previous pivot `prevPiv` (`newEntry = (piv * r - factor * p) / prevPiv`, exact integer
division by Bareiss's theorem), structurally recursive on `pivRow`. -/
@[expose] def bareissCombine (piv prevPiv factor : Int) : List Int → List Int → List Int
  | [], _ => []
  | p :: ps, row =>
      match row with
      | [] => []
      | r :: rs =>
          Int.ediv (piv * r - factor * p) prevPiv :: bareissCombine piv prevPiv factor ps rs

/-- Find the first row in `rows` whose head entry is nonzero, returning `(row, remaining, flipped)`
where `flipped = true` iff an odd number of row swaps occurred. -/
@[expose] def findPivotRow : List (List Int) → Bool → Option (List Int × List (List Int) × Bool)
  | [], _ => none
  | row :: rest, parity =>
      match row with
      | x :: _ =>
          if x ≠ 0 then some (row, rest, parity)
          else
            match findPivotRow rest (!parity) with
            | none => none
            | some (pRow, rem, par) => some (pRow, row :: rem, par)
      | [] => none

/-- Exact fraction-free Bareiss determinant helper, structurally recursive on `fuel`. -/
@[expose] def bareissDetAux : Nat → Int → Int → List (List Int) → Int
  | 0, _, _, _ => 0
  | fuel + 1, prevPiv, sgn, rows =>
      match rows with
      | [] => sgn
      | [lastRow] => sgn * getIntAt 0 lastRow
      | _ =>
          match findPivotRow rows false with
          | none => 0
          | some (pivRow, rest, flipped) =>
              match pivRow with
              | [] => 0
              | piv :: pivTail =>
                  let sgn' := if flipped then -sgn else sgn
                  let nextRows := rest.map (fun r =>
                    match r with
                    | [] => []
                    | factor :: rTail => bareissCombine piv prevPiv factor pivTail rTail)
                  bareissDetAux fuel piv sgn' nextRows

/-- Exact integer determinant of a square `k × k` integer matrix via fraction-free Bareiss
elimination (zero division rounding, zero fractions, zero axioms). -/
@[expose] def intMatDet (M : List (List Int)) : Int :=
  match M with
  | [] => 1
  | _ => bareissDetAux M.length 1 1 M

/-- Structural ascending natural range `[s, s + 1, ..., s + len - 1]`. -/
@[expose] def rangeFrom (s : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => s :: rangeFrom (s + 1) len

/-- Length of a mapped `rangeFrom` list equals its requested length. -/
theorem length_map_rangeFrom {α : Type} (f : Nat → α) :
    ∀ (s len : Nat), ((rangeFrom s len).map f).length = len
  | _, 0 => rfl
  | s, len + 1 => congrArg Nat.succ (length_map_rangeFrom f (s + 1) len)

/-- Pointwise congruence for mapping over `rangeFrom s len`. -/
theorem map_rangeFrom_congr {α : Type} {f g : Nat → α} :
    ∀ (s len : Nat), (∀ k, s ≤ k → k < s + len → f k = g k) →
      (rangeFrom s len).map f = (rangeFrom s len).map g
  | _, 0, _ => rfl
  | s, len + 1, h => by
      change f s :: (rangeFrom (s + 1) len).map f = g s :: (rangeFrom (s + 1) len).map g
      rw [h s (Nat.le_refl s) (by omega0),
          map_rangeFrom_congr (s + 1) len (fun k hk1 hk2 => h k (by omega0) (by omega0))]

/-- Shifting the starting offset of `rangeFrom` shifts the mapped function argument by `1`. -/
theorem map_rangeFrom_shift {α : Type} (f : Nat → α) :
    ∀ (s len : Nat), (rangeFrom (s + 1) len).map f = (rangeFrom s len).map (fun k => f (k + 1))
  | _, 0 => rfl
  | s, len + 1 => by
      change f (s + 1) :: (rangeFrom (s + 2) len).map f =
        f (s + 1) :: (rangeFrom (s + 1) len).map (fun k => f (k + 1))
      rw [map_rangeFrom_shift f (s + 1) len]

/-- Indexing into `(rangeFrom s len).map f` via `getIntAt` reads `f (s + idx)`. -/
theorem getIntAt_map_rangeFrom (f : Nat → Int) :
    ∀ (s len idx : Nat), idx < len → getIntAt idx ((rangeFrom s len).map f) = f (s + idx)
  | _, 0, _, hLt => False.elim (Nat.not_lt_zero _ hLt)
  | s, len + 1, 0, _ => by
      change f s = f (s + 0)
      rw [Nat.add_zero]
  | s, len + 1, idx + 1, hLt => by
      change getIntAt idx ((rangeFrom (s + 1) len).map f) = f (s + (idx + 1))
      rw [getIntAt_map_rangeFrom f (s + 1) len idx (by omega0)]
      exact congrArg f (by omega0)

/-- `i`-th row of the `m × m` integer identity matrix. -/
@[expose] def idRow (i m : Nat) : List Int :=
  (rangeFrom 0 m).map (fun j => if i = j then 1 else 0)

/-- The `m × m` integer identity matrix. -/
@[expose] def idMat (m : Nat) : List (List Int) :=
  (rangeFrom 0 m).map (fun i => idRow i m)

private theorem bareissCombine_zero_piv :
    ∀ (m : Nat) (row : List Int), row.length = m →
      bareissCombine 1 1 0 ((rangeFrom 0 m).map (fun _ => (0 : Int))) row = row
  | 0, [], _ => rfl
  | 0, _ :: _, h => by cases h
  | m + 1, [], h => by cases h
  | m + 1, r :: rs, h => by
      change Int.ediv (1 * r - 0 * 0) 1 ::
          bareissCombine 1 1 0 ((rangeFrom 1 m).map (fun _ => (0 : Int))) rs = r :: rs
      have hSimp : 1 * r - 0 * 0 = r := by ring1
      rw [hSimp, ediv_one, map_rangeFrom_shift (fun _ => (0 : Int)) 0 m]
      exact congrArg (r :: ·) (bareissCombine_zero_piv m rs (Nat.succ.inj h))

/-- The Bareiss determinant helper evaluates to `1` on every positive-size identity matrix. -/
theorem bareissDetAux_idMat :
    ∀ m : Nat, 0 < m → bareissDetAux m 1 1 (idMat m) = 1
  | 0, h => False.elim (Nat.not_lt_zero 0 h)
  | 1, _ => rfl
  | m + 2, _ => by
      have hHeadRow : idRow 0 (m + 2) = 1 :: (rangeFrom 0 (m + 1)).map (fun _ => (0 : Int)) := by
        unfold idRow
        change (if (0 : Nat) = 0 then (1 : Int) else 0) ::
            (rangeFrom 1 (m + 1)).map (fun j => if 0 = j then 1 else 0) = _
        rw [ite_eq_left rfl, map_rangeFrom_shift (fun j => if 0 = j then (1 : Int) else 0) 0 (m + 1)]
        exact congrArg ((1 : Int) :: ·) (map_rangeFrom_congr 0 (m + 1) (fun j _ _ => by
          rw [ite_eq_right (fun h => Nat.succ_ne_zero j h.symm)]))
      have hTailRows : (rangeFrom 1 (m + 1)).map (fun i => idRow i (m + 2)) =
          (rangeFrom 0 (m + 1)).map (fun i => (0 : Int) :: idRow i (m + 1)) := by
        rw [map_rangeFrom_shift (fun i => idRow i (m + 2)) 0 (m + 1)]
        refine map_rangeFrom_congr 0 (m + 1) (fun i _ _ => ?_)
        unfold idRow
        change (if i + 1 = 0 then (1 : Int) else 0) ::
            (rangeFrom 1 (m + 1)).map (fun j => if i + 1 = j then 1 else 0) = _
        rw [ite_eq_right (Nat.succ_ne_zero i),
            map_rangeFrom_shift (fun j => if i + 1 = j then (1 : Int) else 0) 0 (m + 1)]
        exact congrArg ((0 : Int) :: ·) (map_rangeFrom_congr 0 (m + 1) (fun j _ _ => by
          by_cases hEq : i = j
          · rw [ite_eq_left (congrArg Nat.succ hEq), ite_eq_left hEq]
          · rw [ite_eq_right (fun h => hEq (Nat.succ.inj h)), ite_eq_right hEq]))
      have hMat : idMat (m + 2) =
          (1 :: (rangeFrom 0 (m + 1)).map (fun _ => (0 : Int))) ::
          ((0 : Int) :: idRow 0 (m + 1)) ::
          (rangeFrom 1 m).map (fun i => (0 : Int) :: idRow i (m + 1)) := by
        unfold idMat
        change idRow 0 (m + 2) :: (rangeFrom 1 (m + 1)).map (fun i => idRow i (m + 2)) = _
        rw [hHeadRow, hTailRows]
        rfl
      rw [hMat]
      change bareissDetAux (m + 1) 1 1
        ((((0 : Int) :: idRow 0 (m + 1)) ::
            (rangeFrom 1 m).map (fun i => (0 : Int) :: idRow i (m + 1))).map
          (fun r => match r with
            | [] => []
            | factor :: rTail =>
                bareissCombine 1 1 factor ((rangeFrom 0 (m + 1)).map (fun _ => (0 : Int))) rTail)) = 1
      have hNext :
          (((0 : Int) :: idRow 0 (m + 1)) ::
              (rangeFrom 1 m).map (fun i => (0 : Int) :: idRow i (m + 1))).map
            (fun r => match r with
              | [] => []
              | factor :: rTail =>
                  bareissCombine 1 1 factor ((rangeFrom 0 (m + 1)).map (fun _ => (0 : Int))) rTail) =
          idMat (m + 1) := by
        have hStep : ∀ (s len : Nat),
            ((rangeFrom s len).map (fun i => (0 : Int) :: idRow i (m + 1))).map
              (fun r => match r with
                | [] => []
                | factor :: rTail =>
                    bareissCombine 1 1 factor
                      ((rangeFrom 0 (m + 1)).map (fun _ => (0 : Int))) rTail) =
            (rangeFrom s len).map (fun i => idRow i (m + 1)) := by
          intro s len
          induction len generalizing s with
          | zero => rfl
          | succ len' ih =>
              change bareissCombine 1 1 0 ((rangeFrom 0 (m + 1)).map (fun _ => (0 : Int)))
                  (idRow s (m + 1)) :: _ = idRow s (m + 1) :: _
              rw [bareissCombine_zero_piv (m + 1) (idRow s (m + 1))
                    (length_map_rangeFrom _ 0 (m + 1)), ih (s + 1)]
        exact hStep 0 (m + 1)
      rw [hNext]
      exact bareissDetAux_idMat (m + 1) (Nat.succ_pos m)

/-- The exact Bareiss integer determinant of the `m × m` identity matrix is `1` for every `m`. -/
theorem intMatDet_idMat (m : Nat) : intMatDet (idMat m) = 1 := by
  unfold intMatDet
  cases m with
  | zero => rfl
  | succ m' =>
      change bareissDetAux (idMat (m' + 1)).length 1 1 (idMat (m' + 1)) = 1
      have hLen : (idMat (m' + 1)).length = m' + 1 := length_map_rangeFrom _ 0 (m' + 1)
      rw [hLen, bareissDetAux_idMat (m' + 1) (Nat.succ_pos m')]

end

end Purelib.LinearAlgebra.Matrix.Integral.Bareiss
