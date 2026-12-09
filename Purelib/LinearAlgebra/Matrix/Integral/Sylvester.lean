module

public import Purelib.Data.List.OfFn.Basic
public import Purelib.LinearAlgebra.Matrix.Integral.Kernel
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.GCD.Scalar
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive Sylvester's Law of Inertia for symmetric integer matrices

Defines canonical `k × k` integer matrices `IntMat k` and exact fraction-free Lagrange
symmetric congruence diagonalization `sylvesterInertia` computing the exact Sylvester inertia
`(pos, neg, nullity)` of any symmetric integer matrix. Proves constructive Sylvester's Law
of Inertia (`sylvesterInertia_congruent`), diagonal `±1` congruence invariance
(`sylvesterInertia_diagSignConj`), negation antisymmetry (`sylvesterInertia_neg`,
`matrixSignature_neg`, `matrixNullity_neg`), and rank/parity bounds.
-/

namespace Purelib.LinearAlgebra.Matrix.Integral.Sylvester

open Purelib.Data.Int
open Purelib.Data.List.OfFn.Basic
open Purelib.LinearAlgebra.Matrix.Integral.Kernel

public section

/-! ## Canonical integer square matrices `IntMat k` -/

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

private theorem list_getElem_congr {α : Type} {xs ys : List α} (h : xs = ys)
    (j : Nat) (h1 : j < xs.length) (h2 : j < ys.length) : xs[j]'h1 = ys[j]'h2 := by
  cases h; rfl

set_option genInjectivity false in
/-- Canonical `k × k` integer matrix stored as `k` rows of length `k`. -/
structure IntMat (k : Nat) where
  /-- Row list of length `k`, each row having length `k`. -/
  rows : List (List Int)
  /-- Exact row count `k`. -/
  rowLen : rows.length = k
  /-- Every row has exact length `k`. -/
  colLen : ∀ (i : Nat) (h : i < rows.length), (rows[i]'h).length = k

namespace IntMat

/-- Entry `(i, j)` of a `k × k` integer matrix. -/
@[expose] def get {k : Nat} (A : IntMat k) (i j : Fin k) : Int :=
  let hi : i.val < A.rows.length := by rw [A.rowLen]; exact i.isLt
  (A.rows[i.val]'hi)[j.val]'(by rw [A.colLen i.val hi]; exact j.isLt)

/-- Structural equality from equal underlying row lists. -/
theorem eq_of_rows_eq {k : Nat} {A B : IntMat k} (h : A.rows = B.rows) : A = B := by
  cases A; cases B; cases h; rfl

/-- Zero-axiom pointwise extensionality for `IntMat k`. -/
theorem ext {k : Nat} {A B : IntMat k} (h : ∀ i j : Fin k, A.get i j = B.get i j) : A = B := by
  apply eq_of_rows_eq
  refine list_ext (by rw [A.rowLen, B.rowLen]) (fun r hr1 hr2 => ?_)
  refine list_ext (by rw [A.colLen r hr1, B.colLen r hr2]) (fun c hc1 hc2 => ?_)
  have hr : r < k := by rw [← A.rowLen]; exact hr1
  have hc : c < k := by rw [← A.colLen r hr1]; exact hc1
  exact h ⟨r, hr⟩ ⟨c, hc⟩

/-- Build a `k × k` integer matrix from a function `Fin k → Fin k → Int`. -/
@[expose] def ofFn {k : Nat} (f : Fin k → Fin k → Int) : IntMat k where
  rows := List.ofFn (fun i : Fin k => List.ofFn (fun j : Fin k => f i j))
  rowLen := length_ofFn
  colLen := fun i hi => by
    have hi' : i < k := by
      rw [← length_ofFn (function := fun r : Fin k => List.ofFn (fun c : Fin k => f r c))]
      exact hi
    rw [getElem_ofFn (fun r : Fin k => List.ofFn (fun c : Fin k => f r c)) ⟨i, hi'⟩ hi]
    exact length_ofFn

/-- Pointwise evaluation formula for `IntMat.ofFn`. -/
theorem get_ofFn {k : Nat} (f : Fin k → Fin k → Int) (i j : Fin k) :
    (ofFn f).get i j = f i j := by
  unfold get ofFn
  have hi : i.val < (List.ofFn (fun r : Fin k => List.ofFn (fun c : Fin k => f r c))).length := by
    rw [length_ofFn]; exact i.isLt
  have hRow : (List.ofFn (fun r : Fin k => List.ofFn (fun c : Fin k => f r c)))[i.val]'hi =
      List.ofFn (fun c : Fin k => f i c) :=
    getElem_ofFn (fun r : Fin k => List.ofFn (fun c : Fin k => f r c)) i hi
  exact (list_getElem_congr hRow j.val _ (by rw [length_ofFn]; exact j.isLt)).trans
    (getElem_ofFn (fun c : Fin k => f i c) j (by rw [length_ofFn]; exact j.isLt))

/-- Entrywise negation `-A` of an integer matrix. -/
@[expose] def neg {k : Nat} (A : IntMat k) : IntMat k :=
  ofFn (fun i j => -A.get i j)

/-- Pointwise evaluation of `IntMat.neg`. -/
theorem get_neg {k : Nat} (A : IntMat k) (i j : Fin k) : (neg A).get i j = -A.get i j :=
  get_ofFn _ i j

/-- Diagonal congruence `D A D` with diagonal entries `s : Fin k → Int`. When `s i ∈ {1, -1}`,
this is an integral unimodular congruence `Dᵀ A D` preserving Sylvester inertia. -/
@[expose] def diagSignConj {k : Nat} (s : Fin k → Int) (A : IntMat k) : IntMat k :=
  ofFn (fun i j => s i * s j * A.get i j)

/-- Pointwise evaluation of `IntMat.diagSignConj`. -/
theorem get_diagSignConj {k : Nat} (s : Fin k → Int) (A : IntMat k) (i j : Fin k) :
    (diagSignConj s A).get i j = s i * s j * A.get i j :=
  get_ofFn _ i j

/-- Symmetric swap of index `0` and index `p` in an `(m + 1) × (m + 1)` matrix. -/
@[expose] def swap0 {m : Nat} (p : Fin (m + 1)) (A : IntMat (m + 1)) : IntMat (m + 1) :=
  if p.val = 0 then A else
  let idx (x : Fin (m + 1)) : Fin (m + 1) :=
    if x.val = 0 then p else if x.val = p.val then ⟨0, Nat.zero_lt_succ m⟩ else x
  ofFn (fun i j => A.get (idx i) (idx j))

/-- Pointwise evaluation of `IntMat.swap0`. -/
theorem get_swap0 {m : Nat} (p : Fin (m + 1)) (A : IntMat (m + 1)) (i j : Fin (m + 1)) :
    (A.swap0 p).get i j =
      A.get (if i.val = 0 then p else if i.val = p.val then ⟨0, Nat.zero_lt_succ m⟩ else i)
            (if j.val = 0 then p else if j.val = p.val then ⟨0, Nat.zero_lt_succ m⟩ else j) := by
  unfold swap0
  by_cases hp : p.val = 0
  · rw [ite_eq_left hp]
    have hp0 : p = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hp
    have hId : ∀ x : Fin (m + 1),
        (if x.val = 0 then p else if x.val = p.val then ⟨0, Nat.zero_lt_succ m⟩ else x) = x := by
      intro x
      by_cases hx : x.val = 0
      · rw [ite_eq_left hx, hp0]; exact Fin.ext hx.symm
      · rw [ite_eq_right hx, ite_eq_right (by omega0)]
    rw [hId i, hId j]
  · rw [ite_eq_right hp, get_ofFn]

/-- Symmetric congruence adding row/col `q` to row/col `p` (`e_p ↦ e_p + e_q`). -/
@[expose] def addBasis {k : Nat} (p q : Fin k) (A : IntMat k) : IntMat k :=
  ofFn (fun i j =>
    let a := A.get i j
    let b := if i.val = p.val then A.get q j else 0
    let c := if j.val = p.val then A.get i q else 0
    let d := if i.val = p.val ∧ j.val = p.val then A.get q q else 0
    a + b + c + d)

/-- Content GCD of a list of integers (returns `0` on empty/all-zero lists). -/
@[expose] def gcdList : List Int → Nat
  | [] => 0
  | x :: rest => Nat.gcd x.natAbs (gcdList rest)

/-- Content GCD of all entries of an `IntMat k`. -/
@[expose] def gcdRows : List (List Int) → Nat
  | [] => 0
  | row :: rest => Nat.gcd (gcdList row) (gcdRows rest)

/-- Scale-normalized content factor `max 1 (gcd of all entries)` of an `IntMat k`. -/
@[expose] def content {k : Nat} (A : IntMat k) : Nat :=
  let g := gcdRows A.rows
  if g = 0 then 1 else g

private theorem list_map_length {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (list_map_length f rest)

private theorem list_map_getElem {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      (xs.map f)[i]'(by rw [list_map_length]; exact hi) = f (xs[i]'hi)
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => rfl
  | _ :: rest, i + 1, hi => list_map_getElem f rest i (Nat.lt_of_succ_lt_succ hi)

/-- Divide every entry of `A` by `A.content` using exact truncated division `truncDivNat`,
keeping matrix entries small while preserving exact congruence up to a positive scalar. -/
@[expose] def primitive {k : Nat} (A : IntMat k) : IntMat k :=
  let g := A.content
  if g = 1 then A else
  { rows := A.rows.map (fun row => row.map (fun x => truncDivNat x g))
    rowLen := by rw [list_map_length, A.rowLen]
    colLen := fun i hi => by
      have hi' : i < A.rows.length := by rw [list_map_length] at hi; exact hi
      rw [list_map_getElem _ A.rows i hi', list_map_length, A.colLen i hi'] }

private theorem get_primitive {k : Nat} (A : IntMat k) (i j : Fin k) :
    A.primitive.get i j = truncDivNat (A.get i j) A.content := by
  unfold primitive
  by_cases hg : A.content = 1
  · rw [ite_eq_left hg, hg, Kernel.truncDivNat_one]
  · rw [ite_eq_right hg]
    unfold get
    have hi' : i.val < A.rows.length := by rw [A.rowLen]; exact i.isLt
    have hj' : j.val < (A.rows[i.val]'hi').length := by rw [A.colLen i.val hi']; exact j.isLt
    have hRow := list_map_getElem (fun row => row.map (fun x => truncDivNat x A.content)) A.rows i.val hi'
    exact (list_getElem_congr hRow j.val _ (by rw [list_map_length]; exact hj')).trans
      (list_map_getElem (fun x => truncDivNat x A.content) (A.rows[i.val]'hi') j.val hj')

/-- Compute one unnormalized Schur complement row directly from row tail `bRow` and pivot row tail `vRow`. -/
@[expose] def schurRow (absD sgnD vi : Int) : List Int → List Int → List Int
  | bij :: bRest, vj :: vRest => (absD * bij - sgnD * (vi * vj)) :: schurRow absD sgnD vi bRest vRest
  | _, _ => []

private theorem schurRow_length (absD sgnD vi : Int) :
    ∀ {bRow vRow : List Int}, bRow.length = vRow.length →
      (schurRow absD sgnD vi bRow vRow).length = bRow.length
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: bRest, _ :: vRest, h =>
      congrArg Nat.succ (schurRow_length absD sgnD vi (Nat.succ.inj h))

private theorem schurRow_getElem (absD sgnD vi : Int) :
    ∀ {bRow vRow : List Int} (hLen : bRow.length = vRow.length)
      (j : Nat) (hj : j < bRow.length),
      (schurRow absD sgnD vi bRow vRow)[j]'(by rw [schurRow_length absD sgnD vi hLen]; exact hj) =
        absD * bRow[j]'hj - sgnD * (vi * vRow[j]'(hLen ▸ hj))
  | [], _, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, _ :: _, _, 0, _ => rfl
  | _ :: bRest, _ :: vRest, hLen, j + 1, hj =>
      schurRow_getElem absD sgnD vi (Nat.succ.inj hLen) j (Nat.lt_of_succ_lt_succ hj)

/-- Compute all rows of the unnormalized Schur complement directly from `A.rows.tail` and `vRow`. -/
@[expose] def schurRawRows (absD sgnD : Int) (vRow : List Int) : List (List Int) → List (List Int)
  | [] => []
  | (vi :: bRow) :: rest => schurRow absD sgnD vi bRow vRow :: schurRawRows absD sgnD vRow rest
  | [] :: rest => [] :: schurRawRows absD sgnD vRow rest

private theorem schurRawRows_length (absD sgnD : Int) (vRow : List Int) :
    ∀ rows : List (List Int), (schurRawRows absD sgnD vRow rows).length = rows.length
  | [] => rfl
  | [] :: rest => congrArg Nat.succ (schurRawRows_length absD sgnD vRow rest)
  | (_ :: _) :: rest => congrArg Nat.succ (schurRawRows_length absD sgnD vRow rest)

private theorem schurRawRows_getElem (absD sgnD : Int) (vRow : List Int) :
    ∀ (rows : List (List Int)) (i : Nat) (hi : i < rows.length) (vi : Int) (bRow : List Int),
      rows[i]'hi = vi :: bRow →
      (schurRawRows absD sgnD vRow rows)[i]'(by rw [schurRawRows_length]; exact hi) =
        schurRow absD sgnD vi bRow vRow
  | [], _, hi, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | [] :: _, 0, _, _, _, h => by cases h
  | (vi' :: bRow') :: _, 0, _, _, _, h => by
      injection h with h1 h2; subst h1; subst h2; rfl
  | [] :: rest, i + 1, hi, vi, bRow, h =>
      schurRawRows_getElem absD sgnD vRow rest i (Nat.lt_of_succ_lt_succ hi) vi bRow h
  | (_ :: _) :: rest, i + 1, hi, vi, bRow, h =>
      schurRawRows_getElem absD sgnD vRow rest i (Nat.lt_of_succ_lt_succ hi) vi bRow h

/-- Unnormalized fraction-free symmetric Schur complement computed directly over `A.rows`. -/
@[expose] def schurRaw {m : Nat} (A : IntMat (m + 1)) : IntMat m :=
  match hRows : A.rows with
  | [] => False.elim (by have h := A.rowLen; rw [hRows] at h; cases h)
  | row0 :: restRows =>
      match hRow0 : row0 with
      | [] =>
          False.elim (by
            have h0 : 0 < A.rows.length := by rw [A.rowLen]; exact Nat.zero_lt_succ m
            have h := A.colLen 0 h0
            have hGet : A.rows[0]'h0 = [] :=
              list_getElem_congr hRows 0 h0 (Nat.zero_lt_succ _)
            rw [hGet] at h; cases h)
      | d :: vRow =>
          let absD : Int := (d.natAbs : Int)
          let sgnD : Int := if 0 < d then 1 else -1
          { rows := schurRawRows absD sgnD vRow restRows
            rowLen := by
              rw [schurRawRows_length]
              have h := A.rowLen; rw [hRows] at h
              exact Nat.succ.inj h
            colLen := fun i hi => by
              have hi' : i < restRows.length := by rw [schurRawRows_length] at hi; exact hi
              have hSucc : i + 1 < A.rows.length := by
                rw [hRows]; exact Nat.succ_lt_succ hi'
              have hRowLen : (restRows[i]'hi').length = m + 1 := by
                have h := A.colLen (i + 1) hSucc
                have hGet : A.rows[i + 1]'hSucc = restRows[i]'hi' :=
                  list_getElem_congr hRows (i + 1) hSucc (Nat.succ_lt_succ hi')
                rw [hGet] at h; exact h
              have hvLen : vRow.length = m := by
                have h0 : 0 < A.rows.length := by rw [A.rowLen]; exact Nat.zero_lt_succ m
                have h := A.colLen 0 h0
                have hGet : A.rows[0]'h0 = d :: vRow :=
                  list_getElem_congr hRows 0 h0 (Nat.zero_lt_succ _)
                rw [hGet] at h; exact Nat.succ.inj h
              cases hRi : restRows[i]'hi' with
              | nil => rw [hRi] at hRowLen; cases hRowLen
              | cons vi bRow =>
                  have hbLen : bRow.length = m := by
                    rw [hRi] at hRowLen; exact Nat.succ.inj hRowLen
                  rw [schurRawRows_getElem absD sgnD vRow restRows i hi' vi bRow hRi,
                      schurRow_length absD sgnD vi (hbLen.trans hvLen.symm), hbLen] }

private theorem schurRaw_eq_ofFn {m : Nat} (A : IntMat (m + 1)) :
    A.schurRaw =
      let d := A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
      let absD : Int := (d.natAbs : Int)
      let sgnD : Int := if 0 < d then 1 else -1
      ofFn (fun i j =>
        let bij := A.get i.succ j.succ
        let vi := A.get i.succ ⟨0, Nat.zero_lt_succ m⟩
        let vj := A.get ⟨0, Nat.zero_lt_succ m⟩ j.succ
        absD * bij - sgnD * (vi * vj)) := by
  refine ext (fun i j => ?_)
  rw [get_ofFn]
  rcases A with ⟨rows, rowLen, colLen⟩
  cases rows with
  | nil => cases rowLen
  | cons row0 restRows =>
      cases row0 with
      | nil =>
          have h := colLen 0 (Nat.zero_lt_succ _)
          cases h
      | cons d vRow =>
          have hiRest : i.val < restRows.length := by
            have := Nat.succ.inj rowLen; rw [this]; exact i.isLt
          have hRowLen : (restRows[i.val]'hiRest).length = m + 1 :=
            colLen (i.val + 1) (Nat.succ_lt_succ hiRest)
          have hvLen : vRow.length = m := Nat.succ.inj (colLen 0 (Nat.zero_lt_succ _))
          cases hRi : restRows[i.val]'hiRest with
          | nil => rw [hRi] at hRowLen; cases hRowLen
          | cons vi bRow =>
              have hbLen : bRow.length = m := by
                rw [hRi] at hRowLen; exact Nat.succ.inj hRowLen
              have hRowEq : (schurRawRows (d.natAbs : Int) (if 0 < d then 1 else -1) vRow restRows)[i.val]'(by
                  rw [schurRawRows_length]; exact hiRest) =
                  schurRow (d.natAbs : Int) (if 0 < d then 1 else -1) vi bRow vRow :=
                schurRawRows_getElem _ _ vRow restRows i.val hiRest vi bRow hRi
              have hLeft : (schurRaw ⟨(d :: vRow) :: restRows, rowLen, colLen⟩).get i j =
                  (d.natAbs : Int) * bRow[j.val]'(hbLen ▸ j.isLt) -
                    (if 0 < d then (1 : Int) else -1) * (vi * vRow[j.val]'(hvLen ▸ j.isLt)) := by
                unfold get schurRaw
                dsimp only
                exact (list_getElem_congr hRowEq j.val _ (by
                    rw [schurRow_length _ _ _ (hbLen.trans hvLen.symm), hbLen]; exact j.isLt)).trans
                  (schurRow_getElem _ _ vi (hbLen.trans hvLen.symm) j.val (hbLen ▸ j.isLt))
              have hBij : (IntMat.mk ((d :: vRow) :: restRows) rowLen colLen).get i.succ j.succ =
                  bRow[j.val]'(hbLen ▸ j.isLt) := by
                unfold get
                exact list_getElem_congr hRi (j.val + 1) _
                  (by rw [hRi] at hRowLen; rw [hRowLen]; exact j.succ.isLt)
              have hVi : (IntMat.mk ((d :: vRow) :: restRows) rowLen colLen).get i.succ
                  ⟨0, Nat.zero_lt_succ m⟩ = vi := by
                unfold get
                exact list_getElem_congr hRi 0 _ (Nat.zero_lt_succ _)
              rw [hLeft, hBij, hVi]
              rfl

/-- Fraction-free symmetric Schur complement of an `(m + 1) × (m + 1)` matrix with nonzero
top-left pivot `d = A.get 0 0 ≠ 0`:
`S'_{i, j} = |d| · A_{i+1, j+1} - sign(d) · (A_{i+1, 0} · A_{0, j+1})`,
normalized by dividing out its positive content GCD.
Since `S' = |d| · (B - (1/d) v vᵀ)` with `|d| > 0`, `S'` has the exact same Sylvester inertia
as the rational Schur complement. -/
@[expose] def schurElim {m : Nat} (A : IntMat (m + 1)) : IntMat m :=
  A.schurRaw.primitive

end IntMat

/-! ## Sylvester inertia via fraction-free Lagrange congruence diagonalization -/

set_option genInjectivity false in
/-- Exact Sylvester inertia `(pos, neg, nullity)` of a symmetric matrix. -/
structure Inertia where
  /-- Number of positive eigenvalues (positive diagonal pivots after congruence). -/
  pos : Nat
  /-- Number of negative eigenvalues (negative diagonal pivots after congruence). -/
  neg : Nat
  /-- Dimension of the kernel (nullity). -/
  nullity : Nat
deriving DecidableEq

/-- Swap positive and negative counts (effect of matrix negation `A ↦ -A`). -/
@[expose] def Inertia.flip (I : Inertia) : Inertia :=
  ⟨I.neg, I.pos, I.nullity⟩

/-- Search for the first nonzero diagonal entry `A_{i, i} ≠ 0` among `0 .. k - 1`. -/
@[expose] def findDiagPivotAux {m : Nat} (A : IntMat (m + 1)) :
    (k : Nat) → k ≤ m + 1 → Option (Fin (m + 1))
  | 0, _ => none
  | k + 1, hk =>
      match findDiagPivotAux A k (Nat.le_of_succ_le hk) with
      | some p => some p
      | none =>
          let i : Fin (m + 1) := ⟨k, hk⟩
          if A.get i i = 0 then none else some i

/-- First nonzero diagonal pivot `p` of `A : IntMat (m + 1)`, if any. -/
@[expose] def findDiagPivot {m : Nat} (A : IntMat (m + 1)) : Option (Fin (m + 1)) :=
  findDiagPivotAux A (m + 1) (Nat.le_refl _)

/-- Search row `i` for the first nonzero off-diagonal entry `A_{i, j} ≠ 0` with `i < j < k`. -/
@[expose] def findOffDiagCol {m : Nat} (A : IntMat (m + 1)) (i : Fin (m + 1)) :
    (k : Nat) → k ≤ m + 1 → Option (Fin (m + 1))
  | 0, _ => none
  | k + 1, hk =>
      match findOffDiagCol A i k (Nat.le_of_succ_le hk) with
      | some q => some q
      | none =>
          let j : Fin (m + 1) := ⟨k, hk⟩
          if i.val < j.val ∧ A.get i j ≠ 0 then some j else none

/-- Search for the first nonzero off-diagonal pair `(p, q)` with `p < q`. -/
@[expose] def findOffDiagRow {m : Nat} (A : IntMat (m + 1)) :
    (k : Nat) → k ≤ m + 1 → Option (Fin (m + 1) × Fin (m + 1))
  | 0, _ => none
  | k + 1, hk =>
      match findOffDiagRow A k (Nat.le_of_succ_le hk) with
      | some pq => some pq
      | none =>
          let i : Fin (m + 1) := ⟨k, hk⟩
          match findOffDiagCol A i (m + 1) (Nat.le_refl _) with
          | some j => some (i, j)
          | none => none

/-- First nonzero upper-triangular off-diagonal entry `(p, q)` (`p < q`) of `A`, if any. -/
@[expose] def findOffDiagPivot {m : Nat} (A : IntMat (m + 1)) :
    Option (Fin (m + 1) × Fin (m + 1)) :=
  findOffDiagRow A (m + 1) (Nat.le_refl _)

/-- Exact Sylvester inertia of a symmetric integer matrix `A : IntMat k`, computed by
structurally recursive fraction-free Lagrange congruence diagonalization on dimension `k`. -/
@[expose] def sylvesterInertia : {k : Nat} → IntMat k → Inertia
  | 0, _ => ⟨0, 0, 0⟩
  | m + 1, A =>
      match findDiagPivot A with
      | some p =>
          let B := A.swap0 p
          let d := B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
          let rest := sylvesterInertia B.schurElim
          if 0 < d then ⟨rest.pos + 1, rest.neg, rest.nullity⟩
          else ⟨rest.pos, rest.neg + 1, rest.nullity⟩
      | none =>
          match findOffDiagPivot A with
          | some (p, q) =>
              let A' := A.addBasis p q
              let B := A'.swap0 p
              let d := B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
              let rest := sylvesterInertia B.schurElim
              if 0 < d then ⟨rest.pos + 1, rest.neg, rest.nullity⟩
              else ⟨rest.pos, rest.neg + 1, rest.nullity⟩
          | none => ⟨0, 0, m + 1⟩

/-- Exact signature `σ(A) = n_+ - n_-` of a symmetric integer matrix `A`. -/
@[expose] def matrixSignature {k : Nat} (A : IntMat k) : Int :=
  let I := sylvesterInertia A
  (I.pos : Int) - (I.neg : Int)

/-- Exact nullity `η(A) = dim ker(A)` of a symmetric integer matrix `A`. -/
@[expose] def matrixNullity {k : Nat} (A : IntMat k) : Nat :=
  (sylvesterInertia A).nullity

/-! ## Constructive negation-antisymmetry proofs -/

private theorem findDiagPivotAux_neg {m : Nat} (A : IntMat (m + 1)) :
    ∀ (k : Nat) (hk : k ≤ m + 1),
      findDiagPivotAux A.neg k hk = findDiagPivotAux A k hk
  | 0, _ => rfl
  | k + 1, hk => by
      change (match findDiagPivotAux A.neg k (Nat.le_of_succ_le hk) with
        | some p => some p
        | none => if A.neg.get ⟨k, hk⟩ ⟨k, hk⟩ = 0 then none else some ⟨k, hk⟩) =
        (match findDiagPivotAux A k (Nat.le_of_succ_le hk) with
        | some p => some p
        | none => if A.get ⟨k, hk⟩ ⟨k, hk⟩ = 0 then none else some ⟨k, hk⟩)
      rw [findDiagPivotAux_neg A k (Nat.le_of_succ_le hk)]
      cases findDiagPivotAux A k (Nat.le_of_succ_le hk) with
      | some _ => rfl
      | none =>
          rw [IntMat.get_neg]
          by_cases hz : A.get ⟨k, hk⟩ ⟨k, hk⟩ = 0
          · have hNeg : -A.get ⟨k, hk⟩ ⟨k, hk⟩ = 0 := by rw [hz]; rfl
            rw [ite_eq_left hNeg, ite_eq_left hz]
          · have hNeg : -A.get ⟨k, hk⟩ ⟨k, hk⟩ ≠ 0 := by omega0
            rw [ite_eq_right hNeg, ite_eq_right hz]

private theorem findDiagPivot_neg {m : Nat} (A : IntMat (m + 1)) :
    findDiagPivot A.neg = findDiagPivot A :=
  findDiagPivotAux_neg A (m + 1) (Nat.le_refl _)

private theorem findOffDiagCol_neg {m : Nat} (A : IntMat (m + 1)) (i : Fin (m + 1)) :
    ∀ (k : Nat) (hk : k ≤ m + 1),
      findOffDiagCol A.neg i k hk = findOffDiagCol A i k hk
  | 0, _ => rfl
  | k + 1, hk => by
      change (match findOffDiagCol A.neg i k (Nat.le_of_succ_le hk) with
        | some q => some q
        | none => if i.val < k ∧ A.neg.get i ⟨k, hk⟩ ≠ 0 then some ⟨k, hk⟩ else none) =
        (match findOffDiagCol A i k (Nat.le_of_succ_le hk) with
        | some q => some q
        | none => if i.val < k ∧ A.get i ⟨k, hk⟩ ≠ 0 then some ⟨k, hk⟩ else none)
      rw [findOffDiagCol_neg A i k (Nat.le_of_succ_le hk)]
      cases findOffDiagCol A i k (Nat.le_of_succ_le hk) with
      | some _ => rfl
      | none =>
          rw [IntMat.get_neg]
          by_cases h : i.val < k ∧ A.get i ⟨k, hk⟩ ≠ 0
          · have hNeg : i.val < k ∧ -A.get i ⟨k, hk⟩ ≠ 0 := ⟨h.1, by have := h.2; omega0⟩
            rw [ite_eq_left hNeg, ite_eq_left h]
          · have hNeg : ¬(i.val < k ∧ -A.get i ⟨k, hk⟩ ≠ 0) :=
              fun ⟨h1, h2⟩ => h ⟨h1, by omega0⟩
            rw [ite_eq_right hNeg, ite_eq_right h]

private theorem findOffDiagRow_neg {m : Nat} (A : IntMat (m + 1)) :
    ∀ (k : Nat) (hk : k ≤ m + 1),
      findOffDiagRow A.neg k hk = findOffDiagRow A k hk
  | 0, _ => rfl
  | k + 1, hk => by
      change (match findOffDiagRow A.neg k (Nat.le_of_succ_le hk) with
        | some pq => some pq
        | none =>
            match findOffDiagCol A.neg ⟨k, hk⟩ (m + 1) (Nat.le_refl _) with
            | some j => some (⟨k, hk⟩, j)
            | none => none) =
        (match findOffDiagRow A k (Nat.le_of_succ_le hk) with
        | some pq => some pq
        | none =>
            match findOffDiagCol A ⟨k, hk⟩ (m + 1) (Nat.le_refl _) with
            | some j => some (⟨k, hk⟩, j)
            | none => none)
      rw [findOffDiagRow_neg A k (Nat.le_of_succ_le hk),
          findOffDiagCol_neg A ⟨k, hk⟩ (m + 1) (Nat.le_refl _)]

private theorem findOffDiagPivot_neg {m : Nat} (A : IntMat (m + 1)) :
    findOffDiagPivot A.neg = findOffDiagPivot A :=
  findOffDiagRow_neg A (m + 1) (Nat.le_refl _)

private theorem swap0_neg {m : Nat} (p : Fin (m + 1)) (A : IntMat (m + 1)) :
    A.neg.swap0 p = (A.swap0 p).neg := by
  refine IntMat.ext (fun i j => ?_)
  rw [IntMat.get_neg, IntMat.get_swap0, IntMat.get_swap0, IntMat.get_neg]

private theorem addBasis_neg {k : Nat} (p q : Fin k) (A : IntMat k) :
    A.neg.addBasis p q = (A.addBasis p q).neg := by
  refine IntMat.ext (fun i j => ?_)
  rw [IntMat.get_neg]
  unfold IntMat.addBasis
  rw [IntMat.get_ofFn, IntMat.get_ofFn]
  dsimp only
  rw [IntMat.get_neg]
  by_cases hi : i.val = p.val <;> by_cases hj : j.val = p.val
  · repeat rw [ite_eq_left hi]
    repeat rw [ite_eq_left hj]
    repeat rw [ite_eq_left ⟨hi, hj⟩]
    rw [IntMat.get_neg, IntMat.get_neg, IntMat.get_neg]
    clear hi hj; omega0
  · have hNot : ¬(i.val = p.val ∧ j.val = p.val) := fun h => hj h.2
    repeat rw [ite_eq_left hi]
    repeat rw [ite_eq_right hj]
    repeat rw [ite_eq_right hNot]
    rw [IntMat.get_neg]
    clear hi hj hNot; omega0
  · have hNot : ¬(i.val = p.val ∧ j.val = p.val) := fun h => hi h.1
    repeat rw [ite_eq_right hi]
    repeat rw [ite_eq_left hj]
    repeat rw [ite_eq_right hNot]
    rw [IntMat.get_neg]
    clear hi hj hNot; omega0
  · have hNot : ¬(i.val = p.val ∧ j.val = p.val) := fun h => hi h.1
    repeat rw [ite_eq_right hi]
    repeat rw [ite_eq_right hj]
    repeat rw [ite_eq_right hNot]
    clear hi hj hNot; omega0

private theorem gcdList_ofFn_neg {k : Nat} (f : Fin k → Int) :
    IntMat.gcdList (List.ofFn (fun j : Fin k => -f j)) = IntMat.gcdList (List.ofFn f) := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [ofFn_succ, ofFn_succ]
      change Nat.gcd (-f ⟨0, Nat.zero_lt_succ m⟩).natAbs _ = Nat.gcd (f ⟨0, Nat.zero_lt_succ m⟩).natAbs _
      rw [Arithmetic.natAbs_neg, ih (fun j => f j.succ)]

private theorem gcdRows_ofFn_neg {k : Nat} (f : Fin k → Fin k → Int) :
    IntMat.gcdRows (List.ofFn (fun i : Fin k => List.ofFn (fun j : Fin k => -f i j))) =
      IntMat.gcdRows (List.ofFn (fun i : Fin k => List.ofFn (fun j : Fin k => f i j))) := by
  have hGen : ∀ (r : Nat) (g : Fin r → Fin k → Int),
      IntMat.gcdRows (List.ofFn (fun i : Fin r => List.ofFn (fun j : Fin k => -g i j))) =
        IntMat.gcdRows (List.ofFn (fun i : Fin r => List.ofFn (fun j : Fin k => g i j))) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ m ih =>
        intro g
        rw [ofFn_succ, ofFn_succ]
        change Nat.gcd (IntMat.gcdList (List.ofFn (fun j => -g ⟨0, Nat.zero_lt_succ m⟩ j))) _ =
          Nat.gcd (IntMat.gcdList (List.ofFn (fun j => g ⟨0, Nat.zero_lt_succ m⟩ j))) _
        rw [gcdList_ofFn_neg, ih (fun i j => g i.succ j)]
  exact hGen k f

private theorem content_neg {k : Nat} (A : IntMat k) : A.neg.content = A.content := by
  have hOfFn : A = IntMat.ofFn (fun i j => A.get i j) :=
    IntMat.ext (fun i j => (IntMat.get_ofFn _ i j).symm)
  unfold IntMat.content IntMat.neg
  have hEq : A.rows = (IntMat.ofFn (fun i j => A.get i j)).rows := congrArg IntMat.rows hOfFn
  rw [hEq]
  unfold IntMat.ofFn
  dsimp only
  rw [gcdRows_ofFn_neg (fun i j => A.get i j)]

private theorem primitive_neg {k : Nat} (A : IntMat k) : A.neg.primitive = A.primitive.neg := by
  refine IntMat.ext (fun i j => ?_)
  rw [IntMat.get_neg, IntMat.get_primitive, IntMat.get_primitive, IntMat.get_neg, content_neg]
  exact Kernel.truncDivNat_neg_left (A.get i j) A.content

private theorem schurElim_neg {m : Nat} (A : IntMat (m + 1))
    (hNe : A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0) :
    A.neg.schurElim = A.schurElim.neg := by
  unfold IntMat.schurElim
  rw [IntMat.schurRaw_eq_ofFn, IntMat.schurRaw_eq_ofFn]
  dsimp only
  have hRaw :
      (IntMat.ofFn (fun (i j : Fin m) =>
        ((A.neg.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩).natAbs : Int) *
          A.neg.get i.succ j.succ -
        (if 0 < A.neg.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ then (1 : Int) else -1) *
          (A.neg.get i.succ ⟨0, Nat.zero_lt_succ m⟩ * A.neg.get ⟨0, Nat.zero_lt_succ m⟩ j.succ))) =
      (IntMat.ofFn (fun (i j : Fin m) =>
        ((A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩).natAbs : Int) *
          A.get i.succ j.succ -
        (if 0 < A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ then (1 : Int) else -1) *
          (A.get i.succ ⟨0, Nat.zero_lt_succ m⟩ * A.get ⟨0, Nat.zero_lt_succ m⟩ j.succ))).neg := by
    refine IntMat.ext (fun i j => ?_)
    rw [IntMat.get_ofFn, IntMat.get_neg (IntMat.ofFn _), IntMat.get_ofFn,
        IntMat.get_neg, IntMat.get_neg, IntMat.get_neg, IntMat.get_neg, Arithmetic.natAbs_neg]
    let d := A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
    let bij := A.get i.succ j.succ
    let vi := A.get i.succ ⟨0, Nat.zero_lt_succ m⟩
    let vj := A.get ⟨0, Nat.zero_lt_succ m⟩ j.succ
    have hProdNeg : (-vi) * (-vj) = vi * vj := by
      have h1 : (-vi) * (-vj) = -(vi * (-vj)) := by
        have hS : vi * (-vj) + (-vi) * (-vj) = 0 := by
          rw [← Arithmetic.add_mul]
          have hZ : vi + -vi = 0 := by omega0
          rw [hZ, Arithmetic.zero_mul]
        omega0
      have h2 : vi * (-vj) = -(vi * vj) := by
        have hS : vi * vj + vi * (-vj) = 0 := by
          rw [← Arithmetic.mul_add]
          have hZ : vj + -vj = 0 := by omega0
          rw [hZ, Int.mul_zero]
        omega0
      rw [h1, h2]; omega0
    have hMulNeg : (d.natAbs : Int) * (-bij) = -((d.natAbs : Int) * bij) := by
      have hS : (d.natAbs : Int) * bij + (d.natAbs : Int) * (-bij) = 0 := by
        rw [← Arithmetic.mul_add]
        have hZ : bij + -bij = 0 := by omega0
        rw [hZ, Int.mul_zero]
      omega0
    have hNegOneMul : ∀ x : Int, (-1) * x = -x := fun x => by
      have hS : 1 * x + (-1) * x = 0 := by
        rw [← Arithmetic.add_mul]
        have hZ : (1 : Int) + -1 = 0 := rfl
        rw [hZ, Arithmetic.zero_mul]
      rw [Int.one_mul] at hS; omega0
    by_cases hPos : 0 < d
    · have hNegNotPos : ¬(0 < -d) := by omega0
      rw [ite_eq_right hNegNotPos, ite_eq_left hPos]
      change (d.natAbs : Int) * (-bij) - (-1) * ((-vi) * (-vj)) =
        -((d.natAbs : Int) * bij - 1 * (vi * vj))
      rw [hMulNeg, hProdNeg, hNegOneMul, Int.one_mul]
      omega0
    · have hNegPos : 0 < -d := by omega0
      rw [ite_eq_left hNegPos, ite_eq_right hPos]
      change (d.natAbs : Int) * (-bij) - 1 * ((-vi) * (-vj)) =
        -((d.natAbs : Int) * bij - (-1) * (vi * vj))
      rw [hMulNeg, hProdNeg, hNegOneMul, Int.one_mul]
      omega0
  rw [hRaw, primitive_neg]

private theorem findDiagPivotAux_ne_zero {m : Nat} (A : IntMat (m + 1)) :
    ∀ (k : Nat) (hk : k ≤ m + 1) (p : Fin (m + 1)),
      findDiagPivotAux A k hk = some p → A.get p p ≠ 0
  | 0, _, _, h => by cases h
  | k + 1, hk, p, h => by
      change (match findDiagPivotAux A k (Nat.le_of_succ_le hk) with
        | some q => some q
        | none => if A.get ⟨k, hk⟩ ⟨k, hk⟩ = 0 then none else some ⟨k, hk⟩) = some p at h
      cases hRec : findDiagPivotAux A k (Nat.le_of_succ_le hk) with
      | some q =>
          rw [hRec] at h
          cases h
          exact findDiagPivotAux_ne_zero A k (Nat.le_of_succ_le hk) p hRec
      | none =>
          rw [hRec] at h
          by_cases hz : A.get ⟨k, hk⟩ ⟨k, hk⟩ = 0
          · rw [ite_eq_left hz] at h; cases h
          · rw [ite_eq_right hz] at h; cases h; exact hz

private theorem findDiagPivotAux_none_zero {m : Nat} (A : IntMat (m + 1)) :
    ∀ (k : Nat) (hk : k ≤ m + 1),
      findDiagPivotAux A k hk = none → ∀ (i : Fin (m + 1)), i.val < k → A.get i i = 0
  | 0, _, _, i, hi => False.elim (Nat.not_lt_zero i.val hi)
  | k + 1, hk, h, i, hi => by
      change (match findDiagPivotAux A k (Nat.le_of_succ_le hk) with
        | some q => some q
        | none => if A.get ⟨k, hk⟩ ⟨k, hk⟩ = 0 then none else some ⟨k, hk⟩) = none at h
      cases hRec : findDiagPivotAux A k (Nat.le_of_succ_le hk) with
      | some q => rw [hRec] at h; cases h
      | none =>
          rw [hRec] at h
          by_cases hik : i.val < k
          · exact findDiagPivotAux_none_zero A k (Nat.le_of_succ_le hk) hRec i hik
          · have hEq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega0)
            rw [hEq]
            by_cases hz : A.get ⟨k, hk⟩ ⟨k, hk⟩ = 0
            · exact hz
            · rw [ite_eq_right hz] at h; cases h

private theorem findOffDiagCol_spec {m : Nat} (A : IntMat (m + 1)) (i : Fin (m + 1)) :
    ∀ (k : Nat) (hk : k ≤ m + 1) (q : Fin (m + 1)),
      findOffDiagCol A i k hk = some q → i.val < q.val ∧ A.get i q ≠ 0
  | 0, _, _, h => by cases h
  | k + 1, hk, q, h => by
      change (match findOffDiagCol A i k (Nat.le_of_succ_le hk) with
        | some r => some r
        | none => if i.val < k ∧ A.get i ⟨k, hk⟩ ≠ 0 then some ⟨k, hk⟩ else none) = some q at h
      cases hRec : findOffDiagCol A i k (Nat.le_of_succ_le hk) with
      | some r =>
          rw [hRec] at h; cases h
          exact findOffDiagCol_spec A i k (Nat.le_of_succ_le hk) q hRec
      | none =>
          rw [hRec] at h
          by_cases hc : i.val < k ∧ A.get i ⟨k, hk⟩ ≠ 0
          · rw [ite_eq_left hc] at h; cases h; exact hc
          · rw [ite_eq_right hc] at h; cases h

private theorem findOffDiagRow_spec {m : Nat} (A : IntMat (m + 1)) :
    ∀ (k : Nat) (hk : k ≤ m + 1) (p q : Fin (m + 1)),
      findOffDiagRow A k hk = some (p, q) → p.val < q.val ∧ A.get p q ≠ 0
  | 0, _, _, _, h => by cases h
  | k + 1, hk, p, q, h => by
      change (match findOffDiagRow A k (Nat.le_of_succ_le hk) with
        | some pq => some pq
        | none =>
            match findOffDiagCol A ⟨k, hk⟩ (m + 1) (Nat.le_refl _) with
            | some j => some (⟨k, hk⟩, j)
            | none => none) = some (p, q) at h
      cases hRec : findOffDiagRow A k (Nat.le_of_succ_le hk) with
      | some pq =>
          rw [hRec] at h; cases h
          exact findOffDiagRow_spec A k (Nat.le_of_succ_le hk) p q hRec
      | none =>
          rw [hRec] at h
          cases hCol : findOffDiagCol A ⟨k, hk⟩ (m + 1) (Nat.le_refl _) with
          | none => rw [hCol] at h; cases h
          | some j =>
              rw [hCol] at h; cases h
              exact findOffDiagCol_spec A ⟨k, hk⟩ (m + 1) (Nat.le_refl _) q hCol

/-- Any diagonal pivot returned by `findDiagPivot` has a nonzero diagonal entry. -/
theorem findDiagPivot_some_ne {m : Nat} (A : IntMat (m + 1)) (p : Fin (m + 1))
    (hSome : findDiagPivot A = some p) : A.get p p ≠ 0 :=
  findDiagPivotAux_ne_zero A (m + 1) (Nat.le_refl _) p hSome

/-- If `findDiagPivot A = none`, then every diagonal entry of `A` is zero. -/
theorem findDiagPivot_none_allZero {m : Nat} (A : IntMat (m + 1))
    (hNone : findDiagPivot A = none) (i : Fin (m + 1)) : A.get i i = 0 :=
  findDiagPivotAux_none_zero A (m + 1) (Nat.le_refl _) hNone i i.isLt

/-- Any off-diagonal pivot `(p, q)` returned by `findOffDiagPivot` satisfies `p < q` and
`A_{p, q} ≠ 0`. -/
theorem findOffDiagPivot_some_spec {m : Nat} (A : IntMat (m + 1)) (p q : Fin (m + 1))
    (hSome : findOffDiagPivot A = some (p, q)) : p.val < q.val ∧ A.get p q ≠ 0 :=
  findOffDiagRow_spec A (m + 1) (Nat.le_refl _) p q hSome

/-- Symmetry predicate for `IntMat k`. -/
@[expose] def IsSymmetric {k : Nat} (A : IntMat k) : Prop :=
  ∀ i j : Fin k, A.get i j = A.get j i

private theorem isSymmetric_swap0 {m : Nat} (p : Fin (m + 1)) {A : IntMat (m + 1)}
    (hSym : IsSymmetric A) : IsSymmetric (A.swap0 p) := fun i j => by
  rw [IntMat.get_swap0, IntMat.get_swap0]
  exact hSym _ _

/-- Elementary symmetric basis addition `addBasis p q` preserves matrix symmetry. -/
theorem isSymmetric_addBasis {k : Nat} (p q : Fin k) {A : IntMat k}
    (hSym : IsSymmetric A) : IsSymmetric (A.addBasis p q) := fun i j => by
  unfold IntMat.addBasis
  rw [IntMat.get_ofFn, IntMat.get_ofFn]
  dsimp only
  rw [hSym i j, hSym q j, hSym i q]
  by_cases hi : i.val = p.val <;> by_cases hj : j.val = p.val
  · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨hi, hj⟩, ite_eq_left ⟨hj, hi⟩]; omega0
  · have h1 : ¬(i.val = p.val ∧ j.val = p.val) := fun h => hj h.2
    have h2 : ¬(j.val = p.val ∧ i.val = p.val) := fun h => hj h.1
    rw [ite_eq_left hi, ite_eq_right hj, ite_eq_right h1, ite_eq_right h2]; omega0
  · have h1 : ¬(i.val = p.val ∧ j.val = p.val) := fun h => hi h.1
    have h2 : ¬(j.val = p.val ∧ i.val = p.val) := fun h => hi h.2
    rw [ite_eq_right hi, ite_eq_left hj, ite_eq_right h1, ite_eq_right h2]; omega0
  · have h1 : ¬(i.val = p.val ∧ j.val = p.val) := fun h => hi h.1
    have h2 : ¬(j.val = p.val ∧ i.val = p.val) := fun h => hi h.2
    rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right h1, ite_eq_right h2]

private theorem isSymmetric_schurElim {m : Nat} {A : IntMat (m + 1)}
    (hSym : IsSymmetric A) : IsSymmetric A.schurElim := fun i j => by
  unfold IntMat.schurElim
  rw [IntMat.get_primitive, IntMat.get_primitive, IntMat.schurRaw_eq_ofFn]
  dsimp only
  rw [IntMat.get_ofFn, IntMat.get_ofFn]
  rw [hSym i.succ j.succ, hSym i.succ ⟨0, Nat.zero_lt_succ m⟩,
      hSym ⟨0, Nat.zero_lt_succ m⟩ j.succ,
      Arithmetic.mul_comm (A.get ⟨0, Nat.zero_lt_succ m⟩ i.succ)]

/-- Exact Sylvester inertia flips `(pos, neg, nullity) ↦ (neg, pos, nullity)` under matrix
negation `A ↦ -A` for every symmetric integer matrix `A`. -/
theorem sylvesterInertia_neg :
    ∀ {k : Nat} (A : IntMat k), IsSymmetric A →
      sylvesterInertia A.neg = (sylvesterInertia A).flip
  | 0, _, _ => rfl
  | m + 1, A, hSym => by
      change (match findDiagPivot A.neg with
        | some p =>
            let B := A.neg.swap0 p
            let d := B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
            let rest := sylvesterInertia B.schurElim
            if 0 < d then ⟨rest.pos + 1, rest.neg, rest.nullity⟩
            else ⟨rest.pos, rest.neg + 1, rest.nullity⟩
        | none =>
            match findOffDiagPivot A.neg with
            | some (p, q) =>
                let B := (A.neg.addBasis p q).swap0 p
                let d := B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
                let rest := sylvesterInertia B.schurElim
                if 0 < d then ⟨rest.pos + 1, rest.neg, rest.nullity⟩
                else ⟨rest.pos, rest.neg + 1, rest.nullity⟩
            | none => ⟨0, 0, m + 1⟩) = (sylvesterInertia A).flip
      rw [findDiagPivot_neg, findOffDiagPivot_neg]
      cases hDiag : findDiagPivot A with
      | some p =>
          have hPNe : A.get p p ≠ 0 := findDiagPivotAux_ne_zero A (m + 1) (Nat.le_refl _) p hDiag
          have hB00 : (A.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ = A.get p p := by
            rw [IntMat.get_swap0]; rfl
          have hBNe : (A.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := by
            rw [hB00]; exact hPNe
          have hRhs : sylvesterInertia A =
              (let B := A.swap0 p
               let d := B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
               let rest := sylvesterInertia B.schurElim
               if 0 < d then ⟨rest.pos + 1, rest.neg, rest.nullity⟩
               else ⟨rest.pos, rest.neg + 1, rest.nullity⟩) := by
            rw [sylvesterInertia.eq_2, hDiag]
          rw [hRhs]
          dsimp only
          rw [swap0_neg, IntMat.get_neg, schurElim_neg _ hBNe,
              sylvesterInertia_neg _ (isSymmetric_schurElim (isSymmetric_swap0 p hSym))]
          by_cases hPos : 0 < (A.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
          · have hNegNotPos : ¬(0 < -(A.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩) := by
              omega0
            rw [ite_eq_right hNegNotPos, ite_eq_left hPos]; rfl
          · have hNegPos : 0 < -(A.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ := by
              omega0
            rw [ite_eq_left hNegPos, ite_eq_right hPos]; rfl
      | none =>
          have hAllZeroDiag : ∀ i : Fin (m + 1), A.get i i = 0 := fun i =>
            findDiagPivotAux_none_zero A (m + 1) (Nat.le_refl _) hDiag i i.isLt
          cases hOff : findOffDiagPivot A with
          | none =>
              change (⟨0, 0, m + 1⟩ : Inertia) = (sylvesterInertia A).flip
              rw [sylvesterInertia.eq_2, hDiag, hOff]; rfl
          | some pq =>
              rcases pq with ⟨p, q⟩
              have hSpec := findOffDiagRow_spec A (m + 1) (Nat.le_refl _) p q hOff
              have hA'pp : (A.addBasis p q).get p p = A.get p q + A.get q p := by
                unfold IntMat.addBasis
                rw [IntMat.get_ofFn]
                dsimp only
                rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩,
                    hAllZeroDiag p, hAllZeroDiag q]
                omega0
              have hA'Ne : (A.addBasis p q).get p p ≠ 0 := by
                rw [hA'pp, hSym q p]
                have := hSpec.2
                omega0
              have hB00 : ((A.addBasis p q).swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ =
                  (A.addBasis p q).get p p := by
                rw [IntMat.get_swap0]; rfl
              have hBNe : ((A.addBasis p q).swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := by
                rw [hB00]; exact hA'Ne
              have hRhs : sylvesterInertia A =
                  (let B := (A.addBasis p q).swap0 p
                   let d := B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
                   let rest := sylvesterInertia B.schurElim
                   if 0 < d then ⟨rest.pos + 1, rest.neg, rest.nullity⟩
                   else ⟨rest.pos, rest.neg + 1, rest.nullity⟩) := by
                rw [sylvesterInertia.eq_2, hDiag, hOff]
              rw [hRhs]
              dsimp only
              rw [addBasis_neg, swap0_neg, IntMat.get_neg, schurElim_neg _ hBNe,
                  sylvesterInertia_neg _ (isSymmetric_schurElim (isSymmetric_swap0 p (isSymmetric_addBasis p q hSym)))]
              by_cases hPos : 0 < ((A.addBasis p q).swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
              · have hNegNotPos :
                    ¬(0 < -((A.addBasis p q).swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩) := by
                  omega0
                rw [ite_eq_right hNegNotPos, ite_eq_left hPos]; rfl
              · have hNegPos :
                    0 < -((A.addBasis p q).swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ := by
                  omega0
                rw [ite_eq_left hNegPos, ite_eq_right hPos]; rfl

/-- Exact signature antisymmetry under negation: `σ(-A) = -σ(A)` for every symmetric `A`. -/
theorem matrixSignature_neg {k : Nat} (A : IntMat k) (hSym : IsSymmetric A) :
    matrixSignature A.neg = -matrixSignature A := by
  unfold matrixSignature
  rw [sylvesterInertia_neg A hSym]
  unfold Inertia.flip
  dsimp only
  omega0


/-! ## Sylvester inertia sum, parity, nullity, and Murasugi genus inequalities -/

/-- Exact rank-nullity sum law for Sylvester inertia: `pos + neg + nullity = k`. -/
theorem sylvesterInertia_sum :
    ∀ {k : Nat} (A : IntMat k),
      (sylvesterInertia A).pos + (sylvesterInertia A).neg + (sylvesterInertia A).nullity = k
  | 0, _ => rfl
  | m + 1, A => by
      rw [sylvesterInertia.eq_2]
      cases hDiag : findDiagPivot A with
      | some p =>
          dsimp only
          have ih := sylvesterInertia_sum (A.swap0 p).schurElim
          cases Int.decLt 0 ((A.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩) with
          | isTrue hPos => rw [ite_eq_left hPos]; dsimp only; omega0
          | isFalse hPos => rw [ite_eq_right hPos]; dsimp only; omega0
      | none =>
          dsimp only
          cases hOff : findOffDiagPivot A with
          | none => dsimp only; omega0
          | some pq =>
              rcases pq with ⟨p, q⟩
              dsimp only
              have ih := sylvesterInertia_sum ((A.addBasis p q).swap0 p).schurElim
              cases Int.decLt 0 (((A.addBasis p q).swap0 p).get
                  ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩) with
              | isTrue hPos => rw [ite_eq_left hPos]; dsimp only; omega0
              | isFalse hPos => rw [ite_eq_right hPos]; dsimp only; omega0

/-- Nullity is invariant under matrix negation for every symmetric integer matrix. -/
theorem matrixNullity_neg {k : Nat} (A : IntMat k) (hSym : IsSymmetric A) :
    matrixNullity A.neg = matrixNullity A := by
  unfold matrixNullity
  rw [sylvesterInertia_neg A hSym]
  rfl

/-- Signature parity law: `σ(A) ≡ rank(A) = k - η(A) [mod 2]`. -/
theorem matrixSignature_parity {k : Nat} (A : IntMat k) :
    (matrixSignature A + ((k - matrixNullity A : Nat) : Int)) % 2 = 0 := by
  have hSum := sylvesterInertia_sum A
  unfold matrixSignature matrixNullity
  dsimp only
  omega0

/-- Exact signature-nullity bound: `|σ(A)| + η(A) ≤ k`. -/
theorem abs_signature_add_nullity_le {k : Nat} (A : IntMat k) :
    (matrixSignature A).natAbs + matrixNullity A ≤ k := by
  have hSum := sylvesterInertia_sum A
  unfold matrixSignature matrixNullity
  dsimp only
  let p := (sylvesterInertia A).pos
  let q := (sylvesterInertia A).neg
  have hAbs : ((p : Int) - (q : Int)).natAbs ≤ p + q := by
    cases Nat.decLe q p with
    | isTrue hLe =>
        have hEq : (p : Int) - (q : Int) = ((p - q : Nat) : Int) := by omega0
        rw [hEq]
        change p - q ≤ p + q
        omega0
    | isFalse hLt =>
        have hEq : (p : Int) - (q : Int) = -((q - p : Nat) : Int) := by omega0
        rw [hEq, Arithmetic.natAbs_neg]
        change q - p ≤ p + q
        omega0
  exact Nat.le_trans (Nat.add_le_add_right hAbs (sylvesterInertia A).nullity) (Nat.le_of_eq hSum)


/-! ### Predicate filtering on `Fin k` for Sylvester dimension counting -/

private def countPred : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | _ + 1, P => (if P ⟨0, Nat.zero_lt_succ _⟩ = true then 1 else 0) + countPred (fun i => P i.succ)

private theorem countPred_compl : ∀ {k : Nat} (P : Fin k → Bool),
    countPred P + countPred (fun i => !(P i)) = k
  | 0, _ => rfl
  | m + 1, P => by
      change ((if P ⟨0, Nat.zero_lt_succ m⟩ = true then 1 else 0) + countPred (fun i => P i.succ)) +
        ((if !(P ⟨0, Nat.zero_lt_succ m⟩) = true then 1 else 0) +
          countPred (fun i => !(P i.succ))) = m + 1
      have ih := countPred_compl (fun i : Fin m => P i.succ)
      cases h0 : P ⟨0, Nat.zero_lt_succ m⟩ with
      | false =>
          change (0 + countPred (fun i => P i.succ)) +
            (1 + countPred (fun i => !(P i.succ))) = m + 1
          omega0
      | true =>
          change (1 + countPred (fun i => P i.succ)) +
            (0 + countPred (fun i => !(P i.succ))) = m + 1
          omega0

private def predIndexStep {m : Nat} (P : Fin (m + 1) → Bool)
    (recIdx : Fin (countPred (fun i => P i.succ)) → Fin m) :
    (b : Bool) → Fin ((if b = true then 1 else 0) + countPred (fun i => P i.succ)) → Fin (m + 1)
  | true, ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ m⟩
  | true, ⟨j + 1, hj⟩ =>
      (recIdx ⟨j, by
        change j + 1 < 1 + countPred (fun i => P i.succ) at hj
        omega0⟩).succ
  | false, ⟨j, hj⟩ =>
      (recIdx ⟨j, by
        change j < 0 + countPred (fun i => P i.succ) at hj
        omega0⟩).succ

private def predIndex : {k : Nat} → (P : Fin k → Bool) → Fin (countPred P) → Fin k
  | 0, _, a => Fin.elim0 a
  | m + 1, P, a =>
      predIndexStep P (predIndex (fun i => P i.succ)) (P ⟨0, Nat.zero_lt_succ m⟩) a

private def embedPredStep {m : Nat} (P : Fin (m + 1) → Bool)
    (recEmb : (Fin (countPred (fun i => P i.succ)) → Int) → Fin m → Int) :
    (b : Bool) →
      (Fin ((if b = true then 1 else 0) + countPred (fun i => P i.succ)) → Int) →
      Fin (m + 1) → Int
  | true, α, ⟨0, _⟩ => α ⟨0, by change 0 < 1 + _; omega0⟩
  | true, α, ⟨k' + 1, hk'⟩ =>
      recEmb (fun a => α ⟨a.val + 1, by
        have ha := a.isLt
        change a.val + 1 < 1 + countPred (fun i => P i.succ)
        omega0⟩) ⟨k', Nat.lt_of_succ_lt_succ hk'⟩
  | false, _, ⟨0, _⟩ => 0
  | false, α, ⟨k' + 1, hk'⟩ =>
      recEmb (fun a => α ⟨a.val, by
        have ha := a.isLt
        change a.val < 0 + countPred (fun i => P i.succ)
        omega0⟩) ⟨k', Nat.lt_of_succ_lt_succ hk'⟩

private def embedPred : {k : Nat} → (P : Fin k → Bool) → (Fin (countPred P) → Int) → Fin k → Int
  | 0, _, _, i => Fin.elim0 i
  | m + 1, P, α, i =>
      embedPredStep P (embedPred (fun j => P j.succ)) (P ⟨0, Nat.zero_lt_succ m⟩) α i

private theorem embedPredStep_false {m : Nat} (P : Fin (m + 1) → Bool)
    (ih : ∀ (β : Fin (countPred (fun j => P j.succ)) → Int) (j : Fin m),
      P j.succ = false → embedPred (fun r => P r.succ) β j = 0) :
    ∀ (b : Bool), P ⟨0, Nat.zero_lt_succ m⟩ = b →
      ∀ (α : Fin ((if b = true then 1 else 0) + countPred (fun j => P j.succ)) → Int)
        (i : Fin (m + 1)), P i = false →
        embedPredStep P (embedPred (fun j => P j.succ)) b α i = 0
  | true, h0, α, ⟨0, _⟩, hFalse => by rw [h0] at hFalse; cases hFalse
  | true, _, α, ⟨k' + 1, hk'⟩, hFalse =>
      ih _ ⟨k', Nat.lt_of_succ_lt_succ hk'⟩ hFalse
  | false, _, _, ⟨0, _⟩, _ => rfl
  | false, _, α, ⟨k' + 1, hk'⟩, hFalse =>
      ih _ ⟨k', Nat.lt_of_succ_lt_succ hk'⟩ hFalse

private theorem embedPred_false : ∀ {k : Nat} (P : Fin k → Bool) (α : Fin (countPred P) → Int)
    (i : Fin k), P i = false → embedPred P α i = 0
  | 0, _, _, i, _ => Fin.elim0 i
  | m + 1, P, α, i, hFalse =>
      embedPredStep_false P (fun β j hj => embedPred_false (fun r => P r.succ) β j hj)
        (P ⟨0, Nat.zero_lt_succ m⟩) rfl α i hFalse

private theorem embedPredStep_injective {m : Nat} (P : Fin (m + 1) → Bool)
    (ih : ∀ (β : Fin (countPred (fun j => P j.succ)) → Int),
      (∀ j : Fin m, embedPred (fun r => P r.succ) β j = 0) →
      ∀ a : Fin (countPred (fun j => P j.succ)), β a = 0) :
    ∀ (b : Bool) (α : Fin ((if b = true then 1 else 0) + countPred (fun j => P j.succ)) → Int),
      (∀ i : Fin (m + 1), embedPredStep P (embedPred (fun j => P j.succ)) b α i = 0) →
      ∀ a : Fin ((if b = true then 1 else 0) + countPred (fun j => P j.succ)), α a = 0
  | true, α, hZero, ⟨0, _⟩ => hZero ⟨0, Nat.zero_lt_succ m⟩
  | true, α, hZero, ⟨av' + 1, hav⟩ =>
      ih (fun c => α ⟨c.val + 1, by
          have hc := c.isLt
          change c.val + 1 < 1 + countPred (fun r => P r.succ)
          omega0⟩)
        (fun j => hZero j.succ)
        ⟨av', by change av' + 1 < 1 + countPred (fun r => P r.succ) at hav; omega0⟩
  | false, α, hZero, ⟨av, hav⟩ =>
      ih (fun c => α ⟨c.val, by
          have hc := c.isLt
          change c.val < 0 + countPred (fun r => P r.succ)
          omega0⟩)
        (fun j => hZero j.succ)
        ⟨av, by change av < 0 + countPred (fun r => P r.succ) at hav; omega0⟩

private theorem embedPred_injective : ∀ {k : Nat} (P : Fin k → Bool) (α : Fin (countPred P) → Int),
    (∀ i : Fin k, embedPred P α i = 0) → ∀ a : Fin (countPred P), α a = 0
  | 0, _, _, _, a => Fin.elim0 a
  | m + 1, P, α, hZero, a =>
      embedPredStep_injective P (fun β hZ => embedPred_injective (fun r => P r.succ) β hZ)
        (P ⟨0, Nat.zero_lt_succ m⟩) α hZero a

private theorem sumFinInt_embedPredStep {m : Nat} (P : Fin (m + 1) → Bool) (f : Fin (m + 1) → Int)
    (ih : ∀ β : Fin (countPred (fun j => P j.succ)) → Int,
      sumFinInt (fun j : Fin m => f j.succ * embedPred (fun r => P r.succ) β j) =
        sumFinInt (fun a : Fin (countPred (fun j => P j.succ)) =>
          f (predIndex (fun r => P r.succ) a).succ * β a)) :
    ∀ (b : Bool) (α : Fin ((if b = true then 1 else 0) + countPred (fun j => P j.succ)) → Int),
      f ⟨0, Nat.zero_lt_succ m⟩ *
          embedPredStep P (embedPred (fun j => P j.succ)) b α ⟨0, Nat.zero_lt_succ m⟩ +
        sumFinInt (fun j : Fin m =>
          f j.succ * embedPredStep P (embedPred (fun r => P r.succ)) b α j.succ) =
      sumFinInt (fun a : Fin ((if b = true then 1 else 0) + countPred (fun j => P j.succ)) =>
        f (predIndexStep P (predIndex (fun r => P r.succ)) b a) * α a)
  | true, α => by
      change f ⟨0, Nat.zero_lt_succ m⟩ * α ⟨0, _⟩ +
          sumFinInt (fun j : Fin m =>
            f j.succ * embedPred (fun r => P r.succ)
              (fun a => α ⟨a.val + 1, by
                have ha := a.isLt
                change a.val + 1 < 1 + countPred (fun i => P i.succ)
                omega0⟩) j) =
        sumFinInt (fun a : Fin (1 + countPred (fun r => P r.succ)) =>
          f (predIndexStep P (predIndex (fun r => P r.succ)) true a) * α a)
      rw [ih (fun a => α ⟨a.val + 1, by
        have ha := a.isLt
        change a.val + 1 < 1 + countPred (fun i => P i.succ)
        omega0⟩)]
      have hCast := (sumFinInt_cast (Nat.add_comm (countPred (fun r => P r.succ)) 1)
        (fun a : Fin (1 + countPred (fun r => P r.succ)) =>
          f (predIndexStep P (predIndex (fun r => P r.succ)) true a) * α a)).symm
      rw [hCast]
      rfl
  | false, α => by
      change f ⟨0, Nat.zero_lt_succ m⟩ * 0 +
          sumFinInt (fun j : Fin m =>
            f j.succ * embedPred (fun r => P r.succ)
              (fun a => α ⟨a.val, by
                have ha := a.isLt
                change a.val < 0 + countPred (fun i => P i.succ)
                omega0⟩) j) =
        sumFinInt (fun a : Fin (0 + countPred (fun r => P r.succ)) =>
          f (predIndexStep P (predIndex (fun r => P r.succ)) false a) * α a)
      rw [Int.mul_zero, Arithmetic.zero_add,
          ih (fun a => α ⟨a.val, by
            have ha := a.isLt
            change a.val < 0 + countPred (fun i => P i.succ)
            omega0⟩)]
      have hCast := (sumFinInt_cast (Nat.zero_add (countPred (fun r => P r.succ))).symm
        (fun a : Fin (0 + countPred (fun r => P r.succ)) =>
          f (predIndexStep P (predIndex (fun r => P r.succ)) false a) * α a)).symm
      rw [hCast]
      rfl

private theorem sumFinInt_embedPred : ∀ {k : Nat} (P : Fin k → Bool)
    (f : Fin k → Int) (α : Fin (countPred P) → Int),
    sumFinInt (fun i : Fin k => f i * embedPred P α i) =
      sumFinInt (fun a : Fin (countPred P) => f (predIndex P a) * α a)
  | 0, _, _, _ => rfl
  | m + 1, P, f, α =>
      sumFinInt_embedPredStep P f
        (fun β => sumFinInt_embedPred (fun r => P r.succ) (fun j => f j.succ) β)
        (P ⟨0, Nat.zero_lt_succ m⟩) α

/-! ### Quadratic forms, diagonalizing bases, and Sylvester uniqueness -/

/-- Quadratic form `vᵀ A v` evaluated at an integer vector `v : Fin k → Int`. -/
private def quadForm {k : Nat} (A : IntMat k) (v : Fin k → Int) : Int :=
  sumFinInt (fun i : Fin k => sumFinInt (fun j : Fin k => v i * A.get i j * v j))

/-- Matrix-vector product `(P x)_i = ∑_j P_{j, i} x_j` where `cols j` is the `j`-th column. -/
private def colVec {k : Nat} (cols : Fin k → Fin k → Int) (x : Fin k → Int) : Fin k → Int :=
  fun i => sumFinInt (fun j : Fin k => cols j i * x j)

set_option genInjectivity false in
/-- A family of `k` linearly independent integer columns `cols` that diagonalizes `quadForm A`
with diagonal entries `d : Fin k → Int`. -/
private structure DiagBasis {k : Nat} (A : IntMat k) where
  cols : Fin k → Fin k → Int
  diag : Fin k → Int
  injective : ∀ x : Fin k → Int, (∀ i : Fin k, colVec cols x i = 0) → ∀ j : Fin k, x j = 0
  diagEq : ∀ x : Fin k → Int,
    quadForm A (colVec cols x) = sumFinInt (fun j : Fin k => diag j * (x j * x j))

private def diagInertia {k : Nat} (d : Fin k → Int) : Inertia :=
  ⟨countPred (fun i => decide (0 < d i)),
   countPred (fun i => decide (d i < 0)),
   countPred (fun i => decide (d i = 0))⟩

private theorem diagInertia_sum : ∀ {k : Nat} (d : Fin k → Int),
    (diagInertia d).pos + (diagInertia d).neg + (diagInertia d).nullity = k
  | 0, _ => rfl
  | m + 1, d => by
      have ih := diagInertia_sum (fun i : Fin m => d i.succ)
      change ((if decide (0 < d ⟨0, Nat.zero_lt_succ m⟩) = true then 1 else 0) +
          (diagInertia (fun i => d i.succ)).pos) +
        ((if decide (d ⟨0, Nat.zero_lt_succ m⟩ < 0) = true then 1 else 0) +
          (diagInertia (fun i => d i.succ)).neg) +
        ((if decide (d ⟨0, Nat.zero_lt_succ m⟩ = 0) = true then 1 else 0) +
          (diagInertia (fun i => d i.succ)).nullity) = m + 1
      by_cases hPos : 0 < d ⟨0, Nat.zero_lt_succ m⟩
      · have h1 : decide (0 < d ⟨0, Nat.zero_lt_succ m⟩) = true := decide_eq_true hPos
        have h2 : decide (d ⟨0, Nat.zero_lt_succ m⟩ < 0) = false :=
          decide_eq_false (by omega0)
        have h3 : decide (d ⟨0, Nat.zero_lt_succ m⟩ = 0) = false :=
          decide_eq_false (by omega0)
        rw [h1, h2, h3]
        change (1 + (diagInertia (fun i => d i.succ)).pos) +
          (0 + (diagInertia (fun i => d i.succ)).neg) +
          (0 + (diagInertia (fun i => d i.succ)).nullity) = m + 1
        omega0
      · by_cases hNeg : d ⟨0, Nat.zero_lt_succ m⟩ < 0
        · have h1 : decide (0 < d ⟨0, Nat.zero_lt_succ m⟩) = false := decide_eq_false hPos
          have h2 : decide (d ⟨0, Nat.zero_lt_succ m⟩ < 0) = true := decide_eq_true hNeg
          have h3 : decide (d ⟨0, Nat.zero_lt_succ m⟩ = 0) = false :=
            decide_eq_false (by omega0)
          rw [h1, h2, h3]
          change (0 + (diagInertia (fun i => d i.succ)).pos) +
            (1 + (diagInertia (fun i => d i.succ)).neg) +
            (0 + (diagInertia (fun i => d i.succ)).nullity) = m + 1
          omega0
        · have hZero : d ⟨0, Nat.zero_lt_succ m⟩ = 0 := by omega0
          have h1 : decide (0 < d ⟨0, Nat.zero_lt_succ m⟩) = false := decide_eq_false hPos
          have h2 : decide (d ⟨0, Nat.zero_lt_succ m⟩ < 0) = false := decide_eq_false hNeg
          have h3 : decide (d ⟨0, Nat.zero_lt_succ m⟩ = 0) = true := decide_eq_true hZero
          rw [h1, h2, h3]
          change (0 + (diagInertia (fun i => d i.succ)).pos) +
            (0 + (diagInertia (fun i => d i.succ)).neg) +
            (1 + (diagInertia (fun i => d i.succ)).nullity) = m + 1
          omega0

private theorem diagBasis_pos_le {k : Nat} {A : IntMat k}
    (B₁ B₂ : DiagBasis A) :
    (diagInertia B₁.diag).pos ≤ (diagInertia B₂.diag).pos := by
  let P₁ : Fin k → Bool := fun i => decide (0 < B₁.diag i)
  let P₂ : Fin k → Bool := fun i => decide (0 < B₂.diag i)
  let Q₂ : Fin k → Bool := fun i => !(P₂ i)
  have hCompl : countPred P₂ + countPred Q₂ = k := countPred_compl P₂
  cases Nat.decLe (countPred P₁) (countPred P₂) with
  | isTrue hLe => exact hLe
  | isFalse hNotLe =>
      have hGt : k < countPred P₁ + countPred Q₂ := by omega0
      let M : Fin k → Fin (countPred P₁ + countPred Q₂) → Int := fun i c =>
        if hLeft : c.val < countPred P₁ then
          B₁.cols (predIndex P₁ ⟨c.val, hLeft⟩) i
        else
          -B₂.cols (predIndex Q₂ ⟨c.val - countPred P₁, by have hc := c.isLt; omega0⟩) i
      rcases exists_nontrivial_kernel_of_lt M hGt with ⟨w, ⟨c0, hc0⟩, hKer⟩
      let α : Fin (countPred P₁) → Int :=
        fun a => w ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩
      let β : Fin (countPred Q₂) → Int :=
        fun b => w ⟨countPred P₁ + b.val, Nat.add_lt_add_left b.isLt _⟩
      let x₁ : Fin k → Int := embedPred P₁ α
      let x₂ : Fin k → Int := embedPred Q₂ β
      have hVecEq : ∀ i : Fin k, colVec B₁.cols x₁ i = colVec B₂.cols x₂ i := by
        intro i
        have hRow := hKer i
        rw [sumFinInt_split] at hRow
        have hPart1 : sumFinInt (fun a : Fin (countPred P₁) =>
            M i ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ * α a) =
            colVec B₁.cols x₁ i := by
          unfold colVec
          rw [sumFinInt_embedPred P₁ (fun j => B₁.cols j i) α]
          refine sumFinInt_congr (fun a => ?_)
          change (if hLeft : a.val < countPred P₁ then
              B₁.cols (predIndex P₁ ⟨a.val, hLeft⟩) i else _) * α a =
            B₁.cols (predIndex P₁ a) i * α a
          rw [dite_eq_left a.isLt]
        have hPart2 : sumFinInt (fun b : Fin (countPred Q₂) =>
            M i ⟨countPred P₁ + b.val, Nat.add_lt_add_left b.isLt _⟩ * β b) =
            -colVec B₂.cols x₂ i := by
          unfold colVec
          rw [sumFinInt_embedPred Q₂ (fun j => B₂.cols j i) β, ← sumFinInt_neg]
          refine sumFinInt_congr (fun b => ?_)
          have hNotLt : ¬(countPred P₁ + b.val < countPred P₁) := by omega0
          change (if hLeft : countPred P₁ + b.val < countPred P₁ then _
            else -B₂.cols (predIndex Q₂ ⟨countPred P₁ + b.val - countPred P₁, _⟩) i) * β b =
            -(B₂.cols (predIndex Q₂ b) i * β b)
          rw [dite_eq_right hNotLt, Arithmetic.neg_mul]
          have hSub : (⟨countPred P₁ + b.val - countPred P₁, by have hb := b.isLt; omega0⟩ :
              Fin (countPred Q₂)) = b :=
            Fin.ext (show countPred P₁ + b.val - countPred P₁ = b.val by omega0)
          rw [hSub]
        rw [hPart1, hPart2] at hRow
        omega0
      have hx1Nz : ∃ j : Fin k, x₁ j ≠ 0 := by
        cases hSearch : findNonzeroVecAux x₁ k (Nat.le_refl k) with
        | some j => exact ⟨j, findNonzeroVecAux_some x₁ k (Nat.le_refl k) j hSearch⟩
        | none =>
            have hx1Zero : ∀ j : Fin k, x₁ j = 0 := fun j =>
              findNonzeroVecAux_none x₁ k (Nat.le_refl k) hSearch j j.isLt
            have hαZero : ∀ a : Fin (countPred P₁), α a = 0 :=
              embedPred_injective P₁ α hx1Zero
            have hCol2Zero : ∀ i : Fin k, colVec B₂.cols x₂ i = 0 := fun i => by
              rw [← hVecEq i]
              unfold colVec
              exact (sumFinInt_congr (fun j => by
                rw [hx1Zero j, Int.mul_zero])).trans sumFinInt_zero
            have hx2Zero : ∀ j : Fin k, x₂ j = 0 := B₂.injective x₂ hCol2Zero
            have hβZero : ∀ b : Fin (countPred Q₂), β b = 0 :=
              embedPred_injective Q₂ β hx2Zero
            cases Nat.decLt c0.val (countPred P₁) with
            | isTrue hL =>
                have hw0 : w c0 = α ⟨c0.val, hL⟩ := rfl
                exact False.elim (hc0 (hw0.trans (hαZero ⟨c0.val, hL⟩)))
            | isFalse hGe =>
                have hw0 : w c0 = β ⟨c0.val - countPred P₁, by have hc := c0.isLt; omega0⟩ :=
                  congrArg w (Fin.ext (show c0.val = countPred P₁ + (c0.val - countPred P₁) by omega0))
                exact False.elim (hc0 (hw0.trans (hβZero ⟨c0.val - countPred P₁, by
                  have hc := c0.isLt; omega0⟩)))
      have hQuadEq : quadForm A (colVec B₁.cols x₁) = quadForm A (colVec B₂.cols x₂) := by
        unfold quadForm
        refine sumFinInt_congr (fun i => sumFinInt_congr (fun j => ?_))
        rw [hVecEq i, hVecEq j]
      have hPosQuad : 0 < quadForm A (colVec B₁.cols x₁) := by
        rw [B₁.diagEq x₁]
        have hTermNonneg : ∀ j : Fin k, 0 ≤ B₁.diag j * (x₁ j * x₁ j) := fun j => by
          cases hP : P₁ j with
          | true =>
              have hDPos : 0 < B₁.diag j := of_decide_eq_true hP
              exact int_mul_nonneg_nonneg (by omega0) (int_sq_nonneg (x₁ j))
          | false =>
              have hx0 : x₁ j = 0 := embedPred_false P₁ α j hP
              rw [hx0, Int.mul_zero, Int.mul_zero]; omega0
        rcases hx1Nz with ⟨j0, hj0⟩
        have hP0 : P₁ j0 = true := by
          cases hP : P₁ j0 with
          | true => rfl
          | false => exact False.elim (hj0 (embedPred_false P₁ α j0 hP))
        have hDPos0 : 0 < B₁.diag j0 := of_decide_eq_true hP0
        exact sumFinInt_pos_of_exists hTermNonneg ⟨j0, int_mul_pos_pos hDPos0 (int_sq_pos hj0)⟩
      have hNonposQuad : quadForm A (colVec B₂.cols x₂) ≤ 0 := by
        rw [B₂.diagEq x₂]
        refine sumFinInt_nonpos (fun j => ?_)
        cases hQ : Q₂ j with
        | true =>
            have hP2False : P₂ j = false := by
              change !(P₂ j) = true at hQ
              cases hP : P₂ j with
              | false => rfl
              | true => rw [hP] at hQ; cases hQ
            have hDLe : B₂.diag j ≤ 0 := by
              have hNotPos : ¬(0 < B₂.diag j) := of_decide_eq_false hP2False
              omega0
            exact int_mul_nonpos_nonneg hDLe (int_sq_nonneg (x₂ j))
        | false =>
            have hx0 : x₂ j = 0 := embedPred_false Q₂ β j hQ
            rw [hx0, Int.mul_zero, Int.mul_zero]; omega0
      exact False.elim (by omega0)

private theorem quadForm_neg {k : Nat} (A : IntMat k) (v : Fin k → Int) :
    quadForm A.neg v = -quadForm A v := by
  unfold quadForm
  rw [← sumFinInt_neg]
  refine sumFinInt_congr (fun i => ?_)
  rw [← sumFinInt_neg]
  refine sumFinInt_congr (fun j => ?_)
  rw [IntMat.get_neg, Arithmetic.mul_neg, Arithmetic.neg_mul]

private theorem countPred_neg_diag : ∀ {k : Nat} (d : Fin k → Int),
    countPred (fun i => decide (0 < -d i)) = countPred (fun i => decide (d i < 0))
  | 0, _ => rfl
  | m + 1, d => by
      change (if decide (0 < -d ⟨0, Nat.zero_lt_succ m⟩) = true then 1 else 0) +
          countPred (fun i => decide (0 < -d i.succ)) =
        (if decide (d ⟨0, Nat.zero_lt_succ m⟩ < 0) = true then 1 else 0) +
          countPred (fun i => decide (d i.succ < 0))
      rw [countPred_neg_diag (fun i => d i.succ)]
      by_cases h : d ⟨0, Nat.zero_lt_succ m⟩ < 0
      · have h1 : decide (0 < -d ⟨0, Nat.zero_lt_succ m⟩) = true := decide_eq_true (by omega0)
        have h2 : decide (d ⟨0, Nat.zero_lt_succ m⟩ < 0) = true := decide_eq_true h
        rw [h1, h2]
      · have h1 : decide (0 < -d ⟨0, Nat.zero_lt_succ m⟩) = false := decide_eq_false (by omega0)
        have h2 : decide (d ⟨0, Nat.zero_lt_succ m⟩ < 0) = false := decide_eq_false h
        rw [h1, h2]

private theorem diagBasis_inertia_eq {k : Nat} {A : IntMat k}
    (B₁ B₂ : DiagBasis A) : diagInertia B₁.diag = diagInertia B₂.diag := by
  have hPos : (diagInertia B₁.diag).pos = (diagInertia B₂.diag).pos :=
    Nat.le_antisymm (diagBasis_pos_le B₁ B₂) (diagBasis_pos_le B₂ B₁)
  let B₁Neg : DiagBasis A.neg :=
    { cols := B₁.cols
      diag := fun j => -B₁.diag j
      injective := B₁.injective
      diagEq := fun x => by
        rw [quadForm_neg, B₁.diagEq x, ← sumFinInt_neg]
        exact sumFinInt_congr (fun j => (Arithmetic.neg_mul _ _).symm) }
  let B₂Neg : DiagBasis A.neg :=
    { cols := B₂.cols
      diag := fun j => -B₂.diag j
      injective := B₂.injective
      diagEq := fun x => by
        rw [quadForm_neg, B₂.diagEq x, ← sumFinInt_neg]
        exact sumFinInt_congr (fun j => (Arithmetic.neg_mul _ _).symm) }
  have hNegPos : (diagInertia B₁Neg.diag).pos = (diagInertia B₂Neg.diag).pos :=
    Nat.le_antisymm (diagBasis_pos_le B₁Neg B₂Neg) (diagBasis_pos_le B₂Neg B₁Neg)
  have hNeg : (diagInertia B₁.diag).neg = (diagInertia B₂.diag).neg := by
    have h1 := countPred_neg_diag B₁.diag
    have h2 := countPred_neg_diag B₂.diag
    change countPred (fun i => decide (B₁.diag i < 0)) =
      countPred (fun i => decide (B₂.diag i < 0))
    rw [← h1, ← h2]
    exact hNegPos
  have hSum1 := diagInertia_sum B₁.diag
  have hSum2 := diagInertia_sum B₂.diag
  have hNull : (diagInertia B₁.diag).nullity = (diagInertia B₂.diag).nullity := by omega0
  cases hI1 : diagInertia B₁.diag
  cases hI2 : diagInertia B₂.diag
  rw [hI1, hI2] at hPos hNeg hNull
  dsimp only at hPos hNeg hNull
  rw [hPos, hNeg, hNull]

/-! ### Content divisibility and constructive lifting of `sylvesterInertia` -/

private theorem gcdList_dvd_getElem : ∀ (xs : List Int) (j : Nat) (hj : j < xs.length),
    IntMat.gcdList xs ∣ (xs[j]'hj).natAbs
  | [], _, hj => False.elim (Nat.not_lt_zero _ hj)
  | x :: rest, 0, _ => (Data.Nat.GCD.Scalar.gcd_dvd (IntMat.gcdList rest) x.natAbs).2
  | x :: rest, j + 1, hj =>
      Data.Nat.Divisibility.trans
        (Data.Nat.GCD.Scalar.gcd_dvd (IntMat.gcdList rest) x.natAbs).1
        (gcdList_dvd_getElem rest j (Nat.lt_of_succ_lt_succ hj))

private theorem gcdRows_dvd_getElem : ∀ (rs : List (List Int)) (i j : Nat)
    (hi : i < rs.length) (hj : j < (rs[i]'hi).length),
    IntMat.gcdRows rs ∣ ((rs[i]'hi)[j]'hj).natAbs
  | [], _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | row :: rest, 0, j, _, hj =>
      Data.Nat.Divisibility.trans
        (Data.Nat.GCD.Scalar.gcd_dvd (IntMat.gcdRows rest) (IntMat.gcdList row)).2
        (gcdList_dvd_getElem row j hj)
  | row :: rest, i + 1, j, hi, hj =>
      Data.Nat.Divisibility.trans
        (Data.Nat.GCD.Scalar.gcd_dvd (IntMat.gcdRows rest) (IntMat.gcdList row)).1
        (gcdRows_dvd_getElem rest i j (Nat.lt_of_succ_lt_succ hi) hj)

private theorem content_pos {k : Nat} (A : IntMat k) : 0 < A.content := by
  unfold IntMat.content
  cases decEq (IntMat.gcdRows A.rows) 0 with
  | isTrue hz => rw [ite_eq_left hz]; exact Nat.zero_lt_one
  | isFalse hne => rw [ite_eq_right hne]; omega0

private theorem content_dvd_entry {k : Nat} (A : IntMat k) (i j : Fin k) :
    A.content ∣ (A.get i j).natAbs := by
  unfold IntMat.content IntMat.get
  cases decEq (IntMat.gcdRows A.rows) 0 with
  | isTrue hz => rw [ite_eq_left hz]; exact ⟨_, (Nat.one_mul _).symm⟩
  | isFalse hne =>
      rw [ite_eq_right hne]
      exact gcdRows_dvd_getElem A.rows i.val j.val _ _

private theorem content_mul_primitive {k : Nat} (A : IntMat k) (i j : Fin k) :
    (A.content : Int) * A.primitive.get i j = A.get i j := by
  rw [IntMat.get_primitive]
  exact Kernel.mul_truncDivNat_of_dvd (content_dvd_entry A i j)

private theorem diagInertia_scale_pos : ∀ {k : Nat} (c : Int), 0 < c →
    ∀ (d : Fin k → Int), diagInertia (fun i => c * d i) = diagInertia d
  | 0, _, _, _ => rfl
  | m + 1, c, hc, d => by
      have ih := diagInertia_scale_pos c hc (fun i : Fin m => d i.succ)
      have hPosEq : decide (0 < c * d ⟨0, Nat.zero_lt_succ m⟩) =
          decide (0 < d ⟨0, Nat.zero_lt_succ m⟩) := by
        by_cases hd : 0 < d ⟨0, Nat.zero_lt_succ m⟩
        · rw [decide_eq_true (int_mul_pos_pos hc hd), decide_eq_true hd]
        · have hLe : c * d ⟨0, Nat.zero_lt_succ m⟩ ≤ 0 := by
            rw [Arithmetic.mul_comm]
            exact int_mul_nonpos_nonneg (by omega0) (by omega0)
          rw [decide_eq_false (by omega0), decide_eq_false hd]
      have hNegEq : decide (c * d ⟨0, Nat.zero_lt_succ m⟩ < 0) =
          decide (d ⟨0, Nat.zero_lt_succ m⟩ < 0) := by
        by_cases hd : d ⟨0, Nat.zero_lt_succ m⟩ < 0
        · have hNeg : 0 < c * (-d ⟨0, Nat.zero_lt_succ m⟩) := int_mul_pos_pos hc (by omega0)
          rw [Arithmetic.mul_neg] at hNeg
          rw [decide_eq_true (by omega0), decide_eq_true hd]
        · have hGe : 0 ≤ c * d ⟨0, Nat.zero_lt_succ m⟩ :=
            int_mul_nonneg_nonneg (by omega0) (by omega0)
          rw [decide_eq_false (by omega0), decide_eq_false hd]
      have hZeroEq : decide (c * d ⟨0, Nat.zero_lt_succ m⟩ = 0) =
          decide (d ⟨0, Nat.zero_lt_succ m⟩ = 0) := by
        by_cases hd : d ⟨0, Nat.zero_lt_succ m⟩ = 0
        · rw [hd, Int.mul_zero]
        · have hNe : c * d ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := Arithmetic.mul_ne_zero (by omega0) hd
          rw [decide_eq_false hNe, decide_eq_false hd]
      have hP : (diagInertia (fun i => c * d i)).pos = (diagInertia d).pos := by
        change (if decide (0 < c * d ⟨0, Nat.zero_lt_succ m⟩) = true then 1 else 0) +
            (diagInertia (fun i => c * d i.succ)).pos =
          (if decide (0 < d ⟨0, Nat.zero_lt_succ m⟩) = true then 1 else 0) +
            (diagInertia (fun i => d i.succ)).pos
        rw [hPosEq, ih]
      have hN : (diagInertia (fun i => c * d i)).neg = (diagInertia d).neg := by
        change (if decide (c * d ⟨0, Nat.zero_lt_succ m⟩ < 0) = true then 1 else 0) +
            (diagInertia (fun i => c * d i.succ)).neg =
          (if decide (d ⟨0, Nat.zero_lt_succ m⟩ < 0) = true then 1 else 0) +
            (diagInertia (fun i => d i.succ)).neg
        rw [hNegEq, ih]
      have hZ : (diagInertia (fun i => c * d i)).nullity = (diagInertia d).nullity := by
        change (if decide (c * d ⟨0, Nat.zero_lt_succ m⟩ = 0) = true then 1 else 0) +
            (diagInertia (fun i => c * d i.succ)).nullity =
          (if decide (d ⟨0, Nat.zero_lt_succ m⟩ = 0) = true then 1 else 0) +
            (diagInertia (fun i => d i.succ)).nullity
        rw [hZeroEq, ih]
      cases h1 : diagInertia (fun i => c * d i)
      cases h2 : diagInertia d
      rw [h1, h2] at hP hN hZ
      dsimp only at hP hN hZ
      rw [hP, hN, hZ]

private theorem diagInertia_cons {m : Nat} (a : Int) (d : Fin m → Int) (hNe : a ≠ 0) :
    diagInertia (finCons a d) =
      if 0 < a then
        ⟨(diagInertia d).pos + 1, (diagInertia d).neg, (diagInertia d).nullity⟩
      else
        ⟨(diagInertia d).pos, (diagInertia d).neg + 1, (diagInertia d).nullity⟩ := by
  by_cases hPos : 0 < a
  · rw [ite_eq_left hPos]
    have h1 : decide (0 < a) = true := decide_eq_true hPos
    have h2 : decide (a < 0) = false := decide_eq_false (by omega0)
    have h3 : decide (a = 0) = false := decide_eq_false hNe
    change Inertia.mk
      ((if decide (0 < a) = true then 1 else 0) + (diagInertia d).pos)
      ((if decide (a < 0) = true then 1 else 0) + (diagInertia d).neg)
      ((if decide (a = 0) = true then 1 else 0) + (diagInertia d).nullity) = _
    rw [h1, h2, h3]
    change Inertia.mk (1 + (diagInertia d).pos) (0 + (diagInertia d).neg)
      (0 + (diagInertia d).nullity) = _
    rw [Nat.zero_add, Nat.zero_add, Nat.add_comm 1]
  · rw [ite_eq_right hPos]
    have hNeg : a < 0 := by omega0
    have h1 : decide (0 < a) = false := decide_eq_false hPos
    have h2 : decide (a < 0) = true := decide_eq_true hNeg
    have h3 : decide (a = 0) = false := decide_eq_false hNe
    change Inertia.mk
      ((if decide (0 < a) = true then 1 else 0) + (diagInertia d).pos)
      ((if decide (a < 0) = true then 1 else 0) + (diagInertia d).neg)
      ((if decide (a = 0) = true then 1 else 0) + (diagInertia d).nullity) = _
    rw [h1, h2, h3]
    change Inertia.mk (0 + (diagInertia d).pos) (1 + (diagInertia d).neg)
      (0 + (diagInertia d).nullity) = _
    rw [Nat.zero_add, Nat.zero_add, Nat.add_comm 1]

private theorem cube_sign_pos {d : Int} (hPos : 0 < d) : 0 < d * d * d :=
  int_mul_pos_pos (int_mul_pos_pos hPos hPos) hPos

private theorem cube_sign_neg {d : Int} (hNeg : d < 0) : d * d * d < 0 := by
  have hSq : 0 < d * d := int_sq_pos (by omega0)
  have hPos : 0 < (d * d) * (-d) := int_mul_pos_pos hSq (by omega0)
  rw [Arithmetic.mul_neg] at hPos
  omega0

private theorem quadForm_schur_identity {m : Nat} (B : IntMat (m + 1)) (hSym : IsSymmetric B)
    (hNe : B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0)
    (x0 : Int) (y : Fin m → Int) :
    let d0 := B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
    let v0 : Fin m → Int := fun i => B.get i.succ ⟨0, Nat.zero_lt_succ m⟩
    let absD : Int := (d0.natAbs : Int)
    let sgnD : Int := if 0 < d0 then 1 else -1
    let raw : IntMat m := IntMat.ofFn (fun i j =>
      absD * B.get i.succ j.succ -
        sgnD * (B.get i.succ ⟨0, Nat.zero_lt_succ m⟩ * B.get ⟨0, Nat.zero_lt_succ m⟩ j.succ))
    let w : Fin (m + 1) → Int := finCons (d0 * x0 - sumFinInt (fun r => v0 r * y r)) (fun i => d0 * y i)
    quadForm B w =
      (d0 * d0 * d0) * (x0 * x0) + (absD * (raw.content : Int)) * quadForm B.schurElim y := by
  intro d0 v0 absD sgnD raw w
  let S := sumFinInt (fun r : Fin m => v0 r * y r)
  have hw0 : w ⟨0, Nat.zero_lt_succ m⟩ = d0 * x0 - S := rfl
  have hSgnAbs : sgnD * absD = d0 := by
    change (if 0 < d0 then (1 : Int) else -1) * (d0.natAbs : Int) = d0
    cases hD : d0 with
    | ofNat n =>
        cases n with
        | zero => exact False.elim (hNe hD)
        | succ k =>
            have hPos : (0 : Int) < Int.ofNat (k + 1) := by
              change (0 : Int) < ((k + 1 : Nat) : Int); omega0
            rw [ite_eq_left hPos, Int.one_mul]; rfl
    | negSucc k =>
        have hNotPos : ¬(0 < Int.negSucc k) := by omega0
        rw [ite_eq_right hNotPos, Arithmetic.neg_mul, Int.one_mul]
        rfl
  have hAbsSq : absD * absD = d0 * d0 := by
    change (d0.natAbs : Int) * (d0.natAbs : Int) = d0 * d0
    cases d0 <;> rfl
  have hRawScaled : ∀ i j : Fin m,
      (absD * (raw.content : Int)) * B.schurElim.get i j =
        (d0 * d0) * B.get i.succ j.succ - d0 * (v0 i * v0 j) := by
    intro i j
    have hSchur : B.schurElim.get i j = raw.primitive.get i j := by
      unfold IntMat.schurElim; rw [IntMat.schurRaw_eq_ofFn]
    rw [hSchur, Arithmetic.mul_assoc, content_mul_primitive raw i j]
    change absD * (IntMat.ofFn (fun r c =>
      absD * B.get r.succ c.succ -
        sgnD * (B.get r.succ ⟨0, Nat.zero_lt_succ m⟩ * B.get ⟨0, Nat.zero_lt_succ m⟩ c.succ))).get i j = _
    rw [IntMat.get_ofFn, Arithmetic.mul_sub, ← Arithmetic.mul_assoc, hAbsSq, ← Arithmetic.mul_assoc,
        Arithmetic.mul_comm absD sgnD, hSgnAbs, hSym ⟨0, Nat.zero_lt_succ m⟩ j.succ]
  have hExp : quadForm B w =
      w ⟨0, Nat.zero_lt_succ m⟩ * d0 * w ⟨0, Nat.zero_lt_succ m⟩ +
      sumFinInt (fun j : Fin m => w ⟨0, Nat.zero_lt_succ m⟩ * v0 j * (d0 * y j)) +
      (sumFinInt (fun i : Fin m => (d0 * y i) * v0 i * w ⟨0, Nat.zero_lt_succ m⟩) +
       sumFinInt (fun i : Fin m =>
         sumFinInt (fun j : Fin m => (d0 * y i) * B.get i.succ j.succ * (d0 * y j)))) := by
    unfold quadForm
    change (w ⟨0, Nat.zero_lt_succ m⟩ * d0 * w ⟨0, Nat.zero_lt_succ m⟩ +
        sumFinInt (fun j : Fin m =>
          w ⟨0, Nat.zero_lt_succ m⟩ * B.get ⟨0, Nat.zero_lt_succ m⟩ j.succ * (d0 * y j))) +
      sumFinInt (fun i : Fin m =>
        (d0 * y i) * v0 i * w ⟨0, Nat.zero_lt_succ m⟩ +
        sumFinInt (fun j : Fin m => (d0 * y i) * B.get i.succ j.succ * (d0 * y j))) = _
    rw [sumFinInt_add]
    have hTop : sumFinInt (fun j : Fin m =>
        w ⟨0, Nat.zero_lt_succ m⟩ * B.get ⟨0, Nat.zero_lt_succ m⟩ j.succ * (d0 * y j)) =
        sumFinInt (fun j : Fin m => w ⟨0, Nat.zero_lt_succ m⟩ * v0 j * (d0 * y j)) :=
      sumFinInt_congr (fun j => by rw [hSym ⟨0, Nat.zero_lt_succ m⟩ j.succ])
    rw [hTop]
  have hCross1 : sumFinInt (fun j : Fin m => w ⟨0, Nat.zero_lt_succ m⟩ * v0 j * (d0 * y j)) =
      w ⟨0, Nat.zero_lt_succ m⟩ * d0 * S := by
    rw [← sumFinInt_mul_left]
    refine sumFinInt_congr (fun j => ?_)
    rw [Arithmetic.mul_assoc, Arithmetic.mul_assoc, Arithmetic.mul_comm (v0 j) (d0 * y j),
        Arithmetic.mul_assoc, Arithmetic.mul_comm (y j) (v0 j)]
  have hCross2 : sumFinInt (fun i : Fin m => (d0 * y i) * v0 i * w ⟨0, Nat.zero_lt_succ m⟩) =
      w ⟨0, Nat.zero_lt_succ m⟩ * d0 * S := by
    rw [← sumFinInt_mul_left]
    refine sumFinInt_congr (fun i => ?_)
    rw [Arithmetic.mul_comm ((d0 * y i) * v0 i) (w ⟨0, Nat.zero_lt_succ m⟩),
        Arithmetic.mul_assoc, Arithmetic.mul_assoc, Arithmetic.mul_comm (y i) (v0 i)]
  have hQuadHead :
      w ⟨0, Nat.zero_lt_succ m⟩ * d0 * w ⟨0, Nat.zero_lt_succ m⟩ +
      w ⟨0, Nat.zero_lt_succ m⟩ * d0 * S +
      w ⟨0, Nat.zero_lt_succ m⟩ * d0 * S =
      (d0 * d0 * d0) * (x0 * x0) - d0 * (S * S) := by
    rw [hw0]
    have hA : (d0 * x0 - S) * d0 = d0 * d0 * x0 - d0 * S := by
      rw [Arithmetic.sub_mul, Arithmetic.mul_comm (d0 * x0) d0, Arithmetic.mul_assoc,
          Arithmetic.mul_comm S d0]
    rw [hA]
    have hB : (d0 * d0 * x0 - d0 * S) * (d0 * x0 - S) =
        (d0 * d0 * d0) * (x0 * x0) - (d0 * d0 * x0) * S - (d0 * S) * (d0 * x0) + (d0 * S) * S := by
      rw [Arithmetic.mul_sub, Arithmetic.sub_mul, Arithmetic.sub_mul]
      have h1 : (d0 * d0 * x0) * (d0 * x0) = (d0 * d0 * d0) * (x0 * x0) := by
        rw [Arithmetic.mul_assoc (d0 * d0) x0 (d0 * x0), ← Arithmetic.mul_assoc x0 d0 x0,
            Arithmetic.mul_comm x0 d0, Arithmetic.mul_assoc d0 x0 x0, ← Arithmetic.mul_assoc]
      rw [h1]; omega0
    have hC : (d0 * d0 * x0 - d0 * S) * S = (d0 * d0 * x0) * S - (d0 * S) * S :=
      Arithmetic.sub_mul _ _ _
    have hD : (d0 * S) * (d0 * x0) = (d0 * d0 * x0) * S := by
      rw [Arithmetic.mul_assoc d0 S (d0 * x0), Arithmetic.mul_comm S (d0 * x0),
          ← Arithmetic.mul_assoc d0 (d0 * x0) S, ← Arithmetic.mul_assoc d0 d0 x0]
    have hE : (d0 * S) * S = d0 * (S * S) := Arithmetic.mul_assoc d0 S S
    rw [hB, hC, hD, hE]
    omega0
  have hQuadTail :
      sumFinInt (fun i : Fin m =>
        sumFinInt (fun j : Fin m => (d0 * y i) * B.get i.succ j.succ * (d0 * y j))) -
      d0 * (S * S) =
      (absD * (raw.content : Int)) * quadForm B.schurElim y := by
    have hSS : d0 * (S * S) =
        sumFinInt (fun i : Fin m =>
          sumFinInt (fun j : Fin m => y i * (d0 * (v0 i * v0 j)) * y j)) := by
      have hInner : ∀ i : Fin m,
          sumFinInt (fun j : Fin m => y i * (d0 * (v0 i * v0 j)) * y j) =
          d0 * ((v0 i * y i) * S) := fun i => by
        rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
        refine sumFinInt_congr (fun j => ?_)
        rw [Arithmetic.mul_comm (y i) (d0 * (v0 i * v0 j)),
            Arithmetic.mul_assoc d0 (v0 i * v0 j) (y i),
            Arithmetic.mul_assoc d0 ((v0 i * v0 j) * y i) (y j),
            Arithmetic.mul_assoc (v0 i) (v0 j) (y i),
            Arithmetic.mul_comm (v0 j) (y i),
            ← Arithmetic.mul_assoc (v0 i) (y i) (v0 j),
            Arithmetic.mul_assoc (v0 i * y i) (v0 j) (y j)]
      rw [sumFinInt_congr hInner, sumFinInt_mul_left, sumFinInt_mul_right]
    have hBPart : sumFinInt (fun i : Fin m =>
        sumFinInt (fun j : Fin m => (d0 * y i) * B.get i.succ j.succ * (d0 * y j))) =
        sumFinInt (fun i : Fin m =>
          sumFinInt (fun j : Fin m => y i * ((d0 * d0) * B.get i.succ j.succ) * y j)) :=
      sumFinInt_congr (fun i => sumFinInt_congr (fun j => by
        rw [Arithmetic.mul_assoc (d0 * y i) (B.get i.succ j.succ) (d0 * y j),
            ← Arithmetic.mul_assoc (B.get i.succ j.succ) d0 (y j),
            Arithmetic.mul_comm (B.get i.succ j.succ) d0,
            Arithmetic.mul_assoc d0 (B.get i.succ j.succ) (y j),
            ← Arithmetic.mul_assoc (d0 * y i) d0 (B.get i.succ j.succ * y j),
            Arithmetic.mul_assoc d0 (y i) d0, Arithmetic.mul_comm (y i) d0,
            ← Arithmetic.mul_assoc d0 d0 (y i),
            Arithmetic.mul_comm (d0 * d0) (y i),
            Arithmetic.mul_assoc (y i) (d0 * d0) (B.get i.succ j.succ * y j),
            ← Arithmetic.mul_assoc (d0 * d0) (B.get i.succ j.succ) (y j),
            ← Arithmetic.mul_assoc (y i) ((d0 * d0) * B.get i.succ j.succ) (y j)]))
    rw [hBPart, hSS, ← sumFinInt_sub]
    unfold quadForm
    rw [← sumFinInt_mul_left]
    refine sumFinInt_congr (fun i => ?_)
    rw [← sumFinInt_sub, ← sumFinInt_mul_left]
    refine sumFinInt_congr (fun j => ?_)
    rw [← Arithmetic.sub_mul, ← Arithmetic.mul_sub, ← hRawScaled i j]
    rw [← Arithmetic.mul_assoc (y i) (absD * (raw.content : Int)) (B.schurElim.get i j),
        Arithmetic.mul_comm (y i) (absD * (raw.content : Int)),
        Arithmetic.mul_assoc (absD * (raw.content : Int)) (y i) (B.schurElim.get i j),
        Arithmetic.mul_assoc (absD * (raw.content : Int)) (y i * B.schurElim.get i j) (y j)]
  rw [hExp, hCross1, hCross2]
  omega0

private def liftSchurBasis {m : Nat} (B : IntMat (m + 1)) (hSym : IsSymmetric B)
    (hNe : B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0)
    (rest : DiagBasis B.schurElim) :
    DiagBasis B :=
  let d0 := B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
  let v0 : Fin m → Int := fun i => B.get i.succ ⟨0, Nat.zero_lt_succ m⟩
  let absD : Int := (d0.natAbs : Int)
  let sgnD : Int := if 0 < d0 then 1 else -1
  let raw : IntMat m := IntMat.ofFn (fun i j =>
    absD * B.get i.succ j.succ -
      sgnD * (B.get i.succ ⟨0, Nat.zero_lt_succ m⟩ * B.get ⟨0, Nat.zero_lt_succ m⟩ j.succ))
  let scale : Int := absD * (raw.content : Int)
  let cols : Fin (m + 1) → Fin (m + 1) → Int :=
    finCons (finCons d0 (fun _ => 0))
      (fun j => finCons (-sumFinInt (fun r => v0 r * rest.cols j r)) (fun i => d0 * rest.cols j i))
  have hCol0 : ∀ x : Fin (m + 1) → Int,
      colVec cols x ⟨0, Nat.zero_lt_succ m⟩ =
        d0 * x ⟨0, Nat.zero_lt_succ m⟩ -
          sumFinInt (fun r : Fin m => v0 r * colVec rest.cols (fun j => x j.succ) r) := by
    intro x
    unfold colVec
    change d0 * x ⟨0, Nat.zero_lt_succ m⟩ +
        sumFinInt (fun j : Fin m =>
          (-sumFinInt (fun r : Fin m => v0 r * rest.cols j r)) * x j.succ) =
      d0 * x ⟨0, Nat.zero_lt_succ m⟩ -
        sumFinInt (fun r : Fin m =>
          v0 r * sumFinInt (fun j : Fin m => rest.cols j r * x j.succ))
    have hSwap :
        sumFinInt (fun j : Fin m =>
          (-sumFinInt (fun r : Fin m => v0 r * rest.cols j r)) * x j.succ) =
        -sumFinInt (fun r : Fin m =>
          v0 r * sumFinInt (fun j : Fin m => rest.cols j r * x j.succ)) := by
      have h1 : sumFinInt (fun j : Fin m =>
          (-sumFinInt (fun r : Fin m => v0 r * rest.cols j r)) * x j.succ) =
          -sumFinInt (fun j : Fin m =>
            sumFinInt (fun r : Fin m => (v0 r * rest.cols j r) * x j.succ)) := by
        rw [← sumFinInt_neg]
        refine sumFinInt_congr (fun j => ?_)
        rw [Arithmetic.neg_mul, ← sumFinInt_mul_right]
      rw [h1, sumFinInt_swap]
      refine congrArg Neg.neg (sumFinInt_congr (fun r => ?_))
      rw [← sumFinInt_mul_left]
      exact sumFinInt_congr (fun j => Arithmetic.mul_assoc (v0 r) (rest.cols j r) (x j.succ))
    rw [hSwap]; rfl
  have hColSucc : ∀ (x : Fin (m + 1) → Int) (i : Fin m),
      colVec cols x i.succ = d0 * colVec rest.cols (fun j => x j.succ) i := by
    intro x i
    unfold colVec
    change 0 * x ⟨0, Nat.zero_lt_succ m⟩ +
        sumFinInt (fun j : Fin m => (d0 * rest.cols j i) * x j.succ) =
      d0 * sumFinInt (fun j : Fin m => rest.cols j i * x j.succ)
    rw [Arithmetic.zero_mul, Arithmetic.zero_add, ← sumFinInt_mul_left]
    exact sumFinInt_congr (fun j => Arithmetic.mul_assoc d0 (rest.cols j i) (x j.succ))
  { cols := cols
    diag := finCons (d0 * d0 * d0) (fun j => scale * rest.diag j)
    injective := fun x hZero => by
      have hRestZero : ∀ i : Fin m, colVec rest.cols (fun j => x j.succ) i = 0 := fun i => by
        have hi := hZero i.succ
        rw [hColSucc x i] at hi
        match Arithmetic.eq_zero_of_mul_eq_zero hi with
        | Or.inl h0 => exact False.elim (hNe h0)
        | Or.inr h0 => exact h0
      have hTailZero : ∀ j : Fin m, x j.succ = 0 := rest.injective (fun j => x j.succ) hRestZero
      have h0 := hZero ⟨0, Nat.zero_lt_succ m⟩
      rw [hCol0 x] at h0
      have hSZero : sumFinInt (fun r : Fin m => v0 r * colVec rest.cols (fun j => x j.succ) r) = 0 :=
        (sumFinInt_congr (fun r => by rw [hRestZero r, Int.mul_zero])).trans sumFinInt_zero
      rw [hSZero, Arithmetic.sub_zero] at h0
      have hx0 : x ⟨0, Nat.zero_lt_succ m⟩ = 0 :=
        match Arithmetic.eq_zero_of_mul_eq_zero h0 with
        | Or.inl h => False.elim (hNe h)
        | Or.inr h => h
      intro j
      rcases j with ⟨jv, hjv⟩
      cases jv with
      | zero => exact hx0
      | succ j' => exact hTailZero ⟨j', Nat.lt_of_succ_lt_succ hjv⟩
    diagEq := fun x => by
      let y := colVec rest.cols (fun j => x j.succ)
      have hVecEq : ∀ i : Fin (m + 1), colVec cols x i =
          finCons (d0 * x ⟨0, Nat.zero_lt_succ m⟩ - sumFinInt (fun r => v0 r * y r))
            (fun r => d0 * y r) i := fun i => by
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero => exact hCol0 x
        | succ i' => exact hColSucc x ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
      have hQuadEq : quadForm B (colVec cols x) =
          quadForm B (finCons (d0 * x ⟨0, Nat.zero_lt_succ m⟩ - sumFinInt (fun r => v0 r * y r))
            (fun r => d0 * y r)) := by
        unfold quadForm
        exact sumFinInt_congr (fun i => sumFinInt_congr (fun j => by rw [hVecEq i, hVecEq j]))
      rw [hQuadEq, quadForm_schur_identity B hSym hNe (x ⟨0, Nat.zero_lt_succ m⟩) y,
          rest.diagEq (fun j => x j.succ), ← sumFinInt_mul_left]
      change (d0 * d0 * d0) * (x ⟨0, Nat.zero_lt_succ m⟩ * x ⟨0, Nat.zero_lt_succ m⟩) +
          sumFinInt (fun j : Fin m => scale * (rest.diag j * (x j.succ * x j.succ))) =
        (d0 * d0 * d0) * (x ⟨0, Nat.zero_lt_succ m⟩ * x ⟨0, Nat.zero_lt_succ m⟩) +
          sumFinInt (fun j : Fin m => (scale * rest.diag j) * (x j.succ * x j.succ))
      exact congrArg (_ + ·) (sumFinInt_congr (fun j => (Arithmetic.mul_assoc _ _ _).symm)) }

private theorem int_ofNat_pos_of_nat_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by
  omega0

private theorem int_lt_zero_of_ne_of_not_pos {a : Int} (hNe : a ≠ 0) (hNotPos : ¬(0 < a)) :
    a < 0 := by
  omega0

private theorem int_not_pos_of_lt_zero {a : Int} (hNeg : a < 0) : ¬(0 < a) := by
  omega0

private theorem liftSchurBasis_inertia {m : Nat} (B : IntMat (m + 1)) (hSym : IsSymmetric B)
    (hNe : B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0)
    (rest : DiagBasis B.schurElim) :
    let d0 := B.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
    let I := diagInertia rest.diag
    diagInertia (liftSchurBasis B hSym hNe rest).diag =
      if 0 < d0 then ⟨I.pos + 1, I.neg, I.nullity⟩ else ⟨I.pos, I.neg + 1, I.nullity⟩ := by
  intro d0 I
  let absD : Int := (d0.natAbs : Int)
  let sgnD : Int := if 0 < d0 then 1 else -1
  let raw : IntMat m := IntMat.ofFn (fun i j =>
    absD * B.get i.succ j.succ -
      sgnD * (B.get i.succ ⟨0, Nat.zero_lt_succ m⟩ * B.get ⟨0, Nat.zero_lt_succ m⟩ j.succ))
  have hAbsPos : (0 : Int) < absD :=
    int_ofNat_pos_of_nat_pos (Arithmetic.natAbs_pos_of_ne_zero hNe)
  have hContPos : (0 : Int) < (raw.content : Int) :=
    int_ofNat_pos_of_nat_pos (content_pos raw)
  have hScalePos : 0 < absD * (raw.content : Int) := int_mul_pos_pos hAbsPos hContPos
  have hCubeNe : d0 * d0 * d0 ≠ 0 := Arithmetic.mul_ne_zero (Arithmetic.mul_ne_zero hNe hNe) hNe
  change diagInertia (finCons (d0 * d0 * d0) (fun j => (absD * (raw.content : Int)) * rest.diag j)) = _
  rw [diagInertia_cons (d0 * d0 * d0) _ hCubeNe,
      diagInertia_scale_pos (absD * (raw.content : Int)) hScalePos rest.diag]
  by_cases hPos : 0 < d0
  · rw [ite_eq_left (cube_sign_pos hPos), ite_eq_left hPos]
  · have hNeg : d0 < 0 := int_lt_zero_of_ne_of_not_pos hNe hPos
    have hCubeNotPos : ¬(0 < d0 * d0 * d0) := int_not_pos_of_lt_zero (cube_sign_neg hNeg)
    rw [ite_eq_right hCubeNotPos, ite_eq_right hPos]

private def liftSwap0Basis {m : Nat} (p : Fin (m + 1)) (A : IntMat (m + 1))
    (B : DiagBasis (A.swap0 p)) : DiagBasis A where
  cols := fun j i => B.cols j (swapIdx p i)
  diag := B.diag
  injective := fun x hZero => B.injective x (fun i => by
    have h := hZero (swapIdx p i)
    unfold colVec at h ⊢
    have hEq : sumFinInt (fun j => B.cols j (swapIdx p (swapIdx p i)) * x j) =
        sumFinInt (fun j => B.cols j i * x j) :=
      sumFinInt_congr (fun j => by rw [swapIdx_invol])
    exact hEq.symm.trans h)
  diagEq := fun x => by
    have hSwap : quadForm A (colVec (fun j i => B.cols j (swapIdx p i)) x) =
        quadForm (A.swap0 p) (colVec B.cols x) := by
      unfold quadForm
      rw [← sumFinInt_swapIdx p]
      refine sumFinInt_congr (fun i => ?_)
      rw [← sumFinInt_swapIdx p]
      refine sumFinInt_congr (fun j => ?_)
      have hGet : (A.swap0 p).get i j = A.get (swapIdx p i) (swapIdx p j) := by
        rw [IntMat.get_swap0]; rfl
      rw [hGet]
      have hVi : colVec (fun c r => B.cols c (swapIdx p r)) x (swapIdx p i) = colVec B.cols x i :=
        sumFinInt_congr (fun c => by dsimp only; rw [swapIdx_invol])
      have hVj : colVec (fun c r => B.cols c (swapIdx p r)) x (swapIdx p j) = colVec B.cols x j :=
        sumFinInt_congr (fun c => by dsimp only; rw [swapIdx_invol])
      rw [hVi, hVj]
    rw [hSwap, B.diagEq x]

private theorem quadForm_addBasis {k : Nat} (p q : Fin k) (A : IntMat k) (v : Fin k → Int) :
    quadForm (A.addBasis p q) v =
      quadForm A (fun i => v i + (if i.val = q.val then v p else 0)) := by
  let e : Fin k → Int := fun i => if i.val = q.val then v p else 0
  have hRhs : quadForm A (fun i => v i + e i) =
      quadForm A v +
      sumFinInt (fun j => v p * A.get q j * v j) +
      sumFinInt (fun i => v i * A.get i q * v p) +
      v p * A.get q q * v p := by
    unfold quadForm
    have hInner : ∀ i : Fin k,
        sumFinInt (fun j : Fin k => (v i + e i) * A.get i j * (v j + e j)) =
        (sumFinInt (fun j : Fin k => v i * A.get i j * v j) + v i * A.get i q * v p) +
        (sumFinInt (fun j : Fin k => e i * A.get i j * v j) + e i * A.get i q * v p) := by
      intro i
      have hSplit : ∀ j : Fin k,
          (v i + e i) * A.get i j * (v j + e j) =
          (v i * A.get i j * v j + v i * A.get i j * e j) +
          (e i * A.get i j * v j + e i * A.get i j * e j) := fun j => by
        rw [Arithmetic.add_mul (v i) (e i), Arithmetic.add_mul,
            Arithmetic.mul_add (v i * A.get i j), Arithmetic.mul_add (e i * A.get i j)]
      rw [sumFinInt_congr hSplit, sumFinInt_add, sumFinInt_add, sumFinInt_add]
      have hE1 : sumFinInt (fun j : Fin k => v i * A.get i j * e j) = v i * A.get i q * v p := by
        have hSingle : sumFinInt (fun j : Fin k => v i * A.get i j * e j) =
            sumFinInt (fun j : Fin k => if j.val = q.val then v i * A.get i q * v p else 0) :=
          sumFinInt_congr (fun j => by
            change v i * A.get i j * (if j.val = q.val then v p else 0) = _
            cases decEq j.val q.val with
            | isTrue hEq =>
                have hFin : j = q := Fin.ext hEq
                rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
            | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Int.mul_zero])
        rw [hSingle, sumFinInt_single]
      have hE2 : sumFinInt (fun j : Fin k => e i * A.get i j * e j) = e i * A.get i q * v p := by
        have hSingle : sumFinInt (fun j : Fin k => e i * A.get i j * e j) =
            sumFinInt (fun j : Fin k => if j.val = q.val then e i * A.get i q * v p else 0) :=
          sumFinInt_congr (fun j => by
            change e i * A.get i j * (if j.val = q.val then v p else 0) = _
            cases decEq j.val q.val with
            | isTrue hEq =>
                have hFin : j = q := Fin.ext hEq
                rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
            | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Int.mul_zero])
        rw [hSingle, sumFinInt_single]
      rw [hE1, hE2]
    rw [sumFinInt_congr hInner, sumFinInt_add, sumFinInt_add, sumFinInt_add]
    have hS1 : sumFinInt (fun i : Fin k => sumFinInt (fun j : Fin k => e i * A.get i j * v j)) =
        sumFinInt (fun j : Fin k => v p * A.get q j * v j) := by
      rw [sumFinInt_swap]
      refine sumFinInt_congr (fun j => ?_)
      have hSingle : sumFinInt (fun i : Fin k => e i * A.get i j * v j) =
          sumFinInt (fun i : Fin k => if i.val = q.val then v p * A.get q j * v j else 0) :=
        sumFinInt_congr (fun i => by
          change (if i.val = q.val then v p else 0) * A.get i j * v j = _
          cases decEq i.val q.val with
          | isTrue hEq =>
              have hFin : i = q := Fin.ext hEq
              rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
          | isFalse hNe =>
              rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul, Arithmetic.zero_mul])
      rw [hSingle, sumFinInt_single]
    have hS2 : sumFinInt (fun i : Fin k => e i * A.get i q * v p) = v p * A.get q q * v p := by
      have hSingle : sumFinInt (fun i : Fin k => e i * A.get i q * v p) =
          sumFinInt (fun i : Fin k => if i.val = q.val then v p * A.get q q * v p else 0) :=
        sumFinInt_congr (fun i => by
          change (if i.val = q.val then v p else 0) * A.get i q * v p = _
          cases decEq i.val q.val with
          | isTrue hEq =>
              have hFin : i = q := Fin.ext hEq
              rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
          | isFalse hNe =>
              rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul, Arithmetic.zero_mul])
      rw [hSingle, sumFinInt_single]
    rw [hS1, hS2]
    omega0
  rw [hRhs]
  unfold quadForm
  have hLhs : ∀ i : Fin k,
      sumFinInt (fun j : Fin k => v i * (A.addBasis p q).get i j * v j) =
      sumFinInt (fun j : Fin k => v i * A.get i j * v j) +
      (if i.val = p.val then sumFinInt (fun j : Fin k => v p * A.get q j * v j) else 0) +
      v i * A.get i q * v p +
      (if i.val = p.val then v p * A.get q q * v p else 0) := by
    intro i
    have hTerm : ∀ j : Fin k,
        v i * (A.addBasis p q).get i j * v j =
        (v i * A.get i j * v j +
          (if i.val = p.val then v p * A.get q j * v j else 0)) +
        ((if j.val = p.val then v i * A.get i q * v p else 0) +
          (if i.val = p.val ∧ j.val = p.val then v p * A.get q q * v p else 0)) := fun j => by
      unfold IntMat.addBasis
      rw [IntMat.get_ofFn]
      dsimp only
      rw [Arithmetic.mul_add, Arithmetic.mul_add, Arithmetic.mul_add,
          Arithmetic.add_mul, Arithmetic.add_mul, Arithmetic.add_mul]
      have hb : v i * (if i.val = p.val then A.get q j else 0) * v j =
          if i.val = p.val then v p * A.get q j * v j else 0 := by
        cases decEq i.val p.val with
        | isTrue hEq =>
            have hFin : i = p := Fin.ext hEq
            rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
        | isFalse hNe =>
            rw [ite_eq_right hNe, ite_eq_right hNe, Int.mul_zero, Arithmetic.zero_mul]
      have hc : v i * (if j.val = p.val then A.get i q else 0) * v j =
          if j.val = p.val then v i * A.get i q * v p else 0 := by
        cases decEq j.val p.val with
        | isTrue hEq =>
            have hFin : j = p := Fin.ext hEq
            rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
        | isFalse hNe =>
            rw [ite_eq_right hNe, ite_eq_right hNe, Int.mul_zero, Arithmetic.zero_mul]
      have hd : v i * (if i.val = p.val ∧ j.val = p.val then A.get q q else 0) * v j =
          if i.val = p.val ∧ j.val = p.val then v p * A.get q q * v p else 0 := by
        cases decEq i.val p.val with
        | isTrue hi =>
            cases decEq j.val p.val with
            | isTrue hj =>
                have hFi : i = p := Fin.ext hi
                have hFj : j = p := Fin.ext hj
                rw [ite_eq_left ⟨hi, hj⟩, ite_eq_left ⟨hi, hj⟩, hFi, hFj]
            | isFalse hj =>
                have hNot : ¬(i.val = p.val ∧ j.val = p.val) := fun h => hj h.2
                rw [ite_eq_right hNot, ite_eq_right hNot, Int.mul_zero, Arithmetic.zero_mul]
        | isFalse hi =>
            have hNot : ¬(i.val = p.val ∧ j.val = p.val) := fun h => hi h.1
            rw [ite_eq_right hNot, ite_eq_right hNot, Int.mul_zero, Arithmetic.zero_mul]
      rw [hb, hc, hd]; omega0
    rw [sumFinInt_congr hTerm, sumFinInt_add, sumFinInt_add, sumFinInt_add]
    have hB : sumFinInt (fun j : Fin k => if i.val = p.val then v p * A.get q j * v j else 0) =
        if i.val = p.val then sumFinInt (fun j : Fin k => v p * A.get q j * v j) else 0 := by
      cases decEq i.val p.val with
      | isTrue hi =>
          rw [ite_eq_left hi]
          exact sumFinInt_congr (fun j => ite_eq_left hi)
      | isFalse hi =>
          rw [ite_eq_right hi]
          exact (sumFinInt_congr (fun j => ite_eq_right hi)).trans sumFinInt_zero
    have hC : sumFinInt (fun j : Fin k => if j.val = p.val then v i * A.get i q * v p else 0) =
        v i * A.get i q * v p := sumFinInt_single p (v i * A.get i q * v p)
    have hD : sumFinInt (fun j : Fin k =>
        if i.val = p.val ∧ j.val = p.val then v p * A.get q q * v p else 0) =
        if i.val = p.val then v p * A.get q q * v p else 0 := by
      cases decEq i.val p.val with
      | isTrue hi =>
          rw [ite_eq_left hi]
          have hS : sumFinInt (fun j : Fin k =>
              if i.val = p.val ∧ j.val = p.val then v p * A.get q q * v p else 0) =
              sumFinInt (fun j : Fin k => if j.val = p.val then v p * A.get q q * v p else 0) :=
            sumFinInt_congr (fun j => by
              cases decEq j.val p.val with
              | isTrue hj => rw [ite_eq_left ⟨hi, hj⟩, ite_eq_left hj]
              | isFalse hj =>
                  have hNot : ¬(i.val = p.val ∧ j.val = p.val) := fun h => hj h.2
                  rw [ite_eq_right hNot, ite_eq_right hj])
          rw [hS, sumFinInt_single]
      | isFalse hi =>
          rw [ite_eq_right hi]
          exact (sumFinInt_congr (fun j => ite_eq_right (fun h => hi h.1))).trans sumFinInt_zero
    rw [hB, hC, hD]; omega0
  rw [sumFinInt_congr hLhs, sumFinInt_add, sumFinInt_add, sumFinInt_add,
      sumFinInt_single, sumFinInt_single]

private theorem colVec_addBasis {k : Nat} (p q : Fin k) (cols : Fin k → Fin k → Int)
    (x : Fin k → Int) (i : Fin k) :
    colVec (fun j r => cols j r + (if r.val = q.val then cols j p else 0)) x i =
    colVec cols x i + (if i.val = q.val then colVec cols x p else 0) := by
  unfold colVec
  cases decEq i.val q.val with
  | isTrue hEq =>
      rw [ite_eq_left hEq]
      have h1 : sumFinInt (fun j : Fin k =>
          (cols j i + (if i.val = q.val then cols j p else 0)) * x j) =
          sumFinInt (fun j : Fin k => cols j i * x j + cols j p * x j) :=
        sumFinInt_congr (fun j => by rw [ite_eq_left hEq, Arithmetic.add_mul])
      exact h1.trans (sumFinInt_add _ _)
  | isFalse hNeI =>
      rw [ite_eq_right hNeI, Int.add_zero]
      exact sumFinInt_congr (fun j => by dsimp only; rw [ite_eq_right hNeI, Int.add_zero])

private def liftAddBasis {k : Nat} (p q : Fin k) (hNe : p.val ≠ q.val)
    (A : IntMat k) (B : DiagBasis (A.addBasis p q)) : DiagBasis A where
  cols := fun j i => B.cols j i + (if i.val = q.val then B.cols j p else 0)
  diag := B.diag
  injective := fun x hZero => by
    have hpZero : colVec B.cols x p = 0 := by
      have hp := hZero p
      rw [colVec_addBasis p q B.cols x p, ite_eq_right hNe, Int.add_zero] at hp
      exact hp
    refine B.injective x (fun i => ?_)
    have hi := hZero i
    rw [colVec_addBasis p q B.cols x i, hpZero] at hi
    cases decEq i.val q.val with
    | isTrue hEq => rw [ite_eq_left hEq, Int.add_zero] at hi; exact hi
    | isFalse hNeI => rw [ite_eq_right hNeI, Int.add_zero] at hi; exact hi
  diagEq := fun x => by
    have hQ : quadForm A (colVec (fun j r => B.cols j r +
        (if r.val = q.val then B.cols j p else 0)) x) =
        quadForm A (fun i => colVec B.cols x i + (if i.val = q.val then colVec B.cols x p else 0)) := by
      unfold quadForm
      exact sumFinInt_congr (fun i => sumFinInt_congr (fun j => by
        rw [colVec_addBasis p q B.cols x i, colVec_addBasis p q B.cols x j]))
    rw [hQ, ← quadForm_addBasis p q A (colVec B.cols x), B.diagEq x]

private theorem findOffDiagCol_none_zero {m : Nat} (A : IntMat (m + 1)) (i : Fin (m + 1)) :
    ∀ (k : Nat) (hk : k ≤ m + 1),
      findOffDiagCol A i k hk = none →
        ∀ j : Fin (m + 1), j.val < k → i.val < j.val → A.get i j = 0
  | 0, _, _, j, hj, _ => False.elim (Nat.not_lt_zero j.val hj)
  | k + 1, hk, h, j, hj, hij => by
      change (match findOffDiagCol A i k (Nat.le_of_succ_le hk) with
        | some q => some q
        | none => if i.val < k ∧ A.get i ⟨k, hk⟩ ≠ 0 then some ⟨k, hk⟩ else none) = none at h
      cases hRec : findOffDiagCol A i k (Nat.le_of_succ_le hk) with
      | some _ => rw [hRec] at h; cases h
      | none =>
          rw [hRec] at h
          cases Nat.decLt j.val k with
          | isTrue hjk => exact findOffDiagCol_none_zero A i k (Nat.le_of_succ_le hk) hRec j hjk hij
          | isFalse hge =>
              have hEq : j = ⟨k, hk⟩ := Fin.ext (show j.val = k by omega0)
              rw [hEq]
              have hik : i.val < k := by rw [hEq] at hij; exact hij
              cases decEq (A.get i ⟨k, hk⟩) 0 with
              | isTrue hz => exact hz
              | isFalse hne => rw [ite_eq_left ⟨hik, hne⟩] at h; cases h

private theorem findOffDiagRow_none_zero {m : Nat} (A : IntMat (m + 1)) :
    ∀ (k : Nat) (hk : k ≤ m + 1),
      findOffDiagRow A k hk = none →
        ∀ i j : Fin (m + 1), i.val < k → i.val < j.val → A.get i j = 0
  | 0, _, _, i, _, hi, _ => False.elim (Nat.not_lt_zero i.val hi)
  | k + 1, hk, h, i, j, hi, hij => by
      change (match findOffDiagRow A k (Nat.le_of_succ_le hk) with
        | some pq => some pq
        | none =>
            match findOffDiagCol A ⟨k, hk⟩ (m + 1) (Nat.le_refl _) with
            | some q => some (⟨k, hk⟩, q)
            | none => none) = none at h
      cases hRec : findOffDiagRow A k (Nat.le_of_succ_le hk) with
      | some _ => rw [hRec] at h; cases h
      | none =>
          rw [hRec] at h
          cases Nat.decLt i.val k with
          | isTrue hik =>
              exact findOffDiagRow_none_zero A k (Nat.le_of_succ_le hk) hRec i j hik hij
          | isFalse hge =>
              have hEq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega0)
              rw [hEq]
              rw [hEq] at hij
              cases hCol : findOffDiagCol A ⟨k, hk⟩ (m + 1) (Nat.le_refl _) with
              | some _ => rw [hCol] at h; cases h
              | none => exact findOffDiagCol_none_zero A ⟨k, hk⟩ (m + 1) (Nat.le_refl _) hCol j j.isLt hij

/-- If `findOffDiagPivot A = none`, then every strictly upper-triangular entry of `A` is zero. -/
theorem findOffDiagPivot_none_allZero {m : Nat} (A : IntMat (m + 1))
    (hNone : findOffDiagPivot A = none) (i j : Fin (m + 1)) (hij : i.val < j.val) :
    A.get i j = 0 :=
  findOffDiagRow_none_zero A (m + 1) (Nat.le_refl _) hNone i j i.isLt hij

private theorem diagInertia_zero : ∀ (k : Nat),
    diagInertia (fun _ : Fin k => (0 : Int)) = ⟨0, 0, k⟩
  | 0 => rfl
  | m + 1 => by
      have ih := diagInertia_zero m
      change Inertia.mk
        ((if decide ((0 : Int) < 0) = true then 1 else 0) + (diagInertia (fun _ : Fin m => (0 : Int))).pos)
        ((if decide ((0 : Int) < 0) = true then 1 else 0) + (diagInertia (fun _ : Fin m => (0 : Int))).neg)
        ((if decide ((0 : Int) = 0) = true then 1 else 0) + (diagInertia (fun _ : Fin m => (0 : Int))).nullity) =
        ⟨0, 0, m + 1⟩
      rw [ih]
      change Inertia.mk (0 + 0) (0 + 0) (1 + m) = ⟨0, 0, m + 1⟩
      exact congrArg (Inertia.mk 0 0) (by omega0)

private def sylvesterInertia_witness :
    ∀ {k : Nat} (A : IntMat k), IsSymmetric A →
      Σ' (B : DiagBasis A), diagInertia B.diag = sylvesterInertia A
  | 0, A, _ =>
      ⟨{ cols := fun i => Fin.elim0 i
         diag := fun i => Fin.elim0 i
         injective := fun _ _ j => Fin.elim0 j
         diagEq := fun _ => rfl }, rfl⟩
  | m + 1, A, hSym => by
      cases hDiag : findDiagPivot A with
      | some p =>
          have hPNe : A.get p p ≠ 0 := findDiagPivotAux_ne_zero A (m + 1) (Nat.le_refl _) p hDiag
          have hB00 : (A.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ = A.get p p := by
            rw [IntMat.get_swap0]; rfl
          have hBNe : (A.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := by
            rw [hB00]; exact hPNe
          have hBSym : IsSymmetric (A.swap0 p) := isSymmetric_swap0 p hSym
          let ih := sylvesterInertia_witness (A.swap0 p).schurElim (isSymmetric_schurElim hBSym)
          let BSwap := liftSchurBasis (A.swap0 p) hBSym hBNe ih.1
          let BFull := liftSwap0Basis p A BSwap
          refine ⟨BFull, ?_⟩
          have hI : diagInertia BFull.diag = diagInertia BSwap.diag := rfl
          rw [hI, liftSchurBasis_inertia (A.swap0 p) hBSym hBNe ih.1, ih.2,
              sylvesterInertia.eq_2, hDiag]
      | none =>
          have hAllZeroDiag : ∀ i : Fin (m + 1), A.get i i = 0 := fun i =>
            findDiagPivotAux_none_zero A (m + 1) (Nat.le_refl _) hDiag i i.isLt
          cases hOff : findOffDiagPivot A with
          | none =>
              have hAllZero : ∀ i j : Fin (m + 1), A.get i j = 0 := fun i j => by
                cases Nat.decLt i.val j.val with
                | isTrue hLt =>
                    exact findOffDiagRow_none_zero A (m + 1) (Nat.le_refl _) hOff i j i.isLt hLt
                | isFalse hGe =>
                    cases Nat.decLt j.val i.val with
                    | isTrue hGt =>
                        rw [hSym i j]
                        exact findOffDiagRow_none_zero A (m + 1) (Nat.le_refl _) hOff j i j.isLt hGt
                    | isFalse hLe =>
                        have hEq : i = j := Fin.ext (show i.val = j.val by omega0)
                        rw [hEq]; exact hAllZeroDiag j
              let BZero : DiagBasis A :=
                { cols := fun j i => if j.val = i.val then 1 else 0
                  diag := fun _ => 0
                  injective := fun x hZero i => by
                    have hi := hZero i
                    unfold colVec at hi
                    have hSingle : sumFinInt (fun j : Fin (m + 1) =>
                        (if j.val = i.val then (1 : Int) else 0) * x j) =
                        sumFinInt (fun j : Fin (m + 1) => if j.val = i.val then x i else 0) :=
                      sumFinInt_congr (fun j => by
                        cases decEq j.val i.val with
                        | isTrue hEq =>
                            have hFin : j = i := Fin.ext hEq
                            rw [ite_eq_left hEq, ite_eq_left hEq, hFin, Int.one_mul]
                        | isFalse hNe =>
                            rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
                    rw [hSingle, sumFinInt_single] at hi
                    exact hi
                  diagEq := fun x => by
                    unfold quadForm
                    have hL : sumFinInt (fun i : Fin (m + 1) =>
                        sumFinInt (fun j : Fin (m + 1) =>
                          colVec (fun c r => if c.val = r.val then 1 else 0) x i * A.get i j *
                            colVec (fun c r => if c.val = r.val then 1 else 0) x j)) = 0 :=
                      (sumFinInt_congr (fun i =>
                        (sumFinInt_congr (fun j => by
                          rw [hAllZero i j, Int.mul_zero, Arithmetic.zero_mul])).trans
                            sumFinInt_zero)).trans sumFinInt_zero
                    have hR : sumFinInt (fun j : Fin (m + 1) => (0 : Int) * (x j * x j)) = 0 :=
                      (sumFinInt_congr (fun j => Arithmetic.zero_mul _)).trans sumFinInt_zero
                    rw [hL, hR] }
              refine ⟨BZero, ?_⟩
              rw [sylvesterInertia.eq_2, hDiag, hOff]
              exact diagInertia_zero (m + 1)
          | some pq =>
              rcases pq with ⟨p, q⟩
              have hSpec := findOffDiagRow_spec A (m + 1) (Nat.le_refl _) p q hOff
              have hpqNe : p.val ≠ q.val := by have hLt := hSpec.1; omega0
              have hA'pp : (A.addBasis p q).get p p = A.get p q + A.get q p := by
                unfold IntMat.addBasis
                rw [IntMat.get_ofFn]; dsimp only
                rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩,
                    hAllZeroDiag p, hAllZeroDiag q]
                omega0
              have hA'Ne : (A.addBasis p q).get p p ≠ 0 := by
                rw [hA'pp, hSym q p]
                have h2 := hSpec.2; omega0
              have hB00 : ((A.addBasis p q).swap0 p).get ⟨0, Nat.zero_lt_succ m⟩
                  ⟨0, Nat.zero_lt_succ m⟩ = (A.addBasis p q).get p p := by
                rw [IntMat.get_swap0]; rfl
              have hBNe : ((A.addBasis p q).swap0 p).get ⟨0, Nat.zero_lt_succ m⟩
                  ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := by
                rw [hB00]; exact hA'Ne
              have hA'Sym : IsSymmetric (A.addBasis p q) := isSymmetric_addBasis p q hSym
              have hBSym : IsSymmetric ((A.addBasis p q).swap0 p) := isSymmetric_swap0 p hA'Sym
              let ih := sylvesterInertia_witness ((A.addBasis p q).swap0 p).schurElim
                (isSymmetric_schurElim hBSym)
              let BSwap := liftSchurBasis ((A.addBasis p q).swap0 p) hBSym hBNe ih.1
              let BAdd := liftSwap0Basis p (A.addBasis p q) BSwap
              let BFull := liftAddBasis p q hpqNe A BAdd
              refine ⟨BFull, ?_⟩
              have hI : diagInertia BFull.diag = diagInertia BSwap.diag := rfl
              rw [hI, liftSchurBasis_inertia ((A.addBasis p q).swap0 p) hBSym hBNe ih.1, ih.2,
                  sylvesterInertia.eq_2, hDiag, hOff]

/-- **Constructive Sylvester's Law of Inertia**: if `A` and `B` are symmetric `k × k` integer
matrices related by an injective integer congruence `P` (`B = Pᵀ A P` entrywise), then
`sylvesterInertia B = sylvesterInertia A`. -/
theorem sylvesterInertia_congruent {k : Nat} (A B : IntMat k)
    (hSymA : IsSymmetric A) (hSymB : IsSymmetric B)
    (P : Fin k → Fin k → Int)
    (hInjP : ∀ x : Fin k → Int,
      (∀ i : Fin k, sumFinInt (fun j : Fin k => P j i * x j) = 0) → ∀ j : Fin k, x j = 0)
    (hCong : ∀ i j : Fin k,
      B.get i j = sumFinInt (fun r : Fin k =>
        sumFinInt (fun c : Fin k => P i r * A.get r c * P j c))) :
    sylvesterInertia B = sylvesterInertia A := by
  have hQuad : ∀ v : Fin k → Int, quadForm B v = quadForm A (colVec P v) := by
    intro v
    unfold quadForm colVec
    have hL : sumFinInt (fun i : Fin k => sumFinInt (fun j : Fin k => v i * B.get i j * v j)) =
        sumFinInt (fun i : Fin k => sumFinInt (fun j : Fin k =>
          sumFinInt (fun r : Fin k => sumFinInt (fun c : Fin k =>
            (P i r * v i) * A.get r c * (P j c * v j))))) :=
      sumFinInt_congr (fun i => sumFinInt_congr (fun j => by
        rw [hCong i j, ← sumFinInt_mul_left, ← sumFinInt_mul_right]
        refine sumFinInt_congr (fun r => ?_)
        rw [← sumFinInt_mul_left, ← sumFinInt_mul_right]
        refine sumFinInt_congr (fun c => ?_)
        rw [← Arithmetic.mul_assoc (v i) (P i r * A.get r c) (P j c),
            ← Arithmetic.mul_assoc (v i) (P i r) (A.get r c),
            Arithmetic.mul_comm (v i) (P i r),
            Arithmetic.mul_assoc (P i r * v i * A.get r c) (P j c) (v j)]))
    have hR : sumFinInt (fun r : Fin k => sumFinInt (fun c : Fin k =>
          sumFinInt (fun i : Fin k => P i r * v i) * A.get r c *
          sumFinInt (fun j : Fin k => P j c * v j))) =
        sumFinInt (fun r : Fin k => sumFinInt (fun c : Fin k =>
          sumFinInt (fun i : Fin k => sumFinInt (fun j : Fin k =>
            (P i r * v i) * A.get r c * (P j c * v j))))) :=
      sumFinInt_congr (fun r => sumFinInt_congr (fun c => by
        rw [← sumFinInt_mul_right, ← sumFinInt_mul_right]
        refine sumFinInt_congr (fun i => ?_)
        rw [← sumFinInt_mul_left]))
    rw [hL, hR]
    have hSwapInner : ∀ i : Fin k,
        sumFinInt (fun j : Fin k => sumFinInt (fun r : Fin k => sumFinInt (fun c : Fin k =>
          (P i r * v i) * A.get r c * (P j c * v j)))) =
        sumFinInt (fun r : Fin k => sumFinInt (fun c : Fin k => sumFinInt (fun j : Fin k =>
          (P i r * v i) * A.get r c * (P j c * v j)))) := fun i => by
      rw [sumFinInt_swap]
      exact sumFinInt_congr (fun r => sumFinInt_swap _)
    rw [sumFinInt_congr hSwapInner, sumFinInt_swap]
    exact sumFinInt_congr (fun r => sumFinInt_swap _)
  let wA := sylvesterInertia_witness A hSymA
  let wB := sylvesterInertia_witness B hSymB
  let compCols : Fin k → Fin k → Int := fun j r =>
    sumFinInt (fun c : Fin k => P c r * wB.1.cols j c)
  have hCompVec : ∀ (x : Fin k → Int) (r : Fin k),
      colVec compCols x r = colVec P (colVec wB.1.cols x) r := by
    intro x r
    unfold colVec
    have h1 : sumFinInt (fun j : Fin k =>
        sumFinInt (fun c : Fin k => P c r * wB.1.cols j c) * x j) =
        sumFinInt (fun j : Fin k => sumFinInt (fun c : Fin k => P c r * (wB.1.cols j c * x j))) :=
      sumFinInt_congr (fun j => by
        rw [← sumFinInt_mul_right]
        exact sumFinInt_congr (fun c => Arithmetic.mul_assoc _ _ _))
    rw [h1, sumFinInt_swap]
    exact sumFinInt_congr (fun c => sumFinInt_mul_left _ _)
  let BOnA : DiagBasis A :=
    { cols := compCols
      diag := wB.1.diag
      injective := fun x hZero =>
        wB.1.injective x (hInjP (colVec wB.1.cols x) (fun r => (hCompVec x r).symm.trans (hZero r)))
      diagEq := fun x => by
        have hEq : quadForm A (colVec compCols x) = quadForm A (colVec P (colVec wB.1.cols x)) := by
          unfold quadForm
          exact sumFinInt_congr (fun i => sumFinInt_congr (fun j => by
            rw [hCompVec x i, hCompVec x j]))
        rw [hEq, ← hQuad (colVec wB.1.cols x), wB.1.diagEq x] }
  rw [← wB.2, ← wA.2]
  exact diagBasis_inertia_eq BOnA wA.1

/-- Diagonal `±1` congruence preserves symmetry. -/
theorem isSymmetric_diagSignConj {k : Nat} (s : Fin k → Int) {A : IntMat k}
    (hSym : IsSymmetric A) : IsSymmetric (A.diagSignConj s) := fun i j => by
  rw [IntMat.get_diagSignConj, IntMat.get_diagSignConj, hSym i j, Arithmetic.mul_comm (s i) (s j)]

/-- **Diagonal `±1` congruence invariance of Sylvester inertia**: for every symmetric `A` and sign
vector `s : Fin k → Int` with `s i ∈ {1, -1}`, `sylvesterInertia (A.diagSignConj s) = sylvesterInertia A`. -/
theorem sylvesterInertia_diagSignConj {k : Nat} (s : Fin k → Int) (A : IntMat k)
    (hSym : IsSymmetric A) (hSign : ∀ i : Fin k, s i = 1 ∨ s i = -1) :
    sylvesterInertia (A.diagSignConj s) = sylvesterInertia A := by
  let P : Fin k → Fin k → Int := fun j i => if j.val = i.val then s i else 0
  have hInjP : ∀ x : Fin k → Int,
      (∀ i : Fin k, sumFinInt (fun j : Fin k => P j i * x j) = 0) → ∀ j : Fin k, x j = 0 := by
    intro x hZero i
    have hi := hZero i
    have hSingle : sumFinInt (fun j : Fin k => P j i * x j) =
        sumFinInt (fun j : Fin k => if j.val = i.val then s i * x i else 0) :=
      sumFinInt_congr (fun j => by
        change (if j.val = i.val then s i else 0) * x j = _
        cases decEq j.val i.val with
        | isTrue hEq =>
            have hFin : j = i := Fin.ext hEq
            rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
        | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
    rw [hSingle, sumFinInt_single] at hi
    have hsNe : s i ≠ 0 := by
      cases hSign i with
      | inl h1 => rw [h1]; decide
      | inr h1 => rw [h1]; decide
    exact match Arithmetic.eq_zero_of_mul_eq_zero hi with
      | Or.inl h => False.elim (hsNe h)
      | Or.inr h => h
  have hCong : ∀ i j : Fin k,
      (A.diagSignConj s).get i j = sumFinInt (fun r : Fin k =>
        sumFinInt (fun c : Fin k => P i r * A.get r c * P j c)) := by
    intro i j
    rw [IntMat.get_diagSignConj]
    have hInner : ∀ r : Fin k,
        sumFinInt (fun c : Fin k => P i r * A.get r c * P j c) =
        P i r * A.get r j * s j := fun r => by
      have hS : sumFinInt (fun c : Fin k => P i r * A.get r c * P j c) =
          sumFinInt (fun c : Fin k => if c.val = j.val then P i r * A.get r j * s j else 0) :=
        sumFinInt_congr (fun c => by
          change P i r * A.get r c * (if j.val = c.val then s c else 0) = _
          cases decEq c.val j.val with
          | isTrue hEq =>
              have hFin : c = j := Fin.ext hEq
              rw [ite_eq_left hEq.symm, ite_eq_left hEq, hFin]
          | isFalse hNe =>
              have hNe' : j.val ≠ c.val := fun h => hNe h.symm
              rw [ite_eq_right hNe', ite_eq_right hNe, Int.mul_zero])
      rw [hS, sumFinInt_single]
    rw [sumFinInt_congr hInner]
    have hOuter : sumFinInt (fun r : Fin k => P i r * A.get r j * s j) =
        sumFinInt (fun r : Fin k => if r.val = i.val then s i * A.get i j * s j else 0) :=
      sumFinInt_congr (fun r => by
        change (if i.val = r.val then s r else 0) * A.get r j * s j = _
        cases decEq r.val i.val with
        | isTrue hEq =>
            have hFin : r = i := Fin.ext hEq
            rw [ite_eq_left hEq.symm, ite_eq_left hEq, hFin]
        | isFalse hNe =>
            have hNe' : i.val ≠ r.val := fun h => hNe h.symm
            rw [ite_eq_right hNe', ite_eq_right hNe, Arithmetic.zero_mul, Arithmetic.zero_mul])
    rw [hOuter, sumFinInt_single, Arithmetic.mul_assoc (s i) (A.get i j) (s j),
        Arithmetic.mul_comm (A.get i j) (s j), ← Arithmetic.mul_assoc]
  exact sylvesterInertia_congruent A (A.diagSignConj s) hSym (isSymmetric_diagSignConj s hSym) P
    hInjP hCong

/-- Diagonal `±1` congruence preserves `matrixSignature`. -/
theorem matrixSignature_diagSignConj {k : Nat} (s : Fin k → Int) (A : IntMat k)
    (hSym : IsSymmetric A) (hSign : ∀ i : Fin k, s i = 1 ∨ s i = -1) :
    matrixSignature (A.diagSignConj s) = matrixSignature A := by
  unfold matrixSignature
  rw [sylvesterInertia_diagSignConj s A hSym hSign]

/-- Diagonal `±1` congruence preserves `matrixNullity`. -/
theorem matrixNullity_diagSignConj {k : Nat} (s : Fin k → Int) (A : IntMat k)
    (hSym : IsSymmetric A) (hSign : ∀ i : Fin k, s i = 1 ∨ s i = -1) :
    matrixNullity (A.diagSignConj s) = matrixNullity A := by
  unfold matrixNullity
  rw [sylvesterInertia_diagSignConj s A hSym hSign]

/-! ## Dimension casts, positive scalar multiples, and block-diagonal direct sums -/

/-- Dimension cast invariance for `sylvesterInertia`. -/
theorem sylvesterInertia_cast {k₁ k₂ : Nat} (h : k₁ = k₂)
    (A : IntMat k₁) (B : IntMat k₂)
    (hEntry : ∀ i j : Fin k₁, A.get i j = B.get ⟨i.val, h ▸ i.isLt⟩ ⟨j.val, h ▸ j.isLt⟩) :
    sylvesterInertia A = sylvesterInertia B := by
  cases h
  exact congrArg sylvesterInertia (IntMat.ext hEntry)

/-- Entrywise zero matrix `0 : IntMat k`. -/
@[expose] def IntMat.zero (k : Nat) : IntMat k :=
  IntMat.ofFn (fun _ _ => 0)

/-- Pointwise evaluation of `IntMat.zero`. -/
theorem IntMat.get_zero (k : Nat) (i j : Fin k) : (IntMat.zero k).get i j = 0 :=
  IntMat.get_ofFn _ i j

/-- `IntMat.zero k` is symmetric. -/
theorem isSymmetric_zero (k : Nat) : IsSymmetric (IntMat.zero k) := fun i j => by
  rw [IntMat.get_zero, IntMat.get_zero]

/-- Entrywise integer scalar multiple `c • A`. -/
@[expose] def IntMat.scale {k : Nat} (c : Int) (A : IntMat k) : IntMat k where
  rows := A.rows.map (fun row => row.map (fun x => c * x))
  rowLen := by rw [IntMat.list_map_length, A.rowLen]
  colLen := fun i hi => by
    have hi' : i < A.rows.length := by rw [IntMat.list_map_length] at hi; exact hi
    rw [IntMat.list_map_getElem _ A.rows i hi', IntMat.list_map_length, A.colLen i hi']

/-- Pointwise evaluation of `IntMat.scale`. -/
theorem IntMat.get_scale {k : Nat} (c : Int) (A : IntMat k) (i j : Fin k) :
    (A.scale c).get i j = c * A.get i j := by
  unfold IntMat.get IntMat.scale
  have hi' : i.val < A.rows.length := by rw [A.rowLen]; exact i.isLt
  have hj' : j.val < (A.rows[i.val]'hi').length := by rw [A.colLen i.val hi']; exact j.isLt
  have hRow := IntMat.list_map_getElem (fun row => row.map (fun x => c * x)) A.rows i.val hi'
  exact (list_getElem_congr hRow j.val _ (by rw [IntMat.list_map_length]; exact hj')).trans
    (IntMat.list_map_getElem (fun x => c * x) (A.rows[i.val]'hi') j.val hj')

/-- Scalar multiplication preserves symmetry. -/
theorem isSymmetric_scale {k : Nat} (c : Int) {A : IntMat k}
    (hSym : IsSymmetric A) : IsSymmetric (A.scale c) := fun i j => by
  rw [IntMat.get_scale, IntMat.get_scale, hSym i j]

private theorem countPred_congr : ∀ {k : Nat} {P Q : Fin k → Bool},
    (∀ i, P i = Q i) → countPred P = countPred Q
  | 0, _, _, _ => rfl
  | _ + 1, P, Q, h => by
      change (if P ⟨0, _⟩ = true then 1 else 0) + countPred (fun i => P i.succ) =
        (if Q ⟨0, _⟩ = true then 1 else 0) + countPred (fun i => Q i.succ)
      rw [h ⟨0, _⟩, countPred_congr (fun i => h i.succ)]

/-- **Positive scalar invariance of Sylvester inertia**: multiplying any symmetric integer matrix
`A` by a strictly positive integer `c > 0` preserves `sylvesterInertia`. -/
theorem sylvesterInertia_scale_pos {k : Nat} (c : Int) (hc : 0 < c)
    (A : IntMat k) (hSym : IsSymmetric A) :
    sylvesterInertia (A.scale c) = sylvesterInertia A := by
  let wA := sylvesterInertia_witness A hSym
  let wS := sylvesterInertia_witness (A.scale c) (isSymmetric_scale c hSym)
  let BScaled : DiagBasis (A.scale c) :=
    { cols := wA.1.cols
      diag := fun j => c * wA.1.diag j
      injective := wA.1.injective
      diagEq := fun x => by
        have hQuad : quadForm (A.scale c) (colVec wA.1.cols x) =
            c * quadForm A (colVec wA.1.cols x) := by
          unfold quadForm
          rw [← sumFinInt_mul_left]
          refine sumFinInt_congr (fun i => ?_)
          rw [← sumFinInt_mul_left]
          refine sumFinInt_congr (fun j => ?_)
          rw [IntMat.get_scale, ← Arithmetic.mul_assoc c,
              ← Arithmetic.mul_assoc (colVec wA.1.cols x i),
              ← Arithmetic.mul_assoc c,
              Arithmetic.mul_comm (colVec wA.1.cols x i) c,
              Arithmetic.mul_assoc (c * colVec wA.1.cols x i)]
        rw [hQuad, wA.1.diagEq x, ← sumFinInt_mul_left]
        exact sumFinInt_congr (fun j => (Arithmetic.mul_assoc c _ _).symm) }
  rw [← wS.2, ← wA.2, ← diagInertia_scale_pos c hc wA.1.diag]
  exact diagBasis_inertia_eq wS.1 BScaled

/-- Sylvester inertia of the zero matrix `IntMat.zero k` is `⟨0, 0, k⟩`. -/
theorem sylvesterInertia_zero (k : Nat) :
    sylvesterInertia (IntMat.zero k) = ⟨0, 0, k⟩ := by
  let w := sylvesterInertia_witness (IntMat.zero k) (isSymmetric_zero k)
  let BZero : DiagBasis (IntMat.zero k) :=
    { cols := fun j i => if j.val = i.val then 1 else 0
      diag := fun _ => 0
      injective := fun x hZero i => by
        have hi := hZero i
        unfold colVec at hi
        have hS : sumFinInt (fun j : Fin k =>
            (if j.val = i.val then (1 : Int) else 0) * x j) =
            sumFinInt (fun j : Fin k => if j.val = i.val then x i else 0) :=
          sumFinInt_congr (fun j => by
            cases decEq j.val i.val with
            | isTrue hEq =>
                have hFin : j = i := Fin.ext hEq
                rw [ite_eq_left hEq, ite_eq_left hEq, hFin, Int.one_mul]
            | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
        rw [hS, sumFinInt_single] at hi
        exact hi
      diagEq := fun x => by
        unfold quadForm
        have hL : sumFinInt (fun i : Fin k => sumFinInt (fun j : Fin k =>
            colVec (fun c r => if c.val = r.val then 1 else 0) x i * (IntMat.zero k).get i j *
              colVec (fun c r => if c.val = r.val then 1 else 0) x j)) = 0 :=
          (sumFinInt_congr (fun i =>
            (sumFinInt_congr (fun j => by
              rw [IntMat.get_zero, Int.mul_zero, Arithmetic.zero_mul])).trans
              sumFinInt_zero)).trans sumFinInt_zero
        have hR : sumFinInt (fun j : Fin k => (0 : Int) * (x j * x j)) = 0 :=
          (sumFinInt_congr (fun j => Arithmetic.zero_mul _)).trans sumFinInt_zero
        rw [hL, hR] }
  rw [← w.2, diagBasis_inertia_eq w.1 BZero, diagInertia_zero]

/-- Block-diagonal direct sum `A ⊕ B : IntMat (k₁ + k₂)`. -/
@[expose] def IntMat.blockDiag {k₁ k₂ : Nat} (A : IntMat k₁) (B : IntMat k₂) :
    IntMat (k₁ + k₂) :=
  IntMat.ofFn (fun i j =>
    if hi : i.val < k₁ then
      if hj : j.val < k₁ then A.get ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < k₁ then 0
      else B.get ⟨i.val - k₁, by have := i.isLt; omega0⟩ ⟨j.val - k₁, by have := j.isLt; omega0⟩)

/-- Pointwise evaluation of `IntMat.blockDiag` in the top-left block. -/
theorem IntMat.get_blockDiag_ll {k₁ k₂ : Nat} (A : IntMat k₁) (B : IntMat k₂) (i j : Fin k₁) :
    (IntMat.blockDiag A B).get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = A.get i j := by
  unfold IntMat.blockDiag
  rw [IntMat.get_ofFn, dite_eq_left i.isLt, dite_eq_left j.isLt]

/-- Pointwise evaluation of `IntMat.blockDiag` in the top-right block. -/
theorem IntMat.get_blockDiag_lr {k₁ k₂ : Nat} (A : IntMat k₁) (B : IntMat k₂)
    (i : Fin k₁) (j : Fin k₂) :
    (IntMat.blockDiag A B).get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩ = 0 := by
  unfold IntMat.blockDiag
  have hNot : ¬ (k₁ + j.val < k₁) := by omega0
  rw [IntMat.get_ofFn, dite_eq_left i.isLt, dite_eq_right hNot]

/-- Pointwise evaluation of `IntMat.blockDiag` in the bottom-left block. -/
theorem IntMat.get_blockDiag_rl {k₁ k₂ : Nat} (A : IntMat k₁) (B : IntMat k₂)
    (i : Fin k₂) (j : Fin k₁) :
    (IntMat.blockDiag A B).get ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = 0 := by
  unfold IntMat.blockDiag
  have hNot : ¬ (k₁ + i.val < k₁) := by omega0
  rw [IntMat.get_ofFn, dite_eq_right hNot, dite_eq_left j.isLt]

/-- Pointwise evaluation of `IntMat.blockDiag` in the bottom-right block. -/
theorem IntMat.get_blockDiag_rr {k₁ k₂ : Nat} (A : IntMat k₁) (B : IntMat k₂) (i j : Fin k₂) :
    (IntMat.blockDiag A B).get ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩
      ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩ = B.get i j := by
  unfold IntMat.blockDiag
  have hNotI : ¬ (k₁ + i.val < k₁) := by omega0
  have hNotJ : ¬ (k₁ + j.val < k₁) := by omega0
  rw [IntMat.get_ofFn, dite_eq_right hNotI, dite_eq_right hNotJ]
  have hi : (⟨k₁ + i.val - k₁, by have := i.isLt; omega0⟩ : Fin k₂) = i :=
    Fin.ext (show k₁ + i.val - k₁ = i.val by omega0)
  have hj : (⟨k₁ + j.val - k₁, by have := j.isLt; omega0⟩ : Fin k₂) = j :=
    Fin.ext (show k₁ + j.val - k₁ = j.val by omega0)
  rw [hi, hj]

/-- Block-diagonal direct sum preserves symmetry. -/
theorem isSymmetric_blockDiag {k₁ k₂ : Nat} {A : IntMat k₁} {B : IntMat k₂}
    (hA : IsSymmetric A) (hB : IsSymmetric B) : IsSymmetric (IntMat.blockDiag A B) := fun i j => by
  unfold IntMat.blockDiag
  rw [IntMat.get_ofFn, IntMat.get_ofFn]
  by_cases hi : i.val < k₁ <;> by_cases hj : j.val < k₁
  · rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hj, dite_eq_left hi]
    exact hA _ _
  · rw [dite_eq_left hi, dite_eq_right hj, dite_eq_right hj, dite_eq_left hi]
  · rw [dite_eq_right hi, dite_eq_left hj, dite_eq_left hj, dite_eq_right hi]
  · rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hj, dite_eq_right hi]
    exact hB _ _

private theorem countPred_split : ∀ {k₁ k₂ : Nat} (P : Fin (k₁ + k₂) → Bool),
    countPred P =
      countPred (fun i : Fin k₁ => P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) +
      countPred (fun j : Fin k₂ => P ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩)
  | 0, k₂, P => by
      have hC : countPred P = countPred (fun j : Fin k₂ => P ⟨0 + j.val, Nat.add_lt_add_left j.isLt 0⟩) := by
        have hCast : ∀ (n₁ n₂ : Nat) (h : n₁ = n₂) (Q : Fin n₁ → Bool),
            countPred Q = countPred (fun i : Fin n₂ => Q ⟨i.val, h ▸ i.isLt⟩) := by
          intro n₁ n₂ h Q; cases h; rfl
        rw [hCast (0 + k₂) k₂ (Nat.zero_add k₂) P]
        exact countPred_congr (fun j => congrArg P (Fin.ext (Nat.zero_add j.val).symm))
      exact hC.trans (Nat.zero_add _).symm
  | m + 1, k₂, P => by
      have hShift : (m + 1) + k₂ = (m + k₂) + 1 := Nat.succ_add m k₂
      have hCast : ∀ (n₁ n₂ : Nat) (h : n₁ = n₂) (Q : Fin n₁ → Bool),
          countPred Q = countPred (fun i : Fin n₂ => Q ⟨i.val, h ▸ i.isLt⟩) := by
        intro n₁ n₂ h Q; cases h; rfl
      rw [hCast ((m + 1) + k₂) ((m + k₂) + 1) hShift P]
      change (if P ⟨0, _⟩ = true then 1 else 0) +
          countPred (fun r : Fin (m + k₂) => P ⟨r.val + 1, by have := r.isLt; omega0⟩) =
        ((if P ⟨0, _⟩ = true then 1 else 0) +
          countPred (fun i : Fin m => P ⟨i.val + 1, by have := i.isLt; omega0⟩)) +
        countPred (fun j : Fin k₂ => P ⟨(m + 1) + j.val, Nat.add_lt_add_left j.isLt (m + 1)⟩)
      rw [countPred_split (fun r : Fin (m + k₂) => P ⟨r.val + 1, by have := r.isLt; omega0⟩)]
      have hL : countPred (fun i : Fin m =>
          P ⟨(⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m k₂)⟩ : Fin (m + k₂)).val + 1,
            by have := i.isLt; omega0⟩) =
          countPred (fun i : Fin m => P ⟨i.val + 1, by have := i.isLt; omega0⟩) :=
        countPred_congr (fun _ => rfl)
      have hR : countPred (fun j : Fin k₂ => P ⟨(m + j.val) + 1, by have := j.isLt; omega0⟩) =
          countPred (fun j : Fin k₂ => P ⟨(m + 1) + j.val, Nat.add_lt_add_left j.isLt (m + 1)⟩) :=
        countPred_congr (fun j => congrArg P (Fin.ext (show (m + j.val) + 1 = (m + 1) + j.val by omega0)))
      rw [hL, hR]
      omega0

/-- **Block-diagonal additivity of Sylvester inertia**:
`sylvesterInertia (A ⊕ B) = sylvesterInertia A + sylvesterInertia B`. -/
theorem sylvesterInertia_blockDiag {k₁ k₂ : Nat} (A : IntMat k₁) (B : IntMat k₂)
    (hA : IsSymmetric A) (hB : IsSymmetric B) :
    sylvesterInertia (IntMat.blockDiag A B) =
      ⟨(sylvesterInertia A).pos + (sylvesterInertia B).pos,
       (sylvesterInertia A).neg + (sylvesterInertia B).neg,
       (sylvesterInertia A).nullity + (sylvesterInertia B).nullity⟩ := by
  let wA := sylvesterInertia_witness A hA
  let wB := sylvesterInertia_witness B hB
  let wAB := sylvesterInertia_witness (IntMat.blockDiag A B) (isSymmetric_blockDiag hA hB)
  let colsAB : Fin (k₁ + k₂) → Fin (k₁ + k₂) → Int := fun j i =>
    if hj : j.val < k₁ then
      if hi : i.val < k₁ then wA.1.cols ⟨j.val, hj⟩ ⟨i.val, hi⟩ else 0
    else
      if hi : i.val < k₁ then 0
      else wB.1.cols ⟨j.val - k₁, by have := j.isLt; omega0⟩ ⟨i.val - k₁, by have := i.isLt; omega0⟩
  let diagAB : Fin (k₁ + k₂) → Int := fun j =>
    if hj : j.val < k₁ then wA.1.diag ⟨j.val, hj⟩
    else wB.1.diag ⟨j.val - k₁, by have := j.isLt; omega0⟩
  have hColL : ∀ (x : Fin (k₁ + k₂) → Int) (i : Fin k₁),
      colVec colsAB x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      colVec wA.1.cols (fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) i := by
    intro x i
    unfold colVec
    rw [sumFinInt_split]
    have h1 : sumFinInt (fun j : Fin k₁ =>
        colsAB ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ *
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        sumFinInt (fun j : Fin k₁ =>
          wA.1.cols j i * x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) :=
      sumFinInt_congr (fun j => by
        change (if hj : j.val < k₁ then
          if hi : i.val < k₁ then wA.1.cols ⟨j.val, hj⟩ ⟨i.val, hi⟩ else 0 else _) * _ = _
        rw [dite_eq_left j.isLt, dite_eq_left i.isLt])
    have h2 : sumFinInt (fun j : Fin k₂ =>
        colsAB ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ *
          x ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩) = 0 :=
      (sumFinInt_congr (fun j => by
        have hNot : ¬ (k₁ + j.val < k₁) := by omega0
        change (if hj : k₁ + j.val < k₁ then _ else
          if hi : i.val < k₁ then (0 : Int) else _) * _ = 0
        rw [dite_eq_right hNot, dite_eq_left i.isLt, Arithmetic.zero_mul])).trans sumFinInt_zero
    rw [h1, h2, Int.add_zero]
  have hColR : ∀ (x : Fin (k₁ + k₂) → Int) (i : Fin k₂),
      colVec colsAB x ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩ =
      colVec wB.1.cols (fun j => x ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩) i := by
    intro x i
    unfold colVec
    rw [sumFinInt_split]
    have hNotI : ¬ (k₁ + i.val < k₁) := by omega0
    have h1 : sumFinInt (fun j : Fin k₁ =>
        colsAB ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
          ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩ *
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = 0 :=
      (sumFinInt_congr (fun j => by
        change (if hj : j.val < k₁ then
          if hi : k₁ + i.val < k₁ then _ else (0 : Int) else _) * _ = 0
        rw [dite_eq_left j.isLt, dite_eq_right hNotI, Arithmetic.zero_mul])).trans sumFinInt_zero
    have h2 : sumFinInt (fun j : Fin k₂ =>
        colsAB ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩
          ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩ *
          x ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩) =
        sumFinInt (fun j : Fin k₂ =>
          wB.1.cols j i * x ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩) :=
      sumFinInt_congr (fun j => by
        have hNotJ : ¬ (k₁ + j.val < k₁) := by omega0
        change (if hj : k₁ + j.val < k₁ then _ else
          if hi : k₁ + i.val < k₁ then _ else
            wB.1.cols ⟨k₁ + j.val - k₁, _⟩ ⟨k₁ + i.val - k₁, _⟩) * _ = _
        rw [dite_eq_right hNotJ, dite_eq_right hNotI]
        have hj : (⟨k₁ + j.val - k₁, by have := j.isLt; omega0⟩ : Fin k₂) = j :=
          Fin.ext (show k₁ + j.val - k₁ = j.val by omega0)
        have hi : (⟨k₁ + i.val - k₁, by have := i.isLt; omega0⟩ : Fin k₂) = i :=
          Fin.ext (show k₁ + i.val - k₁ = i.val by omega0)
        rw [hj, hi])
    rw [h1, h2, Arithmetic.zero_add]
  let BAB : DiagBasis (IntMat.blockDiag A B) :=
    { cols := colsAB
      diag := diagAB
      injective := fun x hZero j => by
        by_cases hj : j.val < k₁
        · have hA0 := wA.1.injective (fun r => x ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)
            (fun i => (hColL x i).symm.trans (hZero ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩))
            ⟨j.val, hj⟩
          exact hA0
        · have hB0 := wB.1.injective (fun r => x ⟨k₁ + r.val, Nat.add_lt_add_left r.isLt k₁⟩)
            (fun i => (hColR x i).symm.trans (hZero ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩))
            ⟨j.val - k₁, by have := j.isLt; omega0⟩
          have hEq : (⟨k₁ + (j.val - k₁), by have := j.isLt; omega0⟩ : Fin (k₁ + k₂)) = j :=
            Fin.ext (show k₁ + (j.val - k₁) = j.val by omega0)
          rw [hEq] at hB0
          exact hB0
      diagEq := fun x => by
        let xL : Fin k₁ → Int := fun r => x ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩
        let xR : Fin k₂ → Int := fun r => x ⟨k₁ + r.val, Nat.add_lt_add_left r.isLt k₁⟩
        unfold quadForm
        rw [sumFinInt_split]
        have hTop : sumFinInt (fun i : Fin k₁ => sumFinInt (fun j : Fin (k₁ + k₂) =>
            colVec colsAB x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ *
            (IntMat.blockDiag A B).get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ j *
            colVec colsAB x j)) = quadForm A (colVec wA.1.cols xL) := by
          unfold quadForm
          refine sumFinInt_congr (fun i => ?_)
          rw [sumFinInt_split]
          have hLR : sumFinInt (fun j : Fin k₂ =>
              colVec colsAB x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ *
              (IntMat.blockDiag A B).get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
                ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩ *
              colVec colsAB x ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩) = 0 :=
            (sumFinInt_congr (fun j => by
              rw [IntMat.get_blockDiag_lr, Int.mul_zero, Arithmetic.zero_mul])).trans sumFinInt_zero
          rw [hLR, Int.add_zero]
          exact sumFinInt_congr (fun j => by
            rw [hColL x i, hColL x j, IntMat.get_blockDiag_ll])
        have hBot : sumFinInt (fun i : Fin k₂ => sumFinInt (fun j : Fin (k₁ + k₂) =>
            colVec colsAB x ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩ *
            (IntMat.blockDiag A B).get ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩ j *
            colVec colsAB x j)) = quadForm B (colVec wB.1.cols xR) := by
          unfold quadForm
          refine sumFinInt_congr (fun i => ?_)
          rw [sumFinInt_split]
          have hRL : sumFinInt (fun j : Fin k₁ =>
              colVec colsAB x ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩ *
              (IntMat.blockDiag A B).get ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩
                ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ *
              colVec colsAB x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = 0 :=
            (sumFinInt_congr (fun j => by
              rw [IntMat.get_blockDiag_rl, Int.mul_zero, Arithmetic.zero_mul])).trans sumFinInt_zero
          rw [hRL, Arithmetic.zero_add]
          exact sumFinInt_congr (fun j => by
            rw [hColR x i, hColR x j, IntMat.get_blockDiag_rr])
        rw [hTop, hBot, wA.1.diagEq xL, wB.1.diagEq xR, sumFinInt_split]
        have hRLhs : sumFinInt (fun j : Fin k₁ =>
            diagAB ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ * (xL j * xL j)) =
            sumFinInt (fun j : Fin k₁ => wA.1.diag j * (xL j * xL j)) :=
          sumFinInt_congr (fun j => by
            change (if hj : j.val < k₁ then wA.1.diag ⟨j.val, hj⟩ else _) * _ = _
            rw [dite_eq_left j.isLt])
        have hRRhs : sumFinInt (fun j : Fin k₂ =>
            diagAB ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩ * (xR j * xR j)) =
            sumFinInt (fun j : Fin k₂ => wB.1.diag j * (xR j * xR j)) :=
          sumFinInt_congr (fun j => by
            have hNot : ¬ (k₁ + j.val < k₁) := by omega0
            change (if hj : k₁ + j.val < k₁ then _ else
              wB.1.diag ⟨k₁ + j.val - k₁, _⟩) * _ = _
            rw [dite_eq_right hNot]
            have hEq : (⟨k₁ + j.val - k₁, by have := j.isLt; omega0⟩ : Fin k₂) = j :=
              Fin.ext (show k₁ + j.val - k₁ = j.val by omega0)
            rw [hEq])
        rw [hRLhs, hRRhs] }
  have hDiag : diagInertia diagAB =
      ⟨(diagInertia wA.1.diag).pos + (diagInertia wB.1.diag).pos,
       (diagInertia wA.1.diag).neg + (diagInertia wB.1.diag).neg,
       (diagInertia wA.1.diag).nullity + (diagInertia wB.1.diag).nullity⟩ := by
    unfold diagInertia
    have hD1 : ∀ (P : Int → Bool),
        countPred (fun i : Fin (k₁ + k₂) => P (diagAB i)) =
        countPred (fun i : Fin k₁ => P (wA.1.diag i)) +
        countPred (fun j : Fin k₂ => P (wB.1.diag j)) := fun P => by
      rw [countPred_split (fun i => P (diagAB i))]
      have hL : countPred (fun i : Fin k₁ =>
          P (diagAB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)) =
          countPred (fun i : Fin k₁ => P (wA.1.diag i)) :=
        countPred_congr (fun i => by
          change P (if hi : i.val < k₁ then wA.1.diag ⟨i.val, hi⟩ else _) = _
          rw [dite_eq_left i.isLt])
      have hR : countPred (fun j : Fin k₂ =>
          P (diagAB ⟨k₁ + j.val, Nat.add_lt_add_left j.isLt k₁⟩)) =
          countPred (fun j : Fin k₂ => P (wB.1.diag j)) :=
        countPred_congr (fun j => by
          have hNot : ¬ (k₁ + j.val < k₁) := by omega0
          change P (if hj : k₁ + j.val < k₁ then _ else wB.1.diag ⟨k₁ + j.val - k₁, _⟩) = _
          rw [dite_eq_right hNot]
          have hEq : (⟨k₁ + j.val - k₁, by have := j.isLt; omega0⟩ : Fin k₂) = j :=
            Fin.ext (show k₁ + j.val - k₁ = j.val by omega0)
          rw [hEq])
      rw [hL, hR]
    rw [hD1 (fun z => decide (0 < z)), hD1 (fun z => decide (z < 0)),
        hD1 (fun z => decide (z = 0))]
  rw [← wAB.2, ← wA.2, ← wB.2, diagBasis_inertia_eq wAB.1 BAB, hDiag]

/-- `1 × 1` integer matrix `[c]`. -/
@[expose] def IntMat.singleton (c : Int) : IntMat 1 :=
  IntMat.ofFn (fun _ _ => c)

/-- `IntMat.singleton c` is symmetric. -/
theorem isSymmetric_singleton (c : Int) : IsSymmetric (IntMat.singleton c) := fun i j => by
  unfold IntMat.singleton
  rw [IntMat.get_ofFn, IntMat.get_ofFn]

/-- Sylvester inertia of the `1 × 1` matrix `[c]`. -/
theorem sylvesterInertia_singleton (c : Int) :
    sylvesterInertia (IntMat.singleton c) =
      if 0 < c then ⟨1, 0, 0⟩ else if c < 0 then ⟨0, 1, 0⟩ else ⟨0, 0, 1⟩ := by
  let z0 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
  have hGet : (IntMat.singleton c).get z0 z0 = c := IntMat.get_ofFn _ _ _
  by_cases hPos : 0 < c
  · have hNe : c ≠ 0 := by omega0
    rw [ite_eq_left hPos, sylvesterInertia.eq_2]
    have hPiv : findDiagPivot (IntMat.singleton c) = some z0 := by
      unfold findDiagPivot findDiagPivotAux
      change (if (IntMat.singleton c).get z0 z0 = 0 then none else some z0) = some z0
      rw [hGet, ite_eq_right hNe]
    rw [hPiv]
    dsimp only
    have hSwap : ((IntMat.singleton c).swap0 z0).get z0 z0 = c := by
      rw [IntMat.get_swap0]; exact hGet
    rw [hSwap, ite_eq_left hPos]; rfl
  · by_cases hNeg : c < 0
    · have hNe : c ≠ 0 := by omega0
      rw [ite_eq_right hPos, ite_eq_left hNeg, sylvesterInertia.eq_2]
      have hPiv : findDiagPivot (IntMat.singleton c) = some z0 := by
        unfold findDiagPivot findDiagPivotAux
        change (if (IntMat.singleton c).get z0 z0 = 0 then none else some z0) = some z0
        rw [hGet, ite_eq_right hNe]
      rw [hPiv]
      dsimp only
      have hSwap : ((IntMat.singleton c).swap0 z0).get z0 z0 = c := by
        rw [IntMat.get_swap0]; exact hGet
      rw [hSwap, ite_eq_right hPos]; rfl
    · have hZero : c = 0 := by omega0
      rw [ite_eq_right hPos, ite_eq_right hNeg, hZero]
      have hEq : IntMat.singleton 0 = IntMat.zero 1 := IntMat.ext (fun _ _ => by
        rw [IntMat.get_zero]; exact IntMat.get_ofFn _ _ _)
      rw [hEq, sylvesterInertia_zero]


end

end Purelib.LinearAlgebra.Matrix.Integral.Sylvester
