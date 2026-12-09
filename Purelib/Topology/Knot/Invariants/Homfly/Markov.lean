module

public import Purelib.Polynomial.Laurent.BivariateInt
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Invariants.Homfly
public import Purelib.Topology.Knot.Invariants.Homfly.Hecke
import Purelib.Data.List.Append
import Purelib.Data.List.Nat.Order
import Purelib.Tactic.QuotientFreeOmega

/-!
# Full Markov invariance of the HOMFLY-PT and Conway polynomials

Constructs the conditional expectation `E_{n-1} : H_n(v, z) → H_{n-1}(v, z)`, proves left/right
Hecke bimodule and trace-compatibility laws, conjugation invariance `homflyPoly_conjugate`, and
full Markov invariance (`homflyPoly_markov`, `conwayPoly_markov`).
-/

namespace Purelib.Topology.Knot.Invariants.Homfly.Markov

open Purelib.Data.List
open Purelib.Data.List.Nat.Order
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.BivariateInt
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Invariants.Homfly
open Purelib.Topology.Knot.Invariants.Homfly.Hecke

public section

/-! ## Permutations on `{0, ..., n - 1}`, embedding, conditional expectation, and Markov invariance -/

/-- Exact permutation predicate on `{0, ..., n - 1}`: length `n`, pairwise distinct entries,
all entries `< n`, and every value `< n` occurs at an index `< n`. -/
def PermOf (n : Nat) (p : List Nat) : Prop :=
  PermDist n p ∧ (∀ k, k < n → getAt k p < n) ∧ (∀ v, v < n → findIndex v p < n)

/-- Every permutation key in `xs` satisfies `PermOf n`. -/
def AllPermOf (n : Nat) : List (List Nat × BivLaurentInt) → Prop
  | [] => True
  | (p, _) :: rest => PermOf n p ∧ AllPermOf n rest

private theorem allPermOf_basis {n : Nat} {p : List Nat} (hp : PermOf n p) :
    AllPermOf n (heckeBasis p).terms := ⟨hp, trivial⟩

private theorem heckeGenPos_basis (i : Nat) (p : List Nat) :
    heckeGenPos i (heckeBasis p) = heckeGenPosBasis i p :=
  applyLinH_basis _ p

private theorem heckeGenNeg_add (i : Nat) (x y : HeckeElem) :
    heckeGenNeg i (heckeAdd x y) = heckeAdd (heckeGenNeg i x) (heckeGenNeg i y) :=
  applyLinH_add _ x y

private theorem heckeGenNeg_scale (i : Nat) (s : BivLaurentInt) (x : HeckeElem) :
    heckeGenNeg i (heckeScale s x) = heckeScale s (heckeGenNeg i x) :=
  applyLinH_scale _ s x

private theorem allPermDist_of_allPermOf {n : Nat} :
    ∀ {xs : List (List Nat × BivLaurentInt)}, AllPermOf n xs → AllPermDist n xs
  | [], _ => trivial
  | (_, _) :: _rest, ⟨hp, hRest⟩ => ⟨hp.1, allPermDist_of_allPermOf hRest⟩

private theorem list_ext_getAt :
    ∀ {xs ys : List Nat}, xs.length = ys.length →
      (∀ j, j < xs.length → getAt j xs = getAt j ys) → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hLen, _ => False.elim (by cases hLen)
  | _ :: _, [], hLen, _ => False.elim (by cases hLen)
  | a :: xs, b :: ys, hLen, hGet => by
      have hHead : a = b := hGet 0 (Nat.zero_lt_succ xs.length)
      have hTail : xs = ys :=
        list_ext_getAt (Nat.succ.inj hLen)
          (fun j hj => hGet (j + 1) (Nat.succ_lt_succ hj))
      rw [hHead, hTail]

private theorem getAt_append_lt :
    ∀ (xs ys : List Nat) (j : Nat), j < xs.length → getAt j (xs ++ ys) = getAt j xs
  | [], _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, ys, j + 1, hj => getAt_append_lt rest ys j (Nat.lt_of_succ_lt_succ hj)

private theorem getAt_append_right :
    ∀ (xs ys : List Nat) (j : Nat), xs.length ≤ j →
      getAt j (xs ++ ys) = getAt (j - xs.length) ys
  | [], ys, j, _ => by change getAt j ys = getAt (j - 0) ys; rw [Nat.sub_zero]
  | _ :: rest, ys, 0, hGe => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hGe))
  | _ :: rest, ys, j + 1, hGe => by
      change getAt j (rest ++ ys) = getAt (j + 1 - (rest.length + 1)) ys
      have hSub : j + 1 - (rest.length + 1) = j - rest.length := by omega0
      rw [hSub]
      exact getAt_append_right rest ys j (Nat.le_of_succ_le_succ hGe)

private theorem getAt_findIndex :
    ∀ (p : List Nat) (v : Nat), findIndex v p < p.length → getAt (findIndex v p) p = v
  | [], _, hLt => False.elim (Nat.not_lt_zero _ hLt)
  | a :: rest, v, hLt => by
      change (if a = v then 0 else findIndex v rest + 1) < rest.length + 1 at hLt
      by_cases hEq : a = v
      · have hF : findIndex v (a :: rest) = 0 := by
          change (if a = v then 0 else _) = 0; rw [ite_eq_left hEq]
        rw [hF]; exact hEq
      · rw [ite_eq_right hEq] at hLt
        have hF : findIndex v (a :: rest) = findIndex v rest + 1 := by
          change (if a = v then 0 else findIndex v rest + 1) = _; rw [ite_eq_right hEq]
        rw [hF]
        exact getAt_findIndex rest v (Nat.lt_of_succ_lt_succ hLt)

private theorem findIndex_le_of_getAt :
    ∀ (p : List Nat) (j : Nat), j < p.length → findIndex (getAt j p) p ≤ j
  | [], _, hj => False.elim (Nat.not_lt_zero _ hj)
  | a :: rest, 0, _ => by
      change (if a = a then 0 else _) ≤ 0; rw [ite_eq_left rfl]; exact Nat.le_refl _
  | a :: rest, j + 1, hj => by
      change (if a = getAt j rest then 0 else findIndex (getAt j rest) rest + 1) ≤ j + 1
      by_cases hEq : a = getAt j rest
      · rw [ite_eq_left hEq]; exact Nat.zero_le _
      · rw [ite_eq_right hEq]
        exact Nat.succ_le_succ (findIndex_le_of_getAt rest j (Nat.lt_of_succ_lt_succ hj))

private theorem findIndex_getAt {n : Nat} {p : List Nat} (hp : PermOf n p)
    {k : Nat} (hk : k < n) : findIndex (getAt k p) p = k := by
  have hkLen : k < p.length := by rw [hp.1.1]; exact hk
  have hLe : findIndex (getAt k p) p ≤ k := findIndex_le_of_getAt p k hkLen
  have hLt : findIndex (getAt k p) p < n := by omega0
  have hGet : getAt (findIndex (getAt k p) p) p = getAt k p :=
    getAt_findIndex p (getAt k p) (by rw [hp.1.1]; exact hLt)
  by_cases hEq : findIndex (getAt k p) p = k
  · exact hEq
  · exact False.elim (hp.1.2 (findIndex (getAt k p) p) k hLt hk hEq hGet)

private theorem findIndex_eq_of_getAt {n : Nat} {p : List Nat} (hp : PermOf n p)
    {k v : Nat} (hk : k < n) (hGet : getAt k p = v) : findIndex v p = k := by
  rw [← hGet]; exact findIndex_getAt hp hk

private theorem permOf_idPerm : ∀ n : Nat, PermOf n (idPerm n) := fun n => by
  refine ⟨permDist_idPerm n, fun k hk => by rw [getAt_idPerm n k hk]; exact hk, fun v hv => ?_⟩
  have hLe : findIndex (getAt v (idPerm n)) (idPerm n) ≤ v :=
    findIndex_le_of_getAt (idPerm n) v (by rw [length_idPerm]; exact hv)
  rw [getAt_idPerm n v hv] at hLe
  omega0

private theorem permOf_swapAt {n i : Nat} {p : List Nat} (hp : PermOf n p) :
    PermOf n (swapAt i p) := by
  refine ⟨permDist_swapAt hp.1, fun k hk => ?_, fun v hv => ?_⟩
  · by_cases hi : i + 1 < n
    · have hLen : i + 1 < p.length := by rw [hp.1.1]; exact hi
      by_cases h1 : k = i
      · rw [h1, getAt_swapAt_left i p hLen]; exact hp.2.1 (i + 1) hi
      · by_cases h2 : k = i + 1
        · rw [h2, getAt_swapAt_right i p hLen]; exact hp.2.1 i (by omega0)
        · rw [getAt_swapAt_ne i k p h1 h2]; exact hp.2.1 k hk
    · have hId : ∀ (j : Nat) (xs : List Nat), ¬(j + 1 < xs.length) → swapAt j xs = xs := by
        intro j xs
        induction xs generalizing j with
        | nil => intro _; cases j <;> rfl
        | cons a rest ih =>
            intro hNot
            cases j with
            | zero =>
                cases rest with
                | nil => rfl
                | cons _ _ => exact False.elim (hNot (by dsimp [List.length]; omega0))
            | succ j' =>
                change a :: swapAt j' rest = a :: rest
                rw [ih j' (fun h => hNot (Nat.succ_lt_succ h))]
      rw [hId i p (by rw [hp.1.1]; exact hi)]
      exact hp.2.1 k hk
  · have hPos := hp.2.2 v hv
    have hGet : getAt (findIndex v p) p = v := getAt_findIndex p v (by rw [hp.1.1]; exact hPos)
    by_cases hi : i + 1 < n
    · have hLen : i + 1 < p.length := by rw [hp.1.1]; exact hi
      have hLenS : (swapAt i p).length = n := by rw [length_swapAt, hp.1.1]
      by_cases h1 : findIndex v p = i
      · have hG : getAt (i + 1) (swapAt i p) = v := by rw [getAt_swapAt_right i p hLen, ← h1, hGet]
        have hLe := findIndex_le_of_getAt (swapAt i p) (i + 1) (by rw [hLenS]; exact hi)
        rw [hG] at hLe; omega0
      · by_cases h2 : findIndex v p = i + 1
        · have hG : getAt i (swapAt i p) = v := by rw [getAt_swapAt_left i p hLen, ← h2, hGet]
          have hLe := findIndex_le_of_getAt (swapAt i p) i (by rw [hLenS]; omega0)
          rw [hG] at hLe; omega0
        · have hG : getAt (findIndex v p) (swapAt i p) = v := by
            rw [getAt_swapAt_ne i (findIndex v p) p h1 h2, hGet]
          have hLe := findIndex_le_of_getAt (swapAt i p) (findIndex v p) (by rw [hLenS]; exact hPos)
          rw [hG] at hLe; omega0
    · have hId : ∀ (j : Nat) (xs : List Nat), ¬(j + 1 < xs.length) → swapAt j xs = xs := by
        intro j xs
        induction xs generalizing j with
        | nil => intro _; cases j <;> rfl
        | cons a rest ih =>
            intro hNot
            cases j with
            | zero =>
                cases rest with
                | nil => rfl
                | cons _ _ => exact False.elim (hNot (by dsimp [List.length]; omega0))
            | succ j' =>
                change a :: swapAt j' rest = a :: rest
                rw [ih j' (fun h => hNot (Nat.succ_lt_succ h))]
      rw [hId i p (by rw [hp.1.1]; exact hi)]
      exact hPos

private theorem permOf_append_last {n : Nat} {p : List Nat} (hp : PermOf n p) :
    PermOf (n + 1) (p ++ [n]) := by
  have hLen : (p ++ [n]).length = n + 1 := by
    rw [Append.length_append, hp.1.1]; rfl
  refine ⟨⟨hLen, fun a b ha hb hab hEq => ?_⟩, fun k hk => ?_, fun v hv => ?_⟩
  · by_cases haN : a < n
    · rw [getAt_append_lt p [n] a (by rw [hp.1.1]; exact haN)] at hEq
      by_cases hbN : b < n
      · rw [getAt_append_lt p [n] b (by rw [hp.1.1]; exact hbN)] at hEq
        exact hp.1.2 a b haN hbN hab hEq
      · have hbEq : b = n := by omega0
        rw [hbEq, getAt_append_right p [n] n (by rw [hp.1.1]; exact Nat.le_refl _)] at hEq
        have hSub : n - p.length = 0 := by rw [hp.1.1]; omega0
        rw [hSub] at hEq
        have haLt := hp.2.1 a haN
        change getAt a p = n at hEq
        omega0
    · have haEq : a = n := by omega0
      rw [haEq, getAt_append_right p [n] n (by rw [hp.1.1]; exact Nat.le_refl _)] at hEq
      have hSub : n - p.length = 0 := by rw [hp.1.1]; omega0
      rw [hSub] at hEq
      have hbN : b < n := by omega0
      rw [getAt_append_lt p [n] b (by rw [hp.1.1]; exact hbN)] at hEq
      have hbLt := hp.2.1 b hbN
      change n = getAt b p at hEq
      omega0
  · by_cases hkN : k < n
    · rw [getAt_append_lt p [n] k (by rw [hp.1.1]; exact hkN)]
      have := hp.2.1 k hkN; omega0
    · have hkEq : k = n := by omega0
      rw [hkEq, getAt_append_right p [n] n (by rw [hp.1.1]; exact Nat.le_refl _)]
      have hSub : n - p.length = 0 := by rw [hp.1.1]; omega0
      rw [hSub]; change n < n + 1; omega0
  · by_cases hvN : v < n
    · have hPos := hp.2.2 v hvN
      have hG : getAt (findIndex v p) (p ++ [n]) = v := by
        rw [getAt_append_lt p [n] (findIndex v p) (by rw [hp.1.1]; exact hPos)]
        exact getAt_findIndex p v (by rw [hp.1.1]; exact hPos)
      have hLe := findIndex_le_of_getAt (p ++ [n]) (findIndex v p) (by rw [hLen]; omega0)
      rw [hG] at hLe; omega0
    · have hvEq : v = n := by omega0
      rw [hvEq, findIndex_append_of_lt p (fun k hk => hp.2.1 k (by rw [← hp.1.1]; exact hk)), hp.1.1]
      omega0

private theorem length_deleteVal_of_lt {v : Nat} :
    ∀ (p : List Nat), findIndex v p < p.length → (deleteVal v p).length + 1 = p.length
  | [], hLt => False.elim (Nat.not_lt_zero _ hLt)
  | a :: rest, hLt => by
      change (if a = v then 0 else findIndex v rest + 1) < rest.length + 1 at hLt
      by_cases hEq : a = v
      · change (if a = v then rest else a :: deleteVal v rest).length + 1 = rest.length + 1
        rw [ite_eq_left hEq]
      · rw [ite_eq_right hEq] at hLt
        change (if a = v then rest else a :: deleteVal v rest).length + 1 = rest.length + 1
        rw [ite_eq_right hEq]
        change (deleteVal v rest).length + 1 + 1 = rest.length + 1
        rw [length_deleteVal_of_lt rest (Nat.lt_of_succ_lt_succ hLt)]

private theorem getAt_deleteVal_lt {v : Nat} :
    ∀ (p : List Nat) (j : Nat), j < findIndex v p → getAt j (deleteVal v p) = getAt j p
  | [], _, hj => False.elim (Nat.not_lt_zero _ hj)
  | a :: rest, j, hj => by
      change j < (if a = v then 0 else findIndex v rest + 1) at hj
      by_cases hEq : a = v
      · rw [ite_eq_left hEq] at hj; exact False.elim (Nat.not_lt_zero _ hj)
      · rw [ite_eq_right hEq] at hj
        change getAt j (if a = v then rest else a :: deleteVal v rest) = getAt j (a :: rest)
        rw [ite_eq_right hEq]
        cases j with
        | zero => rfl
        | succ j' => exact getAt_deleteVal_lt rest j' (Nat.lt_of_succ_lt_succ hj)

private theorem getAt_deleteVal_ge {v : Nat} :
    ∀ (p : List Nat) (j : Nat), findIndex v p ≤ j → getAt j (deleteVal v p) = getAt (j + 1) p
  | [], j, _ => by cases j <;> rfl
  | a :: rest, j, hj => by
      change (if a = v then 0 else findIndex v rest + 1) ≤ j at hj
      by_cases hEq : a = v
      · change getAt j (if a = v then rest else a :: deleteVal v rest) = getAt j rest
        rw [ite_eq_left hEq]
      · rw [ite_eq_right hEq] at hj
        change getAt j (if a = v then rest else a :: deleteVal v rest) = getAt (j + 1) (a :: rest)
        rw [ite_eq_right hEq]
        cases j with
        | zero => exact False.elim (by omega0)
        | succ j' => exact getAt_deleteVal_ge rest j' (Nat.le_of_succ_le_succ hj)

private theorem permOf_deleteVal {m : Nat} {p : List Nat} (hp : PermOf (m + 1) p) :
    PermOf m (deleteVal m p) := by
  have hkLt : findIndex m p < m + 1 := hp.2.2 m (Nat.lt_succ_self m)
  have hLen1 : (deleteVal m p).length + 1 = m + 1 := by
    rw [← hp.1.1]; exact length_deleteVal_of_lt p (by rw [hp.1.1]; exact hkLt)
  have hLen : (deleteVal m p).length = m := Nat.succ.inj hLen1
  have hGet : ∀ j, j < m → getAt j (deleteVal m p) =
      if j < findIndex m p then getAt j p else getAt (j + 1) p := fun j _ => by
    by_cases h : j < findIndex m p
    · rw [ite_eq_left h]; exact getAt_deleteVal_lt p j h
    · rw [ite_eq_right h]; exact getAt_deleteVal_ge p j (by omega0)
  have hMapIdx : ∀ j, j < m → (if j < findIndex m p then j else j + 1) < m + 1 ∧
      (if j < findIndex m p then j else j + 1) ≠ findIndex m p := fun j hj => by
    by_cases h : j < findIndex m p
    · rw [ite_eq_left h]; exact ⟨by omega0, by omega0⟩
    · rw [ite_eq_right h]; exact ⟨by omega0, by omega0⟩
  have hGetIdx : ∀ j, j < m → getAt j (deleteVal m p) =
      getAt (if j < findIndex m p then j else j + 1) p := fun j hj => by
    rw [hGet j hj]
    by_cases h : j < findIndex m p
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  refine ⟨⟨hLen, fun a b ha hb hab hEq => ?_⟩, fun j hj => ?_, fun v hv => ?_⟩
  · rw [hGetIdx a ha, hGetIdx b hb] at hEq
    have hNe : (if a < findIndex m p then a else a + 1) ≠ (if b < findIndex m p then b else b + 1) := by
      by_cases h1 : a < findIndex m p <;> by_cases h2 : b < findIndex m p
      · rw [ite_eq_left h1, ite_eq_left h2]; exact hab
      · rw [ite_eq_left h1, ite_eq_right h2]; omega0
      · rw [ite_eq_right h1, ite_eq_left h2]; omega0
      · rw [ite_eq_right h1, ite_eq_right h2]; omega0
    exact hp.1.2 _ _ (hMapIdx a ha).1 (hMapIdx b hb).1 hNe hEq
  · rw [hGetIdx j hj]
    have hLt := hp.2.1 _ (hMapIdx j hj).1
    have hNeM : getAt (if j < findIndex m p then j else j + 1) p ≠ m := by
      intro hEqM
      have hM := getAt_findIndex p m (by rw [hp.1.1]; exact hkLt)
      exact (hMapIdx j hj).2 (by
        by_cases hEq : (if j < findIndex m p then j else j + 1) = findIndex m p
        · exact hEq
        · exact False.elim (hp.1.2 _ _ (hMapIdx j hj).1 hkLt hEq (hEqM.trans hM.symm)))
    omega0
  · have hvPos := hp.2.2 v (by omega0)
    have hGetV := getAt_findIndex p v (by rw [hp.1.1]; exact hvPos)
    have hNePos : findIndex v p ≠ findIndex m p := by
      intro hEq
      have hM := getAt_findIndex p m (by rw [hp.1.1]; exact hkLt)
      rw [hEq] at hGetV
      rw [hM] at hGetV
      omega0
    by_cases hLt : findIndex v p < findIndex m p
    · have hG : getAt (findIndex v p) (deleteVal m p) = v := by
        rw [getAt_deleteVal_lt p _ hLt, hGetV]
      have hLe := findIndex_le_of_getAt (deleteVal m p) (findIndex v p) (by rw [hLen]; omega0)
      rw [hG] at hLe; omega0
    · have hPosGt : findIndex m p < findIndex v p := by omega0
      have hG : getAt (findIndex v p - 1) (deleteVal m p) = v := by
        rw [getAt_deleteVal_ge p (findIndex v p - 1) (by omega0)]
        have hSub : findIndex v p - 1 + 1 = findIndex v p := by omega0
        rw [hSub, hGetV]
      have hLe := findIndex_le_of_getAt (deleteVal m p) (findIndex v p - 1) (by rw [hLen]; omega0)
      rw [hG] at hLe; omega0

private theorem permOf_eq_of_deleteVal_findIndex {m : Nat} {p q : List Nat}
    (hp : PermOf (m + 1) p) (hq : PermOf (m + 1) q)
    (hDel : deleteVal m p = deleteVal m q) (hFind : findIndex m p = findIndex m q) :
    p = q := by
  refine list_ext_getAt (by rw [hp.1.1, hq.1.1]) (fun j hj => ?_)
  rw [hp.1.1] at hj
  by_cases hLt : j < findIndex m p
  · have hLt' : j < findIndex m q := by rw [← hFind]; exact hLt
    rw [← getAt_deleteVal_lt p j hLt, ← getAt_deleteVal_lt q j hLt', hDel]
  · by_cases hEq : j = findIndex m p
    · have hEq' : j = findIndex m q := hEq.trans hFind
      rw [hEq, getAt_findIndex p m (by rw [hp.1.1]; exact hp.2.2 m (Nat.lt_succ_self m)),
          ← hEq, hEq', getAt_findIndex q m (by rw [hq.1.1]; exact hq.2.2 m (Nat.lt_succ_self m))]
    · have hGe : findIndex m p ≤ j - 1 := by omega0
      have hGe' : findIndex m q ≤ j - 1 := by rw [← hFind]; exact hGe
      have hJ : j - 1 + 1 = j := by omega0
      rw [← hJ, ← getAt_deleteVal_ge p (j - 1) hGe, ← getAt_deleteVal_ge q (j - 1) hGe', hDel]

/-- Swap the values `a` and `b` everywhere in a permutation list `p` (left transposition action). -/
@[expose] def swapVals (a b : Nat) : List Nat → List Nat
  | [] => []
  | x :: rest => (if x = a then b else if x = b then a else x) :: swapVals a b rest

private theorem length_swapVals (a b : Nat) :
    ∀ p : List Nat, (swapVals a b p).length = p.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (length_swapVals a b rest)

private theorem getAt_swapVals (a b : Nat) :
    ∀ (p : List Nat) (j : Nat), j < p.length →
      getAt j (swapVals a b p) =
        if getAt j p = a then b else if getAt j p = b then a else getAt j p
  | [], _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ :: _, 0, _ => rfl
  | _ :: rest, j + 1, hj => getAt_swapVals a b rest j (Nat.lt_of_succ_lt_succ hj)

private theorem swapVals_swapVals (a b : Nat) :
    ∀ p : List Nat, swapVals a b (swapVals a b p) = p
  | [] => rfl
  | x :: rest => by
      change (if (if x = a then b else if x = b then a else x) = a then b
        else if (if x = a then b else if x = b then a else x) = b then a
        else (if x = a then b else if x = b then a else x)) ::
          swapVals a b (swapVals a b rest) = x :: rest
      rw [swapVals_swapVals a b rest]
      by_cases h1 : x = a
      · rw [ite_eq_left h1]
        by_cases hab : b = a
        · rw [ite_eq_left hab, h1, hab]
        · rw [ite_eq_right hab, ite_eq_left rfl, h1]
      · rw [ite_eq_right h1]
        by_cases h2 : x = b
        · rw [ite_eq_left h2, ite_eq_left rfl, h2]
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

private theorem permOf_swapVals {n a b : Nat} (ha : a < n) (hb : b < n)
    {p : List Nat} (hp : PermOf n p) : PermOf n (swapVals a b p) := by
  have hLen : (swapVals a b p).length = n := by rw [length_swapVals, hp.1.1]
  refine ⟨⟨hLen, fun u w hu hw huw hEq => ?_⟩, fun k hk => ?_, fun v hv => ?_⟩
  · rw [getAt_swapVals a b p u (by rw [hp.1.1]; exact hu),
        getAt_swapVals a b p w (by rw [hp.1.1]; exact hw)] at hEq
    have hNe : getAt u p ≠ getAt w p := hp.1.2 u w hu hw huw
    by_cases hu1 : getAt u p = a <;> by_cases hw1 : getAt w p = a
    · exact hNe (hu1.trans hw1.symm)
    · rw [ite_eq_left hu1, ite_eq_right hw1] at hEq
      by_cases hw2 : getAt w p = b
      · rw [ite_eq_left hw2] at hEq; exact hNe (hu1.trans (hEq.symm.trans hw2.symm))
      · rw [ite_eq_right hw2] at hEq; exact hw2 hEq.symm
    · rw [ite_eq_right hu1, ite_eq_left hw1] at hEq
      by_cases hu2 : getAt u p = b
      · rw [ite_eq_left hu2] at hEq; exact hNe (hu2.trans (hEq.symm.trans hw1.symm))
      · rw [ite_eq_right hu2] at hEq; exact hu2 hEq
    · rw [ite_eq_right hu1, ite_eq_right hw1] at hEq
      by_cases hu2 : getAt u p = b <;> by_cases hw2 : getAt w p = b
      · exact hNe (hu2.trans hw2.symm)
      · rw [ite_eq_left hu2, ite_eq_right hw2] at hEq; exact hw1 hEq.symm
      · rw [ite_eq_right hu2, ite_eq_left hw2] at hEq; exact hu1 hEq
      · rw [ite_eq_right hu2, ite_eq_right hw2] at hEq; exact hNe hEq
  · rw [getAt_swapVals a b p k (by rw [hp.1.1]; exact hk)]
    by_cases h1 : getAt k p = a
    · rw [ite_eq_left h1]; exact hb
    · rw [ite_eq_right h1]
      by_cases h2 : getAt k p = b
      · rw [ite_eq_left h2]; exact ha
      · rw [ite_eq_right h2]; exact hp.2.1 k hk
  · let v' := if v = a then b else if v = b then a else v
    have hv'Lt : v' < n := by
      dsimp only [v']
      by_cases h1 : v = a
      · rw [ite_eq_left h1]; exact hb
      · rw [ite_eq_right h1]
        by_cases h2 : v = b
        · rw [ite_eq_left h2]; exact ha
        · rw [ite_eq_right h2]; exact hv
    have hPos := hp.2.2 v' hv'Lt
    have hGet := getAt_findIndex p v' (by rw [hp.1.1]; exact hPos)
    have hGetS : getAt (findIndex v' p) (swapVals a b p) = v := by
      rw [getAt_swapVals a b p (findIndex v' p) (by rw [hp.1.1]; exact hPos), hGet]
      by_cases h1 : v = a
      · have hv' : v' = b := by dsimp only [v']; rw [ite_eq_left h1]
        rw [hv']
        by_cases hab : b = a
        · rw [ite_eq_left hab, h1, hab]
        · rw [ite_eq_right hab, ite_eq_left rfl, h1]
      · by_cases h2 : v = b
        · have hv' : v' = a := by dsimp only [v']; rw [ite_eq_right h1, ite_eq_left h2]
          rw [hv', ite_eq_left rfl, h2]
        · have hv' : v' = v := by dsimp only [v']; rw [ite_eq_right h1, ite_eq_right h2]
          rw [hv', ite_eq_right h1, ite_eq_right h2]
    have hLe := findIndex_le_of_getAt (swapVals a b p) (findIndex v' p) (by rw [hLen]; exact hPos)
    rw [hGetS] at hLe; omega0

private theorem findIndex_swapVals_left {n a b : Nat} (ha : a < n) (hb : b < n)
    {p : List Nat} (hp : PermOf n p) :
    findIndex a (swapVals a b p) = findIndex b p := by
  have hPos := hp.2.2 b hb
  refine findIndex_eq_of_getAt (permOf_swapVals ha hb hp) hPos ?_
  rw [getAt_swapVals a b p (findIndex b p) (by rw [hp.1.1]; exact hPos),
      getAt_findIndex p b (by rw [hp.1.1]; exact hPos)]
  by_cases hba : b = a
  · rw [ite_eq_left hba, hba]
  · rw [ite_eq_right hba, ite_eq_left rfl]

private theorem findIndex_swapVals_right {n a b : Nat} (ha : a < n) (hb : b < n)
    {p : List Nat} (hp : PermOf n p) :
    findIndex b (swapVals a b p) = findIndex a p := by
  have hPos := hp.2.2 a ha
  refine findIndex_eq_of_getAt (permOf_swapVals ha hb hp) hPos ?_
  rw [getAt_swapVals a b p (findIndex a p) (by rw [hp.1.1]; exact hPos),
      getAt_findIndex p a (by rw [hp.1.1]; exact hPos), ite_eq_left rfl]

private theorem findIndex_swapVals_other {n a b v : Nat} (ha : a < n) (hb : b < n) (hv : v < n)
    (hva : v ≠ a) (hvb : v ≠ b) {p : List Nat} (hp : PermOf n p) :
    findIndex v (swapVals a b p) = findIndex v p := by
  have hPos := hp.2.2 v hv
  refine findIndex_eq_of_getAt (permOf_swapVals ha hb hp) hPos ?_
  rw [getAt_swapVals a b p (findIndex v p) (by rw [hp.1.1]; exact hPos),
      getAt_findIndex p v (by rw [hp.1.1]; exact hPos), ite_eq_right hva, ite_eq_right hvb]

private theorem allPermOf_addHInsert {n : Nat} {p : List Nat} (hp : PermOf n p)
    (c : BivLaurentInt) :
    ∀ {ys : List (List Nat × BivLaurentInt)}, AllPermOf n ys →
      AllPermOf n (addHInsert p c ys)
  | [], _ => by
      rw [addHInsert.eq_1]
      by_cases hc : c = BivariateInt.zero
      · rw [ite_eq_left hc]; trivial
      · rw [ite_eq_right hc]; exact ⟨hp, trivial⟩
  | (p2, c2) :: rest, ⟨hp2, hRest⟩ => by
      rw [addHInsert.eq_2]
      cases listNatLt p p2 with
      | true =>
          dsimp only
          by_cases hc : c = BivariateInt.zero
          · rw [ite_eq_left hc]; exact ⟨hp2, hRest⟩
          · rw [ite_eq_right hc]; exact ⟨hp, hp2, hRest⟩
      | false =>
          dsimp only
          by_cases hEq : p = p2
          · rw [ite_eq_left hEq]
            by_cases hs : BivariateInt.add c c2 = BivariateInt.zero
            · rw [ite_eq_left hs]; exact hRest
            · rw [ite_eq_right hs]; exact ⟨hp, hRest⟩
          · rw [ite_eq_right hEq]
            exact ⟨hp2, allPermOf_addHInsert hp c hRest⟩

private theorem allPermOf_addHTerms {n : Nat} :
    ∀ {xs ys : List (List Nat × BivLaurentInt)},
      AllPermOf n xs → AllPermOf n ys → AllPermOf n (addHTerms xs ys)
  | [], _, _, hY => hY
  | (_p, c) :: xs, _ys, ⟨hp, hXs⟩, hY =>
      allPermOf_addHTerms (xs := xs) hXs (allPermOf_addHInsert hp c hY)

private theorem allPermOf_scaleHTerms {n : Nat} (s : BivLaurentInt) :
    ∀ {xs : List (List Nat × BivLaurentInt)},
      AllPermOf n xs → AllPermOf n (scaleHTerms s xs)
  | [], _ => trivial
  | (p, c) :: rest, ⟨hp, hRest⟩ => by
      rw [scaleHTerms.eq_2]
      dsimp only
      by_cases hz : BivariateInt.mul s c = BivariateInt.zero
      · rw [ite_eq_left hz]; exact allPermOf_scaleHTerms s hRest
      · rw [ite_eq_right hz]; exact ⟨hp, allPermOf_scaleHTerms s hRest⟩

private theorem allPermOf_linExtH {n m : Nat} {f : List Nat → HeckeElem}
    (hf : ∀ p, PermOf n p → AllPermOf m (f p).terms) :
    ∀ {xs : List (List Nat × BivLaurentInt)},
      AllPermOf n xs → AllPermOf m (linExtH f xs).terms
  | [], _ => trivial
  | (p, c) :: _rest, ⟨hp, hRest⟩ =>
      allPermOf_addHTerms (allPermOf_scaleHTerms c (hf p hp)) (allPermOf_linExtH hf hRest)

private theorem allPermOf_applyLinH {n m : Nat} {f : List Nat → HeckeElem}
    (hf : ∀ p, PermOf n p → AllPermOf m (f p).terms) {x : HeckeElem}
    (hx : AllPermOf n x.terms) : AllPermOf m (applyLinH f x).terms :=
  allPermOf_linExtH hf hx

private theorem allPermOf_genPos {n : Nat} (i : Nat) {x : HeckeElem}
    (hx : AllPermOf n x.terms) : AllPermOf n (heckeGenPos i x).terms := by
  refine allPermOf_applyLinH (fun p hp => ?_) hx
  unfold heckeGenPosBasis
  by_cases hLt : getAt i p < getAt (i + 1) p
  · rw [ite_eq_left hLt]; exact ⟨permOf_swapAt hp, trivial⟩
  · rw [ite_eq_right hLt]
    exact allPermOf_addHTerms ⟨permOf_swapAt hp, trivial⟩
      (allPermOf_scaleHTerms _ (allPermOf_basis hp))

private theorem allPermOf_genNeg {n : Nat} (i : Nat) {x : HeckeElem}
    (hx : AllPermOf n x.terms) : AllPermOf n (heckeGenNeg i x).terms := by
  refine allPermOf_applyLinH (fun p hp => ?_) hx
  unfold heckeGenNegBasis
  by_cases hLt : getAt i p < getAt (i + 1) p
  · rw [ite_eq_left hLt]
    exact allPermOf_addHTerms ⟨permOf_swapAt hp, trivial⟩
      (allPermOf_scaleHTerms _ (allPermOf_basis hp))
  · rw [ite_eq_right hLt]; exact ⟨permOf_swapAt hp, trivial⟩

private theorem allPermOf_braidStep {n : Nat} (g : Generator n) {x : HeckeElem}
    (hx : AllPermOf n x.terms) : AllPermOf n (heckeBraidStep g x).terms := by
  unfold heckeBraidStep
  cases g.sign with
  | positive => exact allPermOf_scaleHTerms _ (allPermOf_genPos g.index.val hx)
  | negative => exact allPermOf_scaleHTerms _ (allPermOf_genNeg g.index.val hx)

private theorem allPermOf_heckeWord {n : Nat} (w : Word n) {x : HeckeElem}
    (hx : AllPermOf n x.terms) : AllPermOf n (heckeWord w x).terms := by
  induction w generalizing x with
  | nil => exact hx
  | cons g rest ih => exact ih (allPermOf_braidStep g hx)

private theorem allPermOf_braidHecke {n : Nat} (w : Word n) :
    AllPermOf n (braidHecke w).terms :=
  allPermOf_heckeWord w ⟨permOf_idPerm n, trivial⟩

private theorem allPermOf_applyDescendingGens {n : Nat} :
    ∀ (count startIdx : Nat) {x : HeckeElem},
      AllPermOf n x.terms → AllPermOf n (applyDescendingGens count startIdx x).terms
  | 0, _, _, hx => hx
  | count + 1, startIdx, _, hx =>
      allPermOf_applyDescendingGens count (startIdx - 1) (allPermOf_genPos startIdx hx)

private theorem applyLinH_congr_permOf {n : Nat} {f g : List Nat → HeckeElem}
    (hFg : ∀ p, PermOf n p → f p = g p) :
    ∀ {xs : List (List Nat × BivLaurentInt)}, AllPermOf n xs →
      linExtH f xs = linExtH g xs
  | [], _ => rfl
  | (p, c) :: rest, ⟨hp, hRest⟩ => by
      change heckeAdd (heckeScale c (f p)) (linExtH f rest) =
        heckeAdd (heckeScale c (g p)) (linExtH g rest)
      rw [hFg p hp, applyLinH_congr_permOf hFg hRest]

private theorem applyLinH_congr_elem_permOf {n : Nat} {f g : List Nat → HeckeElem}
    (hFg : ∀ p, PermOf n p → f p = g p) {x : HeckeElem} (hx : AllPermOf n x.terms) :
    applyLinH f x = applyLinH g x :=
  applyLinH_congr_permOf hFg hx

/-- Canonical algebra embedding `H_m → H_{m + 1}` sending `T_p ↦ T_{p ++ [m]}`. -/
@[expose] def embedHecke (m : Nat) (x : HeckeElem) : HeckeElem :=
  applyLinH (fun p => heckeBasis (p ++ [m])) x

private theorem embedHecke_basis (m : Nat) (p : List Nat) :
    embedHecke m (heckeBasis p) = heckeBasis (p ++ [m]) :=
  applyLinH_basis _ p

private theorem embedHecke_add (m : Nat) (x y : HeckeElem) :
    embedHecke m (heckeAdd x y) = heckeAdd (embedHecke m x) (embedHecke m y) :=
  applyLinH_add _ x y

private theorem embedHecke_scale (m : Nat) (s : BivLaurentInt) (x : HeckeElem) :
    embedHecke m (heckeScale s x) = heckeScale s (embedHecke m x) :=
  applyLinH_scale _ s x

private theorem allPermOf_embedHecke {m : Nat} {x : HeckeElem} (hx : AllPermOf m x.terms) :
    AllPermOf (m + 1) (embedHecke m x).terms :=
  allPermOf_applyLinH (fun _ hp => allPermOf_basis (permOf_append_last hp)) hx

private theorem swapAt_append_of_lt {i : Nat} :
    ∀ (p : List Nat) (v : Nat), i + 1 < p.length → swapAt i (p ++ [v]) = swapAt i p ++ [v]
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | [_], _, h => False.elim (by dsimp [List.length] at h; omega0)
  | a :: b :: rest, v, h => by
      cases i with
      | zero => rfl
      | succ i' =>
          change a :: swapAt i' ((b :: rest) ++ [v]) = a :: (swapAt i' (b :: rest) ++ [v])
          rw [swapAt_append_of_lt (b :: rest) v (Nat.lt_of_succ_lt_succ h)]

private theorem heckeGenPos_embed {m i : Nat} (hi : i + 1 < m) {x : HeckeElem}
    (hx : AllPermOf m x.terms) :
    heckeGenPos i (embedHecke m x) = embedHecke m (heckeGenPos i x) := by
  unfold heckeGenPos embedHecke
  rw [applyLinH_comp_elem, applyLinH_comp_elem]
  refine applyLinH_congr_elem_permOf (fun p hp => ?_) hx
  rw [applyLinH_basis]
  unfold heckeGenPosBasis
  have hLen : i + 1 < p.length := by rw [hp.1.1]; exact hi
  rw [getAt_append_lt p [m] i (by omega0), getAt_append_lt p [m] (i + 1) hLen,
      swapAt_append_of_lt p m hLen]
  by_cases hLt : getAt i p < getAt (i + 1) p
  · rw [ite_eq_left hLt, ite_eq_left hLt, applyLinH_basis]
  · rw [ite_eq_right hLt, ite_eq_right hLt, applyLinH_add, applyLinH_basis,
        applyLinH_scale, applyLinH_basis]

private theorem heckeGenNeg_eq_pos_sub (i : Nat) (x : HeckeElem) :
    heckeGenNeg i x = heckeAdd (heckeGenPos i x) (heckeScale (BivariateInt.neg (zPow 1)) x) := by
  have hBasis : ∀ p, heckeGenNegBasis i p =
      heckeAdd (heckeGenPosBasis i p) (heckeScale (BivariateInt.neg (zPow 1)) (heckeBasis p)) := by
    intro p
    unfold heckeGenNegBasis heckeGenPosBasis
    by_cases hLt : getAt i p < getAt (i + 1) p
    · rw [ite_eq_left hLt, ite_eq_left hLt]
    · rw [ite_eq_right hLt, ite_eq_right hLt]
      refine hecke_ext (fun q => ?_)
      rw [coeffH_add, coeffH_add, coeffH_scale, coeffH_scale, BivariateInt.add_assoc,
          BivariateInt.neg_mul, BivariateInt.add_neg, BivariateInt.add_zero]
  unfold heckeGenNeg heckeGenPos applyLinH
  have hAux : ∀ xs : List (List Nat × BivLaurentInt),
      linExtH (heckeGenNegBasis i) xs =
        heckeAdd (linExtH (heckeGenPosBasis i) xs)
          (heckeScale (BivariateInt.neg (zPow 1)) (linExtH heckeBasis xs)) := by
    intro xs
    induction xs with
    | nil =>
        change heckeZero = heckeAdd heckeZero (heckeScale (BivariateInt.neg (zPow 1)) heckeZero)
        rw [heckeScale_heckeZero, heckeAdd_zero]
    | cons hd tl ih =>
        rcases hd with ⟨p, c⟩
        change heckeAdd (heckeScale c (heckeGenNegBasis i p)) (linExtH (heckeGenNegBasis i) tl) =
          heckeAdd (heckeAdd (heckeScale c (heckeGenPosBasis i p)) (linExtH (heckeGenPosBasis i) tl))
            (heckeScale (BivariateInt.neg (zPow 1))
              (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl)))
        rw [hBasis p, ih, heckeScale_add, heckeScale_add, heckeScale_scale, heckeScale_scale,
            BivariateInt.mul_comm c (BivariateInt.neg (zPow 1))]
        refine hecke_ext (fun q => ?_)
        repeat rw [coeffH_add]
        refine BivariateInt.ext (fun ev ez => ?_)
        repeat rw [BivariateInt.coeff_add]
        omega0
  have hLinId : linExtH heckeBasis x.terms = x := by
    have hT : ∀ {xs : List (List Nat × BivLaurentInt)}, isCanH xs = true →
        ∀ q, coeffH q (linExtH heckeBasis xs) = coeffHTerms q xs := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons hd tl ih =>
          rcases hd with ⟨p, c⟩
          intro hCan q
          have ⟨_, hRest⟩ := and_true_iff.mp hCan
          change coeffH q (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl)) =
            if q = p then c else coeffHTerms q tl
          rw [coeffH_add, coeffH_scale, coeffH_basis, ih (isCanH_of_from hRest) q]
          by_cases hq : q = p
          · rw [ite_eq_left hq, ite_eq_left hq, BivariateInt.mul_one]
            have hZ : coeffHTerms q tl = BivariateInt.zero := by
              rw [hq]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p) hRest
            rw [hZ, BivariateInt.add_zero]
          · rw [ite_eq_right hq, ite_eq_right hq, BivariateInt.mul_zero, BivariateInt.zero_add]
    exact hecke_ext (fun q => hT x.canonical q)
  rw [hAux x.terms, hLinId]

private theorem heckeGenNeg_embed {m i : Nat} (hi : i + 1 < m) {x : HeckeElem}
    (hx : AllPermOf m x.terms) :
    heckeGenNeg i (embedHecke m x) = embedHecke m (heckeGenNeg i x) := by
  rw [heckeGenNeg_eq_pos_sub, heckeGenNeg_eq_pos_sub, embedHecke_add, embedHecke_scale,
      heckeGenPos_embed hi hx]

private theorem heckeBraidStep_liftGenerator {m : Nat} (g : Generator m) {x : HeckeElem}
    (hx : AllPermOf m x.terms) :
    heckeBraidStep (liftGenerator g) (embedHecke m x) = embedHecke m (heckeBraidStep g x) := by
  have hi : g.index.val + 1 < m := by have := g.index.isLt; omega0
  unfold heckeBraidStep liftGenerator
  cases g.sign with
  | positive =>
      dsimp only
      rw [heckeGenPos_embed hi hx, embedHecke_scale]
  | negative =>
      dsimp only
      rw [heckeGenNeg_embed hi hx, embedHecke_scale]

private theorem braidHecke_liftWord {m : Nat} (w : Word m) :
    braidHecke (liftWord w) = embedHecke m (braidHecke w) := by
  have hAux : ∀ (u : Word m) (x : HeckeElem), AllPermOf m x.terms →
      heckeWord (liftWord u) (embedHecke m x) = embedHecke m (heckeWord u x) := by
    intro u
    induction u with
    | nil => intro _ _; rfl
    | cons g rest ih =>
        intro x hx
        change heckeWord (liftWord rest) (heckeBraidStep (liftGenerator g) (embedHecke m x)) =
          embedHecke m (heckeWord rest (heckeBraidStep g x))
        rw [heckeBraidStep_liftGenerator g hx, ih _ (allPermOf_braidStep g hx)]
  unfold braidHecke
  have hOne : heckeOne (m + 1) = embedHecke m (heckeOne m) := by
    unfold heckeOne
    change heckeBasis (idPerm m ++ [m]) = embedHecke m (heckeBasis (idPerm m))
    exact (embedHecke_basis m (idPerm m)).symm
  rw [hOne]
  exact hAux w (heckeOne m) (allPermOf_basis (permOf_idPerm m))

/-- Ocneanu conditional expectation basis map `E_m : H_{m + 1} → H_m` (for `m ≥ 1`). -/
@[expose] def condExpBasis (m : Nat) (p : List Nat) : HeckeElem :=
  let k := findIndex m p
  if k = m then
    heckeScale ocneanuMu (heckeBasis (deleteVal m p))
  else
    heckeScale (vPow (-1)) (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis (deleteVal m p)))

/-- Ocneanu conditional expectation `E_m : H_{m + 1} → H_m` satisfying
`ocneanuTrace (m + 1) x = ocneanuTrace m (condExp m x)` for every `m ≥ 1`. -/
@[expose] def condExp (m : Nat) (x : HeckeElem) : HeckeElem :=
  applyLinH (condExpBasis m) x

private theorem condExp_add (m : Nat) (x y : HeckeElem) :
    condExp m (heckeAdd x y) = heckeAdd (condExp m x) (condExp m y) :=
  applyLinH_add _ x y

private theorem condExp_scale (m : Nat) (s : BivLaurentInt) (x : HeckeElem) :
    condExp m (heckeScale s x) = heckeScale s (condExp m x) :=
  applyLinH_scale _ s x

private theorem condExp_basis (m : Nat) (p : List Nat) :
    condExp m (heckeBasis p) = condExpBasis m p :=
  applyLinH_basis _ p

private theorem allPermOf_condExp {m : Nat} {x : HeckeElem} (hx : AllPermOf (m + 1) x.terms) :
    AllPermOf m (condExp m x).terms := by
  refine allPermOf_applyLinH (fun p hp => ?_) hx
  unfold condExpBasis
  by_cases hk : findIndex m p = m
  · rw [ite_eq_left hk]
    exact allPermOf_scaleHTerms _ ⟨permOf_deleteVal hp, trivial⟩
  · rw [ite_eq_right hk]
    exact allPermOf_scaleHTerms _
      (allPermOf_applyDescendingGens _ _ ⟨permOf_deleteVal hp, trivial⟩)

private theorem ocneanuTrace_succ (m : Nat) (hm : 1 ≤ m) (x : HeckeElem) :
    ocneanuTrace (m + 1) x = ocneanuTrace m (condExp m x) := by
  cases m with
  | zero => exact False.elim (by omega0)
  | succ k =>
      unfold condExp
      rw [ocneanuTrace_eq_traceList, ocneanuTrace_applyLinH]
      have hCongr : ∀ (f g : List Nat → BivLaurentInt), (∀ p, f p = g p) →
          ∀ xs : List (List Nat × BivLaurentInt), traceList f xs = traceList g xs := by
        intro f g hfg xs
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
            rcases hd with ⟨p, c⟩
            change BivariateInt.add (BivariateInt.mul c (f p)) (traceList f tl) =
              BivariateInt.add (BivariateInt.mul c (g p)) (traceList g tl)
            rw [hfg p, ih]
      refine hCongr _ _ (fun p => ?_) x.terms
      unfold condExpBasis
      change (if findIndex (k + 1) p = k + 1 then
          BivariateInt.mul ocneanuMu (ocneanuTrace (k + 1) (heckeBasis (deleteVal (k + 1) p)))
        else
          BivariateInt.mul (vPow (-1))
            (ocneanuTrace (k + 1)
              (applyDescendingGens (k + 1 - 1 - findIndex (k + 1) p) (k + 1 - 2)
                (heckeBasis (deleteVal (k + 1) p))))) = _
      by_cases hk : findIndex (k + 1) p = k + 1
      · rw [ite_eq_left hk, ite_eq_left hk, ocneanuTrace_scale]
      · rw [ite_eq_right hk, ite_eq_right hk, ocneanuTrace_scale]

private theorem condExp_embed (m : Nat) {x : HeckeElem} (hx : AllPermOf m x.terms) :
    condExp m (embedHecke m x) = heckeScale ocneanuMu x := by
  unfold condExp embedHecke
  rw [applyLinH_comp_elem]
  have hEq : applyLinH (fun p => applyLinH (condExpBasis m) (heckeBasis (p ++ [m]))) x =
      applyLinH (fun p => heckeScale ocneanuMu (heckeBasis p)) x := by
    refine applyLinH_congr_elem_permOf (fun p hp => ?_) hx
    rw [applyLinH_basis]
    unfold condExpBasis
    have hFind : findIndex m (p ++ [m]) = m := by
      rw [findIndex_append_of_lt p (fun k hk => hp.2.1 k (by rw [← hp.1.1]; exact hk)), hp.1.1]
    have hDel : deleteVal m (p ++ [m]) = p :=
      deleteVal_append_of_lt p (fun k hk => hp.2.1 k (by rw [← hp.1.1]; exact hk))
    rw [ite_eq_left hFind, hDel]
  rw [hEq]
  have hAux : ∀ xs : List (List Nat × BivLaurentInt),
      linExtH (fun p => heckeScale ocneanuMu (heckeBasis p)) xs =
        heckeScale ocneanuMu (linExtH heckeBasis xs) := by
    intro xs
    induction xs with
    | nil => exact (heckeScale_heckeZero ocneanuMu).symm
    | cons hd tl ih =>
        rcases hd with ⟨p, c⟩
        change heckeAdd (heckeScale c (heckeScale ocneanuMu (heckeBasis p)))
            (linExtH (fun q => heckeScale ocneanuMu (heckeBasis q)) tl) =
          heckeScale ocneanuMu (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl))
        rw [ih, heckeScale_add, heckeScale_scale, heckeScale_scale, BivariateInt.mul_comm]
  have hLinId : linExtH heckeBasis x.terms = x := by
    have hT : ∀ {xs : List (List Nat × BivLaurentInt)}, isCanH xs = true →
        ∀ q, coeffH q (linExtH heckeBasis xs) = coeffHTerms q xs := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons hd tl ih =>
          rcases hd with ⟨p, c⟩
          intro hCan q
          have ⟨_, hRest⟩ := and_true_iff.mp hCan
          change coeffH q (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl)) =
            if q = p then c else coeffHTerms q tl
          rw [coeffH_add, coeffH_scale, coeffH_basis, ih (isCanH_of_from hRest) q]
          by_cases hq : q = p
          · rw [ite_eq_left hq, ite_eq_left hq, BivariateInt.mul_one]
            have hZ : coeffHTerms q tl = BivariateInt.zero := by
              rw [hq]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p) hRest
            rw [hZ, BivariateInt.add_zero]
          · rw [ite_eq_right hq, ite_eq_right hq, BivariateInt.mul_zero, BivariateInt.zero_add]
    exact hecke_ext (fun q => hT x.canonical q)
  change linExtH (fun p => heckeScale ocneanuMu (heckeBasis p)) x.terms = heckeScale ocneanuMu x
  rw [hAux x.terms, hLinId]

private theorem condExp_embed_top (m : Nat) (hm : 1 ≤ m) {x : HeckeElem}
    (hx : AllPermOf m x.terms) :
    condExp m (heckeGenPos (m - 1) (embedHecke m x)) = heckeScale (vPow (-1)) x := by
  unfold condExp heckeGenPos embedHecke
  rw [applyLinH_comp_elem, applyLinH_comp_elem]
  have hEq : applyLinH (fun p => applyLinH (fun q => applyLinH (condExpBasis m)
      (heckeGenPosBasis (m - 1) q)) (heckeBasis (p ++ [m]))) x =
      applyLinH (fun p => heckeScale (vPow (-1)) (heckeBasis p)) x := by
    refine applyLinH_congr_elem_permOf (fun p hp => ?_) hx
    rw [applyLinH_basis]
    unfold heckeGenPosBasis
    have hLen : (p ++ [m]).length = m + 1 := by rw [Append.length_append, hp.1.1]; rfl
    have hG1 : getAt (m - 1) (p ++ [m]) = getAt (m - 1) p :=
      getAt_append_lt p [m] (m - 1) (by rw [hp.1.1]; omega0)
    have hG2 : getAt (m - 1 + 1) (p ++ [m]) = m := by
      have hM : m - 1 + 1 = m := by omega0
      rw [hM, getAt_append_right p [m] m (by rw [hp.1.1]; exact Nat.le_refl _)]
      have hSub : m - p.length = 0 := by rw [hp.1.1]; omega0
      rw [hSub]; rfl
    have hLt : getAt (m - 1) (p ++ [m]) < getAt (m - 1 + 1) (p ++ [m]) := by
      rw [hG1, hG2]; exact hp.2.1 (m - 1) (by omega0)
    rw [ite_eq_left hLt, applyLinH_basis]
    unfold condExpBasis
    have hPermQ : PermOf (m + 1) (swapAt (m - 1) (p ++ [m])) := permOf_swapAt (permOf_append_last hp)
    have hFind : findIndex m (swapAt (m - 1) (p ++ [m])) = m - 1 := by
      refine findIndex_eq_of_getAt hPermQ (by omega0) ?_
      rw [getAt_swapAt_left (m - 1) (p ++ [m]) (by rw [hLen]; omega0), hG2]
    have hNe : findIndex m (swapAt (m - 1) (p ++ [m])) ≠ m := by rw [hFind]; omega0
    rw [ite_eq_right hNe, hFind]
    have hZero : m - 1 - (m - 1) = 0 := by omega0
    rw [hZero]
    have hDel : deleteVal m (swapAt (m - 1) (p ++ [m])) = p := by
      have hPermD := permOf_deleteVal hPermQ
      refine list_ext_getAt (by rw [hPermD.1.1, hp.1.1]) (fun j hj => ?_)
      rw [hPermD.1.1] at hj
      by_cases hJ : j < m - 1
      · rw [getAt_deleteVal_lt _ j (by rw [hFind]; exact hJ),
            getAt_swapAt_ne (m - 1) j (p ++ [m]) (by omega0) (by omega0),
            getAt_append_lt p [m] j (by rw [hp.1.1]; omega0)]
      · have hJEq : j = m - 1 := by omega0
        rw [hJEq, getAt_deleteVal_ge _ (m - 1) (by rw [hFind]; exact Nat.le_refl _),
            getAt_swapAt_right (m - 1) (p ++ [m]) (by rw [hLen]; omega0), hG1]
    rw [hDel]; rfl
  rw [hEq]
  have hAux : ∀ xs : List (List Nat × BivLaurentInt),
      linExtH (fun p => heckeScale (vPow (-1)) (heckeBasis p)) xs =
        heckeScale (vPow (-1)) (linExtH heckeBasis xs) := by
    intro xs
    induction xs with
    | nil => exact (heckeScale_heckeZero (vPow (-1))).symm
    | cons hd tl ih =>
        rcases hd with ⟨p, c⟩
        change heckeAdd (heckeScale c (heckeScale (vPow (-1)) (heckeBasis p)))
            (linExtH (fun q => heckeScale (vPow (-1)) (heckeBasis q)) tl) =
          heckeScale (vPow (-1)) (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl))
        rw [ih, heckeScale_add, heckeScale_scale, heckeScale_scale, BivariateInt.mul_comm]
  have hLinId : linExtH heckeBasis x.terms = x := by
    have hT : ∀ {xs : List (List Nat × BivLaurentInt)}, isCanH xs = true →
        ∀ q, coeffH q (linExtH heckeBasis xs) = coeffHTerms q xs := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons hd tl ih =>
          rcases hd with ⟨p, c⟩
          intro hCan q
          have ⟨_, hRest⟩ := and_true_iff.mp hCan
          change coeffH q (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl)) =
            if q = p then c else coeffHTerms q tl
          rw [coeffH_add, coeffH_scale, coeffH_basis, ih (isCanH_of_from hRest) q]
          by_cases hq : q = p
          · rw [ite_eq_left hq, ite_eq_left hq, BivariateInt.mul_one]
            have hZ : coeffHTerms q tl = BivariateInt.zero := by
              rw [hq]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p) hRest
            rw [hZ, BivariateInt.add_zero]
          · rw [ite_eq_right hq, ite_eq_right hq, BivariateInt.mul_zero, BivariateInt.zero_add]
    exact hecke_ext (fun q => hT x.canonical q)
  change linExtH (fun p => heckeScale (vPow (-1)) (heckeBasis p)) x.terms = heckeScale (vPow (-1)) x
  rw [hAux x.terms, hLinId]

private theorem vPow_neg1_sub_z_mul_mu :
    BivariateInt.add (vPow (-1)) (BivariateInt.mul (BivariateInt.neg (zPow 1)) ocneanuMu) = vPow 1 := by
  decide

private theorem condExp_embed_top_neg (m : Nat) (hm : 1 ≤ m) {x : HeckeElem}
    (hx : AllPermOf m x.terms) :
    condExp m (heckeGenNeg (m - 1) (embedHecke m x)) = heckeScale (vPow 1) x := by
  rw [heckeGenNeg_eq_pos_sub, condExp_add, condExp_scale, condExp_embed_top m hm hx,
      condExp_embed m hx, heckeScale_scale]
  refine hecke_ext (fun q => ?_)
  rw [coeffH_add, coeffH_scale, coeffH_scale, coeffH_scale, ← BivariateInt.add_mul,
      vPow_neg1_sub_z_mul_mu]

/-- **Positive and negative Markov stabilization invariance** of the HOMFLY-PT polynomial:
`homflyPoly (Markov.stabilize c hn sign) = homflyPoly c`. -/
theorem homflyPoly_stabilize (c : Closure) (hn : 0 < c.strands) (sign : CrossingSign) :
    homflyPoly (Markov.stabilize c hn sign) = homflyPoly c := by
  rcases c with ⟨m, w⟩
  unfold homflyPoly Markov.stabilize Markov.stabilizeWord braidHecke
  dsimp only at hn ⊢
  rw [heckeWord_append]
  have hLift : heckeWord (liftWord w) (heckeOne (m + 1)) = embedHecke m (braidHecke w) :=
    braidHecke_liftWord w
  rw [hLift, ocneanuTrace_succ m hn]
  have hPerm : AllPermOf m (braidHecke w).terms := allPermOf_braidHecke w
  change ocneanuTrace m (condExp m (heckeBraidStep (stabilizeGenerator m hn sign)
      (embedHecke m (braidHecke w)))) = ocneanuTrace m (braidHecke w)
  unfold heckeBraidStep stabilizeGenerator
  cases sign with
  | positive =>
      dsimp only
      rw [condExp_scale, condExp_embed_top m hn hPerm, heckeScale_scale,
          BivariateInt.vPow_mul]
      change ocneanuTrace m (heckeScale (vPow 0) (braidHecke w)) = ocneanuTrace m (braidHecke w)
      rw [BivariateInt.vPow_zero, heckeScale_one]
  | negative =>
      dsimp only
      rw [condExp_scale, condExp_embed_top_neg m hn hPerm, heckeScale_scale,
          BivariateInt.vPow_mul]
      change ocneanuTrace m (heckeScale (vPow 0) (braidHecke w)) = ocneanuTrace m (braidHecke w)
      rw [BivariateInt.vPow_zero, heckeScale_one]

/-! ## Left Hecke action, conditional-expectation bimodule laws, and full Markov invariance -/

/-- Left action of the Hecke generator `g_i` (`g_i · T_p`) on a single basis permutation `p`:
- if `findIndex i p < findIndex (i + 1) p`: `T_{s_i · p}`,
- else: `T_{s_i · p} + z · T_p`. -/
@[expose] def heckeLeftGenPosBasis (i : Nat) (p : List Nat) : HeckeElem :=
  let q := swapVals i (i + 1) p
  if findIndex i p < findIndex (i + 1) p then heckeBasis q
  else heckeAdd (heckeBasis q) (heckeScale (zPow 1) (heckeBasis p))

/-- Left action of the Hecke generator `g_i` on `x : HeckeElem`. -/
@[expose] def heckeLeftGenPos (i : Nat) (x : HeckeElem) : HeckeElem :=
  applyLinH (heckeLeftGenPosBasis i) x

/-- Left action of `g_i⁻¹ = g_i - z` on `x : HeckeElem`. -/
@[expose] def heckeLeftGenNeg (i : Nat) (x : HeckeElem) : HeckeElem :=
  heckeAdd (heckeLeftGenPos i x) (heckeScale (BivariateInt.neg (zPow 1)) x)

/-- Left action of a braid generator `σ_i^{±1}` in `H_n(v, z)`. -/
@[expose] def heckeLeftBraidStep {n : Nat} (g : Generator n) (x : HeckeElem) : HeckeElem :=
  match g.sign with
  | .positive => heckeScale (vPow 1) (heckeLeftGenPos g.index.val x)
  | .negative => heckeScale (vPow (-1)) (heckeLeftGenNeg g.index.val x)

private theorem heckeLeftGenPos_add (i : Nat) (x y : HeckeElem) :
    heckeLeftGenPos i (heckeAdd x y) = heckeAdd (heckeLeftGenPos i x) (heckeLeftGenPos i y) :=
  applyLinH_add _ x y

private theorem heckeLeftGenPos_scale (i : Nat) (s : BivLaurentInt) (x : HeckeElem) :
    heckeLeftGenPos i (heckeScale s x) = heckeScale s (heckeLeftGenPos i x) :=
  applyLinH_scale _ s x

private theorem heckeLeftGenPos_basis (i : Nat) (p : List Nat) :
    heckeLeftGenPos i (heckeBasis p) = heckeLeftGenPosBasis i p :=
  applyLinH_basis _ p

private theorem allPermOf_leftGenPos {n i : Nat} (hi : i + 1 < n) {x : HeckeElem}
    (hx : AllPermOf n x.terms) : AllPermOf n (heckeLeftGenPos i x).terms := by
  refine allPermOf_applyLinH (fun p hp => ?_) hx
  unfold heckeLeftGenPosBasis
  have hpS := permOf_swapVals (a := i) (b := i + 1) (by omega0) hi hp
  by_cases hLt : findIndex i p < findIndex (i + 1) p
  · rw [ite_eq_left hLt]; exact (allPermOf_basis hpS)
  · rw [ite_eq_right hLt]
    exact allPermOf_addHTerms (allPermOf_basis hpS) (allPermOf_scaleHTerms _ (allPermOf_basis hp))

private theorem heckeGenPos_sq {n i : Nat} (hi : i + 1 < n) {x : HeckeElem}
    (hx : AllPermOf n x.terms) :
    heckeGenPos i (heckeGenPos i x) = heckeAdd x (heckeScale (zPow 1) (heckeGenPos i x)) := by
  have hBasis : ∀ p, PermOf n p →
      heckeGenPos i (heckeGenPosBasis i p) =
        heckeAdd (heckeBasis p) (heckeScale (zPow 1) (heckeGenPosBasis i p)) := by
    intro p hp
    have hLen : i + 1 < p.length := by rw [hp.1.1]; exact hi
    have hNe : getAt i p ≠ getAt (i + 1) p := hp.1.2 i (i + 1) (by omega0) hi (by omega0)
    unfold heckeGenPosBasis
    by_cases hLt : getAt i p < getAt (i + 1) p
    · rw [ite_eq_left hLt, heckeGenPos_basis]
      unfold heckeGenPosBasis
      rw [getAt_swapAt_left i p hLen, getAt_swapAt_right i p hLen]
      have hNotLt : ¬(getAt (i + 1) p < getAt i p) := by omega0
      rw [ite_eq_right hNotLt, swapAt_swapAt]
    · rw [ite_eq_right hLt, heckeGenPos_add, heckeGenPos_scale, heckeGenPos_basis, heckeGenPos_basis]
      unfold heckeGenPosBasis
      rw [getAt_swapAt_left i p hLen, getAt_swapAt_right i p hLen]
      have hGt : getAt (i + 1) p < getAt i p := by omega0
      rw [ite_eq_left hGt, ite_eq_right hLt, swapAt_swapAt]
  have hStep : ∀ {xs : List (List Nat × BivLaurentInt)}, AllPermOf n xs →
      heckeGenPos i (linExtH (heckeGenPosBasis i) xs) =
        heckeAdd (linExtH heckeBasis xs)
          (heckeScale (zPow 1) (linExtH (heckeGenPosBasis i) xs)) := by
    intro xs
    induction xs with
    | nil =>
        intro _
        change heckeGenPos i heckeZero = heckeAdd heckeZero (heckeScale (zPow 1) heckeZero)
        rw [heckeScale_heckeZero, heckeAdd_zero]; rfl
    | cons hd tl ih =>
        rcases hd with ⟨p, c⟩
        intro ⟨hp, hRest⟩
        change heckeGenPos i (heckeAdd (heckeScale c (heckeGenPosBasis i p))
            (linExtH (heckeGenPosBasis i) tl)) =
          heckeAdd (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl))
            (heckeScale (zPow 1) (heckeAdd (heckeScale c (heckeGenPosBasis i p))
              (linExtH (heckeGenPosBasis i) tl)))
        rw [heckeGenPos_add, heckeGenPos_scale, hBasis p hp, ih hRest,
            heckeScale_add, heckeScale_add, heckeScale_scale, heckeScale_scale,
            BivariateInt.mul_comm c (zPow 1)]
        refine hecke_ext (fun q => ?_)
        repeat rw [coeffH_add]
        refine BivariateInt.ext (fun ev ez => ?_)
        repeat rw [BivariateInt.coeff_add]
        omega0
  have hLinId : linExtH heckeBasis x.terms = x := by
    have hT : ∀ {xs : List (List Nat × BivLaurentInt)}, isCanH xs = true →
        ∀ q, coeffH q (linExtH heckeBasis xs) = coeffHTerms q xs := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons hd tl ih =>
          rcases hd with ⟨p, c⟩
          intro hCan q
          have ⟨_, hRest⟩ := and_true_iff.mp hCan
          change coeffH q (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl)) =
            if q = p then c else coeffHTerms q tl
          rw [coeffH_add, coeffH_scale, coeffH_basis, ih (isCanH_of_from hRest) q]
          by_cases hq : q = p
          · rw [ite_eq_left hq, ite_eq_left hq, BivariateInt.mul_one]
            have hZ : coeffHTerms q tl = BivariateInt.zero := by
              rw [hq]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p) hRest
            rw [hZ, BivariateInt.add_zero]
          · rw [ite_eq_right hq, ite_eq_right hq, BivariateInt.mul_zero, BivariateInt.zero_add]
    exact hecke_ext (fun q => hT x.canonical q)
  have hMain := hStep hx
  rw [hLinId] at hMain
  exact hMain

private theorem heckeGenPos_far_comm {i j : Nat} (hFar : i + 1 < j ∨ j + 1 < i) (x : HeckeElem) :
    heckeGenPos i (heckeGenPos j x) = heckeGenPos j (heckeGenPos i x) := by
  unfold heckeGenPos
  rw [applyLinH_comp_elem, applyLinH_comp_elem]
  refine applyLinH_congr_all (fun p => ?_) x
  cases hFar with
  | inl h => exact (heckeGenBasis_far_comm (i := i) (j := j) h .positive .positive p).symm
  | inr h => exact heckeGenBasis_far_comm (i := j) (j := i) h .positive .positive p

private theorem heckeGenPos_braid {n i : Nat} (hi : i + 2 < n) {x : HeckeElem}
    (hx : AllPermOf n x.terms) :
    heckeGenPos i (heckeGenPos (i + 1) (heckeGenPos i x)) =
      heckeGenPos (i + 1) (heckeGenPos i (heckeGenPos (i + 1) x)) := by
  unfold heckeGenPos
  rw [applyLinH_comp_elem, applyLinH_comp_elem, applyLinH_comp_elem, applyLinH_comp_elem]
  refine applyLinH_congr_elem_permOf (fun p hp => ?_) hx
  have hB := heckeGenPos_braid_basis hi hp.1
  unfold heckeGenPos at hB
  rw [applyLinH_basis, applyLinH_basis] at hB
  rw [← applyLinH_comp_elem, ← applyLinH_comp_elem]
  exact hB

private theorem swapAt_swapVals_comm (j a b : Nat) (p : List Nat) :
    swapAt j (swapVals a b p) = swapVals a b (swapAt j p) := by
  induction p generalizing j with
  | nil => cases j <;> rfl
  | cons x rest ih =>
      cases j with
      | zero =>
          cases rest with
          | nil => rfl
          | cons y tl => rfl
      | succ j' =>
          change _ :: swapAt j' (swapVals a b rest) = _ :: swapVals a b (swapAt j' rest)
          rw [ih j']

private theorem swapPair_lt_iff {k u v : Nat} (hNe : u ≠ v)
    (hNot1 : ¬(u = k ∧ v = k + 1)) (hNot2 : ¬(u = k + 1 ∧ v = k)) :
    ((if u = k then k + 1 else if u = k + 1 then k else u) <
      (if v = k then k + 1 else if v = k + 1 then k else v)) ↔ u < v := by
  by_cases hu1 : u = k
  · rw [ite_eq_left hu1]
    have hv1 : v ≠ k := fun h => hNe (hu1.trans h.symm)
    have hv2 : v ≠ k + 1 := fun h => hNot1 ⟨hu1, h⟩
    rw [ite_eq_right hv1, ite_eq_right hv2]
    exact ⟨fun h => by omega0, fun h => by omega0⟩
  · rw [ite_eq_right hu1]
    by_cases hu2 : u = k + 1
    · rw [ite_eq_left hu2]
      have hv1 : v ≠ k := fun h => hNot2 ⟨hu2, h⟩
      have hv2 : v ≠ k + 1 := fun h => hNe (hu2.trans h.symm)
      rw [ite_eq_right hv1, ite_eq_right hv2]
      exact ⟨fun h => by omega0, fun h => by omega0⟩
    · rw [ite_eq_right hu2]
      by_cases hv1 : v = k
      · rw [ite_eq_left hv1]
        exact ⟨fun h => by omega0, fun h => by omega0⟩
      · rw [ite_eq_right hv1]
        by_cases hv2 : v = k + 1
        · rw [ite_eq_left hv2]
          exact ⟨fun h => by omega0, fun h => by omega0⟩
        · rw [ite_eq_right hv2]

private theorem heckeLeftGenPos_genPos_comm_basis {n i j : Nat} (hi : i + 1 < n) (hj : j + 1 < n)
    {p : List Nat} (hp : PermOf n p) :
    heckeLeftGenPos i (heckeGenPos j (heckeBasis p)) =
      heckeGenPos j (heckeLeftGenPos i (heckeBasis p)) := by
  have hLen : j + 1 < p.length := by rw [hp.1.1]; exact hj
  have hLenS : j + 1 < (swapVals i (i + 1) p).length := by rw [length_swapVals]; exact hLen
  have hpR : PermOf n (swapAt j p) := permOf_swapAt hp
  have hpL : PermOf n (swapVals i (i + 1) p) := permOf_swapVals (by omega0) hi hp
  have hComm : swapAt j (swapVals i (i + 1) p) = swapVals i (i + 1) (swapAt j p) :=
    swapAt_swapVals_comm j i (i + 1) p
  let a := getAt j p
  let b := getAt (j + 1) p
  have habNe : a ≠ b := hp.1.2 j (j + 1) (by omega0) hj (by omega0)
  by_cases hCase1 : a = i ∧ b = i + 1
  · have hEqSwap : swapVals i (i + 1) p = swapAt j p := by
      refine list_ext_getAt (by rw [length_swapVals, length_swapAt]) (fun k hk => ?_)
      rw [length_swapVals, hp.1.1] at hk
      rw [getAt_swapVals i (i + 1) p k (by rw [hp.1.1]; exact hk)]
      by_cases hk1 : k = j
      · rw [hk1, getAt_swapAt_left j p hLen]
        change (if a = i then i + 1 else if a = i + 1 then i else a) = b
        rw [ite_eq_left hCase1.1, hCase1.2]
      · by_cases hk2 : k = j + 1
        · rw [hk2, getAt_swapAt_right j p hLen]
          change (if b = i then i + 1 else if b = i + 1 then i else b) = a
          rw [ite_eq_right (by omega0 : b ≠ i), ite_eq_left hCase1.2, hCase1.1]
        · rw [getAt_swapAt_ne j k p hk1 hk2]
          have hNe1 : getAt k p ≠ i := fun h => hp.1.2 k j hk (by omega0) hk1 (h.trans hCase1.1.symm)
          have hNe2 : getAt k p ≠ i + 1 := fun h => hp.1.2 k (j + 1) hk hj hk2 (h.trans hCase1.2.symm)
          rw [ite_eq_right hNe1, ite_eq_right hNe2]
    have hFi : findIndex i p = j := findIndex_eq_of_getAt hp (by omega0) hCase1.1
    have hFi1 : findIndex (i + 1) p = j + 1 := findIndex_eq_of_getAt hp hj hCase1.2
    have hLtV : getAt j p < getAt (j + 1) p := by change a < b; omega0
    have hLtI : findIndex i p < findIndex (i + 1) p := by omega0
    rw [heckeGenPos_basis, heckeLeftGenPos_basis]
    unfold heckeGenPosBasis heckeLeftGenPosBasis
    rw [ite_eq_left hLtV, ite_eq_left hLtI, heckeLeftGenPos_basis, heckeGenPos_basis]
    unfold heckeLeftGenPosBasis heckeGenPosBasis
    have hFiR : findIndex i (swapAt j p) = j + 1 :=
      findIndex_eq_of_getAt hpR hj (by rw [getAt_swapAt_right j p hLen]; exact hCase1.1)
    have hFi1R : findIndex (i + 1) (swapAt j p) = j :=
      findIndex_eq_of_getAt hpR (by omega0) (by rw [getAt_swapAt_left j p hLen]; exact hCase1.2)
    have hNotLtI : ¬(findIndex i (swapAt j p) < findIndex (i + 1) (swapAt j p)) := by omega0
    have hNotLtV : ¬(getAt j (swapVals i (i + 1) p) < getAt (j + 1) (swapVals i (i + 1) p)) := by
      rw [hEqSwap, getAt_swapAt_left j p hLen, getAt_swapAt_right j p hLen]
      change ¬(b < a); omega0
    rw [ite_eq_right hNotLtI, ite_eq_right hNotLtV, hEqSwap, swapAt_swapAt,
        ← hEqSwap, swapVals_swapVals, hEqSwap]
  · by_cases hCase2 : a = i + 1 ∧ b = i
    · have hEqSwap : swapVals i (i + 1) p = swapAt j p := by
        refine list_ext_getAt (by rw [length_swapVals, length_swapAt]) (fun k hk => ?_)
        rw [length_swapVals, hp.1.1] at hk
        rw [getAt_swapVals i (i + 1) p k (by rw [hp.1.1]; exact hk)]
        by_cases hk1 : k = j
        · rw [hk1, getAt_swapAt_left j p hLen]
          change (if a = i then i + 1 else if a = i + 1 then i else a) = b
          rw [ite_eq_right (by omega0 : a ≠ i), ite_eq_left hCase2.1, hCase2.2]
        · by_cases hk2 : k = j + 1
          · rw [hk2, getAt_swapAt_right j p hLen]
            change (if b = i then i + 1 else if b = i + 1 then i else b) = a
            rw [ite_eq_left hCase2.2, hCase2.1]
          · rw [getAt_swapAt_ne j k p hk1 hk2]
            have hNe1 : getAt k p ≠ i := fun h => hp.1.2 k (j + 1) hk hj hk2 (h.trans hCase2.2.symm)
            have hNe2 : getAt k p ≠ i + 1 := fun h => hp.1.2 k j hk (by omega0) hk1 (h.trans hCase2.1.symm)
            rw [ite_eq_right hNe1, ite_eq_right hNe2]
      have hFi : findIndex i p = j + 1 := findIndex_eq_of_getAt hp hj hCase2.2
      have hFi1 : findIndex (i + 1) p = j := findIndex_eq_of_getAt hp (by omega0) hCase2.1
      have hNotLtV : ¬(getAt j p < getAt (j + 1) p) := by change ¬(a < b); omega0
      have hNotLtI : ¬(findIndex i p < findIndex (i + 1) p) := by omega0
      rw [heckeGenPos_basis, heckeLeftGenPos_basis]
      unfold heckeGenPosBasis heckeLeftGenPosBasis
      rw [ite_eq_right hNotLtV, ite_eq_right hNotLtI,
          heckeLeftGenPos_add, heckeLeftGenPos_scale, heckeLeftGenPos_basis, heckeLeftGenPos_basis,
          heckeGenPos_add, heckeGenPos_scale, heckeGenPos_basis, heckeGenPos_basis]
      unfold heckeLeftGenPosBasis heckeGenPosBasis
      have hFiR : findIndex i (swapAt j p) = j :=
        findIndex_eq_of_getAt hpR (by omega0) (by rw [getAt_swapAt_left j p hLen]; exact hCase2.2)
      have hFi1R : findIndex (i + 1) (swapAt j p) = j + 1 :=
        findIndex_eq_of_getAt hpR hj (by rw [getAt_swapAt_right j p hLen]; exact hCase2.1)
      have hLtIR : findIndex i (swapAt j p) < findIndex (i + 1) (swapAt j p) := by omega0
      have hLtVL : getAt j (swapVals i (i + 1) p) < getAt (j + 1) (swapVals i (i + 1) p) := by
        rw [hEqSwap, getAt_swapAt_left j p hLen, getAt_swapAt_right j p hLen]
        change b < a; omega0
      rw [ite_eq_left hLtIR, ite_eq_right hNotLtI, ite_eq_left hLtVL, ite_eq_right hNotLtV,
          hEqSwap, swapAt_swapAt, ← hEqSwap, swapVals_swapVals, hEqSwap]
    · have hSameOrderVal :
          (getAt j (swapVals i (i + 1) p) < getAt (j + 1) (swapVals i (i + 1) p)) ↔
          (getAt j p < getAt (j + 1) p) := by
        rw [getAt_swapVals i (i + 1) p j (by omega0), getAt_swapVals i (i + 1) p (j + 1) hLen]
        exact swapPair_lt_iff habNe hCase1 hCase2
      have hSameOrderIdx :
          (findIndex i (swapAt j p) < findIndex (i + 1) (swapAt j p)) ↔
          (findIndex i p < findIndex (i + 1) p) := by
        have hMove : ∀ v, v < n → findIndex v (swapAt j p) =
            if findIndex v p = j then j + 1
            else if findIndex v p = j + 1 then j
            else findIndex v p := fun v hv => by
          have hPos := hp.2.2 v hv
          have hG := getAt_findIndex p v (by rw [hp.1.1]; exact hPos)
          by_cases h1 : findIndex v p = j
          · rw [ite_eq_left h1]
            exact findIndex_eq_of_getAt hpR hj (by rw [getAt_swapAt_right j p hLen, ← h1, hG])
          · rw [ite_eq_right h1]
            by_cases h2 : findIndex v p = j + 1
            · rw [ite_eq_left h2]
              exact findIndex_eq_of_getAt hpR (by omega0) (by rw [getAt_swapAt_left j p hLen, ← h2, hG])
            · rw [ite_eq_right h2]
              exact findIndex_eq_of_getAt hpR hPos (by rw [getAt_swapAt_ne j _ p h1 h2, hG])
        rw [hMove i (by omega0), hMove (i + 1) hi]
        have hNotBoth1 : ¬(findIndex i p = j ∧ findIndex (i + 1) p = j + 1) := by
          intro ⟨h1, h2⟩
          exact hCase1 ⟨by
              show getAt j p = i; rw [← h1]
              exact getAt_findIndex p i (by rw [hp.1.1]; exact hp.2.2 i (by omega0)),
            by
              show getAt (j + 1) p = i + 1; rw [← h2]
              exact getAt_findIndex p (i + 1) (by rw [hp.1.1]; exact hp.2.2 (i + 1) hi)⟩
        have hNotBoth2 : ¬(findIndex i p = j + 1 ∧ findIndex (i + 1) p = j) := by
          intro ⟨h1, h2⟩
          exact hCase2 ⟨by
              show getAt j p = i + 1; rw [← h2]
              exact getAt_findIndex p (i + 1) (by rw [hp.1.1]; exact hp.2.2 (i + 1) hi),
            by
              show getAt (j + 1) p = i; rw [← h1]
              exact getAt_findIndex p i (by rw [hp.1.1]; exact hp.2.2 i (by omega0))⟩
        have hNeF : findIndex i p ≠ findIndex (i + 1) p := by
          intro hEq
          have h1 := getAt_findIndex p i (by rw [hp.1.1]; exact hp.2.2 i (by omega0))
          have h2 := getAt_findIndex p (i + 1) (by rw [hp.1.1]; exact hp.2.2 (i + 1) hi)
          rw [hEq, h2] at h1; omega0
        exact swapPair_lt_iff hNeF hNotBoth1 hNotBoth2
      rw [heckeGenPos_basis, heckeLeftGenPos_basis]
      unfold heckeGenPosBasis heckeLeftGenPosBasis
      by_cases hV : getAt j p < getAt (j + 1) p <;> by_cases hI : findIndex i p < findIndex (i + 1) p
      · rw [ite_eq_left hV, ite_eq_left hI, heckeLeftGenPos_basis, heckeGenPos_basis]
        unfold heckeLeftGenPosBasis heckeGenPosBasis
        rw [ite_eq_left (hSameOrderIdx.mpr hI), ite_eq_left (hSameOrderVal.mpr hV), hComm]
      · rw [ite_eq_left hV, ite_eq_right hI, heckeLeftGenPos_basis,
            heckeGenPos_add, heckeGenPos_scale, heckeGenPos_basis, heckeGenPos_basis]
        unfold heckeLeftGenPosBasis heckeGenPosBasis
        rw [ite_eq_right (fun h => hI (hSameOrderIdx.mp h)),
            ite_eq_left (hSameOrderVal.mpr hV), ite_eq_left hV, hComm]
      · rw [ite_eq_right hV, ite_eq_left hI, heckeGenPos_basis,
            heckeLeftGenPos_add, heckeLeftGenPos_scale, heckeLeftGenPos_basis, heckeLeftGenPos_basis]
        unfold heckeLeftGenPosBasis heckeGenPosBasis
        rw [ite_eq_left (hSameOrderIdx.mpr hI), ite_eq_left hI,
            ite_eq_right (fun h => hV (hSameOrderVal.mp h)), hComm]
      · rw [ite_eq_right hV, ite_eq_right hI,
            heckeLeftGenPos_add, heckeLeftGenPos_scale, heckeLeftGenPos_basis, heckeLeftGenPos_basis,
            heckeGenPos_add, heckeGenPos_scale, heckeGenPos_basis, heckeGenPos_basis]
        unfold heckeLeftGenPosBasis heckeGenPosBasis
        rw [ite_eq_right (fun h => hI (hSameOrderIdx.mp h)), ite_eq_right hI,
            ite_eq_right (fun h => hV (hSameOrderVal.mp h)), ite_eq_right hV, hComm]
        refine hecke_ext (fun q => ?_)
        repeat first | rw [coeffH_add] | rw [coeffH_scale]
        repeat rw [BivariateInt.mul_add]
        refine BivariateInt.ext (fun ev ez => ?_)
        repeat rw [BivariateInt.coeff_add]
        omega0

private theorem heckeLeftGenPos_genPos_comm {n i j : Nat} (hi : i + 1 < n) (hj : j + 1 < n)
    {x : HeckeElem} (hx : AllPermOf n x.terms) :
    heckeLeftGenPos i (heckeGenPos j x) = heckeGenPos j (heckeLeftGenPos i x) := by
  unfold heckeLeftGenPos heckeGenPos
  rw [applyLinH_comp_elem, applyLinH_comp_elem]
  refine applyLinH_congr_elem_permOf (fun p hp => ?_) hx
  have h := heckeLeftGenPos_genPos_comm_basis hi hj hp
  unfold heckeLeftGenPos heckeGenPos at h
  rw [applyLinH_basis, applyLinH_basis] at h
  exact h

private theorem heckeLeftGenPos_applyDescendingGens {n i : Nat} (hi : i + 1 < n) :
    ∀ (count startIdx : Nat), startIdx + 1 < n → ∀ {x : HeckeElem}, AllPermOf n x.terms →
      heckeLeftGenPos i (applyDescendingGens count startIdx x) =
        applyDescendingGens count startIdx (heckeLeftGenPos i x)
  | 0, _, _, _, _ => rfl
  | count + 1, startIdx, hStart, x, hx => by
      change heckeLeftGenPos i (applyDescendingGens count (startIdx - 1) (heckeGenPos startIdx x)) =
        applyDescendingGens count (startIdx - 1) (heckeGenPos startIdx (heckeLeftGenPos i x))
      rw [heckeLeftGenPos_applyDescendingGens hi count (startIdx - 1) (by omega0) (allPermOf_genPos startIdx hx),
          heckeLeftGenPos_genPos_comm hi hStart hx]

private theorem heckeLeftGenPos_heckeOne {n i : Nat} (hi : i + 1 < n) :
    heckeLeftGenPos i (heckeOne n) = heckeGenPos i (heckeOne n) := by
  unfold heckeOne
  rw [heckeLeftGenPos_basis, heckeGenPos_basis]
  unfold heckeLeftGenPosBasis heckeGenPosBasis
  have hp := permOf_idPerm n
  have hG1 : getAt i (idPerm n) = i := getAt_idPerm n i (by omega0)
  have hG2 : getAt (i + 1) (idPerm n) = i + 1 := getAt_idPerm n (i + 1) hi
  have hF1 : findIndex i (idPerm n) = i := findIndex_eq_of_getAt hp (by omega0) hG1
  have hF2 : findIndex (i + 1) (idPerm n) = i + 1 := findIndex_eq_of_getAt hp hi hG2
  rw [ite_eq_left (by rw [hF1, hF2]; omega0), ite_eq_left (by rw [hG1, hG2]; omega0)]
  congr 1
  refine list_ext_getAt (by rw [length_swapVals, length_swapAt]) (fun k hk => ?_)
  rw [length_swapVals, length_idPerm] at hk
  rw [getAt_swapVals i (i + 1) (idPerm n) k (by rw [length_idPerm]; exact hk), getAt_idPerm n k hk]
  by_cases h1 : k = i
  · rw [ite_eq_left h1, h1, getAt_swapAt_left i (idPerm n) (by rw [length_idPerm]; exact hi), hG2]
  · rw [ite_eq_right h1]
    by_cases h2 : k = i + 1
    · rw [ite_eq_left h2, h2, getAt_swapAt_right i (idPerm n) (by rw [length_idPerm]; exact hi), hG1]
    · rw [ite_eq_right h2, getAt_swapAt_ne i k (idPerm n) h1 h2, getAt_idPerm n k hk]

private theorem swapVals_append_lt {m a b : Nat} (ha : a < m) (hb : b < m) :
    ∀ p : List Nat, swapVals a b (p ++ [m]) = swapVals a b p ++ [m]
  | [] => by
      change [if m = a then b else if m = b then a else m] = [m]
      rw [ite_eq_right (by omega0 : m ≠ a), ite_eq_right (by omega0 : m ≠ b)]
  | x :: rest => congrArg (_ :: ·) (swapVals_append_lt ha hb rest)

private theorem heckeLeftGenPos_embed_embed_top {m : Nat} (hm : 1 ≤ m) {x : HeckeElem}
    (hx : AllPermOf (m - 1) x.terms) :
    heckeLeftGenPos (m - 1) (embedHecke m (embedHecke (m - 1) x)) =
      heckeGenPos (m - 1) (embedHecke m (embedHecke (m - 1) x)) := by
  unfold heckeLeftGenPos heckeGenPos embedHecke
  rw [applyLinH_comp_elem, applyLinH_comp_elem, applyLinH_comp_elem, applyLinH_comp_elem]
  refine applyLinH_congr_elem_permOf (fun p hp => ?_) hx
  rw [applyLinH_basis, applyLinH_basis, applyLinH_basis, applyLinH_basis]
  unfold heckeLeftGenPosBasis heckeGenPosBasis
  let q := (p ++ [m - 1]) ++ [m]
  have hp1 : PermOf m (p ++ [m - 1]) := by
    have h := permOf_append_last hp
    have hEq : m - 1 + 1 = m := by omega0
    rw [hEq] at h; exact h
  have hq : PermOf (m + 1) q := permOf_append_last hp1
  have hLen1 : (p ++ [m - 1]).length = m := hp1.1.1
  have hGm1 : getAt (m - 1) q = m - 1 := by
    rw [getAt_append_lt (p ++ [m - 1]) [m] (m - 1) (by rw [hLen1]; omega0),
        getAt_append_right p [m - 1] (m - 1) (by rw [hp.1.1]; exact Nat.le_refl _)]
    have hSub : m - 1 - p.length = 0 := by rw [hp.1.1]; omega0
    rw [hSub]; rfl
  have hGm : getAt m q = m := by
    rw [getAt_append_right (p ++ [m - 1]) [m] m (by rw [hLen1]; exact Nat.le_refl _)]
    have hSub : m - (p ++ [m - 1]).length = 0 := by rw [hLen1]; omega0
    rw [hSub]; rfl
  have hE : m - 1 + 1 = m := by omega0
  have hGm' : getAt (m - 1 + 1) q = m := by rw [hE]; exact hGm
  have hFm1 : findIndex (m - 1) q = m - 1 := findIndex_eq_of_getAt hq (by omega0) hGm1
  have hFm : findIndex (m - 1 + 1) q = m := by
    rw [hE]
    exact findIndex_eq_of_getAt hq (by omega0) hGm
  rw [ite_eq_left (by rw [hFm1, hFm]; omega0), ite_eq_left (by rw [hGm1, hGm']; omega0)]
  congr 1
  refine list_ext_getAt (by rw [length_swapVals, length_swapAt]) (fun k hk => ?_)
  rw [length_swapVals, hq.1.1] at hk
  rw [getAt_swapVals (m - 1) (m - 1 + 1) q k (by rw [hq.1.1]; exact hk)]
  by_cases h1 : k = m - 1
  · rw [h1, hGm1, ite_eq_left rfl, getAt_swapAt_left (m - 1) q (by rw [hq.1.1]; omega0), hGm', hE]
  · by_cases h2 : k = m
    · rw [h2, hGm, ite_eq_right (by omega0 : m ≠ m - 1), ite_eq_left hE.symm]
      have hSwR : getAt m (swapAt (m - 1) q) = getAt (m - 1) q := by
        rw [← hE]; exact getAt_swapAt_right (m - 1) q (by rw [hq.1.1]; omega0)
      rw [hSwR, hGm1]
    · have hkLt : k < m - 1 := by omega0
      have hGk : getAt k q = getAt k p := by
        rw [getAt_append_lt (p ++ [m - 1]) [m] k (by rw [hLen1]; omega0),
            getAt_append_lt p [m - 1] k (by rw [hp.1.1]; exact hkLt)]
      have hLtP := hp.2.1 k hkLt
      rw [hGk, ite_eq_right (by omega0 : getAt k p ≠ m - 1),
          ite_eq_right (by omega0 : getAt k p ≠ m - 1 + 1),
          getAt_swapAt_ne (m - 1) k q h1 (by omega0), hGk]

private theorem applyDescendingGens_far_comm {j : Nat} :
    ∀ (count startIdx : Nat),
      (startIdx + 1 < j ∨ j + count < startIdx) →
      ∀ (x : HeckeElem),
        applyDescendingGens count startIdx (heckeGenPos j x) =
          heckeGenPos j (applyDescendingGens count startIdx x)
  | 0, _, _, _ => rfl
  | count + 1, startIdx, hFar, x => by
      change applyDescendingGens count (startIdx - 1) (heckeGenPos startIdx (heckeGenPos j x)) =
        heckeGenPos j (applyDescendingGens count (startIdx - 1) (heckeGenPos startIdx x))
      have hStepFar : startIdx + 1 < j ∨ j + 1 < startIdx := by
        rcases hFar with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by omega0)
      rw [heckeGenPos_far_comm hStepFar x]
      refine applyDescendingGens_far_comm count (startIdx - 1) ?_ (heckeGenPos startIdx x)
      rcases hFar with h1 | h2
      · exact Or.inl (by omega0)
      · exact Or.inr (by omega0)

private theorem applyDescendingGens_append (c1 c2 startIdx : Nat) (hGe : c1 ≤ startIdx) (x : HeckeElem) :
    applyDescendingGens (c1 + c2) startIdx x =
      applyDescendingGens c2 (startIdx - c1) (applyDescendingGens c1 startIdx x) := by
  induction c1 generalizing startIdx x with
  | zero =>
      rw [Nat.zero_add, Nat.sub_zero]; rfl
  | succ c1' ih =>
      have hSum : c1' + 1 + c2 = (c1' + c2) + 1 := by omega0
      rw [hSum]
      change applyDescendingGens (c1' + c2) (startIdx - 1) (heckeGenPos startIdx x) =
        applyDescendingGens c2 (startIdx - (c1' + 1))
          (applyDescendingGens c1' (startIdx - 1) (heckeGenPos startIdx x))
      rw [ih (startIdx - 1) (by omega0) (heckeGenPos startIdx x)]
      have hSub : startIdx - 1 - c1' = startIdx - (c1' + 1) := by omega0
      rw [hSub]

private theorem applyDescendingGens_shift_genPos {m k j : Nat}
    (hkj : k < j) (hj : j + 1 < m) {x : HeckeElem} (hx : AllPermOf m x.terms) :
    applyDescendingGens (m - 1 - k) (m - 2) (heckeGenPos (j - 1) x) =
      heckeGenPos j (applyDescendingGens (m - 1 - k) (m - 2) x) := by
  let c1 := m - 2 - j
  let c2 := j - 1 - k
  have hSplit : m - 1 - k = c1 + (2 + c2) := by omega0
  rw [hSplit, applyDescendingGens_append c1 (2 + c2) (m - 2) (by omega0),
      applyDescendingGens_append c1 (2 + c2) (m - 2) (by omega0)]
  have hMidIdx : m - 2 - c1 = j := by omega0
  rw [hMidIdx]
  have hComm1 : applyDescendingGens c1 (m - 2) (heckeGenPos (j - 1) x) =
      heckeGenPos (j - 1) (applyDescendingGens c1 (m - 2) x) := by
    by_cases hc1 : c1 = 0
    · rw [hc1]; rfl
    · exact applyDescendingGens_far_comm c1 (m - 2) (Or.inr (by omega0)) x
  rw [hComm1]
  let y := applyDescendingGens c1 (m - 2) x
  have hy : AllPermOf m y.terms := allPermOf_applyDescendingGens c1 (m - 2) hx
  have hBraidStep : applyDescendingGens (2 + c2) j (heckeGenPos (j - 1) y) =
      applyDescendingGens c2 (j - 2) (heckeGenPos (j - 1) (heckeGenPos j (heckeGenPos (j - 1) y))) := by
    have h2 : 2 + c2 = (c2 + 1) + 1 := by omega0
    rw [h2]
    change applyDescendingGens (c2 + 1) (j - 1) (heckeGenPos j (heckeGenPos (j - 1) y)) = _
    change applyDescendingGens c2 (j - 1 - 1) (heckeGenPos (j - 1) (heckeGenPos j (heckeGenPos (j - 1) y))) = _
    have hSub : j - 1 - 1 = j - 2 := by omega0
    rw [hSub]
  have hBraidStep2 : applyDescendingGens (2 + c2) j y =
      applyDescendingGens c2 (j - 2) (heckeGenPos (j - 1) (heckeGenPos j y)) := by
    have h2 : 2 + c2 = (c2 + 1) + 1 := by omega0
    rw [h2]
    change applyDescendingGens (c2 + 1) (j - 1) (heckeGenPos j y) = _
    change applyDescendingGens c2 (j - 1 - 1) (heckeGenPos (j - 1) (heckeGenPos j y)) = _
    have hSub : j - 1 - 1 = j - 2 := by omega0
    rw [hSub]
  rw [hBraidStep, hBraidStep2]
  have hJ1 : j - 1 + 1 = j := by omega0
  have hBraid := heckeGenPos_braid (n := m) (i := j - 1) (by omega0) hy
  rw [hJ1] at hBraid
  rw [hBraid]
  by_cases hc2 : c2 = 0
  · rw [hc2]; rfl
  · exact applyDescendingGens_far_comm c2 (j - 2) (Or.inl (by omega0))
      (heckeGenPos (j - 1) (heckeGenPos j y))

private theorem applyDescendingGens_add (c s : Nat) (u v : HeckeElem) :
    applyDescendingGens c s (heckeAdd u v) =
      heckeAdd (applyDescendingGens c s u) (applyDescendingGens c s v) := by
  induction c generalizing s u v with
  | zero => rfl
  | succ c' ih =>
      change applyDescendingGens c' (s - 1) (heckeGenPos s (heckeAdd u v)) = _
      rw [heckeGenPos_add, ih]; rfl

private theorem applyDescendingGens_scale (c s : Nat) (sc : BivLaurentInt) (u : HeckeElem) :
    applyDescendingGens c s (heckeScale sc u) =
      heckeScale sc (applyDescendingGens c s u) := by
  induction c generalizing s u with
  | zero => rfl
  | succ c' ih =>
      change applyDescendingGens c' (s - 1) (heckeGenPos s (heckeScale sc u)) = _
      rw [heckeGenPos_scale, ih]; rfl

private theorem condExp_right_genPos {m j : Nat} (hj : j + 1 < m) {x : HeckeElem}
    (hx : AllPermOf (m + 1) x.terms) :
    condExp m (heckeGenPos j x) = heckeGenPos j (condExp m x) := by
  unfold condExp heckeGenPos
  rw [applyLinH_comp_elem, applyLinH_comp_elem]
  refine applyLinH_congr_elem_permOf (fun p hp => ?_) hx
  let k := findIndex m p
  let alpha := deleteVal m p
  have hpA : PermOf m alpha := permOf_deleteVal hp
  have hkLt : k < m + 1 := hp.2.2 m (Nat.lt_succ_self m)
  have hLen : (p.length) = m + 1 := hp.1.1
  have hpS : PermOf (m + 1) (swapAt j p) := permOf_swapAt hp
  by_cases hkm : k = m
  · have hPEq : p = alpha ++ [m] := by
      refine permOf_eq_of_deleteVal_findIndex hp (permOf_append_last hpA) ?_ ?_
      · exact (deleteVal_append_of_lt alpha (fun t ht => hpA.2.1 t (by rw [← hpA.1.1]; exact ht))).symm
      · rw [findIndex_append_of_lt alpha (fun t ht => hpA.2.1 t (by rw [← hpA.1.1]; exact ht)),
            hpA.1.1]; exact hkm
    have hEmb : heckeBasis p = embedHecke m (heckeBasis alpha) := by
      rw [embedHecke_basis, ← hPEq]
    have hL : applyLinH (condExpBasis m) (heckeGenPosBasis j p) =
        condExp m (heckeGenPos j (embedHecke m (heckeBasis alpha))) := by
      rw [← hEmb]; unfold condExp heckeGenPos; rw [applyLinH_basis]
    have hR : applyLinH (heckeGenPosBasis j) (condExpBasis m p) =
        heckeGenPos j (condExp m (embedHecke m (heckeBasis alpha))) := by
      rw [← hEmb]; unfold condExp heckeGenPos; rw [applyLinH_basis]
    rw [hL, hR, heckeGenPos_embed hj (allPermOf_basis hpA),
        condExp_embed m (allPermOf_genPos j (allPermOf_basis hpA)),
        condExp_embed m (allPermOf_basis hpA), heckeGenPos_scale]
  · have hkLtM : k < m := by omega0
    have hCondP : condExpBasis m p =
        heckeScale (vPow (-1)) (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis alpha)) := by
      unfold condExpBasis; rw [ite_eq_right hkm]
    rw [hCondP, applyLinH_scale]
    by_cases hLeft : j + 1 < k
    · have hFindS : findIndex m (swapAt j p) = k := by
        refine findIndex_eq_of_getAt hpS hkLt ?_
        rw [getAt_swapAt_ne j k p (by omega0) (by omega0),
            getAt_findIndex p m (by rw [hLen]; exact hkLt)]
      have hDelS : deleteVal m (swapAt j p) = swapAt j alpha := by
        have hpDS := permOf_deleteVal hpS
        refine list_ext_getAt (by rw [hpDS.1.1, length_swapAt, hpA.1.1]) (fun t ht => ?_)
        rw [hpDS.1.1] at ht
        by_cases htk : t < k
        · rw [getAt_deleteVal_lt _ t (by rw [hFindS]; exact htk)]
          by_cases h1 : t = j
          · rw [h1, getAt_swapAt_left j p (by rw [hLen]; omega0),
                getAt_swapAt_left j alpha (by rw [hpA.1.1]; exact hj),
                getAt_deleteVal_lt p (j + 1) hLeft]
          · by_cases h2 : t = j + 1
            · rw [h2, getAt_swapAt_right j p (by rw [hLen]; omega0),
                  getAt_swapAt_right j alpha (by rw [hpA.1.1]; exact hj),
                  getAt_deleteVal_lt p j (by omega0)]
            · rw [getAt_swapAt_ne j t p h1 h2, getAt_swapAt_ne j t alpha h1 h2,
                  getAt_deleteVal_lt p t htk]
        · rw [getAt_deleteVal_ge _ t (by rw [hFindS]; omega0),
              getAt_swapAt_ne j (t + 1) p (by omega0) (by omega0),
              getAt_swapAt_ne j t alpha (by omega0) (by omega0),
              getAt_deleteVal_ge p t (by omega0)]
      have hOrd : (getAt j p < getAt (j + 1) p) ↔ (getAt j alpha < getAt (j + 1) alpha) := by
        rw [getAt_deleteVal_lt p j (by omega0), getAt_deleteVal_lt p (j + 1) hLeft]
      have hCondS : condExpBasis m (swapAt j p) =
          heckeScale (vPow (-1)) (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis (swapAt j alpha))) := by
        unfold condExpBasis; rw [hFindS, ite_eq_right hkm, hDelS]
      have hFar : applyDescendingGens (m - 1 - k) (m - 2) (heckeGenPos j (heckeBasis alpha)) =
          heckeGenPos j (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis alpha)) := by
        by_cases h0 : m - 1 - k = 0
        · rw [h0]; rfl
        · exact applyDescendingGens_far_comm (m - 1 - k) (m - 2) (Or.inr (by omega0)) (heckeBasis alpha)
      change condExp m (heckeGenPosBasis j p) = heckeScale (vPow (-1))
        (heckeGenPos j (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis alpha)))
      rw [← hFar, heckeGenPos_basis]
      unfold heckeGenPosBasis
      by_cases hLt : getAt j p < getAt (j + 1) p
      · rw [ite_eq_left hLt, ite_eq_left (hOrd.mp hLt), condExp_basis, hCondS]
      · rw [ite_eq_right hLt, ite_eq_right (fun h => hLt (hOrd.mpr h)),
            condExp_add, condExp_scale, condExp_basis, condExp_basis, hCondS, hCondP,
            applyDescendingGens_add, applyDescendingGens_scale,
            heckeScale_add, heckeScale_scale, heckeScale_scale,
            BivariateInt.mul_comm (zPow 1) (vPow (-1))]
    · by_cases hRight : k < j
      · have hFindS : findIndex m (swapAt j p) = k := by
          refine findIndex_eq_of_getAt hpS hkLt ?_
          rw [getAt_swapAt_ne j k p (by omega0) (by omega0),
              getAt_findIndex p m (by rw [hLen]; exact hkLt)]
        have hDelS : deleteVal m (swapAt j p) = swapAt (j - 1) alpha := by
          have hpDS := permOf_deleteVal hpS
          refine list_ext_getAt (by rw [hpDS.1.1, length_swapAt, hpA.1.1]) (fun t ht => ?_)
          rw [hpDS.1.1] at ht
          by_cases htk : t < k
          · rw [getAt_deleteVal_lt _ t (by rw [hFindS]; exact htk),
                getAt_swapAt_ne j t p (by omega0) (by omega0),
                getAt_swapAt_ne (j - 1) t alpha (by omega0) (by omega0),
                getAt_deleteVal_lt p t htk]
          · rw [getAt_deleteVal_ge _ t (by rw [hFindS]; omega0)]
            by_cases h1 : t = j - 1
            · have hT1 : t + 1 = j := by omega0
              rw [hT1, getAt_swapAt_left j p (by rw [hLen]; omega0),
                  h1, getAt_swapAt_left (j - 1) alpha (by rw [hpA.1.1]; omega0),
                  getAt_deleteVal_ge p (j - 1 + 1) (by omega0)]
              have hJ1 : j - 1 + 1 + 1 = j + 1 := by omega0
              rw [hJ1]
            · by_cases h2 : t = j
              · have hJ1 : j - 1 + 1 = j := by omega0
                have hSwR : getAt j (swapAt (j - 1) alpha) = getAt (j - 1) alpha := by
                  rw [← hJ1]; exact getAt_swapAt_right (j - 1) alpha (by rw [hpA.1.1]; omega0)
                rw [h2, getAt_swapAt_right j p (by rw [hLen]; omega0),
                    hSwR, getAt_deleteVal_ge p (j - 1) (by omega0), hJ1]
              · rw [getAt_swapAt_ne j (t + 1) p (by omega0) (by omega0),
                    getAt_swapAt_ne (j - 1) t alpha h1 (by omega0),
                    getAt_deleteVal_ge p t (by omega0)]
        have hOrd : (getAt j p < getAt (j + 1) p) ↔
            (getAt (j - 1) alpha < getAt (j - 1 + 1) alpha) := by
          have hJ1 : j - 1 + 1 = j := by omega0
          rw [getAt_deleteVal_ge p (j - 1) (by omega0),
              getAt_deleteVal_ge p (j - 1 + 1) (by omega0), hJ1]
        have hCondS : condExpBasis m (swapAt j p) =
            heckeScale (vPow (-1))
              (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis (swapAt (j - 1) alpha))) := by
          unfold condExpBasis; rw [hFindS, ite_eq_right hkm, hDelS]
        have hShift := applyDescendingGens_shift_genPos hRight hj (x := heckeBasis alpha) (allPermOf_basis hpA)
        change condExp m (heckeGenPosBasis j p) = heckeScale (vPow (-1))
          (heckeGenPos j (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis alpha)))
        rw [← hShift, heckeGenPos_basis]
        unfold heckeGenPosBasis
        by_cases hLt : getAt j p < getAt (j + 1) p
        · rw [ite_eq_left hLt, ite_eq_left (hOrd.mp hLt), condExp_basis, hCondS]
        · rw [ite_eq_right hLt, ite_eq_right (fun h => hLt (hOrd.mpr h)),
              condExp_add, condExp_scale, condExp_basis, condExp_basis, hCondS, hCondP,
              applyDescendingGens_add, applyDescendingGens_scale,
              heckeScale_add, heckeScale_scale, heckeScale_scale,
              BivariateInt.mul_comm (zPow 1) (vPow (-1))]
      · by_cases hEq1 : k = j + 1
        · have hGm : getAt (j + 1) p = m := by
            rw [← hEq1]; exact getAt_findIndex p m (by rw [hLen]; exact hkLt)
          have hGjLt : getAt j p < m := by
            have hLt := hp.2.1 j (by omega0)
            have hNe : getAt j p ≠ m := by
              rw [← hGm]; exact hp.1.2 j (j + 1) (by omega0) (by omega0) (by omega0)
            omega0
          have hLt : getAt j p < getAt (j + 1) p := by rw [hGm]; exact hGjLt
          have hFindS : findIndex m (swapAt j p) = j := by
            refine findIndex_eq_of_getAt hpS (by omega0) ?_
            rw [getAt_swapAt_left j p (by rw [hLen]; omega0), hGm]
          have hDelS : deleteVal m (swapAt j p) = alpha := by
            have hpDS := permOf_deleteVal hpS
            refine list_ext_getAt (by rw [hpDS.1.1, hpA.1.1]) (fun t ht => ?_)
            rw [hpDS.1.1] at ht
            by_cases htj : t < j
            · rw [getAt_deleteVal_lt _ t (by rw [hFindS]; exact htj),
                  getAt_swapAt_ne j t p (by omega0) (by omega0),
                  getAt_deleteVal_lt p t (by omega0)]
            · by_cases hte : t = j
              · rw [hte, getAt_deleteVal_ge _ j (by rw [hFindS]; exact Nat.le_refl _),
                    getAt_swapAt_right j p (by rw [hLen]; omega0),
                    getAt_deleteVal_lt p j (by omega0)]
              · rw [getAt_deleteVal_ge _ t (by rw [hFindS]; omega0),
                    getAt_swapAt_ne j (t + 1) p (by omega0) (by omega0),
                    getAt_deleteVal_ge p t (by omega0)]
          change condExp m (heckeGenPosBasis j p) =
            heckeScale (vPow (-1)) (heckeGenPos j (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis alpha)))
          unfold heckeGenPosBasis
          rw [ite_eq_left hLt, condExp_basis]
          unfold condExpBasis
          rw [hFindS, ite_eq_right (by omega0 : j ≠ m), hDelS]
          have hCount : m - 1 - j = (m - 1 - k) + 1 := by omega0
          rw [hCount, applyDescendingGens_append (m - 1 - k) 1 (m - 2) (by omega0)]
          have hLastIdx : m - 2 - (m - 1 - k) = j := by omega0
          rw [hLastIdx]; rfl
        · have hEq0 : k = j := by omega0
          have hGm : getAt j p = m := by
            rw [← hEq0]; exact getAt_findIndex p m (by rw [hLen]; exact hkLt)
          have hGj1Lt : getAt (j + 1) p < m := by
            have hLt := hp.2.1 (j + 1) (by omega0)
            have hNe : getAt (j + 1) p ≠ m := by
              rw [← hGm]; exact hp.1.2 (j + 1) j (by omega0) (by omega0) (by omega0)
            omega0
          have hNotLt : ¬(getAt j p < getAt (j + 1) p) := by rw [hGm]; omega0
          have hFindS : findIndex m (swapAt j p) = j + 1 := by
            refine findIndex_eq_of_getAt hpS (by omega0) ?_
            rw [getAt_swapAt_right j p (by rw [hLen]; omega0), hGm]
          have hDelS : deleteVal m (swapAt j p) = alpha := by
            have hpDS := permOf_deleteVal hpS
            refine list_ext_getAt (by rw [hpDS.1.1, hpA.1.1]) (fun t ht => ?_)
            rw [hpDS.1.1] at ht
            by_cases htj : t < j
            · rw [getAt_deleteVal_lt _ t (by rw [hFindS]; omega0),
                  getAt_swapAt_ne j t p (by omega0) (by omega0),
                  getAt_deleteVal_lt p t (by omega0)]
            · by_cases hte : t = j
              · rw [hte, getAt_deleteVal_lt _ j (by rw [hFindS]; omega0),
                    getAt_swapAt_left j p (by rw [hLen]; omega0),
                    getAt_deleteVal_ge p j (by omega0)]
              · rw [getAt_deleteVal_ge _ t (by rw [hFindS]; omega0),
                    getAt_swapAt_ne j (t + 1) p (by omega0) (by omega0),
                    getAt_deleteVal_ge p t (by omega0)]
          change condExp m (heckeGenPosBasis j p) =
            heckeScale (vPow (-1)) (heckeGenPos j (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis alpha)))
          unfold heckeGenPosBasis
          rw [ite_eq_right hNotLt, condExp_add, condExp_scale, condExp_basis, condExp_basis]
          have hCondS : condExpBasis m (swapAt j p) =
              heckeScale (vPow (-1)) (applyDescendingGens (m - 1 - (j + 1)) (m - 2) (heckeBasis alpha)) := by
            unfold condExpBasis; rw [hFindS, ite_eq_right (by omega0 : j + 1 ≠ m), hDelS]
          rw [hCondS, hCondP]
          let u := applyDescendingGens (m - 1 - (j + 1)) (m - 2) (heckeBasis alpha)
          have hu : AllPermOf m u.terms := allPermOf_applyDescendingGens _ _ (allPermOf_basis hpA)
          have hStepU : applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis alpha) = heckeGenPos j u := by
            have hC : m - 1 - k = (m - 1 - (j + 1)) + 1 := by omega0
            rw [hC, applyDescendingGens_append (m - 1 - (j + 1)) 1 (m - 2) (by omega0)]
            have hIdx : m - 2 - (m - 1 - (j + 1)) = j := by omega0
            rw [hIdx]; rfl
          rw [hStepU, heckeGenPos_sq hj hu, heckeScale_add, heckeScale_scale, heckeScale_scale,
              BivariateInt.mul_comm (zPow 1) (vPow (-1))]

private theorem condExp_applyDescendingGens {m : Nat} :
    ∀ (count startIdx : Nat), startIdx + 1 < m → ∀ {x : HeckeElem}, AllPermOf (m + 1) x.terms →
      condExp m (applyDescendingGens count startIdx x) =
        applyDescendingGens count startIdx (condExp m x)
  | 0, _, _, _, _ => rfl
  | count + 1, startIdx, hStart, x, hx => by
      change condExp m (applyDescendingGens count (startIdx - 1) (heckeGenPos startIdx x)) =
        applyDescendingGens count (startIdx - 1) (heckeGenPos startIdx (condExp m x))
      rw [condExp_applyDescendingGens count (startIdx - 1) (by omega0) (allPermOf_genPos startIdx hx),
          condExp_right_genPos hStart hx]

private theorem condExp_left_genPos {m j : Nat} (hj : j + 1 < m) {x : HeckeElem}
    (hx : AllPermOf (m + 1) x.terms) :
    condExp m (heckeLeftGenPos j x) = heckeLeftGenPos j (condExp m x) := by
  unfold condExp heckeLeftGenPos
  rw [applyLinH_comp_elem, applyLinH_comp_elem]
  refine applyLinH_congr_elem_permOf (fun p hp => ?_) hx
  let k := findIndex m p
  let alpha := deleteVal m p
  have hpA : PermOf m alpha := permOf_deleteVal hp
  have hpS : PermOf (m + 1) (swapVals j (j + 1) p) := permOf_swapVals (by omega0) (by omega0) hp
  have hFindM : findIndex m (swapVals j (j + 1) p) = k :=
    findIndex_swapVals_other (by omega0) (by omega0) (Nat.lt_succ_self m) (by omega0) (by omega0) hp
  have hDelS : deleteVal m (swapVals j (j + 1) p) = swapVals j (j + 1) alpha := by
    have hpDS := permOf_deleteVal hpS
    refine list_ext_getAt (by rw [hpDS.1.1, length_swapVals, hpA.1.1]) (fun t ht => ?_)
    rw [hpDS.1.1] at ht
    rw [getAt_swapVals j (j + 1) alpha t (by rw [hpA.1.1]; exact ht)]
    by_cases htk : t < k
    · rw [getAt_deleteVal_lt _ t (by rw [hFindM]; exact htk),
          getAt_swapVals j (j + 1) p t (by rw [hp.1.1]; omega0),
          getAt_deleteVal_lt p t htk]
    · rw [getAt_deleteVal_ge _ t (by rw [hFindM]; omega0),
          getAt_swapVals j (j + 1) p (t + 1) (by rw [hp.1.1]; omega0),
          getAt_deleteVal_ge p t (by omega0)]
  have hFindVal : ∀ v, v < m → findIndex v alpha =
      if findIndex v p < k then findIndex v p else findIndex v p - 1 := fun v hv => by
    have hkLt : k < m + 1 := hp.2.2 m (Nat.lt_succ_self m)
    have hPos := hp.2.2 v (by omega0)
    have hG := getAt_findIndex p v (by rw [hp.1.1]; exact hPos)
    have hNe : findIndex v p ≠ k := by
      intro hEq
      have hM := getAt_findIndex p m (by rw [hp.1.1]; exact hkLt)
      rw [hEq, hM] at hG; omega0
    by_cases hLt : findIndex v p < k
    · rw [ite_eq_left hLt]
      exact findIndex_eq_of_getAt hpA (by omega0) (by rw [getAt_deleteVal_lt p _ hLt, hG])
    · rw [ite_eq_right hLt]
      refine findIndex_eq_of_getAt hpA (by omega0) ?_
      rw [getAt_deleteVal_ge p (findIndex v p - 1) (by omega0)]
      have hSub : findIndex v p - 1 + 1 = findIndex v p := by omega0
      rw [hSub, hG]
  have hOrd : (findIndex j p < findIndex (j + 1) p) ↔ (findIndex j alpha < findIndex (j + 1) alpha) := by
    rw [hFindVal j (by omega0), hFindVal (j + 1) hj]
    have hNe1 : findIndex j p ≠ k := by
      intro hEq
      have h1 := getAt_findIndex p j (by rw [hp.1.1]; exact hp.2.2 j (by omega0))
      have hM := getAt_findIndex p m (by rw [hp.1.1]; exact hp.2.2 m (Nat.lt_succ_self m))
      rw [hEq, hM] at h1; omega0
    have hNe2 : findIndex (j + 1) p ≠ k := by
      intro hEq
      have h1 := getAt_findIndex p (j + 1) (by rw [hp.1.1]; exact hp.2.2 (j + 1) (by omega0))
      have hM := getAt_findIndex p m (by rw [hp.1.1]; exact hp.2.2 m (Nat.lt_succ_self m))
      rw [hEq, hM] at h1; omega0
    by_cases h1 : findIndex j p < k <;> by_cases h2 : findIndex (j + 1) p < k
    · rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_left h1, ite_eq_right h2]; exact ⟨fun _ => by omega0, fun _ => by omega0⟩
    · rw [ite_eq_right h1, ite_eq_left h2]; exact ⟨fun _ => by omega0, fun _ => by omega0⟩
    · rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨fun _ => by omega0, fun _ => by omega0⟩
  change condExp m (heckeLeftGenPosBasis j p) = heckeLeftGenPos j (condExpBasis m p)
  by_cases hkm : k = m
  · have hCP : condExpBasis m p = heckeScale ocneanuMu (heckeBasis alpha) := by
      unfold condExpBasis; rw [ite_eq_left hkm]
    have hCS : condExpBasis m (swapVals j (j + 1) p) =
        heckeScale ocneanuMu (heckeBasis (swapVals j (j + 1) alpha)) := by
      unfold condExpBasis; rw [hFindM, ite_eq_left hkm, hDelS]
    rw [hCP, heckeLeftGenPos_scale, heckeLeftGenPos_basis]
    unfold heckeLeftGenPosBasis
    by_cases hLt : findIndex j p < findIndex (j + 1) p
    · rw [ite_eq_left hLt, ite_eq_left (hOrd.mp hLt), condExp_basis, hCS]
    · rw [ite_eq_right hLt, ite_eq_right (fun h => hLt (hOrd.mpr h)),
          condExp_add, condExp_scale, condExp_basis, condExp_basis, hCS, hCP,
          heckeScale_add, heckeScale_scale, heckeScale_scale,
          BivariateInt.mul_comm (zPow 1) ocneanuMu]
  · have hCP : condExpBasis m p =
        heckeScale (vPow (-1)) (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis alpha)) := by
      unfold condExpBasis; rw [ite_eq_right hkm]
    have hCS : condExpBasis m (swapVals j (j + 1) p) =
        heckeScale (vPow (-1)) (applyDescendingGens (m - 1 - k) (m - 2)
          (heckeBasis (swapVals j (j + 1) alpha))) := by
      unfold condExpBasis; rw [hFindM, ite_eq_right hkm, hDelS]
    rw [hCP, heckeLeftGenPos_scale]
    have hCommD : heckeLeftGenPos j (applyDescendingGens (m - 1 - k) (m - 2) (heckeBasis alpha)) =
        applyDescendingGens (m - 1 - k) (m - 2) (heckeLeftGenPos j (heckeBasis alpha)) := by
      by_cases h0 : m - 1 - k = 0
      · rw [h0]; rfl
      · exact heckeLeftGenPos_applyDescendingGens hj (m - 1 - k) (m - 2) (by omega0) (allPermOf_basis hpA)
    rw [hCommD, heckeLeftGenPos_basis]
    unfold heckeLeftGenPosBasis
    by_cases hLt : findIndex j p < findIndex (j + 1) p
    · rw [ite_eq_left hLt, ite_eq_left (hOrd.mp hLt), condExp_basis, hCS]
    · rw [ite_eq_right hLt, ite_eq_right (fun h => hLt (hOrd.mpr h)),
          condExp_add, condExp_scale, condExp_basis, condExp_basis, hCS, hCP,
          applyDescendingGens_add, applyDescendingGens_scale,
          heckeScale_add, heckeScale_scale, heckeScale_scale,
          BivariateInt.mul_comm (zPow 1) (vPow (-1))]

private theorem heckeBasis_decomp {m : Nat} (hm : 1 ≤ m) {p : List Nat} (hp : PermOf (m + 1) p) :
    let k := findIndex m p
    let alpha := deleteVal m p
    if k = m then
      heckeBasis p = embedHecke m (heckeBasis alpha)
    else
      heckeBasis p = applyDescendingGens (m - 1 - k) (m - 2)
        (heckeGenPos (m - 1) (embedHecke m (heckeBasis alpha))) := by
  dsimp only
  let k := findIndex m p
  let alpha := deleteVal m p
  have hpA : PermOf m alpha := permOf_deleteVal hp
  by_cases hkm : k = m
  · rw [ite_eq_left hkm, embedHecke_basis]
    congr 1
    refine permOf_eq_of_deleteVal_findIndex hp (permOf_append_last hpA) ?_ ?_
    · exact (deleteVal_append_of_lt alpha (fun t ht => hpA.2.1 t (by rw [← hpA.1.1]; exact ht))).symm
    · rw [findIndex_append_of_lt alpha (fun t ht => hpA.2.1 t (by rw [← hpA.1.1]; exact ht)),
          hpA.1.1]; exact hkm
  · rw [ite_eq_right hkm]
    have hkLt : k < m := by have := hp.2.2 m (Nat.lt_succ_self m); omega0
    have hMove : ∀ (count startIdx : Nat) (q : List Nat),
        PermOf (m + 1) q → startIdx + 1 < m + 1 → count ≤ startIdx + 1 →
        findIndex m q = startIdx + 1 →
        ∃ q', applyDescendingGens count startIdx (heckeBasis q) = heckeBasis q' ∧
          PermOf (m + 1) q' ∧ deleteVal m q' = deleteVal m q ∧
          findIndex m q' = startIdx + 1 - count := by
      intro count
      induction count with
      | zero =>
          intro startIdx q hq _ _ hF
          exact ⟨q, rfl, hq, rfl, by omega0⟩
      | succ c' ih =>
          intro startIdx q hq hStart hLe hF
          have hGm : getAt (startIdx + 1) q = m := by
            rw [← hF]; exact getAt_findIndex q m (by rw [hq.1.1, hF]; exact hStart)
          have hG0 : getAt startIdx q < m := by
            have hLt := hq.2.1 startIdx (by omega0)
            have hNe : getAt startIdx q ≠ m := by
              rw [← hGm]; exact hq.1.2 startIdx (startIdx + 1) (by omega0) hStart (by omega0)
            omega0
          have hStep : heckeGenPos startIdx (heckeBasis q) = heckeBasis (swapAt startIdx q) := by
            rw [heckeGenPos_basis]; unfold heckeGenPosBasis
            rw [ite_eq_left (by rw [hGm]; exact hG0)]
          have hqS : PermOf (m + 1) (swapAt startIdx q) := permOf_swapAt hq
          have hFS : findIndex m (swapAt startIdx q) = startIdx := by
            refine findIndex_eq_of_getAt hqS (by omega0) ?_
            rw [getAt_swapAt_left startIdx q (by rw [hq.1.1]; exact hStart), hGm]
          have hDelS : deleteVal m (swapAt startIdx q) = deleteVal m q := by
            have hD1 := permOf_deleteVal hqS
            have hD2 := permOf_deleteVal hq
            refine list_ext_getAt (by rw [hD1.1.1, hD2.1.1]) (fun t ht => ?_)
            rw [hD1.1.1] at ht
            by_cases h1 : t < startIdx
            · rw [getAt_deleteVal_lt _ t (by rw [hFS]; exact h1),
                  getAt_swapAt_ne startIdx t q (by omega0) (by omega0),
                  getAt_deleteVal_lt q t (by rw [hF]; omega0)]
            · by_cases h2 : t = startIdx
              · rw [h2, getAt_deleteVal_ge _ startIdx (by rw [hFS]; exact Nat.le_refl _),
                    getAt_swapAt_right startIdx q (by rw [hq.1.1]; exact hStart),
                    getAt_deleteVal_lt q startIdx (by rw [hF]; omega0)]
              · rw [getAt_deleteVal_ge _ t (by rw [hFS]; omega0),
                    getAt_swapAt_ne startIdx (t + 1) q (by omega0) (by omega0),
                    getAt_deleteVal_ge q t (by rw [hF]; omega0)]
          have hUnf : applyDescendingGens (c' + 1) startIdx (heckeBasis q) =
              applyDescendingGens c' (startIdx - 1) (heckeBasis (swapAt startIdx q)) := by
            change applyDescendingGens c' (startIdx - 1) (heckeGenPos startIdx (heckeBasis q)) = _
            rw [hStep]
          cases c' with
          | zero =>
              exact ⟨swapAt startIdx q, hUnf, hqS, hDelS, by rw [hFS]; omega0⟩
          | succ c'' =>
              have hS1 : startIdx - 1 + 1 = startIdx := by omega0
              rcases ih (startIdx - 1) (swapAt startIdx q) hqS (by omega0) (by omega0) (by rw [hFS, hS1]) with
                ⟨q', hEqQ, hq', hDelQ, hFQ⟩
              exact ⟨q', hUnf.trans hEqQ, hq', hDelQ.trans hDelS, by omega0⟩
    have hBase : PermOf (m + 1) (alpha ++ [m]) := permOf_append_last hpA
    have hGmB : getAt m (alpha ++ [m]) = m := by
      rw [getAt_append_right alpha [m] m (by rw [hpA.1.1]; exact Nat.le_refl _)]
      rw [hpA.1.1, Nat.sub_self]; rfl
    have hStep1 : heckeGenPos (m - 1) (embedHecke m (heckeBasis alpha)) =
        heckeBasis (swapAt (m - 1) (alpha ++ [m])) := by
      rw [embedHecke_basis, heckeGenPos_basis]; unfold heckeGenPosBasis
      have hG1 : getAt (m - 1) (alpha ++ [m]) < m := by
        rw [getAt_append_lt alpha [m] (m - 1) (by rw [hpA.1.1]; omega0)]
        exact hpA.2.1 (m - 1) (by omega0)
      have hG2 : getAt (m - 1 + 1) (alpha ++ [m]) = m := by
        have hM : m - 1 + 1 = m := by omega0
        rw [hM]; exact hGmB
      rw [ite_eq_left (by rw [hG2]; exact hG1)]
    rw [hStep1]
    have hq1 : PermOf (m + 1) (swapAt (m - 1) (alpha ++ [m])) := permOf_swapAt hBase
    have hF1 : findIndex m (swapAt (m - 1) (alpha ++ [m])) = m - 1 := by
      refine findIndex_eq_of_getAt hq1 (by omega0) ?_
      rw [getAt_swapAt_left (m - 1) (alpha ++ [m]) (by rw [hBase.1.1]; omega0)]
      have hM : m - 1 + 1 = m := by omega0
      rw [hM]; exact hGmB
    have hD1 : deleteVal m (swapAt (m - 1) (alpha ++ [m])) = alpha := by
      have hP1 := permOf_deleteVal hq1
      refine list_ext_getAt (by rw [hP1.1.1, hpA.1.1]) (fun t ht => ?_)
      rw [hP1.1.1] at ht
      by_cases h1 : t < m - 1
      · rw [getAt_deleteVal_lt _ t (by rw [hF1]; exact h1),
            getAt_swapAt_ne (m - 1) t (alpha ++ [m]) (by omega0) (by omega0),
            getAt_append_lt alpha [m] t (by rw [hpA.1.1]; omega0)]
      · have hEq : t = m - 1 := by omega0
        rw [hEq, getAt_deleteVal_ge _ (m - 1) (by rw [hF1]; exact Nat.le_refl _),
            getAt_swapAt_right (m - 1) (alpha ++ [m]) (by rw [hBase.1.1]; omega0),
            getAt_append_lt alpha [m] (m - 1) (by rw [hpA.1.1]; omega0)]
    by_cases hZero : m - 1 - k = 0
    · rw [hZero]
      congr 1
      exact permOf_eq_of_deleteVal_findIndex hp hq1 hD1.symm (by rw [hF1]; omega0)
    · have hM2 : m - 2 + 1 = m - 1 := by omega0
      rcases hMove (m - 1 - k) (m - 2) (swapAt (m - 1) (alpha ++ [m])) hq1 (by omega0) (by omega0)
          (by rw [hF1, hM2]) with ⟨q', hEqQ, hq', hDelQ, hFQ⟩
      rw [hEqQ]
      congr 1
      exact permOf_eq_of_deleteVal_findIndex hp hq' (hDelQ.trans hD1).symm (by omega0)

private theorem applyDescendingGens_embed {m : Nat} :
    ∀ (count startIdx : Nat), startIdx + 1 < m → ∀ {x : HeckeElem}, AllPermOf m x.terms →
      applyDescendingGens count startIdx (embedHecke m x) =
        embedHecke m (applyDescendingGens count startIdx x)
  | 0, _, _, _, _ => rfl
  | count + 1, startIdx, hStart, x, hx => by
      change applyDescendingGens count (startIdx - 1) (heckeGenPos startIdx (embedHecke m x)) =
        embedHecke m (applyDescendingGens count (startIdx - 1) (heckeGenPos startIdx x))
      rw [heckeGenPos_embed hStart hx,
          applyDescendingGens_embed count (startIdx - 1) (by omega0) (allPermOf_genPos startIdx hx)]

private theorem condExp_left_top_embed (m : Nat) (hm : 1 ≤ m) {x : HeckeElem}
    (hx : AllPermOf m x.terms) :
    condExp m (heckeLeftGenPos (m - 1) (embedHecke m x)) = heckeScale (vPow (-1)) x := by
  have hBasis : ∀ p, PermOf m p →
      condExp m (heckeLeftGenPos (m - 1) (embedHecke m (heckeBasis p))) =
        heckeScale (vPow (-1)) (heckeBasis p) := by
    intro p hp
    cases m with
    | zero => exact False.elim (by omega0)
    | succ k =>
        cases k with
        | zero =>
            have hP0 : p = [0] := by
              refine list_ext_getAt hp.1.1 (fun j hj => ?_)
              rw [hp.1.1] at hj
              have hj0 : j = 0 := by omega0
              rw [hj0]; have hLt := hp.2.1 0 (by omega0); change getAt 0 p = 0; omega0
            rw [hP0]; decide
        | succ m' =>
            let m0 := m' + 1
            have hDecomp := heckeBasis_decomp (m := m0) (by omega0) hp
            dsimp only at hDecomp
            let r := findIndex m0 p
            let beta := deleteVal m0 p
            have hpB : PermOf m0 beta := permOf_deleteVal hp
            by_cases hrm : r = m0
            · rw [ite_eq_left hrm] at hDecomp
              rw [hDecomp]
              have hTop : heckeLeftGenPos m0 (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta))) =
                  heckeGenPos m0 (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta))) :=
                heckeLeftGenPos_embed_embed_top (m := m0 + 1) (by omega0)
                  (x := heckeBasis beta) (allPermOf_basis hpB)
              have hCT : condExp (m0 + 1) (heckeGenPos m0 (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta)))) =
                  heckeScale (vPow (-1)) (embedHecke m0 (heckeBasis beta)) :=
                condExp_embed_top (m0 + 1) (by omega0) (allPermOf_embedHecke (allPermOf_basis hpB))
              change condExp (m0 + 1) (heckeLeftGenPos m0 (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta)))) = _
              rw [hTop, hCT]
            · rw [ite_eq_right hrm] at hDecomp
              have hEm : embedHecke (m0 + 1) (heckeBasis p) =
                  applyDescendingGens (m0 - 1 - r) (m0 - 2)
                    (heckeGenPos (m0 - 1) (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta)))) := by
                rw [hDecomp]
                have hA := applyDescendingGens_embed (m := m0 + 1) (m0 - 1 - r) (m0 - 2)
                  (by omega0) (allPermOf_genPos (m0 - 1) (allPermOf_embedHecke (allPermOf_basis hpB)))
                rw [← hA, heckeGenPos_embed (m := m0 + 1) (by omega0) (allPermOf_embedHecke (allPermOf_basis hpB))]
              have hEmbPerm : AllPermOf (m0 + 2) (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta))).terms :=
                allPermOf_embedHecke (allPermOf_embedHecke (allPermOf_basis hpB))
              change condExp (m0 + 1) (heckeLeftGenPos m0 (embedHecke (m0 + 1) (heckeBasis p))) = _
              rw [hEm]
              have hL1 := heckeLeftGenPos_applyDescendingGens (n := m0 + 2) (i := m0) (by omega0)
                (m0 - 1 - r) (m0 - 2) (by omega0) (allPermOf_genPos (m0 - 1) hEmbPerm)
              rw [hL1, heckeLeftGenPos_genPos_comm (n := m0 + 2) (by omega0) (by omega0) hEmbPerm]
              have hTop : heckeLeftGenPos m0 (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta))) =
                  heckeGenPos m0 (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta))) :=
                heckeLeftGenPos_embed_embed_top (m := m0 + 1) (by omega0)
                  (x := heckeBasis beta) (allPermOf_basis hpB)
              have hCT : condExp (m0 + 1) (heckeGenPos m0 (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta)))) =
                  heckeScale (vPow (-1)) (embedHecke m0 (heckeBasis beta)) :=
                condExp_embed_top (m0 + 1) (by omega0) (allPermOf_embedHecke (allPermOf_basis hpB))
              change condExp (m0 + 1) (applyDescendingGens (m0 - 1 - r) (m0 - 2)
                  (heckeGenPos (m0 - 1) (heckeLeftGenPos m0
                    (embedHecke (m0 + 1) (embedHecke m0 (heckeBasis beta)))))) = _
              rw [hTop]
              have hC1 := condExp_applyDescendingGens (m := m0 + 1) (m0 - 1 - r) (m0 - 2) (by omega0)
                (allPermOf_genPos (m0 - 1) (allPermOf_genPos m0 hEmbPerm))
              rw [hC1, condExp_right_genPos (m := m0 + 1) (by omega0) (allPermOf_genPos m0 hEmbPerm),
                  hCT, heckeGenPos_scale, applyDescendingGens_scale, ← hDecomp]
  unfold condExp heckeLeftGenPos embedHecke
  rw [applyLinH_comp_elem, applyLinH_comp_elem]
  have hEq : applyLinH (fun p => applyLinH (fun q => applyLinH (condExpBasis m)
      (heckeLeftGenPosBasis (m - 1) q)) (heckeBasis (p ++ [m]))) x =
      applyLinH (fun p => heckeScale (vPow (-1)) (heckeBasis p)) x := by
    refine applyLinH_congr_elem_permOf (fun p hp => ?_) hx
    rw [applyLinH_basis]
    have hB := hBasis p hp
    unfold condExp heckeLeftGenPos embedHecke at hB
    rw [applyLinH_basis, applyLinH_basis] at hB
    exact hB
  rw [hEq]
  have hAux : ∀ xs : List (List Nat × BivLaurentInt),
      linExtH (fun p => heckeScale (vPow (-1)) (heckeBasis p)) xs =
        heckeScale (vPow (-1)) (linExtH heckeBasis xs) := by
    intro xs
    induction xs with
    | nil => exact (heckeScale_heckeZero (vPow (-1))).symm
    | cons hd tl ih =>
        rcases hd with ⟨p, c⟩
        change heckeAdd (heckeScale c (heckeScale (vPow (-1)) (heckeBasis p)))
            (linExtH (fun q => heckeScale (vPow (-1)) (heckeBasis q)) tl) =
          heckeScale (vPow (-1)) (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl))
        rw [ih, heckeScale_add, heckeScale_scale, heckeScale_scale, BivariateInt.mul_comm]
  have hLinId : linExtH heckeBasis x.terms = x := by
    have hT : ∀ {xs : List (List Nat × BivLaurentInt)}, isCanH xs = true →
        ∀ q, coeffH q (linExtH heckeBasis xs) = coeffHTerms q xs := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons hd tl ih =>
          rcases hd with ⟨p, c⟩
          intro hCan q
          have ⟨_, hRest⟩ := and_true_iff.mp hCan
          change coeffH q (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl)) =
            if q = p then c else coeffHTerms q tl
          rw [coeffH_add, coeffH_scale, coeffH_basis, ih (isCanH_of_from hRest) q]
          by_cases hq : q = p
          · rw [ite_eq_left hq, ite_eq_left hq, BivariateInt.mul_one]
            have hZ : coeffHTerms q tl = BivariateInt.zero := by
              rw [hq]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p) hRest
            rw [hZ, BivariateInt.add_zero]
          · rw [ite_eq_right hq, ite_eq_right hq, BivariateInt.mul_zero, BivariateInt.zero_add]
    exact hecke_ext (fun q => hT x.canonical q)
  change linExtH (fun p => heckeScale (vPow (-1)) (heckeBasis p)) x.terms = heckeScale (vPow (-1)) x
  rw [hAux x.terms, hLinId]

/-- **Ocneanu trace symmetry**: `τ_n(g_i · x) = τ_n(x · g_i)` for every `i + 1 < n` and
every `AllPermOf n` Hecke element `x`. -/
theorem ocneanuTrace_left_eq_right :
    ∀ (n i : Nat), i + 1 < n → ∀ {x : HeckeElem}, AllPermOf n x.terms →
      ocneanuTrace n (heckeLeftGenPos i x) = ocneanuTrace n (heckeGenPos i x)
  | 0, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | 1, _, hi, _, _ => False.elim (by omega0)
  | 2, i, hi, x, hx => by
      have hi0 : i = 0 := by omega0
      subst hi0
      unfold heckeLeftGenPos heckeGenPos
      rw [ocneanuTrace_applyLinH, ocneanuTrace_applyLinH]
      have hAux : ∀ {xs : List (List Nat × BivLaurentInt)}, AllPermOf 2 xs →
          traceList (fun p => ocneanuTrace 2 (heckeLeftGenPosBasis 0 p)) xs =
            traceList (fun p => ocneanuTrace 2 (heckeGenPosBasis 0 p)) xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons hd tl ih =>
            rcases hd with ⟨p, c⟩
            intro ⟨hp, hRest⟩
            change BivariateInt.add (BivariateInt.mul c (ocneanuTrace 2 (heckeLeftGenPosBasis 0 p))) _ =
              BivariateInt.add (BivariateInt.mul c (ocneanuTrace 2 (heckeGenPosBasis 0 p))) _
            have hP : p = [0, 1] ∨ p = [1, 0] := by
              have h0 := hp.2.1 0 (by omega0)
              have h1 := hp.2.1 1 (by omega0)
              have hNe := hp.1.2 0 1 (by omega0) (by omega0) (by omega0)
              by_cases hZ : getAt 0 p = 0
              · left
                refine list_ext_getAt hp.1.1 (fun j hj => ?_)
                rw [hp.1.1] at hj
                cases j with
                | zero => exact hZ
                | succ j' =>
                    have hj' : j' = 0 := by omega0
                    rw [hj']; change getAt 1 p = 1; omega0
              · right
                refine list_ext_getAt hp.1.1 (fun j hj => ?_)
                rw [hp.1.1] at hj
                cases j with
                | zero => change getAt 0 p = 1; omega0
                | succ j' =>
                    have hj' : j' = 0 := by omega0
                    rw [hj']; change getAt 1 p = 0; omega0
            have hHead : ocneanuTrace 2 (heckeLeftGenPosBasis 0 p) =
                ocneanuTrace 2 (heckeGenPosBasis 0 p) := by
              rcases hP with rfl | rfl <;> decide
            rw [hHead, ih hRest]
      exact hAux hx
  | m0 + 3, i, hi, x, hx => by
      let M := m0 + 2
      -- n = M + 1, M ≥ 2, M - 1 = m0 + 1 ≥ 1
      by_cases hSmall : i + 1 < M
      · rw [ocneanuTrace_succ M (by omega0), ocneanuTrace_succ M (by omega0),
            condExp_left_genPos hSmall hx, condExp_right_genPos hSmall hx]
        exact ocneanuTrace_left_eq_right M i hSmall (allPermOf_condExp hx)
      · have hiTop : i = M - 1 := by omega0
        subst hiTop
        unfold heckeLeftGenPos heckeGenPos
        rw [ocneanuTrace_applyLinH, ocneanuTrace_applyLinH]
        have hBasis : ∀ p, PermOf (M + 1) p →
            ocneanuTrace (M + 1) (heckeLeftGenPos (M - 1) (heckeBasis p)) =
              ocneanuTrace (M + 1) (heckeGenPos (M - 1) (heckeBasis p)) := by
          intro p hp
          have hDecP := heckeBasis_decomp (m := M) (by omega0) hp
          dsimp only at hDecP
          let k := findIndex M p
          let alpha := deleteVal M p
          have hpA : PermOf M alpha := permOf_deleteVal hp
          by_cases hkm : k = M
          · rw [ite_eq_left hkm] at hDecP
            rw [hDecP, ocneanuTrace_succ M (by omega0), ocneanuTrace_succ M (by omega0),
                condExp_left_top_embed M (by omega0) (allPermOf_basis hpA),
                condExp_embed_top M (by omega0) (allPermOf_basis hpA)]
          · rw [ite_eq_right hkm] at hDecP
            have hkLt : k < M := by have := hp.2.2 M (Nat.lt_succ_self M); omega0
            let cK := M - 1 - k
            have hAEmbPerm : AllPermOf (M + 1) (embedHecke M (heckeBasis alpha)).terms :=
              allPermOf_embedHecke (allPermOf_basis hpA)
            have hStepPerm : AllPermOf (M + 1) (heckeGenPos (M - 1) (embedHecke M (heckeBasis alpha))).terms :=
              allPermOf_genPos (M - 1) hAEmbPerm
            have hDecA0 := heckeBasis_decomp (m := M - 1) (by omega0)
              (show PermOf ((M - 1) + 1) alpha from hpA)
            dsimp only at hDecA0
            let r := findIndex (M - 1) alpha
            let beta := deleteVal (M - 1) alpha
            have hpB : PermOf (M - 1) beta := permOf_deleteVal (show PermOf ((M - 1) + 1) alpha from hpA)
            have hEmbB1 : AllPermOf M (embedHecke (M - 1) (heckeBasis beta)).terms :=
              allPermOf_embedHecke (allPermOf_basis hpB)
            have hEmbB2 : AllPermOf (M + 1) (embedHecke M (embedHecke (M - 1) (heckeBasis beta))).terms :=
              allPermOf_embedHecke hEmbB1
            have hDecA :
                if r = M - 1 then heckeBasis alpha = embedHecke (M - 1) (heckeBasis beta)
                else heckeBasis alpha = applyDescendingGens (M - 2 - r) (M - 3)
                  (heckeGenPos (M - 2) (embedHecke (M - 1) (heckeBasis beta))) := by
              have h1 : M - 1 - 1 = M - 2 := by omega0
              have h2 : M - 1 - 2 = M - 3 := by omega0
              rw [h1, h2] at hDecA0
              exact hDecA0
            have hTrM : ∀ u, ocneanuTrace M u = ocneanuTrace (M - 1) (condExp (M - 1) u) :=
              fun u => ocneanuTrace_succ (M - 1) (by omega0) u
            have hCondAD : ∀ (c : Nat) {u : HeckeElem}, c ≤ M - 2 → AllPermOf M u.terms →
                condExp (M - 1) (applyDescendingGens c (M - 3) u) =
                  applyDescendingGens c (M - 3) (condExp (M - 1) u) := fun c u hc hu => by
              by_cases hc0 : c = 0
              · rw [hc0]; rfl
              · exact condExp_applyDescendingGens (m := M - 1) c (M - 3) (by omega0) hu
            have hEmbAD : ∀ (c : Nat) {u : HeckeElem}, c ≤ M - 2 → AllPermOf (M - 1) u.terms →
                applyDescendingGens c (M - 3) (embedHecke (M - 1) u) =
                  embedHecke (M - 1) (applyDescendingGens c (M - 3) u) := fun c u hc hu => by
              by_cases hc0 : c = 0
              · rw [hc0]; rfl
              · exact applyDescendingGens_embed (m := M - 1) c (M - 3) (by omega0) hu
            have hTopM1 : ∀ {u : HeckeElem}, AllPermOf (M - 1) u.terms →
                condExp (M - 1) (heckeGenPos (M - 2) (embedHecke (M - 1) u)) =
                  heckeScale (vPow (-1)) u := fun hu => by
              have h := condExp_embed_top (M - 1) (by omega0) hu
              have hE : M - 1 - 1 = M - 2 := by omega0
              rw [hE] at h; exact h
            -- First compute condExp M on g_{M-1} · T_alpha · g_{M-1}
            have hLHS_core :
                ocneanuTrace (M + 1) (heckeLeftGenPos (M - 1) (heckeBasis p)) =
                  ocneanuTrace M (applyDescendingGens cK (M - 2)
                    (condExp M (heckeLeftGenPos (M - 1)
                      (heckeGenPos (M - 1) (embedHecke M (heckeBasis alpha)))))) := by
              rw [hDecP, ocneanuTrace_succ M (by omega0)]
              have hL1 := heckeLeftGenPos_applyDescendingGens (n := M + 1) (i := M - 1) (by omega0)
                cK (M - 2) (by omega0) hStepPerm
              rw [hL1, condExp_applyDescendingGens (m := M) cK (M - 2) (by omega0)
                (allPermOf_leftGenPos (by omega0) hStepPerm)]
            rw [hLHS_core]
            -- Now split on k = M - 1 (cK = 0) vs k < M - 1 (cK = c' + 1)
            by_cases hTopK : k = M - 1
            · have hcK0 : M - 1 - findIndex M p = 0 := by omega0
              have hRHS : ocneanuTrace (M + 1) (heckeGenPos (M - 1) (heckeBasis p)) =
                  BivariateInt.add (BivariateInt.mul ocneanuMu (ocneanuTrace M (heckeBasis alpha)))
                    (BivariateInt.mul (BivariateInt.mul (zPow 1) (vPow (-1)))
                      (ocneanuTrace M (heckeBasis alpha))) := by
                rw [hDecP, hcK0]
                change ocneanuTrace (M + 1) (heckeGenPos (M - 1)
                    (heckeGenPos (M - 1) (embedHecke M (heckeBasis alpha)))) = _
                rw [heckeGenPos_sq (n := M + 1) (by omega0) hAEmbPerm,
                    ocneanuTrace_succ M (by omega0), condExp_add, condExp_scale,
                    condExp_embed M (allPermOf_basis hpA),
                    condExp_embed_top M (by omega0) (allPermOf_basis hpA),
                    ocneanuTrace_add, ocneanuTrace_scale, ocneanuTrace_scale, ocneanuTrace_scale,
                    BivariateInt.mul_assoc]
              have hcK0' : cK = 0 := hcK0
              rw [hRHS, hcK0']
              change ocneanuTrace M (condExp M (heckeLeftGenPos (M - 1)
                  (heckeGenPos (M - 1) (embedHecke M (heckeBasis alpha))))) = _
              by_cases hrm : r = M - 1
              · rw [ite_eq_left hrm] at hDecA
                rw [hDecA,
                    heckeLeftGenPos_genPos_comm (n := M + 1) (i := M - 1) (j := M - 1) (by omega0) (by omega0) hEmbB2,
                    heckeLeftGenPos_embed_embed_top (m := M) (by omega0) (allPermOf_basis hpB),
                    heckeGenPos_sq (n := M + 1) (by omega0) hEmbB2,
                    condExp_add, condExp_scale,
                    condExp_embed M hEmbB1,
                    condExp_embed_top M (by omega0) hEmbB1,
                    ocneanuTrace_add, ocneanuTrace_scale, ocneanuTrace_scale, ocneanuTrace_scale,
                    BivariateInt.mul_assoc]
              · rw [ite_eq_right hrm] at hDecA
                let cR := M - 2 - r
                have hEmbA : embedHecke M (heckeBasis alpha) =
                    applyDescendingGens cR (M - 3)
                      (heckeGenPos (M - 2) (embedHecke M (embedHecke (M - 1) (heckeBasis beta)))) := by
                  rw [hDecA]
                  have hS1 := applyDescendingGens_embed (m := M) cR (M - 3) (by omega0)
                    (allPermOf_genPos (M - 2) hEmbB1)
                  rw [← hS1, heckeGenPos_embed (m := M) (i := M - 2) (by omega0) hEmbB1]
                have hFarG : ∀ u : HeckeElem,
                    heckeGenPos (M - 1) (applyDescendingGens cR (M - 3) u) =
                      applyDescendingGens cR (M - 3) (heckeGenPos (M - 1) u) := fun u => by
                  by_cases h0 : cR = 0
                  · rw [h0]; rfl
                  · exact (applyDescendingGens_far_comm cR (M - 3) (Or.inl (by omega0)) u).symm
                rw [hEmbA, hFarG]
                have hL2 := heckeLeftGenPos_applyDescendingGens (n := M + 1) (i := M - 1) (by omega0)
                  cR (M - 3) (by omega0)
                  (allPermOf_genPos (M - 1) (allPermOf_genPos (M - 2) hEmbB2))
                rw [hL2, heckeLeftGenPos_genPos_comm (n := M + 1) (i := M - 1) (j := M - 1) (by omega0) (by omega0)
                    (allPermOf_genPos (M - 2) hEmbB2),
                    heckeLeftGenPos_genPos_comm (n := M + 1) (i := M - 1) (j := M - 2) (by omega0) (by omega0) hEmbB2,
                    heckeLeftGenPos_embed_embed_top (m := M) (by omega0) (allPermOf_basis hpB)]
                have hBr := heckeGenPos_braid (n := M + 1) (i := M - 2) (by omega0) hEmbB2
                have hM1 : M - 2 + 1 = M - 1 := by omega0
                rw [hM1] at hBr
                rw [← hBr]
                rw [condExp_applyDescendingGens (m := M) cR (M - 3) (by omega0)
                    (allPermOf_genPos (M - 2) (allPermOf_genPos (M - 1) (allPermOf_genPos (M - 2) hEmbB2))),
                    condExp_right_genPos (m := M) (j := M - 2) (by omega0)
                      (allPermOf_genPos (M - 1) (allPermOf_genPos (M - 2) hEmbB2)),
                    heckeGenPos_embed (m := M) (i := M - 2) (by omega0) hEmbB1,
                    condExp_embed_top M (by omega0) (allPermOf_genPos (M - 2) hEmbB1),
                    heckeGenPos_scale, applyDescendingGens_scale,
                    heckeGenPos_sq (n := M) (i := M - 2) (by omega0) hEmbB1,
                    applyDescendingGens_add, applyDescendingGens_scale,
                    ocneanuTrace_scale, ocneanuTrace_add, ocneanuTrace_scale,
                    ← hDecA]
                have hT1 : ocneanuTrace M (applyDescendingGens cR (M - 3)
                    (embedHecke (M - 1) (heckeBasis beta))) =
                    BivariateInt.mul ocneanuMu (ocneanuTrace (M - 1)
                      (applyDescendingGens cR (M - 3) (heckeBasis beta))) := by
                  rw [hTrM, hCondAD cR (by omega0) hEmbB1,
                      condExp_embed (M - 1) (allPermOf_basis hpB), applyDescendingGens_scale,
                      ocneanuTrace_scale]
                have hT2 : ocneanuTrace M (heckeBasis alpha) =
                    BivariateInt.mul (vPow (-1)) (ocneanuTrace (M - 1)
                      (applyDescendingGens cR (M - 3) (heckeBasis beta))) := by
                  rw [hDecA, hTrM, hCondAD cR (by omega0) (allPermOf_genPos (M - 2) hEmbB1),
                      hTopM1 (allPermOf_basis hpB),
                      applyDescendingGens_scale, ocneanuTrace_scale]
                rw [hT1, hT2, BivariateInt.mul_add]
                refine BivariateInt.ext (fun ev ez => ?_)
                rw [BivariateInt.coeff_add, BivariateInt.coeff_add]
                have h1 : BivariateInt.mul (vPow (-1)) (BivariateInt.mul ocneanuMu
                    (ocneanuTrace (M - 1) (applyDescendingGens cR (M - 3) (heckeBasis beta)))) =
                  BivariateInt.mul ocneanuMu (BivariateInt.mul (vPow (-1))
                    (ocneanuTrace (M - 1) (applyDescendingGens cR (M - 3) (heckeBasis beta)))) := by
                  rw [← BivariateInt.mul_assoc, BivariateInt.mul_comm (vPow (-1)) ocneanuMu,
                      BivariateInt.mul_assoc]
                have h2 : BivariateInt.mul (vPow (-1)) (BivariateInt.mul (zPow 1)
                    (BivariateInt.mul (vPow (-1))
                      (ocneanuTrace (M - 1) (applyDescendingGens cR (M - 3) (heckeBasis beta))))) =
                  BivariateInt.mul (BivariateInt.mul (zPow 1) (vPow (-1)))
                    (BivariateInt.mul (vPow (-1))
                      (ocneanuTrace (M - 1) (applyDescendingGens cR (M - 3) (heckeBasis beta)))) := by
                  rw [← BivariateInt.mul_assoc, BivariateInt.mul_comm (vPow (-1)) (zPow 1)]
                rw [h1, h2]
            · -- k < M - 1, so cK = c' + 1
              let c' := M - 2 - k
              have hcKSplit : cK = c' + 1 := by omega0
              have hF' : ∀ u : HeckeElem,
                  applyDescendingGens cK (M - 2) u =
                    applyDescendingGens c' (M - 3) (heckeGenPos (M - 2) u) := fun u => by
                rw [hcKSplit]; rfl
              have hFarF' : ∀ u : HeckeElem,
                  heckeGenPos (M - 1) (applyDescendingGens c' (M - 3) u) =
                    applyDescendingGens c' (M - 3) (heckeGenPos (M - 1) u) := fun u => by
                by_cases h0 : c' = 0
                · rw [h0]; rfl
                · exact (applyDescendingGens_far_comm c' (M - 3) (Or.inl (by omega0)) u).symm
              have hRHS : ocneanuTrace (M + 1) (heckeGenPos (M - 1) (heckeBasis p)) =
                  BivariateInt.add
                    (BivariateInt.mul (vPow (-1))
                      (ocneanuTrace M (applyDescendingGens c' (M - 3) (heckeBasis alpha))))
                    (BivariateInt.mul (BivariateInt.mul (vPow (-1)) (zPow 1))
                      (ocneanuTrace M (applyDescendingGens cK (M - 2) (heckeBasis alpha)))) := by
                rw [hDecP, hF', hFarF', ocneanuTrace_succ M (by omega0)]
                have hBr := heckeGenPos_braid (n := M + 1) (i := M - 2) (by omega0) hAEmbPerm
                have hM1 : M - 2 + 1 = M - 1 := by omega0
                rw [hM1] at hBr
                rw [← hBr,
                    condExp_applyDescendingGens (m := M) c' (M - 3) (by omega0)
                      (allPermOf_genPos (M - 2) (allPermOf_genPos (M - 1) (allPermOf_genPos (M - 2) hAEmbPerm))),
                    condExp_right_genPos (m := M) (by omega0)
                      (allPermOf_genPos (M - 1) (allPermOf_genPos (M - 2) hAEmbPerm)),
                    heckeGenPos_embed (m := M) (by omega0) (allPermOf_basis hpA),
                    condExp_embed_top M (by omega0) (allPermOf_genPos (M - 2) (allPermOf_basis hpA)),
                    heckeGenPos_scale, applyDescendingGens_scale,
                    heckeGenPos_sq (n := M) (by omega0) (allPermOf_basis hpA),
                    applyDescendingGens_add, applyDescendingGens_scale,
                    ocneanuTrace_scale, ocneanuTrace_add, ocneanuTrace_scale,
                    BivariateInt.mul_add, ← BivariateInt.mul_assoc, ← hF']
              rw [hRHS]
              by_cases hrm : r = M - 1
              · rw [ite_eq_left hrm] at hDecA
                rw [hDecA,
                    heckeLeftGenPos_genPos_comm (n := M + 1) (i := M - 1) (j := M - 1) (by omega0) (by omega0) hEmbB2,
                    heckeLeftGenPos_embed_embed_top (m := M) (by omega0) (allPermOf_basis hpB),
                    heckeGenPos_sq (n := M + 1) (by omega0) hEmbB2,
                    condExp_add, condExp_scale,
                    condExp_embed M hEmbB1,
                    condExp_embed_top M (by omega0) hEmbB1,
                    applyDescendingGens_add, applyDescendingGens_scale,
                    applyDescendingGens_scale, applyDescendingGens_scale,
                    ocneanuTrace_add, ocneanuTrace_scale, ocneanuTrace_scale, ocneanuTrace_scale,
                    hF']
                have hT1 : ocneanuTrace M (applyDescendingGens c' (M - 3)
                    (embedHecke (M - 1) (heckeBasis beta))) =
                    BivariateInt.mul ocneanuMu (ocneanuTrace (M - 1)
                      (applyDescendingGens c' (M - 3) (heckeBasis beta))) := by
                  rw [hTrM, hCondAD c' (by omega0) hEmbB1,
                      condExp_embed (M - 1) (allPermOf_basis hpB), applyDescendingGens_scale,
                      ocneanuTrace_scale]
                have hT2 : ocneanuTrace M (applyDescendingGens c' (M - 3)
                    (heckeGenPos (M - 2) (embedHecke (M - 1) (heckeBasis beta)))) =
                    BivariateInt.mul (vPow (-1)) (ocneanuTrace (M - 1)
                      (applyDescendingGens c' (M - 3) (heckeBasis beta))) := by
                  rw [hTrM, hCondAD c' (by omega0) (allPermOf_genPos (M - 2) hEmbB1),
                      hTopM1 (allPermOf_basis hpB),
                      applyDescendingGens_scale, ocneanuTrace_scale]
                rw [hT1, hT2]
                have h1 : BivariateInt.mul ocneanuMu (BivariateInt.mul (vPow (-1))
                    (ocneanuTrace (M - 1) (applyDescendingGens c' (M - 3) (heckeBasis beta)))) =
                  BivariateInt.mul (vPow (-1)) (BivariateInt.mul ocneanuMu
                    (ocneanuTrace (M - 1) (applyDescendingGens c' (M - 3) (heckeBasis beta)))) := by
                  rw [← BivariateInt.mul_assoc, BivariateInt.mul_comm ocneanuMu (vPow (-1)),
                      BivariateInt.mul_assoc]
                have h2 : BivariateInt.mul (zPow 1) (BivariateInt.mul (vPow (-1))
                    (BivariateInt.mul (vPow (-1))
                      (ocneanuTrace (M - 1) (applyDescendingGens c' (M - 3) (heckeBasis beta))))) =
                  BivariateInt.mul (BivariateInt.mul (vPow (-1)) (zPow 1))
                    (BivariateInt.mul (vPow (-1))
                      (ocneanuTrace (M - 1) (applyDescendingGens c' (M - 3) (heckeBasis beta)))) := by
                  rw [← BivariateInt.mul_assoc, BivariateInt.mul_comm (zPow 1) (vPow (-1))]
                rw [h1, h2]
              · rw [ite_eq_right hrm] at hDecA
                let cR := M - 2 - r
                have hEmbA : embedHecke M (heckeBasis alpha) =
                    applyDescendingGens cR (M - 3)
                      (heckeGenPos (M - 2) (embedHecke M (embedHecke (M - 1) (heckeBasis beta)))) := by
                  rw [hDecA]
                  have hS1 := applyDescendingGens_embed (m := M) cR (M - 3) (by omega0)
                    (allPermOf_genPos (M - 2) hEmbB1)
                  rw [← hS1, heckeGenPos_embed (m := M) (i := M - 2) (by omega0) hEmbB1]
                have hFarG : ∀ u : HeckeElem,
                    heckeGenPos (M - 1) (applyDescendingGens cR (M - 3) u) =
                      applyDescendingGens cR (M - 3) (heckeGenPos (M - 1) u) := fun u => by
                  by_cases h0 : cR = 0
                  · rw [h0]; rfl
                  · exact (applyDescendingGens_far_comm cR (M - 3) (Or.inl (by omega0)) u).symm
                rw [hEmbA, hFarG]
                have hL2 := heckeLeftGenPos_applyDescendingGens (n := M + 1) (i := M - 1) (by omega0)
                  cR (M - 3) (by omega0)
                  (allPermOf_genPos (M - 1) (allPermOf_genPos (M - 2) hEmbB2))
                rw [hL2, heckeLeftGenPos_genPos_comm (n := M + 1) (i := M - 1) (j := M - 1) (by omega0) (by omega0)
                    (allPermOf_genPos (M - 2) hEmbB2),
                    heckeLeftGenPos_genPos_comm (n := M + 1) (i := M - 1) (j := M - 2) (by omega0) (by omega0) hEmbB2,
                    heckeLeftGenPos_embed_embed_top (m := M) (by omega0) (allPermOf_basis hpB)]
                have hBr := heckeGenPos_braid (n := M + 1) (i := M - 2) (by omega0) hEmbB2
                have hM1 : M - 2 + 1 = M - 1 := by omega0
                rw [hM1] at hBr
                rw [← hBr,
                    condExp_applyDescendingGens (m := M) cR (M - 3) (by omega0)
                      (allPermOf_genPos (M - 2) (allPermOf_genPos (M - 1) (allPermOf_genPos (M - 2) hEmbB2))),
                    condExp_right_genPos (m := M) (j := M - 2) (by omega0)
                      (allPermOf_genPos (M - 1) (allPermOf_genPos (M - 2) hEmbB2)),
                    heckeGenPos_embed (m := M) (i := M - 2) (by omega0) hEmbB1,
                    condExp_embed_top M (by omega0) (allPermOf_genPos (M - 2) hEmbB1),
                    heckeGenPos_scale, applyDescendingGens_scale,
                    heckeGenPos_sq (n := M) (i := M - 2) (by omega0) hEmbB1,
                    applyDescendingGens_add, applyDescendingGens_scale,
                    applyDescendingGens_scale, ← hDecA,
                    applyDescendingGens_add, applyDescendingGens_scale,
                    ocneanuTrace_scale, ocneanuTrace_add, ocneanuTrace_scale,
                    BivariateInt.mul_add, ← BivariateInt.mul_assoc]
                congr 1
                congr 1
                rw [hF', hTrM, hTrM]
                have hEmbG := hEmbAD cR (by omega0) (allPermOf_basis hpB)
                have hEmbGR : AllPermOf M
                    (embedHecke (M - 1) (applyDescendingGens cR (M - 3) (heckeBasis beta))).terms :=
                  allPermOf_embedHecke (allPermOf_applyDescendingGens cR (M - 3) (allPermOf_basis hpB))
                rw [hEmbG,
                    hCondAD c' (by omega0) (allPermOf_genPos (M - 2) hEmbGR),
                    hTopM1 (allPermOf_applyDescendingGens cR (M - 3) (allPermOf_basis hpB)),
                    hDecA,
                    hCondAD c' (by omega0)
                      (allPermOf_applyDescendingGens cR (M - 3)
                        (allPermOf_genPos (M - 2) hEmbB1)),
                    hCondAD cR (by omega0) (allPermOf_genPos (M - 2) hEmbB1),
                    hTopM1 (allPermOf_basis hpB),
                    applyDescendingGens_scale, applyDescendingGens_scale, applyDescendingGens_scale]
        have hAux : ∀ {xs : List (List Nat × BivLaurentInt)}, AllPermOf (M + 1) xs →
            traceList (fun p => ocneanuTrace (M + 1) (heckeLeftGenPosBasis (M - 1) p)) xs =
              traceList (fun p => ocneanuTrace (M + 1) (heckeGenPosBasis (M - 1) p)) xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons hd tl ih =>
              rcases hd with ⟨p, c⟩
              intro ⟨hp, hRest⟩
              change BivariateInt.add (BivariateInt.mul c
                  (ocneanuTrace (M + 1) (heckeLeftGenPosBasis (M - 1) p))) _ =
                BivariateInt.add (BivariateInt.mul c
                  (ocneanuTrace (M + 1) (heckeGenPosBasis (M - 1) p))) _
              have hB := hBasis p hp
              rw [heckeLeftGenPos_basis, heckeGenPos_basis] at hB
              rw [hB, ih hRest]
        exact hAux hx

private theorem heckeLeftGenNeg_scale (i : Nat) (s : BivLaurentInt) (x : HeckeElem) :
    heckeLeftGenNeg i (heckeScale s x) = heckeScale s (heckeLeftGenNeg i x) := by
  unfold heckeLeftGenNeg
  rw [heckeLeftGenPos_scale, heckeScale_add, heckeScale_scale, heckeScale_scale,
      BivariateInt.mul_comm (BivariateInt.neg (zPow 1)) s]

private theorem heckeLeftBraidStep_braidStep_comm {n : Nat} (g h : Generator n)
    {x : HeckeElem} (hx : AllPermOf n x.terms) :
    heckeLeftBraidStep g (heckeBraidStep h x) = heckeBraidStep h (heckeLeftBraidStep g x) := by
  have hg : g.index.val + 1 < n := by have := g.index.isLt; omega0
  have hh : h.index.val + 1 < n := by have := h.index.isLt; omega0
  have hPosPos := heckeLeftGenPos_genPos_comm hg hh hx
  have hNegPos : heckeLeftGenNeg g.index.val (heckeGenPos h.index.val x) =
      heckeGenPos h.index.val (heckeLeftGenNeg g.index.val x) := by
    unfold heckeLeftGenNeg
    rw [heckeGenPos_add, heckeGenPos_scale, hPosPos]
  have hPosNeg : heckeLeftGenPos g.index.val (heckeGenNeg h.index.val x) =
      heckeGenNeg h.index.val (heckeLeftGenPos g.index.val x) := by
    rw [heckeGenNeg_eq_pos_sub, heckeGenNeg_eq_pos_sub, heckeLeftGenPos_add, heckeLeftGenPos_scale, hPosPos]
  have hNegNeg : heckeLeftGenNeg g.index.val (heckeGenNeg h.index.val x) =
      heckeGenNeg h.index.val (heckeLeftGenNeg g.index.val x) := by
    unfold heckeLeftGenNeg
    rw [heckeGenNeg_add, heckeGenNeg_scale, hPosNeg]
  unfold heckeLeftBraidStep heckeBraidStep
  cases g.sign <;> cases h.sign <;> dsimp only
  · rw [heckeLeftGenPos_scale, heckeGenPos_scale, heckeScale_scale, heckeScale_scale,
        BivariateInt.mul_comm (vPow 1) (vPow 1), hPosPos]
  · rw [heckeLeftGenPos_scale, heckeGenNeg_scale, heckeScale_scale, heckeScale_scale,
        BivariateInt.mul_comm (vPow 1) (vPow (-1)), hPosNeg]
  · rw [heckeLeftGenNeg_scale, hNegPos, heckeGenPos_scale, heckeScale_scale, heckeScale_scale,
        BivariateInt.mul_comm (vPow (-1)) (vPow 1)]
  · rw [heckeLeftGenNeg_scale, hNegNeg, heckeGenNeg_scale]

private theorem heckeLeftBraidStep_heckeWord_comm {n : Nat} (g : Generator n) (w : Word n) :
    ∀ {x : HeckeElem}, AllPermOf n x.terms →
      heckeWord w (heckeLeftBraidStep g x) = heckeLeftBraidStep g (heckeWord w x) := by
  induction w with
  | nil => intro _ _; rfl
  | cons h rest ih =>
      intro x hx
      have hLeftPerm : AllPermOf n (heckeLeftBraidStep g x).terms := by
        have hg : g.index.val + 1 < n := by have := g.index.isLt; omega0
        unfold heckeLeftBraidStep
        cases g.sign with
        | positive => exact allPermOf_scaleHTerms _ (allPermOf_leftGenPos hg hx)
        | negative =>
            unfold heckeLeftGenNeg
            exact allPermOf_scaleHTerms _
              (allPermOf_addHTerms (allPermOf_leftGenPos hg hx) (allPermOf_scaleHTerms _ hx))
      change heckeWord rest (heckeBraidStep h (heckeLeftBraidStep g x)) =
        heckeLeftBraidStep g (heckeWord rest (heckeBraidStep h x))
      rw [← heckeLeftBraidStep_braidStep_comm g h hx, ih (allPermOf_braidStep h hx)]

private theorem heckeLeftBraidStep_heckeOne {n : Nat} (g : Generator n) :
    heckeLeftBraidStep g (heckeOne n) = heckeBraidStep g (heckeOne n) := by
  have hg : g.index.val + 1 < n := by have := g.index.isLt; omega0
  unfold heckeLeftBraidStep heckeBraidStep
  cases g.sign with
  | positive => dsimp only; rw [heckeLeftGenPos_heckeOne hg]
  | negative =>
      dsimp only; unfold heckeLeftGenNeg
      rw [heckeGenNeg_eq_pos_sub, heckeLeftGenPos_heckeOne hg]

/-- **Ocneanu conjugation invariance**: `τ_n(σ_i^{±1} · x) = τ_n(x · σ_i^{±1})`, hence
rotating a generator from the front to the back of a braid word preserves `homflyPoly`. -/
theorem ocneanuTrace_conj {n : Nat} (g : Generator n) {x : HeckeElem}
    (hx : AllPermOf n x.terms) :
    ocneanuTrace n (heckeLeftBraidStep g x) = ocneanuTrace n (heckeBraidStep g x) := by
  have hg : g.index.val + 1 < n := by have := g.index.isLt; omega0
  unfold heckeLeftBraidStep heckeBraidStep
  cases g.sign with
  | positive =>
      dsimp only
      rw [ocneanuTrace_scale, ocneanuTrace_scale, ocneanuTrace_left_eq_right n g.index.val hg hx]
  | negative =>
      dsimp only; unfold heckeLeftGenNeg
      rw [heckeGenNeg_eq_pos_sub, ocneanuTrace_scale, ocneanuTrace_scale,
          ocneanuTrace_add, ocneanuTrace_add, ocneanuTrace_left_eq_right n g.index.val hg hx]

/-- Cyclic single-generator rotation invariance of `homflyPoly`:
`homflyPoly ⟨n, g :: w⟩ = homflyPoly ⟨n, w ++ [g]⟩`. -/
theorem homflyPoly_cons_eq_append {n : Nat} (g : Generator n) (w : Word n) :
    homflyPoly ⟨n, g :: w⟩ = homflyPoly ⟨n, w ++ [g]⟩ := by
  unfold homflyPoly braidHecke
  dsimp only
  rw [heckeWord_append]
  change ocneanuTrace n (heckeWord w (heckeBraidStep g (heckeOne n))) =
    ocneanuTrace n (heckeBraidStep g (heckeWord w (heckeOne n)))
  have hOne : AllPermOf n (heckeOne n).terms := allPermOf_basis (permOf_idPerm n)
  have hW : AllPermOf n (heckeWord w (heckeOne n)).terms := allPermOf_braidHecke w
  rw [← heckeLeftBraidStep_heckeOne g,
      heckeLeftBraidStep_heckeWord_comm g w hOne,
      ocneanuTrace_conj g hW]

/-- Conjugation invariance of `homflyPoly`: `homflyPoly ⟨n, conj ++ w ++ conj.inverse⟩ = homflyPoly ⟨n, w⟩`. -/
theorem homflyPoly_conjugate {n : Nat} (conj word : Word n) :
    homflyPoly ⟨n, conj ++ word ++ conj.inverse⟩ = homflyPoly ⟨n, word⟩ := by
  induction conj generalizing word with
  | nil =>
      change homflyPoly ⟨n, ([] ++ word) ++ []⟩ = homflyPoly ⟨n, word⟩
      rw [Append.append_nil]
      rfl
  | cons g rest ih =>
      rw [Word.inverse_cons]
      have hEq1 : (g :: rest) ++ word ++ (Word.inverse rest ++ [g.reverse]) =
          g :: ((rest ++ word ++ Word.inverse rest) ++ [g.reverse]) := by
        change g :: (rest ++ word) ++ (Word.inverse rest ++ [g.reverse]) = _
        rw [← Append.append_assoc (g :: (rest ++ word)) (Word.inverse rest) [g.reverse]]
        rfl
      rw [hEq1, homflyPoly_cons_eq_append]
      have hCancel : Artin.Equivalent
          (((rest ++ word ++ Word.inverse rest) ++ [g.reverse]) ++ [g])
          (rest ++ word ++ Word.inverse rest) := by
        rw [Append.append_assoc]
        have hStep : Artin.Equivalent
            ((rest ++ word ++ Word.inverse rest) ++ [g.reverse, g.reverse.reverse] ++ [])
            ((rest ++ word ++ Word.inverse rest) ++ []) :=
          Artin.Equivalent.step (Artin.Rewrite.cancel (rest ++ word ++ Word.inverse rest) [] g.reverse)
        rw [Append.append_nil, Append.append_nil, Generator.reverse_reverse] at hStep
        exact hStep
      rw [homflyPoly_artin hCancel]
      exact ih word

/-- **Full Markov invariance of the HOMFLY-PT polynomial**: Artin rewrites, braid conjugation,
and positive/negative stabilization all preserve `homflyPoly`. -/
theorem homflyPoly_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    homflyPoly c₁ = homflyPoly c₂ := by
  induction hEq with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | step move =>
      cases move with
      | artin h => exact homflyPoly_artin h
      | conjugate conj word => exact (homflyPoly_conjugate conj word).symm
      | stabilize _ hn sign => exact (homflyPoly_stabilize _ hn sign).symm

/-- **Full Markov invariance of the Conway polynomial**: Artin rewrites, braid conjugation,
and positive/negative stabilization all preserve `conwayPoly`. -/
theorem conwayPoly_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    conwayPoly c₁ = conwayPoly c₂ := by
  unfold conwayPoly
  rw [homflyPoly_markov hEq]

end

end Purelib.Topology.Knot.Invariants.Homfly.Markov
