module

public import Purelib.Data.List.Nat.Order
public import Purelib.Polynomial.Laurent.BivariateInt
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive Iwahori–Hecke algebra `H_n(v, z)` and Artin braid representation

Defines permutation lists, canonical sparse Iwahori–Hecke elements `HeckeElem` over
`BivLaurentInt`, generator actions `heckeGenPos`/`heckeGenNeg`, the Artin braid
representation `heckeWord`, and proves full Artin invariance (`heckeWord_artin`).
-/

namespace Purelib.Topology.Knot.Invariants.Homfly.Hecke

open Purelib.Data.List
open Purelib.Data.List.Nat.Order
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.BivariateInt
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin

public section

/-- Identity permutation `[0, 1, ..., n - 1]`. -/
@[expose] def idPerm : Nat → List Nat
  | 0 => []
  | n + 1 => idPerm n ++ [n]

/-- Read entry at position `i` of a permutation list (default `0` out of range). -/
@[expose] def getAt : Nat → List Nat → Nat
  | 0, a :: _ => a
  | 0, [] => 0
  | i + 1, _ :: rest => getAt i rest
  | _ + 1, [] => 0

/-- Swap adjacent entries at positions `i` and `i + 1` in a permutation list. -/
@[expose] def swapAt : Nat → List Nat → List Nat
  | 0, a :: b :: rest => b :: a :: rest
  | 0, p => p
  | i + 1, a :: rest => a :: swapAt i rest
  | _ + 1, [] => []

/-- `swapAt` preserves list length. -/
theorem length_swapAt : ∀ (i : Nat) (p : List Nat), (swapAt i p).length = p.length
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: rest => congrArg Nat.succ (length_swapAt i rest)

/-- `swapAt` is an involution. -/
theorem swapAt_swapAt : ∀ (i : Nat) (p : List Nat), swapAt i (swapAt i p) = p
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, a :: rest => congrArg (a :: ·) (swapAt_swapAt i rest)

/-- `getAt` at position `i` after `swapAt i` reads old position `i + 1`. -/
theorem getAt_swapAt_left :
    ∀ (i : Nat) (p : List Nat), i + 1 < p.length → getAt i (swapAt i p) = getAt (i + 1) p
  | 0, [], h => by cases h
  | 0, [_], h => by dsimp [List.length] at h; omega0
  | 0, _ :: _ :: _, _ => rfl
  | _ + 1, [], h => by cases h
  | i + 1, _ :: rest, h => getAt_swapAt_left i rest (by dsimp [List.length] at h; omega0)

/-- `getAt` at position `i + 1` after `swapAt i` reads old position `i`. -/
theorem getAt_swapAt_right :
    ∀ (i : Nat) (p : List Nat), i + 1 < p.length → getAt (i + 1) (swapAt i p) = getAt i p
  | 0, [], h => by cases h
  | 0, [_], h => by dsimp [List.length] at h; omega0
  | 0, _ :: _ :: _, _ => rfl
  | _ + 1, [], h => by cases h
  | i + 1, _ :: rest, h => getAt_swapAt_right i rest (by dsimp [List.length] at h; omega0)

/-- `getAt` at position `k ∉ {i, i + 1}` is unchanged by `swapAt i`. -/
theorem getAt_swapAt_ne :
    ∀ (i k : Nat) (p : List Nat), k ≠ i → k ≠ i + 1 → getAt k (swapAt i p) = getAt k p
  | 0, 0, _, h0, _ => False.elim (h0 rfl)
  | 0, 1, _, _, h1 => False.elim (h1 rfl)
  | 0, _ + 2, [], _, _ => rfl
  | 0, _ + 2, [_], _, _ => rfl
  | 0, _ + 2, _ :: _ :: _, _, _ => rfl
  | _ + 1, 0, [], _, _ => rfl
  | _ + 1, 0, _ :: _, _, _ => rfl
  | _ + 1, _ + 1, [], _, _ => rfl
  | i + 1, k + 1, _ :: rest, h0, h1 =>
      getAt_swapAt_ne i k rest (fun h => h0 (congrArg Nat.succ h)) (fun h => h1 (congrArg Nat.succ h))

/-- Disjoint `swapAt` operations commute (`i + 2 ≤ j`). -/
theorem swapAt_far_comm :
    ∀ (i j : Nat) (p : List Nat), i + 2 ≤ j → swapAt j (swapAt i p) = swapAt i (swapAt j p)
  | 0, 0, _, h => by omega0
  | 0, 1, _, h => by omega0
  | 0, _ + 2, [], _ => rfl
  | 0, _ + 2, [_], _ => rfl
  | 0, _ + 2, _ :: _ :: _, _ => rfl
  | _ + 1, 0, _, h => by omega0
  | _ + 1, _ + 1, [], _ => rfl
  | i + 1, j + 1, a :: rest, h =>
      congrArg (a :: ·) (swapAt_far_comm i j rest (by omega0))

/-- Adjacent `swapAt` operations satisfy the Coxeter braid relation when `i + 2 < p.length`. -/
theorem swapAt_braid :
    ∀ (i : Nat) (p : List Nat), i + 2 < p.length →
      swapAt i (swapAt (i + 1) (swapAt i p)) = swapAt (i + 1) (swapAt i (swapAt (i + 1) p))
  | 0, [], h => by cases h
  | 0, [_], h => by dsimp [List.length] at h; omega0
  | 0, [_, _], h => by dsimp [List.length] at h; omega0
  | 0, _ :: _ :: _ :: _, _ => rfl
  | _ + 1, [], h => by cases h
  | i + 1, a :: rest, h =>
      congrArg (a :: ·) (swapAt_braid i rest (by dsimp [List.length] at h; omega0))

/-- Predicate stating that `p` is a list of length `n` with pairwise distinct entries. -/
@[expose] def PermDist (n : Nat) (p : List Nat) : Prop :=
  p.length = n ∧ ∀ k₁ k₂, k₁ < n → k₂ < n → k₁ ≠ k₂ → getAt k₁ p ≠ getAt k₂ p

/-- `idPerm n` has length `n`. -/
theorem length_idPerm : ∀ (n : Nat), (idPerm n).length = n
  | 0 => rfl
  | n + 1 => by
      change (idPerm n ++ [n]).length = n + 1
      rw [List.length_append, length_idPerm n]
      rfl

/-- `getAt k (xs ++ ys)` when `k < xs.length`. -/
private theorem getAt_append_left :
    ∀ (k : Nat) (xs ys : List Nat), k < xs.length → getAt k (xs ++ ys) = getAt k xs
  | 0, [], _, h => by cases h
  | 0, _ :: _, _, _ => rfl
  | k + 1, [], _, h => by cases h
  | k + 1, _ :: rest, ys, h => getAt_append_left k rest ys (by dsimp [List.length] at h; omega0)

/-- `getAt xs.length (xs ++ [v]) = v`. -/
private theorem getAt_append_singleton :
    ∀ (xs : List Nat) (v : Nat), getAt xs.length (xs ++ [v]) = v
  | [], _ => rfl
  | _ :: rest, v => getAt_append_singleton rest v

/-- Entry `i < n` of `idPerm n` equals `i`. -/
theorem getAt_idPerm : ∀ (n k : Nat), k < n → getAt k (idPerm n) = k
  | 0, _, h => by cases h
  | n + 1, k, h => by
      change getAt k (idPerm n ++ [n]) = k
      by_cases hk : k < n
      · rw [getAt_append_left k (idPerm n) [n] (by rw [length_idPerm]; exact hk)]
        exact getAt_idPerm n k hk
      · have hEq : k = n := by omega0
        subst hEq
        have hLen : (idPerm k).length = k := length_idPerm k
        have hGet := getAt_append_singleton (idPerm k) k
        rw [hLen] at hGet
        exact hGet

/-- `idPerm n` satisfies `PermDist n`. -/
theorem permDist_idPerm (n : Nat) : PermDist n (idPerm n) :=
  ⟨length_idPerm n, fun k₁ k₂ h1 h2 hNe => by
    rw [getAt_idPerm n k₁ h1, getAt_idPerm n k₂ h2]
    exact hNe⟩

/-- `swapAt i p = p` whenever `p.length ≤ i + 1`. -/
private theorem swapAt_of_le_length :
    ∀ (i : Nat) (p : List Nat), p.length ≤ i + 1 → swapAt i p = p
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => by dsimp [List.length] at h; omega0
  | _ + 1, [], _ => rfl
  | i + 1, a :: rest, h =>
      congrArg (a :: ·) (swapAt_of_le_length i rest (by dsimp [List.length] at h; omega0))

/-- `swapAt i` preserves `PermDist n` unconditionally. -/
theorem permDist_swapAt {n i : Nat} {p : List Nat} (hp : PermDist n p) :
    PermDist n (swapAt i p) := by
  by_cases hi : i + 1 < n
  · refine ⟨(length_swapAt i p).trans hp.1, fun k₁ k₂ h1 h2 hNe => ?_⟩
    have hLen : i + 1 < p.length := by rw [hp.1]; exact hi
    let mapIdx (k : Nat) : Nat := if k = i then i + 1 else if k = i + 1 then i else k
    have hGet : ∀ k, getAt k (swapAt i p) = getAt (mapIdx k) p := fun k => by
      dsimp only [mapIdx]
      by_cases hki : k = i
      · rw [ite_eq_left hki, hki]; exact getAt_swapAt_left i p hLen
      · rw [ite_eq_right hki]
        by_cases hki1 : k = i + 1
        · rw [ite_eq_left hki1, hki1]; exact getAt_swapAt_right i p hLen
        · rw [ite_eq_right hki1]; exact getAt_swapAt_ne i k p hki hki1
    have hLt : ∀ k, k < n → mapIdx k < n := fun k hk => by
      dsimp only [mapIdx]
      by_cases hki : k = i
      · rw [ite_eq_left hki]; exact hi
      · rw [ite_eq_right hki]
        by_cases hki1 : k = i + 1
        · rw [ite_eq_left hki1]; omega0
        · rw [ite_eq_right hki1]; exact hk
    have hInj : mapIdx k₁ ≠ mapIdx k₂ := by
      intro hEq
      dsimp only [mapIdx] at hEq
      by_cases h1i : k₁ = i <;> by_cases h2i : k₂ = i
      · exact hNe (h1i.trans h2i.symm)
      · rw [ite_eq_left h1i, ite_eq_right h2i] at hEq
        by_cases h2i1 : k₂ = i + 1
        · rw [ite_eq_left h2i1] at hEq; omega0
        · rw [ite_eq_right h2i1] at hEq; exact h2i1 hEq.symm
      · rw [ite_eq_right h1i, ite_eq_left h2i] at hEq
        by_cases h1i1 : k₁ = i + 1
        · rw [ite_eq_left h1i1] at hEq; omega0
        · rw [ite_eq_right h1i1] at hEq; exact h1i1 hEq
      · rw [ite_eq_right h1i, ite_eq_right h2i] at hEq
        by_cases h1i1 : k₁ = i + 1 <;> by_cases h2i1 : k₂ = i + 1
        · exact hNe (h1i1.trans h2i1.symm)
        · rw [ite_eq_left h1i1, ite_eq_right h2i1] at hEq; exact h2i hEq.symm
        · rw [ite_eq_right h1i1, ite_eq_left h2i1] at hEq; exact h1i hEq
        · rw [ite_eq_right h1i1, ite_eq_right h2i1] at hEq; exact hNe hEq
    rw [hGet k₁, hGet k₂]
    exact hp.2 (mapIdx k₁) (mapIdx k₂) (hLt k₁ h1) (hLt k₂ h2) hInj
  · rw [swapAt_of_le_length i p (by have := hp.1; omega0)]
    exact hp

/-! ## Canonical elements of the Iwahori–Hecke algebra `H_n(v, z)` -/

/-- Checks that a Hecke term list is strictly sorted above `prev` with nonzero coefficients. -/
@[expose] def isCanHFrom (prev : List Nat) : List (List Nat × BivLaurentInt) → Bool
  | [] => true
  | (p, c) :: rest => listNatLt prev p && decide (c ≠ BivariateInt.zero) && isCanHFrom p rest

/-- Checks that a Hecke term list is strictly sorted with nonzero coefficients. -/
@[expose] def isCanH : List (List Nat × BivLaurentInt) → Bool
  | [] => true
  | (p, c) :: rest => decide (c ≠ BivariateInt.zero) && isCanHFrom p rest

set_option genInjectivity false in
/-- Canonical finite linear combination in the Iwahori–Hecke algebra over `BivLaurentInt`. -/
structure HeckeElem where
  /-- Strictly sorted list of `(permutation, nonzero BivLaurentInt coefficient)` terms. -/
  terms : List (List Nat × BivLaurentInt)
  /-- Proof that `terms` is strictly sorted with nonzero coefficients. -/
  canonical : isCanH terms = true

/-- Structural extensionality for `HeckeElem`. -/
theorem HeckeElem.ext_terms {x y : HeckeElem} (h : x.terms = y.terms) : x = y := by
  cases x; cases y; dsimp only at h; subst h; rfl

/-- Decidable equality on `HeckeElem`. -/
instance : DecidableEq HeckeElem := fun x y =>
  match decEq x.terms y.terms with
  | isTrue h => isTrue (HeckeElem.ext_terms h)
  | isFalse h => isFalse (fun hEq => h (congrArg HeckeElem.terms hEq))

private theorem isCanHFrom_weaken {a b : List Nat} (hab : listNatLt a b = true) :
    ∀ {xs : List (List Nat × BivLaurentInt)}, isCanHFrom b xs = true → isCanHFrom a xs = true
  | [], _ => rfl
  | (p, _) :: _, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, hNe⟩ := and_true_iff.mp h1
      exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨listNatLt_trans hab hLt, hNe⟩, hRest⟩

/-- Dropping the lower-bound guard of a canonical Hecke tail preserves canonical form. -/
theorem isCanH_of_from {a : List Nat} :
    ∀ {xs : List (List Nat × BivLaurentInt)}, isCanHFrom a xs = true → isCanH xs = true
  | [], _ => rfl
  | (_, _) :: _, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨_, hNe⟩ := and_true_iff.mp h1
      exact and_true_iff.mpr ⟨hNe, hRest⟩

/-- Insert a single `(p, c)` term into a canonical Hecke term list. -/
@[expose] def addHInsert (p : List Nat) (c : BivLaurentInt) :
    List (List Nat × BivLaurentInt) → List (List Nat × BivLaurentInt)
  | [] => if c = BivariateInt.zero then [] else [(p, c)]
  | (p2, c2) :: rest =>
      match listNatLt p p2 with
      | true => if c = BivariateInt.zero then (p2, c2) :: rest else (p, c) :: (p2, c2) :: rest
      | false =>
          if p = p2 then
            let s := BivariateInt.add c c2
            if s = BivariateInt.zero then rest else (p, s) :: rest
          else
            (p2, c2) :: addHInsert p c rest

/-- Add two canonical Hecke term lists. -/
@[expose] def addHTerms :
    List (List Nat × BivLaurentInt) → List (List Nat × BivLaurentInt) →
    List (List Nat × BivLaurentInt)
  | [], ys => ys
  | (p, c) :: xs, ys => addHTerms xs (addHInsert p c ys)

/-- Scale a Hecke term list by a bivariate Laurent scalar `s`. -/
@[expose] def scaleHTerms (s : BivLaurentInt) :
    List (List Nat × BivLaurentInt) → List (List Nat × BivLaurentInt)
  | [] => []
  | (p, c) :: rest =>
      let sc := BivariateInt.mul s c
      if sc = BivariateInt.zero then scaleHTerms s rest
      else (p, sc) :: scaleHTerms s rest

/-- Coefficient lookup at permutation `p` in a Hecke term list. -/
@[expose] def coeffHTerms (p : List Nat) : List (List Nat × BivLaurentInt) → BivLaurentInt
  | [] => BivariateInt.zero
  | (p1, c1) :: rest => if p = p1 then c1 else coeffHTerms p rest

private theorem isCanHFrom_addHInsert (p : List Nat) (c : BivLaurentInt) :
    ∀ {prev : List Nat} {ys : List (List Nat × BivLaurentInt)},
      listNatLt prev p = true → isCanHFrom prev ys = true →
      isCanHFrom prev (addHInsert p c ys) = true
  | _, [], hPrevP, _ => by
      rw [addHInsert.eq_1]
      by_cases hc : c = BivariateInt.zero
      · rw [ite_eq_left hc]; rfl
      · rw [ite_eq_right hc]
        exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hPrevP, decide_eq_true hc⟩, rfl⟩
  | prev, (p2, c2) :: rest, hPrevP, hCan => by
      have ⟨h1, hRest⟩ := and_true_iff.mp hCan
      have ⟨hPrevP2, hNe2⟩ := and_true_iff.mp h1
      rw [addHInsert.eq_2]
      cases hLt : listNatLt p p2 with
      | true =>
          by_cases hc : c = BivariateInt.zero
          · rw [ite_eq_left hc]; exact hCan
          · rw [ite_eq_right hc]
            refine and_true_iff.mpr ⟨and_true_iff.mpr ⟨hPrevP, decide_eq_true hc⟩, ?_⟩
            exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hLt, hNe2⟩, hRest⟩
      | false =>
          by_cases hEq : p = p2
          · rw [ite_eq_left hEq]
            dsimp only
            by_cases hs : BivariateInt.add c c2 = BivariateInt.zero
            · rw [ite_eq_left hs]
              exact isCanHFrom_weaken hPrevP2 hRest
            · rw [ite_eq_right hs]
              rw [hEq]
              exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hPrevP2, decide_eq_true hs⟩, hRest⟩
          · rw [ite_eq_right hEq]
            have hP2P : listNatLt p2 p = true := by
              rcases listNatLt_trichotomy p p2 with hT | hT | hT
              · rw [hT] at hLt; cases hLt
              · exact False.elim (hEq hT)
              · exact hT
            exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hPrevP2, hNe2⟩,
              isCanHFrom_addHInsert p c hP2P hRest⟩

/-- `addHInsert` preserves canonical form. -/
theorem isCanH_addHInsert (p : List Nat) (c : BivLaurentInt) :
    ∀ {ys : List (List Nat × BivLaurentInt)}, isCanH ys = true →
      isCanH (addHInsert p c ys) = true
  | [], _ => by
      rw [addHInsert.eq_1]
      by_cases hc : c = BivariateInt.zero
      · rw [ite_eq_left hc]; rfl
      · rw [ite_eq_right hc]
        exact and_true_iff.mpr ⟨decide_eq_true hc, rfl⟩
  | (p2, c2) :: rest, hCan => by
      have ⟨hNe2, hRest⟩ := and_true_iff.mp hCan
      rw [addHInsert.eq_2]
      cases hLt : listNatLt p p2 with
      | true =>
          by_cases hc : c = BivariateInt.zero
          · rw [ite_eq_left hc]; exact hCan
          · rw [ite_eq_right hc]
            refine and_true_iff.mpr ⟨decide_eq_true hc, ?_⟩
            exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hLt, hNe2⟩, hRest⟩
      | false =>
          by_cases hEq : p = p2
          · rw [ite_eq_left hEq]
            dsimp only
            by_cases hs : BivariateInt.add c c2 = BivariateInt.zero
            · rw [ite_eq_left hs]
              exact isCanH_of_from hRest
            · rw [ite_eq_right hs]
              rw [hEq]
              exact and_true_iff.mpr ⟨decide_eq_true hs, hRest⟩
          · rw [ite_eq_right hEq]
            have hP2P : listNatLt p2 p = true := by
              rcases listNatLt_trichotomy p p2 with hT | hT | hT
              · rw [hT] at hLt; cases hLt
              · exact False.elim (hEq hT)
              · exact hT
            exact and_true_iff.mpr ⟨hNe2, isCanHFrom_addHInsert p c hP2P hRest⟩

/-- `addHTerms` preserves canonical form. -/
theorem isCanH_addHTerms :
    ∀ (xs ys : List (List Nat × BivLaurentInt)), isCanH ys = true →
      isCanH (addHTerms xs ys) = true
  | [], _, hY => hY
  | (p, c) :: xs, ys, hY =>
      isCanH_addHTerms xs (addHInsert p c ys) (isCanH_addHInsert p c hY)

private theorem isCanHFrom_scaleHTerms (s : BivLaurentInt) :
    ∀ {prev : List Nat} {xs : List (List Nat × BivLaurentInt)},
      isCanHFrom prev xs = true → isCanHFrom prev (scaleHTerms s xs) = true
  | _, [], _ => rfl
  | prev, (p, c) :: rest, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, _⟩ := and_true_iff.mp h1
      rw [scaleHTerms.eq_2]
      dsimp only
      by_cases hz : BivariateInt.mul s c = BivariateInt.zero
      · rw [ite_eq_left hz]
        exact isCanHFrom_scaleHTerms s (isCanHFrom_weaken hLt hRest)
      · rw [ite_eq_right hz]
        exact and_true_iff.mpr
          ⟨and_true_iff.mpr ⟨hLt, decide_eq_true hz⟩, isCanHFrom_scaleHTerms s hRest⟩

/-- `scaleHTerms` preserves canonical form. -/
theorem isCanH_scaleHTerms (s : BivLaurentInt) :
    ∀ {xs : List (List Nat × BivLaurentInt)}, isCanH xs = true →
      isCanH (scaleHTerms s xs) = true
  | [], _ => rfl
  | (p, c) :: rest, h => by
      have ⟨_, hRest⟩ := and_true_iff.mp h
      rw [scaleHTerms.eq_2]
      dsimp only
      by_cases hz : BivariateInt.mul s c = BivariateInt.zero
      · rw [ite_eq_left hz]
        exact isCanH_scaleHTerms s (isCanH_of_from hRest)
      · rw [ite_eq_right hz]
        exact and_true_iff.mpr ⟨decide_eq_true hz, isCanHFrom_scaleHTerms s hRest⟩

/-- A canonical Hecke tail above `prev` has zero coefficient at any key `≤ prev`. -/
theorem coeffHTerms_eq_zero_of_lt {prev p : List Nat} (hLe : listNatLt prev p = false) :
    ∀ {xs : List (List Nat × BivLaurentInt)}, isCanHFrom prev xs = true →
      coeffHTerms p xs = BivariateInt.zero
  | [], _ => rfl
  | (p1, _) :: rest, hCan => by
      have ⟨h1, hRest⟩ := and_true_iff.mp hCan
      have ⟨hPrevP1, _⟩ := and_true_iff.mp h1
      have hNe : p ≠ p1 := fun hEq => by rw [hEq, hPrevP1] at hLe; cases hLe
      change (if p = p1 then _ else coeffHTerms p rest) = BivariateInt.zero
      rw [ite_eq_right hNe]
      have hNotLt : listNatLt p1 p = false := by
        cases h2 : listNatLt p1 p with
        | false => rfl
        | true =>
            have hPP := listNatLt_trans hPrevP1 h2
            rw [hPP] at hLe; cases hLe
      exact coeffHTerms_eq_zero_of_lt hNotLt hRest

private theorem canonical_hTerms_eq_of_coeff_eq :
    ∀ {xs ys : List (List Nat × BivLaurentInt)},
      isCanH xs = true → isCanH ys = true →
      (∀ p, coeffHTerms p xs = coeffHTerms p ys) → xs = ys
  | [], [], _, _, _ => rfl
  | (p1, c1) :: _, [], hX, _, hCoeff => by
      have ⟨hNe1, _⟩ := and_true_iff.mp hX
      have hc1 : c1 ≠ BivariateInt.zero := of_decide_eq_true hNe1
      have h0 := hCoeff p1
      change (if p1 = p1 then c1 else _) = BivariateInt.zero at h0
      rw [ite_eq_left rfl] at h0
      exact False.elim (hc1 h0)
  | [], (p2, c2) :: _, _, hY, hCoeff => by
      have ⟨hNe2, _⟩ := and_true_iff.mp hY
      have hc2 : c2 ≠ BivariateInt.zero := of_decide_eq_true hNe2
      have h0 := hCoeff p2
      change BivariateInt.zero = (if p2 = p2 then c2 else _) at h0
      rw [ite_eq_left rfl] at h0
      exact False.elim (hc2 h0.symm)
  | (p1, c1) :: rest1, (p2, c2) :: rest2, hX, hY, hCoeff => by
      have ⟨hNe1, hRest1⟩ := and_true_iff.mp hX
      have ⟨hNe2, hRest2⟩ := and_true_iff.mp hY
      have hc1 : c1 ≠ BivariateInt.zero := of_decide_eq_true hNe1
      have hc2 : c2 ≠ BivariateInt.zero := of_decide_eq_true hNe2
      rcases listNatLt_trichotomy p1 p2 with hLt | hEq | hGt
      · have h0 := hCoeff p1
        have hNe12 : p1 ≠ p2 := fun h => by rw [h, listNatLt_irrefl] at hLt; cases hLt
        change (if p1 = p1 then c1 else _) = (if p1 = p2 then c2 else coeffHTerms p1 rest2) at h0
        rw [ite_eq_left rfl, ite_eq_right hNe12,
            coeffHTerms_eq_zero_of_lt (listNatLt_asymm hLt) hRest2] at h0
        exact False.elim (hc1 h0)
      · subst hEq
        have hHead : c1 = c2 := by
          have h0 := hCoeff p1
          change (if p1 = p1 then c1 else _) = (if p1 = p1 then c2 else _) at h0
          rw [ite_eq_left rfl, ite_eq_left rfl] at h0
          exact h0
        subst hHead
        have hTail : rest1 = rest2 :=
          canonical_hTerms_eq_of_coeff_eq (isCanH_of_from hRest1) (isCanH_of_from hRest2)
            (fun p => by
              by_cases hp : p = p1
              · subst hp
                rw [coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p) hRest1,
                    coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p) hRest2]
              · have h0 := hCoeff p
                change (if p = p1 then c1 else coeffHTerms p rest1) =
                  (if p = p1 then c1 else coeffHTerms p rest2) at h0
                rw [ite_eq_right hp, ite_eq_right hp] at h0
                exact h0)
        rw [hTail]
      · have h0 := hCoeff p2
        have hNe21 : p2 ≠ p1 := fun h => by rw [h, listNatLt_irrefl] at hGt; cases hGt
        change (if p2 = p1 then c1 else coeffHTerms p2 rest1) = (if p2 = p2 then c2 else _) at h0
        rw [ite_eq_right hNe21, ite_eq_left rfl,
            coeffHTerms_eq_zero_of_lt (listNatLt_asymm hGt) hRest1] at h0
        exact False.elim (hc2 h0.symm)

private theorem coeffHTerms_addHInsert (p0 : List Nat) (c0 : BivLaurentInt) (p : List Nat) :
    ∀ {ys : List (List Nat × BivLaurentInt)}, isCanH ys = true →
      coeffHTerms p (addHInsert p0 c0 ys) =
        BivariateInt.add (if p = p0 then c0 else BivariateInt.zero) (coeffHTerms p ys)
  | [], _ => by
      rw [addHInsert.eq_1]
      by_cases hc0 : c0 = BivariateInt.zero
      · rw [ite_eq_left hc0]
        change BivariateInt.zero = BivariateInt.add (if p = p0 then c0 else BivariateInt.zero) BivariateInt.zero
        by_cases hp : p = p0
        · rw [ite_eq_left hp, hc0, BivariateInt.add_zero]
        · rw [ite_eq_right hp, BivariateInt.add_zero]
      · rw [ite_eq_right hc0]
        change (if p = p0 then c0 else BivariateInt.zero) =
          BivariateInt.add (if p = p0 then c0 else BivariateInt.zero) BivariateInt.zero
        rw [BivariateInt.add_zero]
  | (p2, c2) :: rest, hCan => by
      have ⟨_, hRest⟩ := and_true_iff.mp hCan
      rw [addHInsert.eq_2]
      cases hLt : listNatLt p0 p2 with
      | true =>
          dsimp only
          by_cases hc0 : c0 = BivariateInt.zero
          · rw [ite_eq_left hc0]
            by_cases hp : p = p0
            · rw [ite_eq_left hp, hc0, BivariateInt.zero_add]
            · rw [ite_eq_right hp, BivariateInt.zero_add]
          · rw [ite_eq_right hc0]
            change (if p = p0 then c0 else if p = p2 then c2 else coeffHTerms p rest) =
              BivariateInt.add (if p = p0 then c0 else BivariateInt.zero)
                (if p = p2 then c2 else coeffHTerms p rest)
            by_cases hp : p = p0
            · have hNe2 : p ≠ p2 := fun h => by
                rw [hp] at h; rw [h, listNatLt_irrefl] at hLt; cases hLt
              rw [ite_eq_left hp, ite_eq_left hp, ite_eq_right hNe2]
              have hZ : coeffHTerms p rest = BivariateInt.zero := by
                rw [hp]; exact coeffHTerms_eq_zero_of_lt (listNatLt_asymm hLt) hRest
              rw [hZ, BivariateInt.add_zero]
            · rw [ite_eq_right hp, ite_eq_right hp, BivariateInt.zero_add]
      | false =>
          dsimp only
          by_cases hEq : p0 = p2
          · rw [ite_eq_left hEq]
            by_cases hs : BivariateInt.add c0 c2 = BivariateInt.zero
            · rw [ite_eq_left hs]
              change coeffHTerms p rest =
                BivariateInt.add (if p = p0 then c0 else BivariateInt.zero)
                  (if p = p2 then c2 else coeffHTerms p rest)
              by_cases hp : p = p0
              · have hp2 : p = p2 := hp.trans hEq
                rw [ite_eq_left hp, ite_eq_left hp2, hs]
                rw [hp2]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p2) hRest
              · have hNe2 : p ≠ p2 := fun h => hp (h.trans hEq.symm)
                rw [ite_eq_right hp, ite_eq_right hNe2, BivariateInt.zero_add]
            · rw [ite_eq_right hs]
              change (if p = p0 then BivariateInt.add c0 c2 else coeffHTerms p rest) =
                BivariateInt.add (if p = p0 then c0 else BivariateInt.zero)
                  (if p = p2 then c2 else coeffHTerms p rest)
              by_cases hp : p = p0
              · have hp2 : p = p2 := hp.trans hEq
                rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp2]
              · have hNe2 : p ≠ p2 := fun h => hp (h.trans hEq.symm)
                rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hNe2, BivariateInt.zero_add]
          · rw [ite_eq_right hEq]
            change (if p = p2 then c2 else coeffHTerms p (addHInsert p0 c0 rest)) =
              BivariateInt.add (if p = p0 then c0 else BivariateInt.zero)
                (if p = p2 then c2 else coeffHTerms p rest)
            by_cases hp2 : p = p2
            · have hNe0 : p ≠ p0 := fun h => hEq (h.symm.trans hp2)
              rw [ite_eq_left hp2, ite_eq_right hNe0, ite_eq_left hp2, BivariateInt.zero_add]
            · rw [ite_eq_right hp2, ite_eq_right hp2]
              exact coeffHTerms_addHInsert p0 c0 p (isCanH_of_from hRest)

private theorem coeffHTerms_addHTerms (p : List Nat) :
    ∀ (xs ys : List (List Nat × BivLaurentInt)), isCanH xs = true → isCanH ys = true →
      coeffHTerms p (addHTerms xs ys) = BivariateInt.add (coeffHTerms p xs) (coeffHTerms p ys)
  | [], ys, _, _ => (BivariateInt.zero_add _).symm
  | (p1, c1) :: xs, ys, hX, hY => by
      have ⟨_, hRestX⟩ := and_true_iff.mp hX
      change coeffHTerms p (addHTerms xs (addHInsert p1 c1 ys)) =
        BivariateInt.add (if p = p1 then c1 else coeffHTerms p xs) (coeffHTerms p ys)
      rw [coeffHTerms_addHTerms p xs (addHInsert p1 c1 ys) (isCanH_of_from hRestX)
            (isCanH_addHInsert p1 c1 hY),
          coeffHTerms_addHInsert p1 c1 p hY]
      by_cases hp : p = p1
      · rw [ite_eq_left hp, ite_eq_left hp]
        have hZ : coeffHTerms p xs = BivariateInt.zero := by
          rw [hp]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p1) hRestX
        rw [hZ, BivariateInt.zero_add]
      · rw [ite_eq_right hp, ite_eq_right hp, BivariateInt.zero_add]

/-- Zero element of the Iwahori–Hecke algebra. -/
@[expose] def heckeZero : HeckeElem := ⟨[], rfl⟩

/-- Single basis element `T_p` with coefficient `1`. -/
@[expose] def heckeBasis (p : List Nat) : HeckeElem :=
  ⟨[(p, BivariateInt.one)], rfl⟩

/-- Identity element `T_{id_n} ∈ H_n`. -/
@[expose] def heckeOne (n : Nat) : HeckeElem := heckeBasis (idPerm n)

/-- Addition in `HeckeElem`. -/
@[expose] def heckeAdd (x y : HeckeElem) : HeckeElem :=
  ⟨addHTerms x.terms y.terms, isCanH_addHTerms x.terms y.terms y.canonical⟩

/-- Scalar multiplication by `s ∈ BivLaurentInt` in `HeckeElem`. -/
@[expose] def heckeScale (s : BivLaurentInt) (x : HeckeElem) : HeckeElem :=
  ⟨scaleHTerms s x.terms, isCanH_scaleHTerms s x.canonical⟩

/-- Coefficient of basis permutation `p` in `x : HeckeElem`. -/
@[expose] def coeffH (p : List Nat) (x : HeckeElem) : BivLaurentInt :=
  coeffHTerms p x.terms

/-- Coefficient-wise extensionality for `HeckeElem`. -/
theorem hecke_ext {x y : HeckeElem} (h : ∀ p, coeffH p x = coeffH p y) : x = y :=
  HeckeElem.ext_terms (canonical_hTerms_eq_of_coeff_eq x.canonical y.canonical h)

/-- Linear extension of a basis map `f : List Nat → HeckeElem` to `HeckeElem`. -/
@[expose] def linExtH (f : List Nat → HeckeElem) : List (List Nat × BivLaurentInt) → HeckeElem
  | [] => heckeZero
  | (p, c) :: rest => heckeAdd (heckeScale c (f p)) (linExtH f rest)

/-- Apply a basis map `f : List Nat → HeckeElem` linearly to `x : HeckeElem`. -/
@[expose] def applyLinH (f : List Nat → HeckeElem) (x : HeckeElem) : HeckeElem :=
  linExtH f x.terms

/-! ## Iwahori–Hecke generator action and braid representation -/

/-- Right action of the Hecke generator `g_i` (`T_p · g_i`) on a single basis permutation `p`:
- if `p(i) < p(i + 1)`: `T_{p · s_i}`,
- else: `T_{p · s_i} + z · T_p`. -/
@[expose] def heckeGenPosBasis (i : Nat) (p : List Nat) : HeckeElem :=
  let q := swapAt i p
  if getAt i p < getAt (i + 1) p then heckeBasis q
  else heckeAdd (heckeBasis q) (heckeScale (zPow 1) (heckeBasis p))

/-- Right action of the inverse Hecke generator `g_i⁻¹ = g_i - z` on a basis permutation `p`:
- if `p(i) < p(i + 1)`: `T_{p · s_i} - z · T_p`,
- else: `T_{p · s_i}`. -/
@[expose] def heckeGenNegBasis (i : Nat) (p : List Nat) : HeckeElem :=
  let q := swapAt i p
  if getAt i p < getAt (i + 1) p then
    heckeAdd (heckeBasis q) (heckeScale (BivariateInt.neg (zPow 1)) (heckeBasis p))
  else heckeBasis q

/-- Right action of the Hecke generator `g_i` on `x : HeckeElem`. -/
@[expose] def heckeGenPos (i : Nat) (x : HeckeElem) : HeckeElem :=
  applyLinH (heckeGenPosBasis i) x

/-- Right action of `g_i⁻¹` on `x : HeckeElem`. -/
@[expose] def heckeGenNeg (i : Nat) (x : HeckeElem) : HeckeElem :=
  applyLinH (heckeGenNegBasis i) x

/-- Right action of a braid generator `σ_i^{±1}` in `H_n(v, z)`:
- `σ_i ↦ v · g_i`,
- `σ_i⁻¹ ↦ v⁻¹ · g_i⁻¹`. -/
@[expose] def heckeBraidStep {n : Nat} (g : Generator n) (x : HeckeElem) : HeckeElem :=
  match g.sign with
  | .positive => heckeScale (vPow 1) (heckeGenPos g.index.val x)
  | .negative => heckeScale (vPow (-1)) (heckeGenNeg g.index.val x)

/-- Action of a braid word `w : Word n` on `x : HeckeElem`. -/
@[expose] def heckeWord {n : Nat} : Word n → HeckeElem → HeckeElem
  | [], x => x
  | g :: rest, x => heckeWord rest (heckeBraidStep g x)

/-- Image of a braid word `w : Word n` in the Iwahori–Hecke algebra `H_n(v, z)`. -/
@[expose] def braidHecke {n : Nat} (w : Word n) : HeckeElem :=
  heckeWord w (heckeOne n)

/-! ## Linearity and full Artin braid invariance -/

/-- All permutation keys in `xs` satisfy `PermDist n`. -/
@[expose] def AllPermDist (n : Nat) : List (List Nat × BivLaurentInt) → Prop
  | [] => True
  | (p, _) :: rest => PermDist n p ∧ AllPermDist n rest

private theorem coeffHTerms_scaleHTerms_can (s : BivLaurentInt) (p : List Nat) :
    ∀ {xs : List (List Nat × BivLaurentInt)}, isCanH xs = true →
      coeffHTerms p (scaleHTerms s xs) = BivariateInt.mul s (coeffHTerms p xs)
  | [], _ => (BivariateInt.mul_zero s).symm
  | (p1, c1) :: rest, hCan => by
      have ⟨_, hRest⟩ := and_true_iff.mp hCan
      rw [scaleHTerms.eq_2]
      dsimp only
      by_cases hz : BivariateInt.mul s c1 = BivariateInt.zero
      · rw [ite_eq_left hz]
        change coeffHTerms p (scaleHTerms s rest) =
          BivariateInt.mul s (if p = p1 then c1 else coeffHTerms p rest)
        by_cases hp : p = p1
        · rw [ite_eq_left hp, hz]
          rw [coeffHTerms_scaleHTerms_can s p (isCanH_of_from hRest)]
          have hZ : coeffHTerms p rest = BivariateInt.zero := by
            rw [hp]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p1) hRest
          rw [hZ, BivariateInt.mul_zero]
        · rw [ite_eq_right hp]
          exact coeffHTerms_scaleHTerms_can s p (isCanH_of_from hRest)
      · rw [ite_eq_right hz]
        change (if p = p1 then BivariateInt.mul s c1 else coeffHTerms p (scaleHTerms s rest)) =
          BivariateInt.mul s (if p = p1 then c1 else coeffHTerms p rest)
        by_cases hp : p = p1
        · rw [ite_eq_left hp, ite_eq_left hp]
        · rw [ite_eq_right hp, ite_eq_right hp]
          exact coeffHTerms_scaleHTerms_can s p (isCanH_of_from hRest)

/-- Coefficient of the zero Hecke element is zero everywhere. -/
theorem coeffH_zero (p : List Nat) : coeffH p heckeZero = BivariateInt.zero := rfl

/-- Coefficient of a basis element `heckeBasis q` is `1` at `q` and `0` elsewhere. -/
theorem coeffH_basis (p q : List Nat) :
    coeffH p (heckeBasis q) = if p = q then BivariateInt.one else BivariateInt.zero := rfl

/-- `coeffH` is additive on `HeckeElem`. -/
theorem coeffH_add (p : List Nat) (x y : HeckeElem) :
    coeffH p (heckeAdd x y) = BivariateInt.add (coeffH p x) (coeffH p y) :=
  coeffHTerms_addHTerms p x.terms y.terms x.canonical y.canonical

/-- `coeffH` is homogeneous under scalar multiplication by `BivLaurentInt`. -/
theorem coeffH_scale (p : List Nat) (s : BivLaurentInt) (x : HeckeElem) :
    coeffH p (heckeScale s x) = BivariateInt.mul s (coeffH p x) :=
  coeffHTerms_scaleHTerms_can s p x.canonical

/-- Addition in `HeckeElem` is commutative. -/
theorem heckeAdd_comm (x y : HeckeElem) : heckeAdd x y = heckeAdd y x :=
  hecke_ext (fun p => by rw [coeffH_add, coeffH_add, BivariateInt.add_comm])

/-- Addition in `HeckeElem` is associative. -/
theorem heckeAdd_assoc (x y z : HeckeElem) :
    heckeAdd (heckeAdd x y) z = heckeAdd x (heckeAdd y z) :=
  hecke_ext (fun p => by rw [coeffH_add, coeffH_add, coeffH_add, coeffH_add, BivariateInt.add_assoc])

/-- `heckeZero` is a right additive identity. -/
theorem heckeAdd_zero (x : HeckeElem) : heckeAdd x heckeZero = x :=
  hecke_ext (fun p => by rw [coeffH_add, coeffH_zero, BivariateInt.add_zero])

/-- `heckeZero` is a left additive identity. -/
theorem heckeZero_add (x : HeckeElem) : heckeAdd heckeZero x = x :=
  hecke_ext (fun p => by rw [coeffH_add, coeffH_zero, BivariateInt.zero_add])

/-- Scaling by zero annihilates any `HeckeElem`. -/
theorem heckeScale_zero (x : HeckeElem) : heckeScale BivariateInt.zero x = heckeZero :=
  hecke_ext (fun p => by rw [coeffH_scale, coeffH_zero, BivariateInt.zero_mul])

/-- Scaling by one preserves any `HeckeElem`. -/
theorem heckeScale_one (x : HeckeElem) : heckeScale BivariateInt.one x = x :=
  hecke_ext (fun p => by rw [coeffH_scale, BivariateInt.one_mul])

/-- Scalar multiplication distributes over `heckeAdd`. -/
theorem heckeScale_add (s : BivLaurentInt) (x y : HeckeElem) :
    heckeScale s (heckeAdd x y) = heckeAdd (heckeScale s x) (heckeScale s y) :=
  hecke_ext (fun p => by
    rw [coeffH_scale, coeffH_add, coeffH_add, coeffH_scale, coeffH_scale, BivariateInt.mul_add])

/-- Scalar multiplication in `HeckeElem` is associative. -/
theorem heckeScale_scale (s t : BivLaurentInt) (x : HeckeElem) :
    heckeScale s (heckeScale t x) = heckeScale (BivariateInt.mul s t) x :=
  hecke_ext (fun p => by rw [coeffH_scale, coeffH_scale, coeffH_scale, BivariateInt.mul_assoc])

/-- Scaling `heckeZero` yields `heckeZero`. -/
theorem heckeScale_heckeZero (s : BivLaurentInt) : heckeScale s heckeZero = heckeZero :=
  hecke_ext (fun p => by rw [coeffH_scale, coeffH_zero, BivariateInt.mul_zero])

/-- Coefficient of `linExtH f xs` at `q` expressed via `addHInsert`. -/
private theorem linExtH_addHInsert (f : List Nat → HeckeElem) (p0 : List Nat) (c0 : BivLaurentInt) :
    ∀ (ys : List (List Nat × BivLaurentInt)),
      linExtH f (addHInsert p0 c0 ys) = heckeAdd (heckeScale c0 (f p0)) (linExtH f ys)
  | [] => by
      rw [addHInsert.eq_1]
      by_cases hc : c0 = BivariateInt.zero
      · rw [ite_eq_left hc, hc, heckeScale_zero, heckeZero_add]
      · rw [ite_eq_right hc]; rfl
  | (p2, c2) :: rest => by
      rw [addHInsert.eq_2]
      cases hLt : listNatLt p0 p2 with
      | true =>
          dsimp only
          by_cases hc : c0 = BivariateInt.zero
          · rw [ite_eq_left hc, hc, heckeScale_zero, heckeZero_add]
          · rw [ite_eq_right hc]; rfl
      | false =>
          dsimp only
          by_cases hEq : p0 = p2
          · rw [ite_eq_left hEq]
            by_cases hs : BivariateInt.add c0 c2 = BivariateInt.zero
            · rw [ite_eq_left hs]
              change linExtH f rest =
                heckeAdd (heckeScale c0 (f p0)) (heckeAdd (heckeScale c2 (f p2)) (linExtH f rest))
              rw [hEq, ← heckeAdd_assoc]
              have hSum : heckeAdd (heckeScale c0 (f p2)) (heckeScale c2 (f p2)) = heckeZero := by
                refine hecke_ext (fun q => ?_)
                rw [coeffH_add, coeffH_scale, coeffH_scale, ← BivariateInt.add_mul, hs,
                    BivariateInt.zero_mul, coeffH_zero]
              rw [hSum, heckeZero_add]
            · rw [ite_eq_right hs]
              change heckeAdd (heckeScale (BivariateInt.add c0 c2) (f p0)) (linExtH f rest) =
                heckeAdd (heckeScale c0 (f p0)) (heckeAdd (heckeScale c2 (f p2)) (linExtH f rest))
              rw [hEq, ← heckeAdd_assoc]
              have hSum : heckeScale (BivariateInt.add c0 c2) (f p2) =
                  heckeAdd (heckeScale c0 (f p2)) (heckeScale c2 (f p2)) := by
                refine hecke_ext (fun q => ?_)
                rw [coeffH_scale, coeffH_add, coeffH_scale, coeffH_scale, BivariateInt.add_mul]
              rw [hSum]
          · rw [ite_eq_right hEq]
            change heckeAdd (heckeScale c2 (f p2)) (linExtH f (addHInsert p0 c0 rest)) =
              heckeAdd (heckeScale c0 (f p0)) (heckeAdd (heckeScale c2 (f p2)) (linExtH f rest))
            rw [linExtH_addHInsert f p0 c0 rest, ← heckeAdd_assoc,
                heckeAdd_comm (heckeScale c2 (f p2)) (heckeScale c0 (f p0)), heckeAdd_assoc]

private theorem linExtH_addHTerms (f : List Nat → HeckeElem) :
    ∀ (xs ys : List (List Nat × BivLaurentInt)),
      linExtH f (addHTerms xs ys) = heckeAdd (linExtH f xs) (linExtH f ys)
  | [], ys => (heckeZero_add _).symm
  | (p, c) :: xs, ys => by
      change linExtH f (addHTerms xs (addHInsert p c ys)) =
        heckeAdd (heckeAdd (heckeScale c (f p)) (linExtH f xs)) (linExtH f ys)
      rw [linExtH_addHTerms f xs (addHInsert p c ys), linExtH_addHInsert f p c ys,
          ← heckeAdd_assoc, heckeAdd_comm (linExtH f xs) (heckeScale c (f p)), heckeAdd_assoc]

private theorem linExtH_scaleHTerms (f : List Nat → HeckeElem) (s : BivLaurentInt) :
    ∀ (xs : List (List Nat × BivLaurentInt)),
      linExtH f (scaleHTerms s xs) = heckeScale s (linExtH f xs)
  | [] => (heckeScale_heckeZero s).symm
  | (p, c) :: rest => by
      rw [scaleHTerms.eq_2]
      dsimp only
      by_cases hz : BivariateInt.mul s c = BivariateInt.zero
      · rw [ite_eq_left hz]
        change linExtH f (scaleHTerms s rest) =
          heckeScale s (heckeAdd (heckeScale c (f p)) (linExtH f rest))
        rw [heckeScale_add, heckeScale_scale, hz, heckeScale_zero, heckeZero_add,
            linExtH_scaleHTerms f s rest]
      · rw [ite_eq_right hz]
        change heckeAdd (heckeScale (BivariateInt.mul s c) (f p)) (linExtH f (scaleHTerms s rest)) =
          heckeScale s (heckeAdd (heckeScale c (f p)) (linExtH f rest))
        rw [heckeScale_add, heckeScale_scale, linExtH_scaleHTerms f s rest]

/-- `applyLinH f` preserves `heckeAdd`. -/
theorem applyLinH_add (f : List Nat → HeckeElem) (x y : HeckeElem) :
    applyLinH f (heckeAdd x y) = heckeAdd (applyLinH f x) (applyLinH f y) :=
  linExtH_addHTerms f x.terms y.terms

/-- `applyLinH f` preserves `heckeScale`. -/
theorem applyLinH_scale (f : List Nat → HeckeElem) (s : BivLaurentInt) (x : HeckeElem) :
    applyLinH f (heckeScale s x) = heckeScale s (applyLinH f x) :=
  linExtH_scaleHTerms f s x.terms

/-- `applyLinH f` on a single basis element `heckeBasis p` equals `f p`. -/
theorem applyLinH_basis (f : List Nat → HeckeElem) (p : List Nat) :
    applyLinH f (heckeBasis p) = f p := by
  change heckeAdd (heckeScale BivariateInt.one (f p)) heckeZero = f p
  rw [heckeScale_one, heckeAdd_zero]

/-- Two linear maps agreeing on every permutation with `PermDist n` agree on every `AllPermDist n`
element. -/
theorem applyLinH_congr_permDist {n : Nat} {f g : List Nat → HeckeElem}
    (hFg : ∀ p, PermDist n p → f p = g p) :
    ∀ {xs : List (List Nat × BivLaurentInt)}, AllPermDist n xs →
      linExtH f xs = linExtH g xs
  | [], _ => rfl
  | (p, c) :: rest, ⟨hp, hRest⟩ => by
      change heckeAdd (heckeScale c (f p)) (linExtH f rest) =
        heckeAdd (heckeScale c (g p)) (linExtH g rest)
      rw [hFg p hp, applyLinH_congr_permDist hFg hRest]

/-- Two linear maps agreeing on every permutation with `PermDist n` agree on every `AllPermDist n`
element (`applyLinH` form). -/
theorem applyLinH_congr_elem {n : Nat} {f g : List Nat → HeckeElem}
    (hFg : ∀ p, PermDist n p → f p = g p) {x : HeckeElem} (hx : AllPermDist n x.terms) :
    applyLinH f x = applyLinH g x :=
  applyLinH_congr_permDist hFg hx

/-- Two linear maps agreeing on all permutations agree on every `HeckeElem`. -/
theorem applyLinH_congr_all {f g : List Nat → HeckeElem} (hFg : ∀ p, f p = g p) (x : HeckeElem) :
    applyLinH f x = applyLinH g x := by
  unfold applyLinH
  induction x.terms with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨p, c⟩
      change heckeAdd (heckeScale c (f p)) (linExtH f tl) =
        heckeAdd (heckeScale c (g p)) (linExtH g tl)
      rw [hFg p, ih]

/-- Composition of two linear extensions. -/
theorem applyLinH_comp (f g : List Nat → HeckeElem) :
    ∀ (xs : List (List Nat × BivLaurentInt)),
      applyLinH f (linExtH g xs) = linExtH (fun p => applyLinH f (g p)) xs
  | [] => rfl
  | (p, c) :: rest => by
      change applyLinH f (heckeAdd (heckeScale c (g p)) (linExtH g rest)) =
        heckeAdd (heckeScale c (applyLinH f (g p))) (linExtH (fun q => applyLinH f (g q)) rest)
      rw [applyLinH_add, applyLinH_scale, applyLinH_comp f g rest]

/-- Composition of two linear extensions on `HeckeElem`. -/
theorem applyLinH_comp_elem (f g : List Nat → HeckeElem) (x : HeckeElem) :
    applyLinH f (applyLinH g x) = applyLinH (fun p => applyLinH f (g p)) x :=
  applyLinH_comp f g x.terms

private theorem allPermDist_addHInsert {n : Nat} {p : List Nat} (hp : PermDist n p)
    (c : BivLaurentInt) :
    ∀ {ys : List (List Nat × BivLaurentInt)}, AllPermDist n ys →
      AllPermDist n (addHInsert p c ys)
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
            exact ⟨hp2, allPermDist_addHInsert hp c hRest⟩

private theorem allPermDist_addHTerms {n : Nat} :
    ∀ {xs ys : List (List Nat × BivLaurentInt)},
      AllPermDist n xs → AllPermDist n ys → AllPermDist n (addHTerms xs ys)
  | [], _, _, hY => hY
  | (_p, c) :: xs, _ys, ⟨hp, hXs⟩, hY =>
      allPermDist_addHTerms (xs := xs) hXs (allPermDist_addHInsert hp c hY)

private theorem allPermDist_scaleHTerms {n : Nat} (s : BivLaurentInt) :
    ∀ {xs : List (List Nat × BivLaurentInt)},
      AllPermDist n xs → AllPermDist n (scaleHTerms s xs)
  | [], _ => trivial
  | (p, c) :: rest, ⟨hp, hRest⟩ => by
      rw [scaleHTerms.eq_2]
      dsimp only
      by_cases hz : BivariateInt.mul s c = BivariateInt.zero
      · rw [ite_eq_left hz]; exact allPermDist_scaleHTerms s hRest
      · rw [ite_eq_right hz]; exact ⟨hp, allPermDist_scaleHTerms s hRest⟩

private theorem allPermDist_linExtH {n : Nat} {f : List Nat → HeckeElem}
    (hf : ∀ p, PermDist n p → AllPermDist n (f p).terms) :
    ∀ {xs : List (List Nat × BivLaurentInt)},
      AllPermDist n xs → AllPermDist n (linExtH f xs).terms
  | [], _ => trivial
  | (p, c) :: _rest, ⟨hp, hRest⟩ =>
      allPermDist_addHTerms (allPermDist_scaleHTerms c (hf p hp)) (allPermDist_linExtH hf hRest)

/-- `heckeBraidStep` preserves `AllPermDist n`. -/
theorem allPermDist_heckeBraidStep {n : Nat} (g : Generator n) {x : HeckeElem}
    (hx : AllPermDist n x.terms) : AllPermDist n (heckeBraidStep g x).terms := by
  unfold heckeBraidStep
  cases g.sign with
  | positive =>
      refine allPermDist_scaleHTerms _ (allPermDist_linExtH (fun p hp => ?_) hx)
      unfold heckeGenPosBasis
      by_cases hlt : getAt g.index.val p < getAt (g.index.val + 1) p
      · rw [ite_eq_left hlt]; exact ⟨permDist_swapAt hp, trivial⟩
      · rw [ite_eq_right hlt]
        exact allPermDist_addHTerms ⟨permDist_swapAt hp, trivial⟩
          (allPermDist_scaleHTerms _ ⟨hp, trivial⟩)
  | negative =>
      refine allPermDist_scaleHTerms _ (allPermDist_linExtH (fun p hp => ?_) hx)
      unfold heckeGenNegBasis
      by_cases hlt : getAt g.index.val p < getAt (g.index.val + 1) p
      · rw [ite_eq_left hlt]
        exact allPermDist_addHTerms ⟨permDist_swapAt hp, trivial⟩
          (allPermDist_scaleHTerms _ ⟨hp, trivial⟩)
      · rw [ite_eq_right hlt]; exact ⟨permDist_swapAt hp, trivial⟩

/-- Basis-level cancellation: `g_i · g_i⁻¹ = 1` on any `PermDist n` permutation. -/
private theorem heckeGen_cancel_pos_neg {n i : Nat} (hi : i + 1 < n) {p : List Nat}
    (hp : PermDist n p) :
    heckeGenNeg i (heckeGenPosBasis i p) = heckeBasis p := by
  have hLen : i + 1 < p.length := by rw [hp.1]; exact hi
  have hNe : getAt i p ≠ getAt (i + 1) p :=
    hp.2 i (i + 1) (by omega0) hi (by omega0)
  unfold heckeGenNeg heckeGenPosBasis
  by_cases hLt : getAt i p < getAt (i + 1) p
  · rw [ite_eq_left hLt, applyLinH_basis]
    unfold heckeGenNegBasis
    rw [getAt_swapAt_left i p hLen, getAt_swapAt_right i p hLen]
    have hNotLt : ¬(getAt (i + 1) p < getAt i p) := by omega0
    rw [ite_eq_right hNotLt, swapAt_swapAt]
  · rw [ite_eq_right hLt, applyLinH_add, applyLinH_basis, applyLinH_scale, applyLinH_basis]
    unfold heckeGenNegBasis
    rw [getAt_swapAt_left i p hLen, getAt_swapAt_right i p hLen]
    have hGt : getAt (i + 1) p < getAt i p := by omega0
    rw [ite_eq_left hGt, ite_eq_right hLt, swapAt_swapAt]
    refine hecke_ext (fun q => ?_)
    rw [coeffH_add, coeffH_add, coeffH_scale, coeffH_scale, BivariateInt.add_assoc]
    have hCancel :
        BivariateInt.add (BivariateInt.mul (BivariateInt.neg (zPow 1)) (coeffH q (heckeBasis (swapAt i p))))
          (BivariateInt.mul (zPow 1) (coeffH q (heckeBasis (swapAt i p)))) = BivariateInt.zero := by
      rw [BivariateInt.neg_mul, BivariateInt.add_comm, BivariateInt.add_neg]
    rw [hCancel, BivariateInt.add_zero]

/-- Basis-level cancellation: `g_i⁻¹ · g_i = 1` on any `PermDist n` permutation. -/
private theorem heckeGen_cancel_neg_pos {n i : Nat} (hi : i + 1 < n) {p : List Nat}
    (hp : PermDist n p) :
    heckeGenPos i (heckeGenNegBasis i p) = heckeBasis p := by
  have hLen : i + 1 < p.length := by rw [hp.1]; exact hi
  have hNe : getAt i p ≠ getAt (i + 1) p :=
    hp.2 i (i + 1) (by omega0) hi (by omega0)
  unfold heckeGenPos heckeGenNegBasis
  by_cases hLt : getAt i p < getAt (i + 1) p
  · rw [ite_eq_left hLt, applyLinH_add, applyLinH_basis, applyLinH_scale, applyLinH_basis]
    unfold heckeGenPosBasis
    rw [getAt_swapAt_left i p hLen, getAt_swapAt_right i p hLen]
    have hNotLt : ¬(getAt (i + 1) p < getAt i p) := by omega0
    rw [ite_eq_right hNotLt, ite_eq_left hLt, swapAt_swapAt]
    refine hecke_ext (fun q => ?_)
    rw [coeffH_add, coeffH_add, coeffH_scale, coeffH_scale, BivariateInt.add_assoc]
    have hCancel :
        BivariateInt.add (BivariateInt.mul (zPow 1) (coeffH q (heckeBasis (swapAt i p))))
          (BivariateInt.mul (BivariateInt.neg (zPow 1)) (coeffH q (heckeBasis (swapAt i p)))) =
          BivariateInt.zero := by
      rw [BivariateInt.neg_mul, BivariateInt.add_neg]
    rw [hCancel, BivariateInt.add_zero]
  · rw [ite_eq_right hLt, applyLinH_basis]
    unfold heckeGenPosBasis
    rw [getAt_swapAt_left i p hLen, getAt_swapAt_right i p hLen]
    have hGt : getAt (i + 1) p < getAt i p := by omega0
    rw [ite_eq_left hGt, swapAt_swapAt]

/-- `linExtH heckeBasis` is the identity on canonical Hecke elements. -/
private theorem linExtH_heckeBasis :
    ∀ (xs : List (List Nat × BivLaurentInt)) (hCan : isCanH xs = true),
      linExtH heckeBasis xs = ⟨xs, hCan⟩
  | [], _ => rfl
  | (p1, c1) :: tl, hCan => by
      have ⟨_, hRest⟩ := and_true_iff.mp hCan
      have ih := linExtH_heckeBasis tl (isCanH_of_from hRest)
      refine hecke_ext (fun r => ?_)
      change coeffH r (heckeAdd (heckeScale c1 (heckeBasis p1)) (linExtH heckeBasis tl)) =
        if r = p1 then c1 else coeffHTerms r tl
      rw [coeffH_add, coeffH_scale, coeffH_basis, ih]
      by_cases hr : r = p1
      · rw [ite_eq_left hr, ite_eq_left hr, BivariateInt.mul_one]
        have hZ : coeffHTerms r tl = BivariateInt.zero := by
          rw [hr]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p1) hRest
        change BivariateInt.add c1 (coeffHTerms r tl) = c1
        rw [hZ, BivariateInt.add_zero]
      · rw [ite_eq_right hr, ite_eq_right hr, BivariateInt.mul_zero, BivariateInt.zero_add]
        rfl

/-- Braid cancellation in `H_n(v, z)`: `σ_i · σ_i⁻¹ = 1` and `σ_i⁻¹ · σ_i = 1`. -/
theorem heckeBraidStep_cancel {n : Nat} (g : Generator n) {x : HeckeElem}
    (hx : AllPermDist n x.terms) :
    heckeBraidStep g.reverse (heckeBraidStep g x) = x := by
  have hi : g.index.val + 1 < n := by have := g.index.isLt; omega0
  have hvPos : BivariateInt.mul (vPow (-1)) (vPow 1) = BivariateInt.one := by decide
  have hvNeg : BivariateInt.mul (vPow 1) (vPow (-1)) = BivariateInt.one := by decide
  unfold heckeBraidStep Generator.reverse
  cases g.sign with
  | positive =>
      dsimp only [CrossingSign.reverse]
      unfold heckeGenNeg heckeGenPos
      rw [applyLinH_scale, heckeScale_scale, hvPos, heckeScale_one, applyLinH_comp_elem]
      have hEq : applyLinH (fun p => applyLinH (heckeGenNegBasis g.index.val) (heckeGenPosBasis g.index.val p)) x =
          applyLinH heckeBasis x :=
        applyLinH_congr_elem (fun p hp => heckeGen_cancel_pos_neg hi hp) hx
      exact hEq.trans (linExtH_heckeBasis x.terms x.canonical)
  | negative =>
      dsimp only [CrossingSign.reverse]
      unfold heckeGenNeg heckeGenPos
      rw [applyLinH_scale, heckeScale_scale, hvNeg, heckeScale_one, applyLinH_comp_elem]
      have hEq : applyLinH (fun p => applyLinH (heckeGenPosBasis g.index.val) (heckeGenNegBasis g.index.val p)) x =
          applyLinH heckeBasis x :=
        applyLinH_congr_elem (fun p hp => heckeGen_cancel_neg_pos hi hp) hx
      exact hEq.trans (linExtH_heckeBasis x.terms x.canonical)

/-- Signed Hecke generator action on a basis permutation `p`. -/
@[expose] def heckeGenBasis (s : CrossingSign) (i : Nat) (p : List Nat) : HeckeElem :=
  match s with
  | .positive => heckeGenPosBasis i p
  | .negative => heckeGenNegBasis i p

/-- Helper: action of `heckeGenBasis` written uniformly as `T_{swap} + c · T_p`. -/
private def genScalar (s : CrossingSign) (isAsc : Bool) : BivLaurentInt :=
  match s, isAsc with
  | .positive, true => BivariateInt.zero
  | .positive, false => zPow 1
  | .negative, true => BivariateInt.neg (zPow 1)
  | .negative, false => BivariateInt.zero

/-- Uniform formula `heckeGenBasis s i p = T_{swapAt i p} + genScalar s (p_i < p_{i+1}) · T_p`. -/
private theorem heckeGenBasis_eq (s : CrossingSign) (i : Nat) (p : List Nat) :
    heckeGenBasis s i p =
      heckeAdd (heckeBasis (swapAt i p))
        (heckeScale (genScalar s (decide (getAt i p < getAt (i + 1) p))) (heckeBasis p)) := by
  cases s with
  | positive =>
      unfold heckeGenBasis heckeGenPosBasis
      by_cases h : getAt i p < getAt (i + 1) p
      · rw [ite_eq_left h, decide_eq_true h]
        change heckeBasis (swapAt i p) = heckeAdd (heckeBasis (swapAt i p)) (heckeScale BivariateInt.zero _)
        rw [heckeScale_zero, heckeAdd_zero]
      · rw [ite_eq_right h, decide_eq_false h]; rfl
  | negative =>
      unfold heckeGenBasis heckeGenNegBasis
      by_cases h : getAt i p < getAt (i + 1) p
      · rw [ite_eq_left h, decide_eq_true h]; rfl
      · rw [ite_eq_right h, decide_eq_false h]
        change heckeBasis (swapAt i p) = heckeAdd (heckeBasis (swapAt i p)) (heckeScale BivariateInt.zero _)
        rw [heckeScale_zero, heckeAdd_zero]

/-- Far positive Hecke generators (`i + 1 < j`) commute on basis permutations. -/
theorem heckeGenBasis_far_comm {i j : Nat} (hFar : i + 2 ≤ j)
    (si sj : CrossingSign) (p : List Nat) :
    applyLinH (heckeGenBasis sj j) (heckeGenBasis si i p) =
      applyLinH (heckeGenBasis si i) (heckeGenBasis sj j p) := by
  have h1 : getAt j (swapAt i p) = getAt j p := getAt_swapAt_ne i j p (by omega0) (by omega0)
  have h2 : getAt (j + 1) (swapAt i p) = getAt (j + 1) p :=
    getAt_swapAt_ne i (j + 1) p (by omega0) (by omega0)
  have h3 : getAt i (swapAt j p) = getAt i p := getAt_swapAt_ne j i p (by omega0) (by omega0)
  have h4 : getAt (i + 1) (swapAt j p) = getAt (i + 1) p :=
    getAt_swapAt_ne j (i + 1) p (by omega0) (by omega0)
  have hSwap := swapAt_far_comm i j p hFar
  rw [heckeGenBasis_eq si i p, heckeGenBasis_eq sj j p]
  rw [applyLinH_add, applyLinH_basis, applyLinH_scale, applyLinH_basis,
      applyLinH_add, applyLinH_basis, applyLinH_scale, applyLinH_basis]
  rw [heckeGenBasis_eq sj j (swapAt i p), heckeGenBasis_eq sj j p,
      heckeGenBasis_eq si i (swapAt j p), heckeGenBasis_eq si i p]
  rw [h1, h2, h3, h4, hSwap]
  refine hecke_ext (fun q => ?_)
  rw [coeffH_add, coeffH_add, coeffH_scale, coeffH_add, coeffH_scale, coeffH_scale,
      coeffH_add, coeffH_add, coeffH_scale, coeffH_add, coeffH_scale, coeffH_scale]
  rw [BivariateInt.mul_add, BivariateInt.mul_add, ← BivariateInt.mul_assoc,
      ← BivariateInt.mul_assoc]
  have hMulComm :
      BivariateInt.mul (genScalar si (decide (getAt i p < getAt (i + 1) p)))
        (genScalar sj (decide (getAt j p < getAt (j + 1) p))) =
      BivariateInt.mul (genScalar sj (decide (getAt j p < getAt (j + 1) p)))
        (genScalar si (decide (getAt i p < getAt (i + 1) p))) := BivariateInt.mul_comm _ _
  rw [hMulComm]
  refine BivariateInt.ext (fun ev ez => ?_)
  rw [BivariateInt.coeff_add, BivariateInt.coeff_add, BivariateInt.coeff_add,
      BivariateInt.coeff_add, BivariateInt.coeff_add, BivariateInt.coeff_add]
  omega0

/-- Far commutativity in `H_n(v, z)` for braid generators with `|g₁.index - g₂.index| ≥ 2`. -/
theorem heckeBraidStep_far_comm {n : Nat} (g₁ g₂ : Generator n)
    (hFar : g₁.index.val + 1 < g₂.index.val ∨ g₂.index.val + 1 < g₁.index.val)
    (x : HeckeElem) :
    heckeBraidStep g₂ (heckeBraidStep g₁ x) = heckeBraidStep g₁ (heckeBraidStep g₂ x) := by
  have hCommBasis : ∀ p,
      applyLinH (heckeGenBasis g₂.sign g₂.index.val) (heckeGenBasis g₁.sign g₁.index.val p) =
      applyLinH (heckeGenBasis g₁.sign g₁.index.val) (heckeGenBasis g₂.sign g₂.index.val p) := fun p => by
    cases hFar with
    | inl h => exact heckeGenBasis_far_comm (by omega0) g₁.sign g₂.sign p
    | inr h => exact (heckeGenBasis_far_comm (by omega0) g₂.sign g₁.sign p).symm
  have hStep : ∀ (g : Generator n) (y : HeckeElem),
      heckeBraidStep g y =
        heckeScale (match g.sign with | .positive => vPow 1 | .negative => vPow (-1))
          (applyLinH (heckeGenBasis g.sign g.index.val) y) := fun g y => by
    unfold heckeBraidStep heckeGenBasis heckeGenPos heckeGenNeg
    cases g.sign <;> rfl
  rw [hStep g₁, hStep g₂, hStep g₂, hStep g₁]
  rw [applyLinH_scale, applyLinH_scale, heckeScale_scale, heckeScale_scale,
      BivariateInt.mul_comm (match g₂.sign with | .positive => vPow 1 | .negative => vPow (-1))]
  rw [applyLinH_comp_elem, applyLinH_comp_elem]
  exact congrArg (heckeScale _) (applyLinH_congr_all hCommBasis x)

/-- Direct rewrite lemma for `heckeGenPos` on a basis element in the ascending case. -/
private theorem heckeGenPos_lt {i : Nat} {p : List Nat} (h : getAt i p < getAt (i + 1) p) :
    heckeGenPos i (heckeBasis p) = heckeBasis (swapAt i p) := by
  unfold heckeGenPos; rw [applyLinH_basis]; unfold heckeGenPosBasis; rw [ite_eq_left h]

/-- Direct rewrite lemma for `heckeGenPos` on a basis element in the descending case. -/
private theorem heckeGenPos_ge {i : Nat} {p : List Nat} (h : ¬(getAt i p < getAt (i + 1) p)) :
    heckeGenPos i (heckeBasis p) =
      heckeAdd (heckeBasis (swapAt i p)) (heckeScale (zPow 1) (heckeBasis p)) := by
  unfold heckeGenPos; rw [applyLinH_basis]; unfold heckeGenPosBasis; rw [ite_eq_right h]

/-- Positive Hecke generator action distributes over addition. -/
theorem heckeGenPos_add (i : Nat) (x y : HeckeElem) :
    heckeGenPos i (heckeAdd x y) = heckeAdd (heckeGenPos i x) (heckeGenPos i y) :=
  applyLinH_add _ x y

/-- Positive Hecke generator action commutes with scalar multiplication. -/
theorem heckeGenPos_scale (i : Nat) (s : BivLaurentInt) (x : HeckeElem) :
    heckeGenPos i (heckeScale s x) = heckeScale s (heckeGenPos i x) :=
  applyLinH_scale _ s x

/-- Positive Artin braid relation `g_i g_{i+1} g_i = g_{i+1} g_i g_{i+1}` on any `PermDist n`
basis permutation `p` with `i + 2 < n`. -/
theorem heckeGenPos_braid_basis {n i : Nat} (hi : i + 2 < n) {p : List Nat}
    (hp : PermDist n p) :
    heckeGenPos i (heckeGenPos (i + 1) (heckeGenPos i (heckeBasis p))) =
      heckeGenPos (i + 1) (heckeGenPos i (heckeGenPos (i + 1) (heckeBasis p))) := by
  have hLen1 : i + 1 < p.length := by rw [hp.1]; omega0
  have hLen2 : i + 2 < p.length := by rw [hp.1]; exact hi
  have hLenS1 : i + 2 < (swapAt i p).length := by rw [length_swapAt]; exact hLen2
  have hLenS2 : i + 1 < (swapAt (i + 1) p).length := by rw [length_swapAt]; exact hLen1
  have hab : getAt i p ≠ getAt (i + 1) p := hp.2 i (i + 1) (by omega0) (by omega0) (by omega0)
  have hbc : getAt (i + 1) p ≠ getAt (i + 2) p := hp.2 (i + 1) (i + 2) (by omega0) hi (by omega0)
  have hac : getAt i p ≠ getAt (i + 2) p := hp.2 i (i + 2) (by omega0) hi (by omega0)
  let p1 := swapAt i p
  let p2 := swapAt (i + 1) p
  let p12 := swapAt (i + 1) p1
  let p21 := swapAt i p2
  have hp1_0 : getAt i p1 = getAt (i + 1) p := getAt_swapAt_left i p hLen1
  have hp1_1 : getAt (i + 1) p1 = getAt i p := getAt_swapAt_right i p hLen1
  have hp1_2 : getAt (i + 2) p1 = getAt (i + 2) p := getAt_swapAt_ne i (i + 2) p (by omega0) (by omega0)
  have hp2_0 : getAt i p2 = getAt i p := getAt_swapAt_ne (i + 1) i p (by omega0) (by omega0)
  have hp2_1 : getAt (i + 1) p2 = getAt (i + 2) p := getAt_swapAt_left (i + 1) p hLen2
  have hp2_2 : getAt (i + 2) p2 = getAt (i + 1) p := getAt_swapAt_right (i + 1) p hLen2
  have hp12_0 : getAt i p12 = getAt (i + 1) p := by
    rw [getAt_swapAt_ne (i + 1) i p1 (by omega0) (by omega0), hp1_0]
  have hp12_1 : getAt (i + 1) p12 = getAt (i + 2) p := by
    rw [getAt_swapAt_left (i + 1) p1 hLenS1, hp1_2]
  have hp21_1 : getAt (i + 1) p21 = getAt i p := by
    rw [getAt_swapAt_right i p2 hLenS2, hp2_0]
  have hp21_2 : getAt (i + 2) p21 = getAt (i + 1) p := by
    rw [getAt_swapAt_ne i (i + 2) p2 (by omega0) (by omega0), hp2_2]
  have hBraid : swapAt i p12 = swapAt (i + 1) p21 := swapAt_braid i p hLen2
  have hS11 : swapAt i p1 = p := swapAt_swapAt i p
  have hS22 : swapAt (i + 1) p2 = p := swapAt_swapAt (i + 1) p
  by_cases h1 : getAt i p < getAt (i + 1) p <;>
    by_cases h2 : getAt (i + 1) p < getAt (i + 2) p <;>
    by_cases h3 : getAt i p < getAt (i + 2) p
  · -- a < b < c
    have h1a : getAt (i + 1) p1 < getAt (i + 2) p1 := by rw [hp1_1, hp1_2]; exact h3
    have h1b : getAt i p12 < getAt (i + 1) p12 := by rw [hp12_0, hp12_1]; exact h2
    have h2a : getAt i p2 < getAt (i + 1) p2 := by rw [hp2_0, hp2_1]; exact h3
    have h2b : getAt (i + 1) p21 < getAt (i + 2) p21 := by rw [hp21_1, hp21_2]; exact h1
    rw [heckeGenPos_lt h1, heckeGenPos_lt h1a, heckeGenPos_lt h1b,
        heckeGenPos_lt h2, heckeGenPos_lt h2a, heckeGenPos_lt h2b, hBraid]
  · omega0
  · -- a < c < b
    have h1a : getAt (i + 1) p1 < getAt (i + 2) p1 := by rw [hp1_1, hp1_2]; exact h3
    have h1b : ¬(getAt i p12 < getAt (i + 1) p12) := by rw [hp12_0, hp12_1]; exact h2
    have h2a : getAt i p2 < getAt (i + 1) p2 := by rw [hp2_0, hp2_1]; exact h3
    have h2b : getAt (i + 1) p21 < getAt (i + 2) p21 := by rw [hp21_1, hp21_2]; exact h1
    rw [heckeGenPos_lt h1, heckeGenPos_lt h1a, heckeGenPos_ge h1b,
        heckeGenPos_ge h2, heckeGenPos_add, heckeGenPos_scale,
        heckeGenPos_lt h2a, heckeGenPos_lt h1,
        heckeGenPos_add, heckeGenPos_scale, heckeGenPos_lt h2b, heckeGenPos_lt h1a, hBraid]
  · -- c < a < b
    have h1a : ¬(getAt (i + 1) p1 < getAt (i + 2) p1) := by rw [hp1_1, hp1_2]; exact h3
    have h1b : ¬(getAt i p12 < getAt (i + 1) p12) := by rw [hp12_0, hp12_1]; exact h2
    have h1c : ¬(getAt i p1 < getAt (i + 1) p1) := by rw [hp1_0, hp1_1]; omega0
    have h2a : ¬(getAt i p2 < getAt (i + 1) p2) := by rw [hp2_0, hp2_1]; exact h3
    have h2b : getAt (i + 1) p21 < getAt (i + 2) p21 := by rw [hp21_1, hp21_2]; exact h1
    have h2c : getAt (i + 1) p2 < getAt (i + 2) p2 := by rw [hp2_1, hp2_2]; omega0
    rw [heckeGenPos_lt h1, heckeGenPos_ge h2]
    repeat first | rw [heckeGenPos_add] | rw [heckeGenPos_scale]
    rw [heckeGenPos_ge h1a, heckeGenPos_ge h2a, heckeGenPos_lt h1]
    repeat first | rw [heckeGenPos_add] | rw [heckeGenPos_scale]
    rw [heckeGenPos_ge h1b, heckeGenPos_ge h1c, heckeGenPos_lt h2b, heckeGenPos_lt h2c,
        heckeGenPos_ge h1a, hBraid, hS11, hS22]
    dsimp only [p1, p2, p12, p21]
    refine hecke_ext (fun q => ?_)
    repeat first | rw [coeffH_add] | rw [coeffH_scale]
    repeat rw [BivariateInt.mul_add]
    refine BivariateInt.ext (fun ev ez => ?_)
    repeat rw [BivariateInt.coeff_add]
    omega0
  · -- b < a < c
    have h1a : getAt (i + 1) p1 < getAt (i + 2) p1 := by rw [hp1_1, hp1_2]; exact h3
    have h1b : getAt i p12 < getAt (i + 1) p12 := by rw [hp12_0, hp12_1]; exact h2
    have h2a : getAt i p2 < getAt (i + 1) p2 := by rw [hp2_0, hp2_1]; exact h3
    have h2b : ¬(getAt (i + 1) p21 < getAt (i + 2) p21) := by rw [hp21_1, hp21_2]; exact h1
    rw [heckeGenPos_ge h1, heckeGenPos_add, heckeGenPos_scale,
        heckeGenPos_lt h1a, heckeGenPos_lt h2,
        heckeGenPos_add, heckeGenPos_scale, heckeGenPos_lt h1b, heckeGenPos_lt h2a,
        heckeGenPos_ge h2b, hBraid]
  · -- b < c < a
    have h1a : ¬(getAt (i + 1) p1 < getAt (i + 2) p1) := by rw [hp1_1, hp1_2]; exact h3
    have h1b : getAt i p12 < getAt (i + 1) p12 := by rw [hp12_0, hp12_1]; exact h2
    have h1c : getAt i p1 < getAt (i + 1) p1 := by rw [hp1_0, hp1_1]; omega0
    have h2a : ¬(getAt i p2 < getAt (i + 1) p2) := by rw [hp2_0, hp2_1]; exact h3
    have h2b : ¬(getAt (i + 1) p21 < getAt (i + 2) p21) := by rw [hp21_1, hp21_2]; exact h1
    have h2c : ¬(getAt (i + 1) p2 < getAt (i + 2) p2) := by rw [hp2_1, hp2_2]; omega0
    rw [heckeGenPos_ge h1, heckeGenPos_lt h2]
    repeat first | rw [heckeGenPos_add] | rw [heckeGenPos_scale]
    rw [heckeGenPos_ge h1a, heckeGenPos_lt h2, heckeGenPos_ge h2a]
    repeat first | rw [heckeGenPos_add] | rw [heckeGenPos_scale]
    rw [heckeGenPos_lt h1b, heckeGenPos_lt h1c, heckeGenPos_ge h2b,
        heckeGenPos_ge h2c, hBraid, hS11, hS22]
    dsimp only [p1, p2, p12, p21]
    refine hecke_ext (fun q => ?_)
    repeat first | rw [coeffH_add] | rw [coeffH_scale]
    repeat rw [BivariateInt.mul_add]
    refine BivariateInt.ext (fun ev ez => ?_)
    repeat rw [BivariateInt.coeff_add]
    omega0
  · omega0
  · -- c < b < a
    have h1a : ¬(getAt (i + 1) p1 < getAt (i + 2) p1) := by rw [hp1_1, hp1_2]; exact h3
    have h1b : ¬(getAt i p12 < getAt (i + 1) p12) := by rw [hp12_0, hp12_1]; exact h2
    have h1c : getAt i p1 < getAt (i + 1) p1 := by rw [hp1_0, hp1_1]; omega0
    have h2a : ¬(getAt i p2 < getAt (i + 1) p2) := by rw [hp2_0, hp2_1]; exact h3
    have h2b : ¬(getAt (i + 1) p21 < getAt (i + 2) p21) := by rw [hp21_1, hp21_2]; exact h1
    have h2c : getAt (i + 1) p2 < getAt (i + 2) p2 := by rw [hp2_1, hp2_2]; omega0
    rw [heckeGenPos_ge h1, heckeGenPos_ge h2]
    repeat first | rw [heckeGenPos_add] | rw [heckeGenPos_scale]
    rw [heckeGenPos_ge h1a, heckeGenPos_ge h2, heckeGenPos_ge h2a, heckeGenPos_ge h1]
    repeat first | rw [heckeGenPos_add] | rw [heckeGenPos_scale]
    rw [heckeGenPos_ge h1b, heckeGenPos_lt h1c, heckeGenPos_ge h2a, heckeGenPos_ge h1,
        heckeGenPos_ge h2b, heckeGenPos_lt h2c, heckeGenPos_ge h1a, heckeGenPos_ge h2,
        hBraid, hS11, hS22]
    dsimp only [p1, p2, p12, p21]
    refine hecke_ext (fun q => ?_)
    repeat first | rw [coeffH_add] | rw [coeffH_scale]
    repeat rw [BivariateInt.mul_add]
    refine BivariateInt.ext (fun ev ez => ?_)
    repeat rw [BivariateInt.coeff_add]
    omega0

/-- Positive Artin braid relation on any `AllPermDist n` element `x : HeckeElem`. -/
theorem heckeBraidStep_artin_pos {n : Nat} (idx : Fin (n - 2))
    {x : HeckeElem} (hx : AllPermDist n x.terms) :
    let g1 : Generator n := Generator.lower idx .positive
    let g2 : Generator n := Generator.upper idx .positive
    heckeBraidStep g1 (heckeBraidStep g2 (heckeBraidStep g1 x)) =
      heckeBraidStep g2 (heckeBraidStep g1 (heckeBraidStep g2 x)) := by
  have hi2 : idx.val + 2 < n := by have := idx.isLt; omega0
  dsimp only [heckeBraidStep, Generator.lower, Generator.upper]
  unfold heckeGenPos
  repeat first | rw [applyLinH_scale] | rw [heckeScale_scale]
  rw [applyLinH_comp_elem, applyLinH_comp_elem, applyLinH_comp_elem, applyLinH_comp_elem]
  exact congrArg (heckeScale _) (applyLinH_congr_elem (fun p hp => by
    have hB := heckeGenPos_braid_basis hi2 hp
    unfold heckeGenPos at hB
    rw [applyLinH_basis, applyLinH_basis] at hB
    rw [← applyLinH_comp_elem, ← applyLinH_comp_elem]
    exact hB) hx)

/-- Negative Artin braid relation deduced from the positive relation and inversion. -/
theorem heckeBraidStep_artin_neg {n : Nat} (idx : Fin (n - 2))
    {x : HeckeElem} (hx : AllPermDist n x.terms) :
    let g1 : Generator n := Generator.lower idx .negative
    let g2 : Generator n := Generator.upper idx .negative
    heckeBraidStep g1 (heckeBraidStep g2 (heckeBraidStep g1 x)) =
      heckeBraidStep g2 (heckeBraidStep g1 (heckeBraidStep g2 x)) := by
  dsimp only
  let p1 : Generator n := Generator.lower idx .positive
  let p2 : Generator n := Generator.upper idx .positive
  let n1 : Generator n := Generator.lower idx .negative
  let n2 : Generator n := Generator.upper idx .negative
  have hInv1 : n1.reverse = p1 := rfl
  have hInv2 : n2.reverse = p2 := rfl
  have hInv1' : p1.reverse = n1 := rfl
  have hInv2' : p2.reverse = n2 := rfl
  let y := heckeBraidStep n1 (heckeBraidStep n2 (heckeBraidStep n1 x))
  have hy : AllPermDist n y.terms :=
    allPermDist_heckeBraidStep n1 (allPermDist_heckeBraidStep n2 (allPermDist_heckeBraidStep n1 hx))
  have hFwd : heckeBraidStep p1 (heckeBraidStep p2 (heckeBraidStep p1 y)) = x := by
    dsimp only [y]
    rw [← hInv1, heckeBraidStep_cancel n1 (allPermDist_heckeBraidStep n2 (allPermDist_heckeBraidStep n1 hx))]
    rw [← hInv2, heckeBraidStep_cancel n2 (allPermDist_heckeBraidStep n1 hx)]
    exact heckeBraidStep_cancel n1 hx
  have hBraid := heckeBraidStep_artin_pos idx hy
  dsimp only at hBraid
  have hEq : heckeBraidStep p2 (heckeBraidStep p1 (heckeBraidStep p2 y)) = x :=
    hBraid.symm.trans hFwd
  have hStep1 := congrArg (heckeBraidStep n2) hEq
  rw [← hInv2', heckeBraidStep_cancel p2
    (allPermDist_heckeBraidStep p1 (allPermDist_heckeBraidStep p2 hy))] at hStep1
  have hStep2 := congrArg (heckeBraidStep n1) hStep1
  rw [← hInv1', heckeBraidStep_cancel p1 (allPermDist_heckeBraidStep p2 hy)] at hStep2
  have hStep3 := congrArg (heckeBraidStep n2) hStep2
  rw [← hInv2', heckeBraidStep_cancel p2 hy] at hStep3
  exact hStep3

/-- `heckeWord` distributes over word concatenation. -/
theorem heckeWord_append {n : Nat} (w₁ w₂ : Word n) (x : HeckeElem) :
    heckeWord (w₁ ++ w₂) x = heckeWord w₂ (heckeWord w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons g rest ih => exact ih (heckeBraidStep g x)

/-- `heckeWord` preserves `AllPermDist n`. -/
theorem allPermDist_heckeWord {n : Nat} (w : Word n) {x : HeckeElem}
    (hx : AllPermDist n x.terms) : AllPermDist n (heckeWord w x).terms := by
  induction w generalizing x with
  | nil => exact hx
  | cons g rest ih => exact ih (allPermDist_heckeBraidStep g hx)

/-- Full Artin braid invariance of `heckeWord` on `AllPermDist n` elements. -/
theorem heckeWord_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    ∀ (x : HeckeElem), AllPermDist n x.terms → heckeWord w₁ x = heckeWord w₂ x := by
  induction hEq with
  | refl _ => intro _ _; rfl
  | symm _ ih => intro x hx; exact (ih x hx).symm
  | trans _ _ ih1 ih2 => intro x hx; exact (ih1 x hx).trans (ih2 x hx)
  | step hStep =>
      intro x hx
      cases hStep with
      | cancel pre suf g =>
          rw [heckeWord_append, heckeWord_append, heckeWord_append]
          have hPre : AllPermDist n (heckeWord pre x).terms := allPermDist_heckeWord pre hx
          change heckeWord suf (heckeBraidStep g.reverse (heckeBraidStep g (heckeWord pre x))) =
            heckeWord suf (heckeWord pre x)
          rw [heckeBraidStep_cancel g hPre]
      | far pre suf g₁ g₂ hFar =>
          rw [heckeWord_append, heckeWord_append, heckeWord_append, heckeWord_append]
          change heckeWord suf (heckeBraidStep g₂ (heckeBraidStep g₁ (heckeWord pre x))) =
            heckeWord suf (heckeBraidStep g₁ (heckeBraidStep g₂ (heckeWord pre x)))
          rw [heckeBraidStep_far_comm g₁ g₂ hFar]
      | artin pre suf idx sign =>
          rw [heckeWord_append, heckeWord_append, heckeWord_append, heckeWord_append]
          have hPre : AllPermDist n (heckeWord pre x).terms := allPermDist_heckeWord pre hx
          cases sign with
          | positive =>
              change heckeWord suf (heckeBraidStep (Generator.lower idx .positive)
                  (heckeBraidStep (Generator.upper idx .positive)
                    (heckeBraidStep (Generator.lower idx .positive) (heckeWord pre x)))) =
                heckeWord suf (heckeBraidStep (Generator.upper idx .positive)
                  (heckeBraidStep (Generator.lower idx .positive)
                    (heckeBraidStep (Generator.upper idx .positive) (heckeWord pre x))))
              rw [heckeBraidStep_artin_pos idx hPre]
          | negative =>
              change heckeWord suf (heckeBraidStep (Generator.lower idx .negative)
                  (heckeBraidStep (Generator.upper idx .negative)
                    (heckeBraidStep (Generator.lower idx .negative) (heckeWord pre x)))) =
                heckeWord suf (heckeBraidStep (Generator.upper idx .negative)
                  (heckeBraidStep (Generator.lower idx .negative)
                    (heckeBraidStep (Generator.upper idx .negative) (heckeWord pre x))))
              rw [heckeBraidStep_artin_neg idx hPre]

/-- Artin invariance of `braidHecke`. -/
theorem braidHecke_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    braidHecke w₁ = braidHecke w₂ :=
  heckeWord_artin hEq (heckeOne n) ⟨permDist_idPerm n, trivial⟩

end

end Purelib.Topology.Knot.Invariants.Homfly.Hecke
