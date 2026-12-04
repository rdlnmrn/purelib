module

public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Fin.Bijection.Transposition
public import Purelib.NumberTheory.Prime.Basic
import Purelib.Algebra.Modular.PrimeField
import Purelib.Data.Fin.Bijection.Generated.Decomposition
import Purelib.Data.Fin.Bijection.Generated.Star
import Purelib.Data.Fin.Bijection.Perfect.Five
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive Finite Cauchy's Theorem and Symmetric-Group Nonsolvability

Provides:
1. `finGroup_cauchy`: McKay's elementary finite tuple-shift proof of Cauchy's theorem on
   `FinGroup` (zero quotients, zero choice): for every prime `p ∣ G.order`, there exists
   `g : Fin G.order` with `g ≠ G.id` and `G.pow g p = G.id`.
2. `prime_cycle_of_order_prime` and `symmetric_of_prime_cycle_and_transposition`: any
   permutation action on `Fin p` (`p` prime) containing a nontrivial element of order `p`
   and a transposition contains every `Bijection p p`.
3. `nonsolvable_of_hom_to_full_action` and `nonsolvable_of_prime_cycle_and_transposition`:
   any `FinGroup` admitting a homomorphism into `S_p` (`p ≥ 5` prime) whose image contains
   an element of order `p` and a transposition is nonsolvable.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Fin.Bijection.Transposition
  (transposition swapIndices swapIndices_left swapIndices_right
   swapIndices_of_ne transposition_conjugate)
open Purelib.NumberTheory (Prime)

/-! ## Section 1: Constructive Finite Cauchy's Theorem on `FinGroup` -/

section CauchyTheorem

/-- Structural `mem_map` introduction (axiom-free). -/
private theorem mem_map_intro {α β : Type*} (f : α → β) :
    {l : List α} → {x : α} → x ∈ l → f x ∈ l.map f
  | [], _, h => nomatch h
  | a :: as, x, h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ ht => exact List.mem_cons_of_mem (f a) (mem_map_intro f ht)

/-- Structural `mem_map` elimination (axiom-free). -/
private theorem mem_map_elim {α β : Type*} (f : α → β) :
    {l : List α} → {y : β} → y ∈ l.map f → ∃ x, x ∈ l ∧ f x = y
  | [], _, h => nomatch h
  | a :: as, y, h => by
      cases h with
      | head => exact ⟨a, List.mem_cons_self, rfl⟩
      | tail _ ht =>
          obtain ⟨x, hx, hfx⟩ := mem_map_elim f ht
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- Structural `mem_append` introduction (axiom-free). -/
private theorem mem_append_inl {α : Type*} : {l1 l2 : List α} → {x : α} → x ∈ l1 → x ∈ l1 ++ l2
  | [], _, _, h => nomatch h
  | a :: as, l2, x, h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ ht => exact List.mem_cons_of_mem a (mem_append_inl ht)

/-- Structural `mem_append` right introduction (axiom-free). -/
private theorem mem_append_inr {α : Type*} : (l1 : List α) → {l2 : List α} → {x : α} → x ∈ l2 → x ∈ l1 ++ l2
  | [], _, _, h => h
  | a :: as, _, _, h => List.mem_cons_of_mem a (mem_append_inr as h)

/-- Structural `mem_append` elimination (axiom-free). -/
private theorem mem_append_elim {α : Type*} : {l1 l2 : List α} → {x : α} → x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, _, h => Or.inr h
  | a :: as, l2, x, h => by
      cases h with
      | head => exact Or.inl List.mem_cons_self
      | tail _ ht =>
          cases mem_append_elim ht with
          | inl h1 => exact Or.inl (List.mem_cons_of_mem a h1)
          | inr h2 => exact Or.inr h2

/-- Structural `mem_filter` introduction (axiom-free). -/
private theorem mem_filter_intro {α : Type*} (p : α → Bool) :
    {l : List α} → {x : α} → x ∈ l → p x = true → x ∈ l.filter p
  | [], _, h, _ => nomatch h
  | a :: as, x, h, hp => by
      change x ∈ match p a with | true => a :: as.filter p | false => as.filter p
      cases h with
      | head => rw [hp]; exact List.mem_cons_self
      | tail _ ht =>
          cases p a with
          | true => exact List.mem_cons_of_mem a (mem_filter_intro p ht hp)
          | false => exact mem_filter_intro p ht hp

/-- Structural `mem_filter` elimination (axiom-free). -/
private theorem mem_filter_elim {α : Type*} (p : α → Bool) :
    {l : List α} → {x : α} → x ∈ l.filter p → x ∈ l ∧ p x = true
  | [], _, h => nomatch h
  | a :: as, x, h => by
      change x ∈ match p a with | true => a :: as.filter p | false => as.filter p at h
      cases hpa : p a with
      | true =>
          rw [hpa] at h
          cases h with
          | head => exact ⟨List.mem_cons_self, hpa⟩
          | tail _ ht =>
              have ⟨hm, hp⟩ := mem_filter_elim p ht
              exact ⟨List.mem_cons_of_mem a hm, hp⟩
      | false =>
          rw [hpa] at h
          have ⟨hm, hp⟩ := mem_filter_elim p h
          exact ⟨List.mem_cons_of_mem a hm, hp⟩

/-- Structural `mem_flatMap` introduction (axiom-free). -/
private theorem mem_flatMap_intro {α β : Type*} (f : α → List β) :
    {l : List α} → {x : α} → {y : β} → x ∈ l → y ∈ f x → y ∈ l.flatMap f
  | [], _, _, h, _ => nomatch h
  | a :: as, x, y, h, hy => by
      change y ∈ f a ++ as.flatMap f
      cases h with
      | head => exact mem_append_inl hy
      | tail _ ht => exact mem_append_inr (f a) (mem_flatMap_intro f ht hy)

/-- Structural `mem_flatMap` elimination (axiom-free). -/
private theorem mem_flatMap_elim {α β : Type*} (f : α → List β) :
    {l : List α} → {y : β} → y ∈ l.flatMap f → ∃ x, x ∈ l ∧ y ∈ f x
  | [], _, h => nomatch h
  | a :: as, y, h => by
      change y ∈ f a ++ as.flatMap f at h
      cases mem_append_elim h with
      | inl h1 => exact ⟨a, List.mem_cons_self, h1⟩
      | inr h2 =>
          obtain ⟨x, hx, hy⟩ := mem_flatMap_elim f h2
          exact ⟨x, List.mem_cons_of_mem a hx, hy⟩

/-- Structural `length_map` (axiom-free). -/
private theorem list_length_map {α β : Type*} (f : α → β) :
    (l : List α) → (l.map f).length = l.length
  | [] => rfl
  | _ :: as => congrArg Nat.succ (list_length_map f as)

/-- Structural exhaustive enumeration of `Fin n` (axiom-free). -/
private def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (finList k).map Fin.succ

private theorem finList_length : (n : Nat) → (finList n).length = n
  | 0 => rfl
  | k + 1 => by
      change ((finList k).map Fin.succ).length + 1 = k + 1
      rw [list_length_map, finList_length k]

private theorem finList_mem : {n : Nat} → (x : Fin n) → x ∈ finList n
  | 0, x => Fin.elim0 x
  | k + 1, x => by
      cases x using Fin.cases with
      | zero => exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (mem_map_intro Fin.succ (finList_mem j))

/-- For any prime `p` and `0 < r < p`, there exists `m : Nat` with `(r * m) % p = 1`
(obtained directly from `Purelib.Algebra.Modular.PrimeField.primeFinField`). -/
private theorem exists_mul_mod_eq_one_of_prime {p r : Nat} (hp : Prime p)
    (hrPos : 0 < r) (hrLt : r < p) : ∃ m : Nat, (r * m) % p = 1 := by
  let _inst := Purelib.Algebra.Modular.PrimeField.primeFinField hp
  let a : Fin p := ⟨r, hrLt⟩
  have haNz : a ≠ 0 := fun h => by
    have hv := congrArg Fin.val h
    change r = 0 % p at hv
    rw [Nat.zero_mod] at hv; omega0
  let invA : Fin p := a⁻¹
  have hMul := Purelib.Algebra.Field.ExplicitField.mul_inv_cancel a haNz
  have hv := congrArg Fin.val hMul
  change (r * invA.val) % p = 1 % p at hv
  rw [Nat.mod_eq_of_lt hp.one_lt] at hv
  exact ⟨invA.val, hv⟩

private def listMemBool {α : Type*} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => if x = y then true else listMemBool x ys

private theorem listMemBool_eq_true_iff {α : Type*} [DecidableEq α] (x : α) :
    (l : List α) → (listMemBool x l = true → x ∈ l) ∧ (x ∈ l → listMemBool x l = true)
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | y :: ys => by
      constructor
      · intro h
        unfold listMemBool at h
        by_cases hxy : x = y
        · subst hxy; exact List.mem_cons_self
        · rw [ite_eq_right hxy] at h
          exact List.mem_cons_of_mem y ((listMemBool_eq_true_iff x ys).1 h)
      · intro h
        unfold listMemBool
        by_cases hxy : x = y
        · rw [ite_eq_left hxy]
        · rw [ite_eq_right hxy]
          cases h with
          | head => exact False.elim (hxy rfl)
          | tail _ hTail => exact (listMemBool_eq_true_iff x ys).2 hTail

private theorem list_nodup_cons_iff {α : Type*} {a : α} {l : List α} :
    (a :: l).Nodup → a ∉ l ∧ l.Nodup := by
  intro h
  cases h with
  | cons hNotMem hTail => exact ⟨fun hm => hNotMem a hm rfl, hTail⟩

private theorem list_nodup_cons_intro {α : Type*} {a : α} {l : List α}
    (hNotMem : a ∉ l) (hTail : l.Nodup) : (a :: l).Nodup :=
  List.Pairwise.cons (fun _ hb hEq => hNotMem (hEq ▸ hb)) hTail

private theorem list_nodup_filter {α : Type*} (p : α → Bool) :
    {l : List α} → l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
      have ⟨hNotMem, hTail⟩ := list_nodup_cons_iff h
      change (match p a with | true => a :: l.filter p | false => l.filter p).Nodup
      cases p a with
      | false => exact list_nodup_filter p hTail
      | true =>
          apply list_nodup_cons_intro _ (list_nodup_filter p hTail)
          intro hm
          exact hNotMem (mem_filter_elim p hm).1

private theorem list_nodup_map {α β : Type*} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    {l : List α} → l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
      have ⟨hNotMem, hTail⟩ := list_nodup_cons_iff h
      apply list_nodup_cons_intro _ (list_nodup_map hf hTail)
      intro hm
      obtain ⟨b, hbMem, hbEq⟩ := mem_map_elim f hm
      exact hNotMem ((hf b a hbEq) ▸ hbMem)

private theorem finList_nodup : (n : Nat) → (finList n).Nodup
  | 0 => List.Pairwise.nil
  | k + 1 => by
      apply list_nodup_cons_intro
      · intro hm
        obtain ⟨j, _, hj⟩ := mem_map_elim Fin.succ hm
        have hVal := congrArg Fin.val hj
        cases hVal
      · exact list_nodup_map (fun _ _ h => Fin.succ_inj.mp h) (finList_nodup k)

private theorem list_nodup_append {α : Type*} :
    {l1 l2 : List α} → l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 → x ∉ l2) → (l1 ++ l2).Nodup
  | [], _, _, h2, _ => h2
  | a :: l1, l2, h1, h2, hDisj => by
      have ⟨hNotMem, hTail⟩ := list_nodup_cons_iff h1
      apply list_nodup_cons_intro
      · intro hm
        cases mem_append_elim hm with
        | inl hIn1 => exact hNotMem hIn1
        | inr hIn2 => exact hDisj a List.mem_cons_self hIn2
      · exact list_nodup_append hTail h2 fun x hx => hDisj x (List.mem_cons_of_mem a hx)

private theorem list_length_filter_add_not {α : Type*} (p : α → Bool) :
    (l : List α) → (l.filter p).length + (l.filter fun x => !p x).length = l.length
  | [] => rfl
  | a :: l => by
      have ih := list_length_filter_add_not p l
      change (match p a with | true => a :: l.filter p | false => l.filter p).length +
        (match !p a with | true => a :: l.filter (fun x => !p x) | false => l.filter (fun x => !p x)).length =
        l.length + 1
      cases p a with
      | true =>
          change (a :: l.filter p).length + (l.filter fun x => !p x).length = l.length + 1
          rw [List.length_cons]; omega0
      | false =>
          change (l.filter p).length + (a :: l.filter fun x => !p x).length = l.length + 1
          rw [List.length_cons]; omega0

private theorem list_filter_mem_eq_length {α : Type*} [DecidableEq α]
    (l : List α) (hL : l.Nodup) :
    (s : List α) → s.Nodup → (∀ x, x ∈ s → x ∈ l) →
    (l.filter fun x => listMemBool x s).length = s.length := by
  induction l with
  | nil =>
      intro s _ hSub
      cases s with
      | nil => rfl
      | cons a _ => exact False.elim (nomatch (hSub a List.mem_cons_self))
  | cons a rest ih =>
      intro s hS hSub
      have ⟨haNotRest, hRestNodup⟩ := list_nodup_cons_iff hL
      change (match listMemBool a s with
        | true => a :: rest.filter (fun x => listMemBool x s)
        | false => rest.filter (fun x => listMemBool x s)).length = s.length
      cases hMemA : listMemBool a s with
      | false =>
          have haNotS : a ∉ s := fun hm =>
            Bool.noConfusion (hMemA.symm.trans ((listMemBool_eq_true_iff a s).2 hm))
          apply ih hRestNodup s hS
          intro x hx
          cases hSub x hx with
          | head => exact False.elim (haNotS hx)
          | tail _ hIn => exact hIn
      | true =>
          have haInS : a ∈ s := (listMemBool_eq_true_iff a s).1 hMemA
          let s' := s.filter (fun x => decide (x ≠ a))
          have hFilterRest : rest.filter (fun x => listMemBool x s) =
              rest.filter (fun x => listMemBool x s') := by
            have hGo : ∀ (xs : List α), a ∉ xs →
                xs.filter (fun x => listMemBool x s) = xs.filter (fun x => listMemBool x s') := by
              intro xs
              induction xs with
              | nil => intro _; rfl
              | cons y ys ihy =>
                  intro hNotA
                  have hyNeA : y ≠ a := fun hEq => hNotA (hEq ▸ List.mem_cons_self)
                  have hRestNotA : a ∉ ys := fun hm => hNotA (List.mem_cons_of_mem y hm)
                  have hBoolEq : listMemBool y s = listMemBool y s' := by
                    cases h1 : listMemBool y s with
                    | true =>
                        have hyS : y ∈ s := (listMemBool_eq_true_iff y s).1 h1
                        have hDec : decide (y ≠ a) = true := by
                          cases hd : decide (y ≠ a) with
                          | true => rfl | false => exact False.elim (of_decide_eq_false hd hyNeA)
                        have hyS' : y ∈ s' := mem_filter_intro _ hyS hDec
                        exact ((listMemBool_eq_true_iff y s').2 hyS').symm
                    | false =>
                        cases h2 : listMemBool y s' with
                        | false => rfl
                        | true =>
                            have hyS' : y ∈ s' := (listMemBool_eq_true_iff y s').1 h2
                            have hyS : y ∈ s := (mem_filter_elim _ hyS').1
                            exact False.elim (Bool.noConfusion (h1.symm.trans ((listMemBool_eq_true_iff y s).2 hyS)))
                  change (match listMemBool y s with | true => y :: _ | false => _) =
                    (match listMemBool y s' with | true => y :: _ | false => _)
                  rw [hBoolEq, ihy hRestNotA]
            exact hGo rest haNotRest
          have hS'Len : s'.length + 1 = s.length := by
            have hCount : ∀ (u : List α), u.Nodup → a ∈ u →
                (u.filter (fun x => decide (x ≠ a))).length + 1 = u.length := by
              intro u
              induction u with
              | nil => intro _ hm; nomatch hm
              | cons b bs ihb =>
                  intro hUN haU
                  have ⟨hbNotBs, hBsN⟩ := list_nodup_cons_iff hUN
                  change (match decide (b ≠ a) with
                    | true => b :: bs.filter (fun x => decide (x ≠ a))
                    | false => bs.filter (fun x => decide (x ≠ a))).length + 1 = bs.length + 1
                  by_cases hba : b = a
                  · subst hba
                    have hDec : decide (b ≠ b) = false := by
                      cases hd : decide (b ≠ b) with
                      | false => rfl | true => exact False.elim (of_decide_eq_true hd rfl)
                    rw [hDec]
                    have hAll : ∀ (ws : List α), b ∉ ws → ws.filter (fun x => decide (x ≠ b)) = ws := by
                      intro ws
                      induction ws with
                      | nil => intro _; rfl
                      | cons c cs ihc =>
                          intro hNb
                          have hcNe : c ≠ b := fun hEq => hNb (hEq ▸ List.mem_cons_self)
                          have hDecC : decide (c ≠ b) = true := by
                            cases hd : decide (c ≠ b) with
                            | true => rfl | false => exact False.elim (of_decide_eq_false hd hcNe)
                          change (match decide (c ≠ b) with | true => c :: _ | false => _) = c :: cs
                          rw [hDecC, ihc fun hm => hNb (List.mem_cons_of_mem c hm)]
                    rw [hAll bs hbNotBs]
                  · have hDec : decide (b ≠ a) = true := by
                      cases hd : decide (b ≠ a) with
                      | true => rfl | false => exact False.elim (of_decide_eq_false hd hba)
                    rw [hDec, List.length_cons]
                    have haBs : a ∈ bs := by
                      cases haU with
                      | head => exact False.elim (hba rfl)
                      | tail _ hm => exact hm
                    have hRec := ihb hBsN haBs
                    omega0
            exact hCount s hS haInS
          have hS'Sub : ∀ x, x ∈ s' → x ∈ rest := by
            intro x hx
            have ⟨hxS, hxDec⟩ := mem_filter_elim _ hx
            have hxNeA : x ≠ a := of_decide_eq_true hxDec
            cases hSub x hxS with
            | head => exact False.elim (hxNeA rfl)
            | tail _ hIn => exact hIn
          rw [List.length_cons, hFilterRest, ih hRestNodup s' (list_nodup_filter _ hS) hS'Sub, hS'Len]

private def allLists (G : FinGroup) : Nat → List (List (Fin G.order))
  | 0 => [[]]
  | k + 1 => (finList G.order).flatMap fun a => (allLists G k).map (a :: ·)

private theorem allLists_length (G : FinGroup) :
    (k : Nat) → (allLists G k).length = G.order ^ k
  | 0 => rfl
  | k + 1 => by
      change ((finList G.order).flatMap fun a => (allLists G k).map (a :: ·)).length = G.order ^ (k + 1)
      have hGo : ∀ (xs : List (Fin G.order)),
          (xs.flatMap fun a => (allLists G k).map (a :: ·)).length = xs.length * (allLists G k).length := by
        intro xs
        induction xs with
        | nil => exact (Nat.zero_mul _).symm
        | cons a rest ihr =>
            change ((allLists G k).map (a :: ·) ++ rest.flatMap _).length = (rest.length + 1) * (allLists G k).length
            have hSuccMul : ∀ a b : Nat, (a + 1) * b = a * b + b := fun a b => by
              rw [Nat.mul_comm (a + 1) b, Nat.mul_succ, Nat.mul_comm b a]
            rw [List.length_append, list_length_map, ihr, hSuccMul, Nat.add_comm]
      rw [hGo, finList_length, allLists_length G k, pow_succ, Nat.mul_comm]

private theorem allLists_nodup (G : FinGroup) : (k : Nat) → (allLists G k).Nodup
  | 0 => list_nodup_cons_intro (fun h => nomatch h) List.Pairwise.nil
  | k + 1 => by
      have ih := allLists_nodup G k
      have hGo : ∀ (xs : List (Fin G.order)), xs.Nodup →
          (xs.flatMap fun a => (allLists G k).map (a :: ·)).Nodup := by
        intro xs
        induction xs with
        | nil => intro _; exact List.Pairwise.nil
        | cons a rest ihr =>
            intro hN
            have ⟨haNot, hRestN⟩ := list_nodup_cons_iff hN
            apply list_nodup_append
            · exact list_nodup_map (fun _ _ h => List.cons.inj h |>.2) ih
            · exact ihr hRestN
            · intro l hl1 hl2
              obtain ⟨t1, _, rfl⟩ := mem_map_elim (a :: ·) hl1
              obtain ⟨b, hbMem, hInB⟩ := mem_flatMap_elim (fun c => (allLists G k).map (c :: ·)) hl2
              obtain ⟨t2, _, hEq⟩ := mem_map_elim (b :: ·) hInB
              have hab : b = a := (List.cons.inj hEq).1
              exact haNot (hab ▸ hbMem)
      exact hGo (finList G.order) (finList_nodup G.order)

private theorem allLists_mem (G : FinGroup) :
    {k : Nat} → (l : List (Fin G.order)) → l.length = k → l ∈ allLists G k
  | 0, [], _ => List.mem_cons_self
  | 0, _ :: _, h => False.elim (Nat.noConfusion h)
  | _ + 1, [], h => False.elim (Nat.noConfusion h)
  | k + 1, a :: rest, h => by
      have hLen : rest.length = k := Nat.succ.inj h
      exact mem_flatMap_intro (fun c => (allLists G k).map (c :: ·)) (finList_mem a)
        (mem_map_intro (a :: ·) (allLists_mem G rest hLen))

private theorem allLists_length_of_mem (G : FinGroup) :
    {k : Nat} → {l : List (Fin G.order)} → l ∈ allLists G k → l.length = k
  | 0, l, hl => by
      cases hl with
      | head => rfl
      | tail _ h => nomatch h
  | k + 1, l, hl => by
      obtain ⟨a, _, hIn⟩ := mem_flatMap_elim (fun c => (allLists G k).map (c :: ·)) hl
      obtain ⟨rest, hRest, rfl⟩ := mem_map_elim (a :: ·) hIn
      exact congrArg Nat.succ (allLists_length_of_mem G hRest)

private def listProd (G : FinGroup) : List (Fin G.order) → Fin G.order
  | [] => G.id
  | a :: xs => G.mul a (listProd G xs)

private theorem listProd_append (G : FinGroup) :
    (l1 l2 : List (Fin G.order)) → listProd G (l1 ++ l2) = G.mul (listProd G l1) (listProd G l2)
  | [], l2 => (G.id_mul (listProd G l2)).symm
  | a :: xs, l2 => by
      change G.mul a (listProd G (xs ++ l2)) = G.mul (G.mul a (listProd G xs)) (listProd G l2)
      rw [listProd_append G xs l2, G.mul_assoc]

private theorem listProd_replicate (G : FinGroup) (g : Fin G.order) :
    (n : Nat) → listProd G (List.replicate n g) = G.pow g n
  | 0 => rfl
  | n + 1 => by
      change G.mul g (listProd G (List.replicate n g)) = G.mul (G.pow g n) g
      rw [listProd_replicate G g n]
      have hComm : ∀ k : Nat, G.mul g (G.pow g k) = G.mul (G.pow g k) g := by
        intro k
        induction k with
        | zero => rw [G.pow_zero, G.mul_id, G.id_mul]
        | succ k ihk => rw [G.pow_succ, ← G.mul_assoc, ihk]
      exact hComm n

private def shiftList {α : Type*} : List α → List α
  | [] => []
  | a :: xs => xs ++ [a]

private def shiftIter {α : Type*} : Nat → List α → List α
  | 0, l => l
  | k + 1, l => shiftList (shiftIter k l)

private theorem shiftList_length {α : Type*} : (l : List α) → (shiftList l).length = l.length
  | [] => rfl
  | a :: xs => by
      change (xs ++ [a]).length = xs.length + 1
      rw [List.length_append]; rfl

private theorem shiftIter_length {α : Type*} : (k : Nat) → (l : List α) → (shiftIter k l).length = l.length
  | 0, _ => rfl
  | k + 1, l => (shiftList_length _).trans (shiftIter_length k l)

private theorem shiftIter_add {α : Type*} (m : Nat) :
    (n : Nat) → (l : List α) → shiftIter (m + n) l = shiftIter n (shiftIter m l)
  | 0, _ => rfl
  | n + 1, l => congrArg shiftList (shiftIter_add m n l)

private theorem listProd_shiftList (G : FinGroup) {l : List (Fin G.order)}
    (hProd : listProd G l = G.id) : listProd G (shiftList l) = G.id := by
  cases l with
  | nil => rfl
  | cons a xs =>
      change listProd G (xs ++ [a]) = G.id
      rw [listProd_append G xs [a]]
      change G.mul (listProd G xs) (G.mul a G.id) = G.id
      rw [G.mul_id]
      have hInv : listProd G xs = G.inv a := by
        change G.mul a (listProd G xs) = G.id at hProd
        calc listProd G xs = G.mul G.id (listProd G xs) := (G.id_mul _).symm
          _ = G.mul (G.mul (G.inv a) a) (listProd G xs) := by rw [G.inv_mul]
          _ = G.mul (G.inv a) (G.mul a (listProd G xs)) := G.mul_assoc _ _ _
          _ = G.mul (G.inv a) G.id := by rw [hProd]
          _ = G.inv a := G.mul_id _
      rw [hInv, G.inv_mul]

private theorem listProd_shiftIter (G : FinGroup) :
    (k : Nat) → {l : List (Fin G.order)} → listProd G l = G.id → listProd G (shiftIter k l) = G.id
  | 0, _, h => h
  | k + 1, _, h => listProd_shiftList G (listProd_shiftIter G k h)

private theorem getD_append {α : Type*} (d : α) :
    (xs ys : List α) → (i : Nat) →
    (xs ++ ys).getD i d = if i < xs.length then xs.getD i d else ys.getD (i - xs.length) d
  | [], ys, i => by
      change ys.getD i d = if i < 0 then d else ys.getD (i - 0) d
      have hNot : ¬ i < 0 := Nat.not_lt_zero i
      rw [ite_eq_right hNot, Nat.sub_zero]
  | x :: xs, ys, 0 => by
      change x = if 0 < xs.length + 1 then x else _
      rw [ite_eq_left (Nat.zero_lt_succ _)]
  | x :: xs, ys, i + 1 => by
      change (xs ++ ys).getD i d = if i + 1 < xs.length + 1 then xs.getD i d else ys.getD (i + 1 - (xs.length + 1)) d
      rw [getD_append d xs ys i]
      by_cases hi : i < xs.length
      · rw [ite_eq_left hi, ite_eq_left (Nat.succ_lt_succ hi)]
      · have hNot : ¬ i + 1 < xs.length + 1 := fun h => hi (Nat.lt_of_succ_lt_succ h)
        rw [ite_eq_right hi, ite_eq_right hNot, Nat.succ_sub_succ]

private theorem getD_shiftList {α : Type*} (d : α) (l : List α) (hPos : 0 < l.length)
    (i : Nat) (hi : i < l.length) :
    (shiftList l).getD i d = l.getD ((i + 1) % l.length) d := by
  cases l with
  | nil => cases hPos
  | cons a xs =>
      change (xs ++ [a]).getD i d = (a :: xs).getD ((i + 1) % (xs.length + 1)) d
      rw [getD_append d xs [a] i]
      by_cases hLt : i < xs.length
      · rw [ite_eq_left hLt]
        have hMod : (i + 1) % (xs.length + 1) = i + 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hLt)
        rw [hMod]; rfl
      · rw [ite_eq_right hLt]
        have hiEq : i = xs.length := by rw [List.length_cons] at hi; omega0
        rw [hiEq, Nat.sub_self, Nat.mod_self]; rfl

private theorem getD_shiftIter {α : Type*} (d : α) (l : List α) (hPos : 0 < l.length) :
    (k : Nat) → (i : Nat) → i < l.length →
    (shiftIter k l).getD i d = l.getD ((i + k) % l.length) d
  | 0, i, hi => by
      change l.getD i d = l.getD ((i + 0) % l.length) d
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
  | k + 1, i, hi => by
      have hLenK : (shiftIter k l).length = l.length := shiftIter_length k l
      have hPosK : 0 < (shiftIter k l).length := hLenK.symm ▸ hPos
      have hiK : i < (shiftIter k l).length := hLenK.symm ▸ hi
      rw [shiftIter, getD_shiftList d (shiftIter k l) hPosK i hiK, hLenK]
      rw [getD_shiftIter d l hPos k ((i + 1) % l.length) (Nat.mod_lt _ hPos)]
      have hMod : ((i + 1) % l.length + k) % l.length = (i + (k + 1)) % l.length := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hPos), ← Nat.add_mod]
        have hAssoc : i + 1 + k = i + (k + 1) := by omega0
        rw [hAssoc]
      rw [hMod]

private theorem list_eq_of_getD {α : Type*} (d : α) :
    (l1 l2 : List α) → l1.length = l2.length →
    (∀ i, i < l1.length → l1.getD i d = l2.getD i d) → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => False.elim (Nat.noConfusion h)
  | _ :: _, [], h, _ => False.elim (Nat.noConfusion h)
  | a :: as, b :: bs, hLen, hGet => by
      have hab : a = b := hGet 0 (Nat.zero_lt_succ _)
      have hTail : as = bs := list_eq_of_getD d as bs (Nat.succ.inj hLen) fun i hi =>
        hGet (i + 1) (Nat.succ_lt_succ hi)
      rw [hab, hTail]

private theorem shiftIter_length_eq {α : Type*} (d : α) (l : List α) (hPos : 0 < l.length) :
    shiftIter l.length l = l := by
  apply list_eq_of_getD d _ _ (shiftIter_length l.length l)
  intro i hi
  have hi' : i < l.length := (shiftIter_length l.length l) ▸ hi
  rw [getD_shiftIter d l hPos l.length i hi', Nat.add_mod_right, Nat.mod_eq_of_lt hi']

private theorem shiftIter_mod {α : Type*} (d : α) (l : List α) (hPos : 0 < l.length) (k : Nat) :
    shiftIter k l = shiftIter (k % l.length) l := by
  apply list_eq_of_getD d _ _ ((shiftIter_length k l).trans (shiftIter_length (k % l.length) l).symm)
  intro i hi
  have hi' : i < l.length := (shiftIter_length k l) ▸ hi
  rw [getD_shiftIter d l hPos k i hi', getD_shiftIter d l hPos (k % l.length) i hi']
  have hMod : (i + k % l.length) % l.length = (i + k) % l.length := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hPos), ← Nat.add_mod]
  rw [hMod]

private theorem shiftIter_mul_eq_self {α : Type*} {l : List α} {k : Nat}
    (hFix : shiftIter k l = l) : (m : Nat) → shiftIter (k * m) l = l
  | 0 => by rw [Nat.mul_zero]; rfl
  | m + 1 => by
      rw [Nat.mul_succ, shiftIter_add, shiftIter_mul_eq_self hFix m, hFix]

private def isConstList {α : Type*} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: xs => xs.all (fun x => decide (x = a))

private theorem isConstList_eq_true_iff {α : Type*} [DecidableEq α] (d : α) (l : List α) :
    (isConstList l = true → ∀ i, i < l.length → l.getD i d = l.getD 0 d) ∧
    ((∀ i, i < l.length → l.getD i d = l.getD 0 d) → isConstList l = true) := by
  cases l with
  | nil =>
      exact ⟨fun _ _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ => rfl⟩
  | cons a xs =>
      have hAll : ∀ (ys : List α),
          (ys.all (fun x => decide (x = a)) = true → ∀ j, j < ys.length → ys.getD j d = a) ∧
          ((∀ j, j < ys.length → ys.getD j d = a) → ys.all (fun x => decide (x = a)) = true) := by
        intro ys
        induction ys with
        | nil => exact ⟨fun _ _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ => rfl⟩
        | cons y rest ihy =>
            constructor
            · intro hAllT j hj
              change (decide (y = a) && rest.all (fun x => decide (x = a))) = true at hAllT
              have ⟨hyT, hRestT⟩ : decide (y = a) = true ∧ rest.all (fun x => decide (x = a)) = true := by
                cases h1 : decide (y = a) <;> cases h2 : rest.all (fun x => decide (x = a)) <;>
                  rw [h1, h2] at hAllT <;> first | exact ⟨rfl, rfl⟩ | cases hAllT
              cases j with
              | zero => exact of_decide_eq_true hyT
              | succ j => exact ihy.1 hRestT j (Nat.lt_of_succ_lt_succ hj)
            · intro hGet
              change (decide (y = a) && rest.all (fun x => decide (x = a))) = true
              have hyEq : y = a := hGet 0 (Nat.zero_lt_succ _)
              have hDecY : decide (y = a) = true := by
                cases hd : decide (y = a) with
                | true => rfl | false => exact False.elim (of_decide_eq_false hd hyEq)
              rw [hDecY, Bool.true_and]
              exact ihy.2 fun j hj => hGet (j + 1) (Nat.succ_lt_succ hj)
      constructor
      · intro hT i hi
        cases i with
        | zero => rfl
        | succ j => exact (hAll xs).1 hT j (Nat.lt_of_succ_lt_succ hi)
      · intro hGet
        exact (hAll xs).2 fun j hj => hGet (j + 1) (Nat.succ_lt_succ hj)

private theorem isConstList_shiftList {α : Type*} [DecidableEq α] (d : α) (l : List α)
    (hPos : 0 < l.length) :
    isConstList (shiftList l) = isConstList l := by
  cases h : isConstList l with
  | true =>
      have hConst := (isConstList_eq_true_iff d l).1 h
      apply (isConstList_eq_true_iff d (shiftList l)).2
      intro i hi
      have hi' : i < l.length := (shiftList_length l) ▸ hi
      rw [getD_shiftList d l hPos i hi', getD_shiftList d l hPos 0 hPos]
      exact (hConst _ (Nat.mod_lt _ hPos)).trans (hConst _ (Nat.mod_lt _ hPos)).symm
  | false =>
      cases hS : isConstList (shiftList l) with
      | false => rfl
      | true =>
          have hConstS := (isConstList_eq_true_iff d (shiftList l)).1 hS
          have hConstL : isConstList l = true := by
            apply (isConstList_eq_true_iff d l).2
            intro i hi
            have hBack : shiftIter (l.length - 1) (shiftList l) = l := by
              have h1 : shiftIter (l.length - 1) (shiftList l) = shiftIter (1 + (l.length - 1)) l :=
                (shiftIter_add 1 (l.length - 1) l).symm
              have hSum : 1 + (l.length - 1) = l.length := by omega0
              rw [h1, hSum]; exact shiftIter_length_eq d l hPos
            have hPosS : 0 < (shiftList l).length := (shiftList_length l).symm ▸ hPos
            have hiS : i < (shiftList l).length := (shiftList_length l).symm ▸ hi
            rw [← hBack, getD_shiftIter d (shiftList l) hPosS (l.length - 1) i hiS,
              getD_shiftIter d (shiftList l) hPosS (l.length - 1) 0 hPosS]
            exact (hConstS _ (Nat.mod_lt _ hPosS)).trans (hConstS _ (Nat.mod_lt _ hPosS)).symm
          exact False.elim (Bool.noConfusion (h.symm.trans hConstL))

private theorem isConstList_shiftIter {α : Type*} [DecidableEq α] (d : α) (l : List α)
    (hPos : 0 < l.length) :
    (k : Nat) → isConstList (shiftIter k l) = isConstList l
  | 0 => rfl
  | k + 1 =>
      (isConstList_shiftList d (shiftIter k l) ((shiftIter_length k l).symm ▸ hPos)).trans
        (isConstList_shiftIter d l hPos k)

private theorem shifts_nodup_of_nonconst {α : Type*} [DecidableEq α] (d : α)
    {p : Nat} (hp : Prime p) {l : List α} (hLen : l.length = p) (hNonConst : isConstList l = false) :
    ((finList p).map fun k => shiftIter k.val l).Nodup := by
  have hPos : 0 < l.length := hLen.symm ▸ hp.pos
  have hInj : ∀ j k : Fin p, shiftIter j.val l = shiftIter k.val l → j = k := by
    intro j k hEq
    by_cases hjk : j = k
    · exact hjk
    · exfalso
      -- WLOG `j < k` (otherwise swap)
      have hDiffFix : ∀ {a b : Fin p}, a.val < b.val → shiftIter a.val l = shiftIter b.val l → False := by
        intro a b hab hAB
        let r := b.val - a.val
        have hrPos : 0 < r := by omega0
        have hrLt : r < p := by have := b.isLt; omega0
        have hFixR : shiftIter r l = l := by
          -- Apply `shiftIter (p - a.val)` to both sides of `shiftIter a.val l = shiftIter b.val l`!
          have hStep := congrArg (shiftIter (p - a.val)) hAB
          rw [← shiftIter_add, ← shiftIter_add] at hStep
          have hL : a.val + (p - a.val) = l.length := by have := a.isLt; omega0
          have hR : b.val + (p - a.val) = l.length + r := by have := a.isLt; omega0
          rw [hL, shiftIter_length_eq d l hPos, hR, shiftIter_add, shiftIter_length_eq d l hPos] at hStep
          exact hStep.symm
        -- Since `0 < r < p` and `p` is prime, Bézout gives `m` with `(r * m) % p = 1`!
        obtain ⟨m, hRM⟩ := exists_mul_mod_eq_one_of_prime hp hrPos hrLt
        have hFix1 : shiftIter 1 l = l := by
          have hMul := shiftIter_mul_eq_self hFixR m
          rw [shiftIter_mod d l hPos (r * m), hLen, hRM] at hMul
          exact hMul
        -- Now `shiftList l = l`, so `l` is constant!
        have hConst : isConstList l = true := by
          apply (isConstList_eq_true_iff d l).2
          intro i hi
          induction i with
          | zero => rfl
          | succ i ihi =>
              have hiLt : i < l.length := Nat.lt_of_succ_lt hi
              have hStep := congrArg (fun u => u.getD i d) hFix1
              rw [shiftIter, shiftIter, getD_shiftList d l hPos i hiLt, Nat.mod_eq_of_lt hi] at hStep
              exact hStep.trans (ihi hiLt)
        exact Bool.noConfusion (hNonConst.symm.trans hConst)
      by_cases hLt : j.val < k.val
      · exact hDiffFix hLt hEq
      · have hGt : k.val < j.val := by
          have hNe : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          omega0
        exact hDiffFix hGt hEq.symm
  exact list_nodup_map hInj (finList_nodup p)

private theorem dvd_length_of_shift_closed {α : Type*} [DecidableEq α] (d : α)
    {p : Nat} (hp : Prime p) :
    (n : Nat) → (l : List (List α)) → l.length ≤ n → l.Nodup →
    (∀ x, x ∈ l → x.length = p ∧ isConstList x = false) →
    (∀ x, x ∈ l → shiftList x ∈ l) →
    p ∣ l.length
  | 0, l, hLe, _, _, _ => by
      have h0 : l.length = 0 := Nat.eq_zero_of_le_zero hLe
      rw [h0]; exact ⟨0, rfl⟩
  | n + 1, l, hLe, hNodup, hProps, hClosed => by
      cases l with
      | nil => exact ⟨0, rfl⟩
      | cons a rest =>
          let orbit : List (List α) := (finList p).map fun k => shiftIter k.val a
          have haProps := hProps a List.mem_cons_self
          have hOrbitNodup : orbit.Nodup := shifts_nodup_of_nonconst d hp haProps.1 haProps.2
          have hShiftMem : ∀ (k : Nat) (x : List α), x ∈ a :: rest → shiftIter k x ∈ a :: rest := by
            intro k
            induction k with
            | zero => intro _ hx; exact hx
            | succ k ihk => intro x hx; exact hClosed _ (ihk x hx)
          have hOrbitSub : ∀ x, x ∈ orbit → x ∈ a :: rest := by
            intro x hx
            obtain ⟨k, _, rfl⟩ := mem_map_elim (fun j : Fin p => shiftIter j.val a) hx
            exact hShiftMem k.val a List.mem_cons_self
          let rem := (a :: rest).filter fun x => !listMemBool x orbit
          have hSplit := list_length_filter_add_not (fun x => listMemBool x orbit) (a :: rest)
          have hOrbCard : ((a :: rest).filter fun x => listMemBool x orbit).length = p := by
            rw [list_filter_mem_eq_length (a :: rest) hNodup orbit hOrbitNodup hOrbitSub,
              list_length_map, finList_length]
          have hLenEq : p + rem.length = (a :: rest).length := by rw [← hOrbCard]; exact hSplit
          have hRemLe : rem.length ≤ n := by have := hp.pos; omega0
          have hRemClosed : ∀ x, x ∈ rem → shiftList x ∈ rem := by
            intro x hx
            have ⟨hxIn, hxNotOrbB⟩ := mem_filter_elim _ hx
            apply mem_filter_intro _ (hClosed x hxIn)
            cases hOrbS : listMemBool (shiftList x) orbit with
            | false => rfl
            | true =>
                exfalso
                have hInOrb : shiftList x ∈ orbit := (listMemBool_eq_true_iff _ orbit).1 hOrbS
                obtain ⟨k, _, hkEq⟩ := mem_map_elim (fun j : Fin p => shiftIter j.val a) hInOrb
                have hLenX : x.length = p := (hProps x hxIn).1
                have hPosX : 0 < x.length := hLenX.symm ▸ hp.pos
                have hXEq : x = shiftIter ((k.val + p - 1) % p) a := by
                  have h1 := congrArg (shiftIter (p - 1)) hkEq.symm
                  rw [← shiftIter_add] at h1
                  have hLHS : shiftIter (p - 1) (shiftList x) = x := by
                    change shiftIter (p - 1) (shiftIter 1 x) = x
                    have hSum : 1 + (p - 1) = x.length := by have := hp.pos; omega0
                    rw [← shiftIter_add 1 (p - 1) x, hSum]
                    exact shiftIter_length_eq d x hPosX
                  rw [hLHS] at h1
                  have hPosA : 0 < a.length := haProps.1.symm ▸ hp.pos
                  rw [shiftIter_mod d a hPosA, haProps.1] at h1
                  have hSumK : k.val + (p - 1) = k.val + p - 1 := by have := hp.pos; omega0
                  rw [hSumK] at h1
                  exact h1
                have hXInOrb : x ∈ orbit :=
                  mem_map_intro (fun j : Fin p => shiftIter j.val a)
                    (finList_mem ⟨(k.val + p - 1) % p, Nat.mod_lt _ hp.pos⟩) |> fun hm => hXEq.symm ▸ hm
                have hTrue := (listMemBool_eq_true_iff x orbit).2 hXInOrb
                rw [hTrue] at hxNotOrbB
                exact Bool.noConfusion hxNotOrbB
          have hRemDvd : p ∣ rem.length :=
            dvd_length_of_shift_closed d hp n rem hRemLe (list_nodup_filter _ hNodup)
              (fun x hx => hProps x (mem_filter_elim _ hx).1) hRemClosed
          obtain ⟨q, hq⟩ := hRemDvd
          refine ⟨q + 1, ?_⟩
          rw [← hLenEq, hq]
          have hMul : p * (q + 1) = p * q + p := Nat.mul_succ p q
          rw [hMul, Nat.add_comm]

/-- **Constructive Finite Cauchy's Theorem on `FinGroup`**:
For any prime `p` dividing `G.order`, there exists an element `g : Fin G.order`
with `g ≠ G.id` and `G.pow g p = G.id`. -/
theorem finGroup_cauchy (G : FinGroup) {p : Nat} (hp : Prime p) (hDvd : p ∣ G.order) :
    ∃ g : Fin G.order, g ≠ G.id ∧ G.pow g p = G.id := by
  have hp2 : 2 ≤ p := hp.two_le
  let appendInv (l : List (Fin G.order)) : List (Fin G.order) := l ++ [G.inv (listProd G l)]
  let X : List (List (Fin G.order)) := (allLists G (p - 1)).map appendInv
  have hAppendInj : ∀ l1 l2 : List (Fin G.order), appendInv l1 = appendInv l2 → l1 = l2 := by
    intro l1 l2 hEq
    have hLen : l1.length = l2.length := by
      have h := congrArg List.length hEq
      change (l1 ++ [G.inv (listProd G l1)]).length = (l2 ++ [G.inv (listProd G l2)]).length at h
      rw [List.length_append, List.length_append] at h
      change l1.length + 1 = l2.length + 1 at h; omega0
    apply list_eq_of_getD G.id l1 l2 hLen
    intro i hi
    have hGet := congrArg (fun u => u.getD i G.id) hEq
    change (l1 ++ [G.inv (listProd G l1)]).getD i G.id = (l2 ++ [G.inv (listProd G l2)]).getD i G.id at hGet
    rw [getD_append G.id l1 _ i, getD_append G.id l2 _ i, ite_eq_left hi, ite_eq_left (hLen ▸ hi)] at hGet
    exact hGet
  have hXNodup : X.Nodup := list_nodup_map hAppendInj (allLists_nodup G (p - 1))
  have hXLen : X.length = G.order ^ (p - 1) := by
    rw [list_length_map, allLists_length]
  have hXDvd : p ∣ X.length := by
    rw [hXLen]
    have hSub : p - 1 = (p - 2) + 1 := by omega0
    rw [hSub, pow_succ]
    obtain ⟨q, hq⟩ := hDvd
    refine ⟨G.order ^ (p - 2) * q, ?_⟩
    rw [hq, Nat.mul_left_comm]
  have hXMem : ∀ l : List (Fin G.order), l.length = p → listProd G l = G.id → l ∈ X := by
    intro l hLen hProd
    have hSplitLast : ∀ (xs : List (Fin G.order)), 1 ≤ xs.length →
        ∃ init last, xs = init ++ [last] := by
      intro xs
      induction xs with
      | nil => intro h; cases h
      | cons a rest ih =>
          intro _
          cases rest with
          | nil => exact ⟨[], a, rfl⟩
          | cons b bs =>
              obtain ⟨init', last, hEq⟩ := ih (Nat.succ_le_succ (Nat.zero_le _))
              exact ⟨a :: init', last, congrArg (a :: ·) hEq⟩
    obtain ⟨init, last, hSplit⟩ := hSplitLast l (by omega0)
    have hInitLen : init.length = p - 1 := by
      have hL := congrArg List.length hSplit
      rw [List.length_append] at hL; change l.length = init.length + 1 at hL; omega0
    have hLast : last = G.inv (listProd G init) := by
      rw [hSplit, listProd_append] at hProd
      change G.mul (listProd G init) (G.mul last G.id) = G.id at hProd
      rw [G.mul_id] at hProd
      calc last = G.mul G.id last := (G.id_mul _).symm
        _ = G.mul (G.mul (G.inv (listProd G init)) (listProd G init)) last := by rw [G.inv_mul]
        _ = G.mul (G.inv (listProd G init)) (G.mul (listProd G init) last) := G.mul_assoc _ _ _
        _ = G.mul (G.inv (listProd G init)) G.id := by rw [hProd]
        _ = G.inv (listProd G init) := G.mul_id _
    rw [hSplit, hLast]
    exact mem_map_intro appendInv (allLists_mem G init hInitLen)
  have hXProps : ∀ l, l ∈ X → l.length = p ∧ listProd G l = G.id := by
    intro l hl
    obtain ⟨init, hInit, rfl⟩ := mem_map_elim appendInv hl
    have hInitLen := allLists_length_of_mem G hInit
    constructor
    · change (init ++ [G.inv (listProd G init)]).length = p
      rw [List.length_append, hInitLen]; change p - 1 + 1 = p; omega0
    · change listProd G (init ++ [G.inv (listProd G init)]) = G.id
      rw [listProd_append]
      change G.mul (listProd G init) (G.mul (G.inv (listProd G init)) G.id) = G.id
      rw [G.mul_id, G.mul_inv]
  let F := X.filter isConstList
  let N := X.filter fun l => !isConstList l
  have hSplitLen : F.length + N.length = X.length := list_length_filter_add_not isConstList X
  have hNDvd : p ∣ N.length := by
    apply dvd_length_of_shift_closed G.id hp N.length N (Nat.le_refl _) (list_nodup_filter _ hXNodup)
    · intro x hx
      have ⟨hxX, hxB⟩ := mem_filter_elim _ hx
      refine ⟨(hXProps x hxX).1, ?_⟩
      cases hC : isConstList x with
      | false => rfl | true => rw [hC] at hxB; exact Bool.noConfusion hxB
    · intro x hx
      have ⟨hxX, hxB⟩ := mem_filter_elim _ hx
      have ⟨hxLen, hxProd⟩ := hXProps x hxX
      apply mem_filter_intro _ (hXMem (shiftList x) ((shiftList_length x).trans hxLen) (listProd_shiftList G hxProd))
      rw [isConstList_shiftList G.id x (hxLen.symm ▸ hp.pos)]; exact hxB
  have hFDvd : p ∣ F.length := by
    obtain ⟨qX, hqX⟩ := hXDvd
    obtain ⟨qN, hqN⟩ := hNDvd
    have hMulAdd : ∀ a b c : Nat, a * (b + c) = a * b + a * c := fun a b c => by
      induction c with
      | zero => rfl
      | succ c ihc => rw [Nat.add_succ, Nat.mul_succ, Nat.mul_succ, ihc, Nat.add_assoc]
    have hLeQ : qN ≤ qX := by
      by_cases h : qN ≤ qX
      · exact h
      · exfalso
        have hLt : qX + 1 ≤ qN := by omega0
        have h1 : p * (qX + 1) ≤ p * qN := Nat.mul_le_mul_left p hLt
        rw [Nat.mul_succ] at h1
        have := hp.pos; omega0
    refine ⟨qX - qN, ?_⟩
    have hSum : qN + (qX - qN) = qX := by omega0
    have hMulEq : p * qN + p * (qX - qN) = p * qX := by
      rw [← hMulAdd, hSum]
    omega0
  let idList : List (Fin G.order) := List.replicate p G.id
  have hIdInF : idList ∈ F := by
    apply mem_filter_intro isConstList
    · apply hXMem idList (List.length_replicate)
      rw [listProd_replicate]
      have hPowId : ∀ k : Nat, G.pow G.id k = G.id := by
        intro k; induction k with | zero => rfl | succ k ihk => rw [G.pow_succ, ihk, G.mul_id]
      exact hPowId p
    · apply (isConstList_eq_true_iff G.id idList).2
      intro i hi
      have hGetRep : ∀ (n j : Nat), j < n → (List.replicate n G.id).getD j G.id = G.id := by
        intro n
        induction n with
        | zero => intro _ h; cases h
        | succ n ihn =>
            intro j hj
            cases j with | zero => rfl | succ j => exact ihn j (Nat.lt_of_succ_lt_succ hj)
      rw [List.length_replicate] at hi
      rw [hGetRep p i hi, hGetRep p 0 hp.pos]
  have hFPos : 0 < F.length := by
    cases hF : F with
    | nil => rw [hF] at hIdInF; nomatch hIdInF
    | cons _ _ => exact Nat.zero_lt_succ _
  have hFGe2 : 2 ≤ F.length := by
    obtain ⟨q, hq⟩ := hFDvd
    have hqPos : 1 ≤ q := by
      cases q with
      | zero => rw [Nat.mul_zero] at hq; rw [hq] at hFPos; cases hFPos
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hGe : p ≤ F.length := by
      rw [hq]
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * q := Nat.mul_le_mul_left p hqPos
    omega0
  have hFNodup : F.Nodup := list_nodup_filter _ hXNodup
  -- Since `F` is `Nodup` and `2 ≤ F.length`, one of its first two elements differs from `idList`!
  have hExOther : ∃ l ∈ F, l ≠ idList := by
    cases hF : F with
    | nil => rw [hF] at hFGe2; cases hFGe2
    | cons a rest =>
        cases rest with
        | nil => rw [hF] at hFGe2; exact False.elim (Nat.not_succ_le_self 1 hFGe2)
        | cons b rest2 =>
            rw [hF] at hFNodup
            have ⟨haNot, _⟩ := list_nodup_cons_iff hFNodup
            by_cases ha : a = idList
            · refine ⟨b, List.mem_cons_of_mem a List.mem_cons_self, fun hb => ?_⟩
              exact haNot (by rw [ha, ← hb]; exact List.mem_cons_self)
            · exact ⟨a, List.mem_cons_self, ha⟩
  obtain ⟨l, hlF, hlNeId⟩ := hExOther
  have ⟨hlX, hlConst⟩ := mem_filter_elim isConstList hlF
  have ⟨hlLen, hlProd⟩ := hXProps l hlX
  let g : Fin G.order := l.getD 0 G.id
  have hlEqRep : l = List.replicate p g := by
    apply list_eq_of_getD G.id l (List.replicate p g) (hlLen.trans List.length_replicate.symm)
    intro i hi
    have hGetRep : ∀ (n j : Nat), j < n → (List.replicate n g).getD j G.id = g := by
      intro n
      induction n with
      | zero => intro _ h; cases h
      | succ n ihn =>
          intro j hj
          cases j with | zero => rfl | succ j => exact ihn j (Nat.lt_of_succ_lt_succ hj)
    rw [hGetRep p i (hlLen ▸ hi)]
    exact (isConstList_eq_true_iff G.id l).1 hlConst i hi
  refine ⟨g, fun hgId => hlNeId (hlEqRep.trans (congrArg (List.replicate p) hgId)), ?_⟩
  rw [← listProd_replicate G g p, ← hlEqRep, hlProd]

end CauchyTheorem

/-! ## Section 2: Prime Cycle + Transposition Generates `S_p` & Nonsolvability -/

/-- Iterate a finite bijection `π : Bijection n n` `k` times. -/
@[expose] def iterBijection {n : Nat} (π : Bijection n n) : Nat → Bijection n n
  | 0 => Bijection.identity n
  | k + 1 => Bijection.comp π (iterBijection π k)

/-- `iterBijection π k` is in `A` whenever `π` is in `A`. -/
theorem iterBijection_mem {n : Nat} {A : Action n} {π : Bijection n n} (hπ : A.contains π) :
    (k : Nat) → A.contains (iterBijection π k)
  | 0 => A.identity
  | k + 1 => A.comp (iterBijection_mem hπ k) hπ

/-- `iterBijection π (m + k)` agrees pointwise with `(iterBijection π k) ∘ (iterBijection π m)`. -/
theorem iterBijection_add {n : Nat} (π : Bijection n n) (m : Nat) :
    (k : Nat) → ∀ x : Fin n,
    (iterBijection π (m + k)).forward x = (iterBijection π k).forward ((iterBijection π m).forward x)
  | 0, _ => rfl
  | k + 1, x => congrArg π.forward (iterBijection_add π m k x)

/-- `iterBijection π (k * m)` agrees pointwise with `iterBijection (iterBijection π k) m`. -/
theorem iterBijection_mul {n : Nat} (π : Bijection n n) (k : Nat) :
    (m : Nat) → ∀ x : Fin n,
    (iterBijection π (k * m)).forward x = (iterBijection (iterBijection π k) m).forward x
  | 0, _ => rfl
  | m + 1, x => by
      rw [Nat.mul_succ, iterBijection_add, iterBijection_mul π k m x]; rfl

/-- Any nontrivial bijection `π : Bijection p p` (`p` prime) with `π^p = id` acts transitively on `Fin p`
(i.e. is a `p`-cycle). -/
theorem prime_cycle_of_order_prime {p : Nat} (hp : Prime p) (π : Bijection p p)
    (hPow : Bijection.Same (iterBijection π p) (Bijection.identity p))
    (hMove : ∃ a : Fin p, π.forward a ≠ a) :
    ∀ x y : Fin p, ∃ k : Nat, k < p ∧ (iterBijection π k).forward x = y := by
  obtain ⟨a, haMove⟩ := hMove
  -- First show `k ↦ (iterBijection π k).forward a` is injective on `Fin p`!
  have hMod : ∀ (k : Nat) (x : Fin p),
      (iterBijection π k).forward x = (iterBijection π (k % p)).forward x := by
    intro k
    induction k with
    | zero => intro x; rw [Nat.zero_mod]
    | succ k ihk =>
        intro x
        change π.forward ((iterBijection π k).forward x) = (iterBijection π ((k + 1) % p)).forward x
        rw [ihk x]
        have hLtP : k % p < p := Nat.mod_lt k hp.pos
        have hModStep : (k + 1) % p = (k % p + 1) % p := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
        rw [hModStep]
        by_cases hWrap : k % p + 1 < p
        · rw [Nat.mod_eq_of_lt hWrap]; rfl
        · have hEqP : k % p + 1 = p := by omega0
          rw [hEqP, Nat.mod_self]
          change (iterBijection π (k % p + 1)).forward x = x
          rw [hEqP]; exact hPow x
  have hInj : ∀ j k : Fin p,
      (iterBijection π j.val).forward a = (iterBijection π k.val).forward a → j = k := by
    intro j k hEq
    by_cases hjk : j = k
    · exact hjk
    · exfalso
      have hFixDiff : ∀ {u v : Fin p}, u.val < v.val →
          (iterBijection π u.val).forward a = (iterBijection π v.val).forward a → False := by
        intro u v huv hUV
        let r := v.val - u.val
        have hrPos : 0 < r := by omega0
        have hrLt : r < p := by have := v.isLt; omega0
        -- Apply `π^{p - u.val}` to both sides to get `(iterBijection π r).forward a = a`!
        have hFixR : (iterBijection π r).forward a = a := by
          have h1 := congrArg (iterBijection π (p - u.val)).forward hUV
          rw [← iterBijection_add, ← iterBijection_add] at h1
          have hL : u.val + (p - u.val) = p := by have := u.isLt; omega0
          have hR : v.val + (p - u.val) = p + r := by have := u.isLt; omega0
          rw [hL, hPow a, hR, iterBijection_add, hPow a] at h1
          exact h1.symm
        -- Since `0 < r < p` and `p` is prime, pick `m` with `(r * m) % p = 1`, giving `π.forward a = a`!
        obtain ⟨m, hRM⟩ := exists_mul_mod_eq_one_of_prime hp hrPos hrLt
        have hFixRM : ∀ t : Nat, (iterBijection π (r * t)).forward a = a := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht => rw [Nat.mul_succ, iterBijection_add, iht, hFixR]
        have hFix1 : π.forward a = a := by
          have h1 := hFixRM m
          rw [hMod (r * m) a, hRM] at h1
          exact h1
        exact haMove hFix1
      by_cases hLt : j.val < k.val
      · exact hFixDiff hLt hEq
      · exact hFixDiff (by have : j.val ≠ k.val := fun h => hjk (Fin.ext h); omega0) hEq.symm
  -- Since `j ↦ (iterBijection π j.val).forward a` is an injective map `Fin p → Fin p`, it is surjective!
  let orb := (finList p).map fun j => (iterBijection π j.val).forward a
  have hOrbNodup : orb.Nodup := list_nodup_map hInj (finList_nodup p)
  have hOrbSurj : ∀ z : Fin p, z ∈ orb := by
    intro z
    cases hMem : listMemBool z orb with
    | true => exact (listMemBool_eq_true_iff z orb).1 hMem
    | false =>
        exfalso
        have hNot : z ∉ orb := fun hm =>
          Bool.noConfusion (hMem.symm.trans ((listMemBool_eq_true_iff z orb).2 hm))
        have hBigger : (z :: orb).Nodup := list_nodup_cons_intro hNot hOrbNodup
        have hSub : ∀ w, w ∈ z :: orb → w ∈ finList p := fun w _ => finList_mem w
        have hLenEq := list_filter_mem_eq_length (finList p) (finList_nodup p) (z :: orb) hBigger hSub
        have hLe : ((finList p).filter fun w => listMemBool w (z :: orb)).length ≤ (finList p).length := by
          have hS := list_length_filter_add_not (fun w => listMemBool w (z :: orb)) (finList p)
          omega0
        rw [hLenEq, List.length_cons, list_length_map, finList_length] at hLe
        omega0
  intro x y
  obtain ⟨ix, _, hix⟩ := mem_map_elim (fun j : Fin p => (iterBijection π j.val).forward a) (hOrbSurj x)
  obtain ⟨iy, _, hiy⟩ := mem_map_elim (fun j : Fin p => (iterBijection π j.val).forward a) (hOrbSurj y)
  refine ⟨(iy.val + p - ix.val) % p, Nat.mod_lt _ hp.pos, ?_⟩
  rw [← hix, ← iterBijection_add, hMod]
  have hSum : (ix.val + (iy.val + p - ix.val) % p) % p = iy.val := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos), ← Nat.add_mod]
    have hA : ix.val + (iy.val + p - ix.val) = iy.val + p := by have := ix.isLt; omega0
    rw [hA, Nat.add_mod_right, Nat.mod_eq_of_lt iy.isLt]
  rw [hSum, hiy]

/-- Conjugating a transposition `(u, v)` by any bijection `σ` gives the transposition `(σ u, σ v)`. -/
private theorem conjugate_transposition {n : Nat} (σ : Bijection n n) (u v : Fin n) :
    Bijection.Same (Bijection.comp σ (Bijection.comp (transposition u v) σ.reverse))
      (transposition (σ.forward u) (σ.forward v)) := by
  intro x
  change σ.forward (swapIndices u v (σ.backward x)) = swapIndices (σ.forward u) (σ.forward v) x
  by_cases h1 : x = σ.forward u
  · subst h1
    rw [σ.backward_forward, swapIndices_left, swapIndices_left]
  · by_cases h2 : x = σ.forward v
    · subst h2
      rw [σ.backward_forward, swapIndices_right, swapIndices_right]
    · have hb1 : σ.backward x ≠ u := fun h => h1 (by rw [← h, σ.forward_backward])
      have hb2 : σ.backward x ≠ v := fun h => h2 (by rw [← h, σ.forward_backward])
      rw [swapIndices_of_ne hb1 hb2, σ.forward_backward, swapIndices_of_ne h1 h2]

/-- **Prime Cycle + Transposition Generates `S_p`**:
If `p` is prime and an action `A : Action p` contains a nontrivial bijection of order `p`
and a transposition `transposition u v` (`u ≠ v`), then `A` contains EVERY `Bijection p p`. -/
theorem symmetric_of_prime_cycle_and_transposition {p : Nat} (hp : Prime p) (A : Action p)
    {c : Bijection p p} (hc : A.contains c)
    (hcPow : Bijection.Same (iterBijection c p) (Bijection.identity p))
    (hcMove : ∃ a : Fin p, c.forward a ≠ a)
    {u v : Fin p} (huv : u ≠ v) (hτ : A.contains (transposition u v)) :
    ∀ π : Bijection p p, A.contains π := by
  have hTrans := prime_cycle_of_order_prime hp c hcPow hcMove
  obtain ⟨k, hkLt, hkuv⟩ := hTrans u v
  have hkPos : 0 < k := by
    cases k with
    | zero => exact False.elim (huv hkuv)
    | succ _ => exact Nat.zero_lt_succ _
  -- Replace `c` by `c' := c^k`: `c' ∈ A`, `(c')^p = id`, `c' u = v ≠ u`, so `c'` is still a `p`-cycle!
  let c' : Bijection p p := iterBijection c k
  have hc'Mem : A.contains c' := iterBijection_mem hc k
  have hc'Pow : Bijection.Same (iterBijection c' p) (Bijection.identity p) := by
    intro x
    rw [← iterBijection_mul c k p x, Nat.mul_comm]
    have hMul : ∀ (q : Nat) (w : Fin p), (iterBijection c (p * q)).forward w = w := by
      intro q
      induction q with
      | zero => intro _; rfl
      | succ q ihq => intro w; rw [Nat.mul_succ, iterBijection_add, ihq w]; exact hcPow w
    exact hMul k x
  have hc'Move : ∃ a : Fin p, c'.forward a ≠ a := ⟨u, fun h => huv (hkuv.symm.trans h).symm⟩
  have hc'Trans := prime_cycle_of_order_prime hp c' hc'Pow hc'Move
  -- Step 1: By conjugation, `A` contains every adjacent swap `transposition ((c')^j u) ((c')^(j+1) u)`!
  have hAdj : ∀ j : Nat, A.contains
      (transposition ((iterBijection c' j).forward u) ((iterBijection c' (j + 1)).forward u)) := by
    intro j
    have hConj := conjugate_transposition (iterBijection c' j) u v
    have hSwapEq : (iterBijection c' j).forward v = (iterBijection c' (j + 1)).forward u := by
      rw [← hkuv]
      change (iterBijection c' j).forward ((iterBijection c' 1).forward u) =
        (iterBijection c' 1).forward ((iterBijection c' j).forward u)
      rw [← iterBijection_add c' 1 j u, ← iterBijection_add c' j 1 u, Nat.add_comm 1 j]
    rw [hSwapEq] at hConj
    have hMem := A.comp (A.comp (A.reverse (iterBijection_mem hc'Mem j)) hτ) (iterBijection_mem hc'Mem j)
    exact A.same hConj hMem
  -- Step 2: By induction on `m`, `A` contains the star transposition `transposition u ((c')^m u)`!
  have hStar : ∀ m : Nat, A.contains (transposition u ((iterBijection c' m).forward u)) := by
    intro m
    induction m with
    | zero =>
        apply A.same _ A.identity
        intro x
        change x = swapIndices u u x
        by_cases hx : x = u
        · subst hx; exact (swapIndices_left x x).symm
        · exact (swapIndices_of_ne hx hx).symm
    | succ m ihm =>
        by_cases hEq1 : u = (iterBijection c' m).forward u
        · have h1 := hAdj m
          rw [← hEq1] at h1
          exact h1
        · by_cases hEq2 : u = (iterBijection c' (m + 1)).forward u
          · rw [← hEq2]
            apply A.same _ A.identity
            intro x
            change x = swapIndices u u x
            by_cases hx : x = u
            · subst hx; exact (swapIndices_left x x).symm
            · exact (swapIndices_of_ne hx hx).symm
          · have hNeM : (iterBijection c' m).forward u ≠ (iterBijection c' (m + 1)).forward u := by
              intro hEq
              have hStep : (iterBijection c' m).forward u = (iterBijection c' m).forward v := by
                rw [hEq, ← hkuv]
                change (iterBijection c' 1).forward ((iterBijection c' m).forward u) =
                  (iterBijection c' m).forward ((iterBijection c' 1).forward u)
                rw [← iterBijection_add c' m 1 u, ← iterBijection_add c' 1 m u, Nat.add_comm m 1]
              have hUV : u = v := by
                have := congrArg (iterBijection c' m).backward hStep
                rw [(iterBijection c' m).backward_forward, (iterBijection c' m).backward_forward] at this
                exact this
              exact huv hUV
            have hConj := transposition_conjugate hEq1 hEq2 hNeM
            exact A.same hConj (A.comp (A.comp ihm (hAdj m)) ihm)
  -- Step 3: Since `{(c')^m u}` covers all `Fin p`, `A` contains the full star at `u`, hence all of `S_p`!
  have hAllStar : ∀ j : Fin p, A.contains (Action.Generated.star u j) := by
    intro j
    obtain ⟨m, _, hm⟩ := hc'Trans u j
    rw [← hm]; exact hStar m
  exact Action.Generated.contains_of_stars u A hAllStar

/-- The permutation action on `Fin n` given by the image of a group homomorphism `ρ : Fin G.order → Bijection n n`. -/
@[expose] def homImageAction (G : FinGroup) {n : Nat}
    (ρ : Fin G.order → Bijection n n)
    (hId : Bijection.Same (ρ G.id) (Bijection.identity n))
    (hMul : ∀ g h : Fin G.order, Bijection.Same (ρ (G.mul g h)) (Bijection.comp (ρ g) (ρ h))) :
    Action n where
  contains π := ∃ g : Fin G.order, Bijection.Same (ρ g) π
  identity := ⟨G.id, hId⟩
  comp {first second} h1 h2 := by
    obtain ⟨g1, hg1⟩ := h1
    obtain ⟨g2, hg2⟩ := h2
    refine ⟨G.mul g2 g1, fun x => ?_⟩
    rw [hMul g2 g1 x]
    change (ρ g2).forward ((ρ g1).forward x) = second.forward (first.forward x)
    rw [hg1 x, hg2 (first.forward x)]
  reverse {π} hπ := by
    obtain ⟨g, hg⟩ := hπ
    refine ⟨G.inv g, fun x => ?_⟩
    have hInv : (ρ g).forward ((ρ (G.inv g)).forward x) = x := by
      change (Bijection.comp (ρ g) (ρ (G.inv g))).forward x = x
      rw [← hMul g (G.inv g) x, G.mul_inv, hId x]; rfl
    have hEq : π.forward ((ρ (G.inv g)).forward x) = x := (hg _).symm.trans hInv
    calc (ρ (G.inv g)).forward x = π.backward (π.forward ((ρ (G.inv g)).forward x)) := (π.backward_forward _).symm
      _ = π.backward x := by rw [hEq]
  same hSame hπ := by
    obtain ⟨g, hg⟩ := hπ
    exact ⟨g, fun x => (hg x).trans (hSame x)⟩

/-- Any derived element of `homImageAction G ρ` lifts to a derived element of `G.regularAction`
at the same depth. -/
private theorem homImageAction_derived_lift (G : FinGroup) {n : Nat}
    (ρ : Fin G.order → Bijection n n)
    (hId : Bijection.Same (ρ G.id) (Bijection.identity n))
    (hMul : ∀ g h : Fin G.order, Bijection.Same (ρ (G.mul g h)) (Bijection.comp (ρ g) (ρ h))) :
    (d : Nat) → ∀ {π : Bijection n n},
    (derivedAt (homImageAction G ρ hId hMul) d).contains π →
    ∃ g : Fin G.order, (derivedAt G.regularAction d).contains (G.leftMul g) ∧ Bijection.Same (ρ g) π
  | 0, _, hπ => by
      obtain ⟨g, hg⟩ := hπ
      exact ⟨g, ⟨g, fun _ => rfl⟩, hg⟩
  | d + 1, _, hπ => by
      induction hπ with
      | identity =>
          refine ⟨G.id, (derivedAt G.regularAction (d + 1)).same (fun x => (G.id_mul x).symm)
            (derivedAt G.regularAction (d + 1)).identity, hId⟩
      | commutator h1 h2 =>
          obtain ⟨g1, hg1D, hg1S⟩ := homImageAction_derived_lift G ρ hId hMul d h1
          obtain ⟨g2, hg2D, hg2S⟩ := homImageAction_derived_lift G ρ hId hMul d h2
          let commG := G.comm g1 g2
          have hCommMem : (derivedAt G.regularAction (d + 1)).contains (G.leftMul commG) :=
            (derivedAt G.regularAction (d + 1)).same (G.leftMul_comm_same g1 g2)
              (Purelib.Data.Fin.Bijection.DerivedMember.commutator hg1D hg2D)
          refine ⟨commG, hCommMem, fun x => ?_⟩
          have hRev : ∀ (g : Fin G.order) (p : Bijection n n), Bijection.Same (ρ g) p →
              ∀ y : Fin n, (ρ (G.inv g)).forward y = p.backward y := by
            intro g p hpS y
            have hInv : (ρ g).forward ((ρ (G.inv g)).forward y) = y := by
              change (Bijection.comp (ρ g) (ρ (G.inv g))).forward y = y
              rw [← hMul g (G.inv g) y, G.mul_inv, hId y]; rfl
            have h1 : p.forward ((ρ (G.inv g)).forward y) = y := (hpS _).symm.trans hInv
            calc (ρ (G.inv g)).forward y = p.backward (p.forward ((ρ (G.inv g)).forward y)) :=
                  (p.backward_forward _).symm
              _ = p.backward y := by rw [h1]
          dsimp only [commG, FinGroup.comm]
          have hStep1 := hMul (G.inv g2) (G.mul (G.inv g1) (G.mul g2 g1)) x
          have hStep2 := hMul (G.inv g1) (G.mul g2 g1) x
          have hStep3 := hMul g2 g1 x
          change (ρ (G.mul (G.inv g2) (G.mul (G.inv g1) (G.mul g2 g1)))).forward x = _
          rw [hStep1]
          change (ρ (G.inv g2)).forward ((ρ (G.mul (G.inv g1) (G.mul g2 g1))).forward x) = _
          rw [hStep2]
          change (ρ (G.inv g2)).forward ((ρ (G.inv g1)).forward ((ρ (G.mul g2 g1)).forward x)) = _
          rw [hStep3]
          change (ρ (G.inv g2)).forward ((ρ (G.inv g1)).forward ((ρ g2).forward ((ρ g1).forward x))) = _
          rw [hg1S x, hg2S _, hRev _ _ hg1S _, hRev _ _ hg2S _]; rfl
      | comp _ _ ih1 ih2 =>
          obtain ⟨g1, hg1D, hg1S⟩ := ih1
          obtain ⟨g2, hg2D, hg2S⟩ := ih2
          refine ⟨G.mul g2 g1, ?_, fun x => ?_⟩
          · apply (derivedAt G.regularAction (d + 1)).same _
              (Purelib.Data.Fin.Bijection.DerivedMember.comp hg1D hg2D)
            intro y; change G.mul g2 (G.mul g1 y) = G.mul (G.mul g2 g1) y; exact (G.mul_assoc g2 g1 y).symm
          · rw [hMul g2 g1 x]; change (ρ g2).forward ((ρ g1).forward x) = _; rw [hg1S x, hg2S _]; rfl
      | reverse _ ih =>
          obtain ⟨g, hgD, hgS⟩ := ih
          refine ⟨G.inv g, ?_, fun x => ?_⟩
          · apply (derivedAt G.regularAction (d + 1)).same _
              (Purelib.Data.Fin.Bijection.DerivedMember.reverse hgD)
            intro _; rfl
          · have hInv : (ρ g).forward ((ρ (G.inv g)).forward x) = x := by
              change (Bijection.comp (ρ g) (ρ (G.inv g))).forward x = x
              rw [← hMul g (G.inv g) x, G.mul_inv, hId x]; rfl
            have h2 := (hgS _).symm.trans hInv
            calc (ρ (G.inv g)).forward x = _ := (Bijection.backward_forward _ _).symm
              _ = _ := congrArg _ h2
      | same _ hSame ih =>
          obtain ⟨g, hgD, hgS⟩ := ih
          exact ⟨g, hgD, fun x => (hgS x).trans (hSame x)⟩

/-- **Nonsolvability from a Surjective Homomorphism onto `S_n` (`5 ≤ n`)**:
If `G : FinGroup` admits a homomorphism `ρ : Fin G.order → Bijection n n` (`5 ≤ n`) whose
image contains every `Bijection n n`, then `G` is NOT solvable. -/
theorem nonsolvable_of_hom_to_full_action (G : FinGroup) {n : Nat} (hFive : 5 ≤ n)
    (ρ : Fin G.order → Bijection n n)
    (hId : Bijection.Same (ρ G.id) (Bijection.identity n))
    (hMul : ∀ g h : Fin G.order, Bijection.Same (ρ (G.mul g h)) (Bijection.comp (ρ g) (ρ h)))
    (hFull : ∀ π : Bijection n n, (homImageAction G ρ hId hMul).contains π) :
    ¬ ∃ d : Nat, Action.Trivial (derivedAt G.regularAction d) := by
  intro ⟨d, hd⟩
  obtain ⟨π, hπD, idx, hMove⟩ :=
    Purelib.Data.Fin.Bijection.Perfect.Five.full_derived_moves hFive (homImageAction G ρ hId hMul) hFull d
  obtain ⟨g, hgD, hgS⟩ := homImageAction_derived_lift G ρ hId hMul d hπD
  have hgId : g = G.id := by
    have hFix := hd hgD G.id
    change G.mul g G.id = G.id at hFix
    rw [G.mul_id] at hFix; exact hFix
  rw [hgId] at hgS
  exact hMove ((hgS idx).symm.trans (hId idx))

/-- **Nonsolvability from Prime Cycle + Transposition (`p ≥ 5` prime)**:
If `G : FinGroup` has a homomorphism `ρ : Fin G.order → Bijection p p` (`p ≥ 5` prime)
whose image contains a nontrivial element of order `p` and a transposition `transposition u v` (`u ≠ v`),
then `G` is NOT solvable. -/
theorem nonsolvable_of_prime_cycle_and_transposition (G : FinGroup) {p : Nat} (hp : Prime p) (hFive : 5 ≤ p)
    (ρ : Fin G.order → Bijection p p)
    (hId : Bijection.Same (ρ G.id) (Bijection.identity p))
    (hMul : ∀ g h : Fin G.order, Bijection.Same (ρ (G.mul g h)) (Bijection.comp (ρ g) (ρ h)))
    (gCyc : Fin G.order) (hCycPow : G.pow gCyc p = G.id)
    (hCycMove : ∃ a : Fin p, (ρ gCyc).forward a ≠ a)
    (gSwap : Fin G.order) {u v : Fin p} (huv : u ≠ v)
    (hSwap : Bijection.Same (ρ gSwap) (transposition u v)) :
    ¬ ∃ d : Nat, Action.Trivial (derivedAt G.regularAction d) := by
  let A := homImageAction G ρ hId hMul
  have hComm : ∀ m : Nat, G.mul (G.pow gCyc m) gCyc = G.mul gCyc (G.pow gCyc m) := by
    intro m
    induction m with
    | zero => rw [G.pow_zero, G.id_mul, G.mul_id]
    | succ m ihm => rw [G.pow_succ, ihm, G.mul_assoc, ihm]
  have hIter : ∀ (k : Nat) (x : Fin p), (iterBijection (ρ gCyc) k).forward x = (ρ (G.pow gCyc k)).forward x := by
    intro k
    induction k with
    | zero => intro x; exact (hId x).symm
    | succ k ihk =>
        intro x
        change (ρ gCyc).forward ((iterBijection (ρ gCyc) k).forward x) = (ρ (G.mul (G.pow gCyc k) gCyc)).forward x
        rw [ihk x, hComm k, hMul gCyc (G.pow gCyc k) x]; rfl
  have hcPow : Bijection.Same (iterBijection (ρ gCyc) p) (Bijection.identity p) := fun x =>
    (hIter p x).trans ((congrArg (fun g => (ρ g).forward x) hCycPow).trans (hId x))
  have hFull : ∀ π : Bijection p p, A.contains π :=
    symmetric_of_prime_cycle_and_transposition hp A
      ⟨gCyc, fun _ => rfl⟩ hcPow hCycMove huv ⟨gSwap, hSwap⟩
  exact nonsolvable_of_hom_to_full_action G hFive ρ hId hMul hFull

end Purelib.Algebra.Galois
