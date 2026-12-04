module

public import Purelib.Data.List.Nat.Order
public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Braid.TemperleyLieb.Pairings
public import Purelib.Topology.Knot.Braid.Word.Writhe
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Knot.Invariants.KauffmanBracket.LocalTangle

/-!
# Constructive Temperley–Lieb algebra and Markov-invariant braid Jones polynomial

Defines canonical sparse Temperley–Lieb elements `TLElem n` over `LaurentInt`, the Artin
braid representation `tlWord` / `braidTL`, and the braid Jones polynomial `braidJones`.
Proves full Artin invariance, the oriented Kauffman/Jones skein relation, mirror inversion,
and full Markov invariance (`braidJones_markov`).
-/

namespace Purelib.Topology.Knot.Braid.TemperleyLieb

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List
open Purelib.Data.List.Nat.Order
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Braid.TemperleyLieb.Pairings
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.LocalTangle
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits

public section

/-! ## Canonical sparse Temperley–Lieb module `TLElem n` over `LaurentInt` -/

/-- Canonical strictly-sorted nonzero invariant for sparse `Pairing n × LaurentInt` lists. -/
@[expose] def TLCanonical {n : Nat} : List (Pairing n × LaurentInt) → Prop
  | [] => True
  | [(_, c)] => c ≠ zero
  | (p₁, c₁) :: (p₂, c₂) :: rest =>
      c₁ ≠ zero ∧ listNatLt p₁.val p₂.val = true ∧ TLCanonical ((p₂, c₂) :: rest)

private theorem tlCanonical_tail {n : Nat} {hd : Pairing n × LaurentInt}
    {tl : List (Pairing n × LaurentInt)} (h : TLCanonical (hd :: tl)) : TLCanonical tl := by
  cases tl with
  | nil => trivial
  | cons _ _ => exact h.2.2

/-- Structural insertion helper for merging sorted sparse `TL` term lists without well-founded recursion. -/
@[expose] def addTLTermsInsert {n : Nat} (p₁ : Pairing n) (c₁ : LaurentInt)
    (xs : List (Pairing n × LaurentInt))
    (addTail : List (Pairing n × LaurentInt) → List (Pairing n × LaurentInt)) :
    List (Pairing n × LaurentInt) → List (Pairing n × LaurentInt)
  | [] => (p₁, c₁) :: xs
  | (p₂, c₂) :: ys =>
      if listNatLt p₁.val p₂.val then (p₁, c₁) :: addTail ((p₂, c₂) :: ys)
      else if listNatLt p₂.val p₁.val then (p₂, c₂) :: addTLTermsInsert p₁ c₁ xs addTail ys
      else
        let s := add c₁ c₂
        if s = zero then addTail ys else (p₁, s) :: addTail ys

/-- Merge two canonically sorted sparse `TL` term lists by summing coefficients of equal pairings. -/
@[expose] def addTLTerms {n : Nat} :
    List (Pairing n × LaurentInt) → List (Pairing n × LaurentInt) → List (Pairing n × LaurentInt)
  | [], ys => ys
  | (p₁, c₁) :: xs, ys => addTLTermsInsert p₁ c₁ xs (addTLTerms xs) ys

private theorem addTLTerms_nil_left {n : Nat} (ys : List (Pairing n × LaurentInt)) :
    addTLTerms [] ys = ys := rfl

private theorem addTLTerms_nil_right {n : Nat} (xs : List (Pairing n × LaurentInt)) :
    addTLTerms xs [] = xs := by
  cases xs with
  | nil => rfl
  | cons _ _ => rfl

private theorem addTLTerms_cons_cons {n : Nat} (p₁ p₂ : Pairing n) (c₁ c₂ : LaurentInt)
    (xs ys : List (Pairing n × LaurentInt)) :
    addTLTerms ((p₁, c₁) :: xs) ((p₂, c₂) :: ys) =
      if listNatLt p₁.val p₂.val then (p₁, c₁) :: addTLTerms xs ((p₂, c₂) :: ys)
      else if listNatLt p₂.val p₁.val then (p₂, c₂) :: addTLTerms ((p₁, c₁) :: xs) ys
      else
        let s := add c₁ c₂
        if s = zero then addTLTerms xs ys else (p₁, s) :: addTLTerms xs ys := rfl

/-- Scale a sparse `TL` term list by `c : LaurentInt`. -/
@[expose] def scaleTLTerms {n : Nat} (c : LaurentInt) :
    List (Pairing n × LaurentInt) → List (Pairing n × LaurentInt)
  | [] => []
  | (p, v) :: rest =>
      let w := mul c v
      if w = zero then scaleTLTerms c rest else (p, w) :: scaleTLTerms c rest

/-- Coefficient lookup of a pairing `q` in a sparse `TL` term list. -/
@[expose] def coeffTLTerms {n : Nat} (q : Pairing n) :
    List (Pairing n × LaurentInt) → LaurentInt
  | [] => zero
  | (p, c) :: rest => if p = q then c else coeffTLTerms q rest

/-- Predicate stating `k` precedes the head pairing of a sparse `TL` list. -/
private def tlHeadLt {n : Nat} (k : Pairing n) : List (Pairing n × LaurentInt) → Prop
  | [] => True
  | (p, _) :: _ => listNatLt k.val p.val = true

private theorem coeffTLTerms_cons {n : Nat} (q p : Pairing n) (c : LaurentInt)
    (xs : List (Pairing n × LaurentInt)) :
    coeffTLTerms q ((p, c) :: xs) = if p = q then c else coeffTLTerms q xs := rfl

private theorem coeffTLTerms_lt {n : Nat} {q : Pairing n} :
    ∀ {xs : List (Pairing n × LaurentInt)}, TLCanonical xs → tlHeadLt q xs →
      coeffTLTerms q xs = zero
  | [], _, _ => rfl
  | [(p, _)], _, hLt => by
      rw [coeffTLTerms_cons]
      have hNe : p ≠ q := fun h => by
        subst h; change listNatLt p.val p.val = true at hLt; rw [listNatLt_irrefl] at hLt; cases hLt
      rw [ite_eq_right hNe]; rfl
  | (p₁, _) :: (p₂, c₂) :: rest, hCan, hLt => by
      rw [coeffTLTerms_cons]
      have hNe : p₁ ≠ q := fun h => by
        subst h; change listNatLt p₁.val p₁.val = true at hLt; rw [listNatLt_irrefl] at hLt; cases hLt
      rw [ite_eq_right hNe]
      exact coeffTLTerms_lt hCan.2.2 (listNatLt_trans hLt hCan.2.1)

private theorem tlCanonical_cons {n : Nat} {p : Pairing n} {c : LaurentInt}
    {xs : List (Pairing n × LaurentInt)} (hc : c ≠ zero) (hCan : TLCanonical xs)
    (hLt : tlHeadLt p xs) :
    TLCanonical ((p, c) :: xs) := by
  cases xs with
  | nil => exact hc
  | cons hd tl => exact ⟨hc, hLt, hCan⟩

private theorem addTLTerms_head_lt {n : Nat} {k : Pairing n}
    {xs ys : List (Pairing n × LaurentInt)}
    (hx : tlHeadLt k xs) (hy : tlHeadLt k ys) (hCx : TLCanonical xs) (hCy : TLCanonical ys) :
    tlHeadLt k (addTLTerms xs ys) := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons hd₁ xs ihX =>
      rcases hd₁ with ⟨p₁, c₁⟩
      induction ys with
      | nil => exact hx
      | cons hd₂ ys ihY =>
          rcases hd₂ with ⟨p₂, c₂⟩
          rw [addTLTerms_cons_cons]
          by_cases h1 : listNatLt p₁.val p₂.val = true
          · rw [ite_eq_left h1]; exact hx
          · rw [ite_eq_right h1]
            by_cases h2 : listNatLt p₂.val p₁.val = true
            · rw [ite_eq_left h2]; exact hy
            · rw [ite_eq_right h2]
              by_cases hZ : add c₁ c₂ = zero
              · rw [ite_eq_left hZ]
                have hx' : tlHeadLt k xs := by
                  cases xs with
                  | nil => trivial
                  | cons _ _ => exact listNatLt_trans hx hCx.2.1
                have hy' : tlHeadLt k ys := by
                  cases ys with
                  | nil => trivial
                  | cons _ _ => exact listNatLt_trans hy hCy.2.1
                exact ihX hx' hy' (tlCanonical_tail hCx) (tlCanonical_tail hCy)
              · rw [ite_eq_right hZ]; exact hx

/-- Addition of canonical `Pairing n × LaurentInt` lists preserves canonicality. -/
theorem addTLTerms_canonical {n : Nat} {xs ys : List (Pairing n × LaurentInt)}
    (hCx : TLCanonical xs) (hCy : TLCanonical ys) : TLCanonical (addTLTerms xs ys) := by
  induction xs generalizing ys with
  | nil => exact hCy
  | cons hd₁ xs ihX =>
      rcases hd₁ with ⟨p₁, c₁⟩
      have hc1 : c₁ ≠ zero := by cases xs with | nil => exact hCx | cons _ _ => exact hCx.1
      induction ys with
      | nil => exact hCx
      | cons hd₂ ys ihY =>
          rcases hd₂ with ⟨p₂, c₂⟩
          have hc2 : c₂ ≠ zero := by cases ys with | nil => exact hCy | cons _ _ => exact hCy.1
          rw [addTLTerms_cons_cons]
          by_cases h1 : listNatLt p₁.val p₂.val = true
          · rw [ite_eq_left h1]
            have hTail := ihX (tlCanonical_tail hCx) hCy
            have hx' : tlHeadLt p₁ xs := by
              cases xs with | nil => trivial | cons _ _ => exact hCx.2.1
            exact tlCanonical_cons hc1 hTail (addTLTerms_head_lt hx' h1 (tlCanonical_tail hCx) hCy)
          · rw [ite_eq_right h1]
            by_cases h2 : listNatLt p₂.val p₁.val = true
            · rw [ite_eq_left h2]
              have hTail := ihY (tlCanonical_tail hCy)
              have hy' : tlHeadLt p₂ ys := by
                cases ys with | nil => trivial | cons _ _ => exact hCy.2.1
              exact tlCanonical_cons hc2 hTail (addTLTerms_head_lt h2 hy' hCx (tlCanonical_tail hCy))
            · rw [ite_eq_right h2]
              have hEq : p₁ = p₂ := by
                rcases listNatLt_trichotomy p₁.val p₂.val with ha | hb | hc
                · exact False.elim (h1 ha)
                · exact Pairing.eq_of_val_eq hb
                · exact False.elim (h2 hc)
              subst hEq
              have hTail := ihX (tlCanonical_tail hCx) (tlCanonical_tail hCy)
              by_cases hZ : add c₁ c₂ = zero
              · rw [ite_eq_left hZ]; exact hTail
              · rw [ite_eq_right hZ]
                have hx' : tlHeadLt p₁ xs := by
                  cases xs with | nil => trivial | cons _ _ => exact hCx.2.1
                have hy' : tlHeadLt p₁ ys := by
                  cases ys with | nil => trivial | cons _ _ => exact hCy.2.1
                exact tlCanonical_cons hZ hTail
                  (addTLTerms_head_lt hx' hy' (tlCanonical_tail hCx) (tlCanonical_tail hCy))

private theorem coeffTLTerms_add {n : Nat} (q : Pairing n)
    {xs ys : List (Pairing n × LaurentInt)}
    (hCx : TLCanonical xs) (hCy : TLCanonical ys) :
    coeffTLTerms q (addTLTerms xs ys) = add (coeffTLTerms q xs) (coeffTLTerms q ys) := by
  induction xs generalizing ys with
  | nil => rw [addTLTerms_nil_left]; change coeffTLTerms q ys = add zero (coeffTLTerms q ys); rw [zero_add]
  | cons hd₁ xs ihX =>
      rcases hd₁ with ⟨p₁, c₁⟩
      induction ys with
      | nil => rw [addTLTerms_nil_right]; change _ = add _ zero; rw [add_zero]
      | cons hd₂ ys ihY =>
          rcases hd₂ with ⟨p₂, c₂⟩
          rw [addTLTerms_cons_cons]
          by_cases h1 : listNatLt p₁.val p₂.val = true
          · rw [ite_eq_left h1, coeffTLTerms_cons, coeffTLTerms_cons]
            by_cases hq1 : p₁ = q
            · subst hq1; rw [ite_eq_left rfl, ite_eq_left rfl, coeffTLTerms_lt hCy h1, add_zero]
            · rw [ite_eq_right hq1, ite_eq_right hq1]
              exact ihX (tlCanonical_tail hCx) hCy
          · rw [ite_eq_right h1]
            by_cases h2 : listNatLt p₂.val p₁.val = true
            · rw [ite_eq_left h2]
              by_cases hq2 : p₂ = q
              · subst hq2
                rw [coeffTLTerms_cons, ite_eq_left rfl, coeffTLTerms_lt hCx h2, zero_add,
                    coeffTLTerms_cons, ite_eq_left rfl]
              · rw [coeffTLTerms_cons, ite_eq_right hq2,
                    coeffTLTerms_cons q p₂ c₂ ys, ite_eq_right hq2]
                exact ihY (tlCanonical_tail hCy)
            · rw [ite_eq_right h2]
              have hEq : p₁ = p₂ := by
                rcases listNatLt_trichotomy p₁.val p₂.val with ha | hb | hc
                · exact False.elim (h1 ha)
                · exact Pairing.eq_of_val_eq hb
                · exact False.elim (h2 hc)
              subst hEq
              by_cases hZ : add c₁ c₂ = zero
              · rw [ite_eq_left hZ, coeffTLTerms_cons, coeffTLTerms_cons]
                by_cases hq1 : p₁ = q
                · subst hq1
                  rw [ite_eq_left rfl, ite_eq_left rfl, hZ]
                  have hx' : tlHeadLt p₁ xs := by
                    cases xs with | nil => trivial | cons _ _ => exact hCx.2.1
                  have hy' : tlHeadLt p₁ ys := by
                    cases ys with | nil => trivial | cons _ _ => exact hCy.2.1
                  rw [ihX (tlCanonical_tail hCx) (tlCanonical_tail hCy),
                      coeffTLTerms_lt (tlCanonical_tail hCx) hx',
                      coeffTLTerms_lt (tlCanonical_tail hCy) hy', add_zero]
                · rw [ite_eq_right hq1, ite_eq_right hq1]
                  exact ihX (tlCanonical_tail hCx) (tlCanonical_tail hCy)
              · rw [ite_eq_right hZ, coeffTLTerms_cons, coeffTLTerms_cons, coeffTLTerms_cons]
                by_cases hq1 : p₁ = q
                · subst hq1; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
                · rw [ite_eq_right hq1, ite_eq_right hq1, ite_eq_right hq1]
                  exact ihX (tlCanonical_tail hCx) (tlCanonical_tail hCy)

private theorem scaleTLTerms_head_lt {n : Nat} {k : Pairing n} (c : LaurentInt) :
    ∀ {xs : List (Pairing n × LaurentInt)},
      tlHeadLt k xs →
      TLCanonical xs →
      tlHeadLt k (scaleTLTerms c xs)
  | [], _, _ => trivial
  | (_, v) :: xs, hx, hCx => by
      unfold scaleTLTerms
      by_cases hZ : mul c v = zero
      · rw [ite_eq_left hZ]
        have hx' : tlHeadLt k xs := by
          cases xs with | nil => trivial | cons _ _ => exact listNatLt_trans hx hCx.2.1
        exact scaleTLTerms_head_lt c hx' (tlCanonical_tail hCx)
      · rw [ite_eq_right hZ]; exact hx

/-- Scalar multiplication of a canonical `Pairing n × LaurentInt` list preserves canonicality. -/
theorem scaleTLTerms_canonical {n : Nat} (c : LaurentInt) :
    ∀ {xs : List (Pairing n × LaurentInt)}, TLCanonical xs → TLCanonical (scaleTLTerms c xs)
  | [], _ => trivial
  | (p, v) :: xs, hCx => by
      unfold scaleTLTerms
      have hTail := scaleTLTerms_canonical c (tlCanonical_tail hCx)
      by_cases hZ : mul c v = zero
      · rw [ite_eq_left hZ]; exact hTail
      · rw [ite_eq_right hZ]
        have hx' : tlHeadLt p xs := by
          cases xs with | nil => trivial | cons _ _ => exact hCx.2.1
        exact tlCanonical_cons hZ hTail (scaleTLTerms_head_lt c hx' (tlCanonical_tail hCx))

private theorem coeffTLTerms_scale {n : Nat} (c : LaurentInt) (q : Pairing n) :
    ∀ {xs : List (Pairing n × LaurentInt)}, TLCanonical xs →
      coeffTLTerms q (scaleTLTerms c xs) = mul c (coeffTLTerms q xs)
  | [], _ => by unfold scaleTLTerms coeffTLTerms; rw [mul_zero]
  | (p, v) :: xs, hCx => by
      unfold scaleTLTerms
      by_cases hZ : mul c v = zero
      · rw [ite_eq_left hZ, coeffTLTerms_cons]
        by_cases hq : p = q
        · subst hq
          rw [ite_eq_left rfl, hZ]
          have hx' : tlHeadLt p xs := by
            cases xs with | nil => trivial | cons _ _ => exact hCx.2.1
          rw [coeffTLTerms_scale c p (tlCanonical_tail hCx),
              coeffTLTerms_lt (tlCanonical_tail hCx) hx', mul_zero]
        · rw [ite_eq_right hq]
          exact coeffTLTerms_scale c q (tlCanonical_tail hCx)
      · rw [ite_eq_right hZ, coeffTLTerms_cons, coeffTLTerms_cons]
        by_cases hq : p = q
        · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hq, ite_eq_right hq]
          exact coeffTLTerms_scale c q (tlCanonical_tail hCx)

private theorem tlTerms_ext {n : Nat} :
    ∀ {xs ys : List (Pairing n × LaurentInt)}, TLCanonical xs → TLCanonical ys →
      (∀ q : Pairing n, coeffTLTerms q xs = coeffTLTerms q ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], (p, c) :: ys, _, hCy, hEq => by
      have hc : c ≠ zero := by cases ys with | nil => exact hCy | cons _ _ => exact hCy.1
      have h := hEq p
      rw [coeffTLTerms_cons, ite_eq_left rfl] at h
      exact False.elim (hc h.symm)
  | (p, c) :: xs, [], hCx, _, hEq => by
      have hc : c ≠ zero := by cases xs with | nil => exact hCx | cons _ _ => exact hCx.1
      have h := hEq p
      rw [coeffTLTerms_cons, ite_eq_left rfl] at h
      exact False.elim (hc h)
  | (p₁, c₁) :: xs, (p₂, c₂) :: ys, hCx, hCy, hEq => by
      have hc1 : c₁ ≠ zero := by cases xs with | nil => exact hCx | cons _ _ => exact hCx.1
      have hc2 : c₂ ≠ zero := by cases ys with | nil => exact hCy | cons _ _ => exact hCy.1
      rcases listNatLt_trichotomy p₁.val p₂.val with h1 | h2 | h3
      · have h := hEq p₁
        rw [coeffTLTerms_cons, ite_eq_left rfl, coeffTLTerms_lt hCy h1] at h
        exact False.elim (hc1 h)
      · have hP : p₁ = p₂ := Pairing.eq_of_val_eq h2
        subst hP
        have hC : c₁ = c₂ := by
          have h := hEq p₁
          rw [coeffTLTerms_cons, coeffTLTerms_cons, ite_eq_left rfl, ite_eq_left rfl] at h; exact h
        subst hC
        have hTail : xs = ys := tlTerms_ext (tlCanonical_tail hCx) (tlCanonical_tail hCy) (fun q => by
          by_cases hq : p₁ = q
          · subst hq
            have hx' : tlHeadLt p₁ xs := by
              cases xs with | nil => trivial | cons _ _ => exact hCx.2.1
            have hy' : tlHeadLt p₁ ys := by
              cases ys with | nil => trivial | cons _ _ => exact hCy.2.1
            rw [coeffTLTerms_lt (tlCanonical_tail hCx) hx', coeffTLTerms_lt (tlCanonical_tail hCy) hy']
          · have h := hEq q
            rw [coeffTLTerms_cons, coeffTLTerms_cons, ite_eq_right hq, ite_eq_right hq] at h; exact h)
        rw [hTail]
      · have h := hEq p₂
        have hX := coeffTLTerms_lt hCx h3
        rw [hX, coeffTLTerms_cons, ite_eq_left rfl] at h
        exact False.elim (hc2 h.symm)

set_option genInjectivity false in
/-- Canonical element of the Temperley–Lieb / Brauer pairing module on `n` strands over `LaurentInt`. -/
structure TLElem (n : Nat) where
  /-- Strictly sorted nonzero `(Pairing n, LaurentInt)` pairs. -/
  terms : List (Pairing n × LaurentInt)
  /-- Canonical sortedness and non-zero invariant. -/
  canonical : TLCanonical terms

namespace TLElem

/-- Zero element of `TLElem n`. -/
@[expose] def zero {n : Nat} : TLElem n := ⟨[], trivial⟩

/-- Single basis term `c · p` (normalized to `zero` if `c = 0`). -/
@[expose] def single {n : Nat} (p : Pairing n) (c : LaurentInt) : TLElem n :=
  if h : c = Integer.zero then zero else ⟨[(p, c)], h⟩

/-- Identity basis element `1 · idPairing n`. -/
@[expose] def id (n : Nat) : TLElem n := single (Pairing.idPairing n) one

/-- Addition in `TLElem n`. -/
@[expose] def add {n : Nat} (x y : TLElem n) : TLElem n :=
  ⟨addTLTerms x.terms y.terms, addTLTerms_canonical x.canonical y.canonical⟩

/-- Scalar multiplication by `c : LaurentInt` in `TLElem n`. -/
@[expose] def scale {n : Nat} (c : LaurentInt) (x : TLElem n) : TLElem n :=
  ⟨scaleTLTerms c x.terms, scaleTLTerms_canonical c x.canonical⟩

/-- Coefficient of basis pairing `q` in `x : TLElem n`. -/
@[expose] def coeff {n : Nat} (x : TLElem n) (q : Pairing n) : LaurentInt :=
  coeffTLTerms q x.terms

/-- Extensionality for `TLElem n`. -/
theorem ext {n : Nat} {x y : TLElem n} (h : ∀ q, x.coeff q = y.coeff q) : x = y := by
  cases x with
  | mk tx hx =>
      cases y with
      | mk ty hy =>
          have hT : tx = ty := tlTerms_ext hx hy h
          subst hT; rfl

/-- Coefficient of `TLElem.zero` is zero at every pairing. -/
theorem coeff_zero {n : Nat} (q : Pairing n) : (zero (n := n)).coeff q = Integer.zero := rfl

/-- Coefficients add under `TLElem.add`. -/
theorem coeff_add {n : Nat} (x y : TLElem n) (q : Pairing n) :
    (add x y).coeff q = Integer.add (x.coeff q) (y.coeff q) :=
  coeffTLTerms_add q x.canonical y.canonical

/-- Coefficients scale under `TLElem.scale`. -/
theorem coeff_scale {n : Nat} (c : LaurentInt) (x : TLElem n) (q : Pairing n) :
    (scale c x).coeff q = Integer.mul c (x.coeff q) :=
  coeffTLTerms_scale c q x.canonical

/-- Coefficient of a single basis term `single p c` at `q`. -/
theorem coeff_single {n : Nat} (p q : Pairing n) (c : LaurentInt) :
    (single p c).coeff q = if p = q then c else Integer.zero := by
  unfold single
  by_cases hc : c = Integer.zero
  · rw [dite_eq_left hc, coeff_zero]
    by_cases hpq : p = q
    · rw [ite_eq_left hpq, hc]
    · rw [ite_eq_right hpq]
  · rw [dite_eq_right hc]
    unfold coeff
    rw [coeffTLTerms_cons]
    by_cases hpq : p = q
    · rw [ite_eq_left hpq, ite_eq_left hpq]
    · rw [ite_eq_right hpq, ite_eq_right hpq]; rfl

/-- Addition in `TLElem n` is commutative. -/
theorem add_comm {n : Nat} (x y : TLElem n) : add x y = add y x :=
  ext (fun q => by rw [coeff_add, coeff_add, Integer.add_comm])

/-- Addition in `TLElem n` is associative. -/
theorem add_assoc {n : Nat} (x y z : TLElem n) : add (add x y) z = add x (add y z) :=
  ext (fun q => by rw [coeff_add, coeff_add, coeff_add, coeff_add, Integer.add_assoc])

/-- `zero` is a left additive identity in `TLElem n`. -/
theorem zero_add {n : Nat} (x : TLElem n) : add zero x = x :=
  ext (fun q => by rw [coeff_add, coeff_zero, Integer.zero_add])

/-- `zero` is a right additive identity in `TLElem n`. -/
theorem add_zero {n : Nat} (x : TLElem n) : add x zero = x :=
  ext (fun q => by rw [coeff_add, coeff_zero, Integer.add_zero])

/-- Scaling by `0` annihilates any `TLElem n`. -/
theorem scale_zero {n : Nat} (x : TLElem n) : scale Integer.zero x = zero :=
  ext (fun q => by rw [coeff_scale, coeff_zero, Integer.zero_mul])

/-- Scaling `zero` yields `zero`. -/
theorem scale_zero_right {n : Nat} (c : LaurentInt) : scale c (zero (n := n)) = zero :=
  ext (fun q => by rw [coeff_scale, coeff_zero, mul_zero])

/-- Scaling by `1` fixes any `TLElem n`. -/
theorem scale_one {n : Nat} (x : TLElem n) : scale one x = x :=
  ext (fun q => by rw [coeff_scale, one_mul])

/-- Scalar multiplication distributes over `TLElem.add`. -/
theorem scale_add {n : Nat} (c : LaurentInt) (x y : TLElem n) :
    scale c (add x y) = add (scale c x) (scale c y) :=
  ext (fun q => by rw [coeff_scale, coeff_add, coeff_add, coeff_scale, coeff_scale, mul_add])

/-- Scalar addition distributes over `TLElem.scale`. -/
theorem add_scale {n : Nat} (c₁ c₂ : LaurentInt) (x : TLElem n) :
    scale (Integer.add c₁ c₂) x = add (scale c₁ x) (scale c₂ x) :=
  ext (fun q => by rw [coeff_scale, coeff_add, coeff_scale, coeff_scale, add_mul])

/-- Scalar multiplication in `TLElem n` is associative. -/
theorem scale_scale {n : Nat} (c₁ c₂ : LaurentInt) (x : TLElem n) :
    scale c₁ (scale c₂ x) = scale (mul c₁ c₂) x :=
  ext (fun q => by rw [coeff_scale, coeff_scale, coeff_scale, mul_assoc])

/-- Scaling a single basis term multiplies its coefficient. -/
theorem scale_single {n : Nat} (c₁ c₂ : LaurentInt) (p : Pairing n) :
    scale c₁ (single p c₂) = single p (mul c₁ c₂) :=
  ext (fun q => by
    rw [coeff_scale, coeff_single, coeff_single]
    by_cases h : p = q
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero])

/-- Adding two single terms at the same pairing adds their coefficients. -/
theorem add_single {n : Nat} (p : Pairing n) (c₁ c₂ : LaurentInt) :
    add (single p c₁) (single p c₂) = single p (Integer.add c₁ c₂) :=
  ext (fun q => by
    rw [coeff_add, coeff_single, coeff_single, coeff_single]
    by_cases h : p = q
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, Integer.add_zero])

/-- Linear extension of a basis map `f : Pairing n → TLElem m` over a sparse list. -/
@[expose] def linExtTerms {n m : Nat} (f : Pairing n → TLElem m) :
    List (Pairing n × LaurentInt) → TLElem m
  | [] => zero
  | (p, c) :: rest => add (scale c (f p)) (linExtTerms f rest)

/-- Linear extension of a basis map `f : Pairing n → TLElem m` to `TLElem n → TLElem m`. -/
@[expose] def linExt {n m : Nat} (f : Pairing n → TLElem m) (x : TLElem n) : TLElem m :=
  linExtTerms f x.terms

/-- `linExt f` maps `zero` to `zero`. -/
theorem linExt_zero {n m : Nat} (f : Pairing n → TLElem m) : linExt f zero = zero := rfl

/-- `linExt f` on a single basis term scales `f p` by `c`. -/
theorem linExt_single {n m : Nat} (f : Pairing n → TLElem m) (p : Pairing n) (c : LaurentInt) :
    linExt f (single p c) = scale c (f p) := by
  unfold linExt single
  by_cases hc : c = Integer.zero
  · rw [dite_eq_left hc, hc, scale_zero]; rfl
  · rw [dite_eq_right hc]; unfold linExtTerms; exact add_zero _

private theorem linExtTerms_cons {n m : Nat} (f : Pairing n → TLElem m) (p : Pairing n) (c : LaurentInt)
    (rest : List (Pairing n × LaurentInt)) :
    linExtTerms f ((p, c) :: rest) = add (scale c (f p)) (linExtTerms f rest) := rfl

private theorem linExtTerms_add {n m : Nat} (f : Pairing n → TLElem m)
    {xs ys : List (Pairing n × LaurentInt)} :
    linExtTerms f (addTLTerms xs ys) = add (linExtTerms f xs) (linExtTerms f ys) := by
  induction xs generalizing ys with
  | nil => rw [addTLTerms_nil_left]; change _ = add zero _; rw [zero_add]
  | cons hd₁ xs ihX =>
      rcases hd₁ with ⟨p₁, c₁⟩
      induction ys with
      | nil => rw [addTLTerms_nil_right]; change _ = add _ zero; rw [add_zero]
      | cons hd₂ ys ihY =>
          rcases hd₂ with ⟨p₂, c₂⟩
          rw [addTLTerms_cons_cons]
          by_cases h1 : listNatLt p₁.val p₂.val = true
          · rw [ite_eq_left h1, linExtTerms_cons, linExtTerms_cons, ihX, add_assoc]
          · rw [ite_eq_right h1]
            by_cases h2 : listNatLt p₂.val p₁.val = true
            · rw [ite_eq_left h2, linExtTerms_cons, linExtTerms_cons f p₂,
                  ihY, ← add_assoc, add_comm (scale c₂ (f p₂)), add_assoc]
            · rw [ite_eq_right h2]
              have hEq : p₁ = p₂ := by
                rcases listNatLt_trichotomy p₁.val p₂.val with ha | hb | hc
                · exact False.elim (h1 ha)
                · exact Pairing.eq_of_val_eq hb
                · exact False.elim (h2 hc)
              subst hEq
              by_cases hZ : Integer.add c₁ c₂ = Integer.zero
              · rw [ite_eq_left hZ, ihX, linExtTerms_cons, linExtTerms_cons]
                have hCanc : add (scale c₁ (f p₁)) (scale c₂ (f p₁)) = zero := by
                  rw [← add_scale, hZ, scale_zero]
                have hReord :
                    add (add (scale c₁ (f p₁)) (linExtTerms f xs))
                        (add (scale c₂ (f p₁)) (linExtTerms f ys)) =
                    add (add (scale c₁ (f p₁)) (scale c₂ (f p₁)))
                        (add (linExtTerms f xs) (linExtTerms f ys)) := by
                  rw [add_assoc, ← add_assoc (linExtTerms f xs), add_comm (linExtTerms f xs),
                      add_assoc (scale c₂ (f p₁)), ← add_assoc]
                rw [hReord, hCanc, zero_add]
              · rw [ite_eq_right hZ, linExtTerms_cons, linExtTerms_cons, linExtTerms_cons,
                    ihX, add_scale]
                rw [add_assoc, ← add_assoc (scale c₂ (f p₁)),
                    add_comm (scale c₂ (f p₁)) (linExtTerms f xs),
                    add_assoc (linExtTerms f xs), ← add_assoc, add_assoc,
                    ← add_assoc (linExtTerms f xs),
                    add_comm (linExtTerms f xs) (scale c₂ (f p₁)),
                    add_assoc (scale c₂ (f p₁)), ← add_assoc]

/-- `linExt f` is additive. -/
theorem linExt_add {n m : Nat} (f : Pairing n → TLElem m) (x y : TLElem n) :
    linExt f (add x y) = add (linExt f x) (linExt f y) :=
  linExtTerms_add f

private theorem linExtTerms_scale {n m : Nat} (f : Pairing n → TLElem m) (c : LaurentInt) :
    ∀ xs : List (Pairing n × LaurentInt),
      linExtTerms f (scaleTLTerms c xs) = scale c (linExtTerms f xs)
  | [] => by unfold scaleTLTerms linExtTerms; rw [scale_zero_right]
  | (p, v) :: rest => by
      unfold scaleTLTerms
      by_cases hZ : mul c v = Integer.zero
      · rw [ite_eq_left hZ, linExtTerms_scale f c rest, linExtTerms_cons,
            scale_add, scale_scale, hZ, scale_zero, zero_add]
      · rw [ite_eq_right hZ, linExtTerms_cons, linExtTerms_cons,
            linExtTerms_scale f c rest, scale_add, scale_scale]

/-- `linExt f` is homogeneous under scalar multiplication. -/
theorem linExt_scale {n m : Nat} (f : Pairing n → TLElem m) (c : LaurentInt) (x : TLElem n) :
    linExt f (scale c x) = scale c (linExt f x) :=
  linExtTerms_scale f c x.terms

private theorem linExtTerms_comp {n m k : Nat} (g : Pairing m → TLElem k) (f : Pairing n → TLElem m) :
    ∀ xs : List (Pairing n × LaurentInt),
      linExt g (linExtTerms f xs) = linExtTerms (fun p => linExt g (f p)) xs
  | [] => rfl
  | (p, c) :: rest => by
      unfold linExtTerms
      rw [linExt_add, linExt_scale, linExtTerms_comp g f rest]

/-- Composition law for linear extensions `linExt g ∘ linExt f`. -/
theorem linExt_comp {n m k : Nat} (g : Pairing m → TLElem k) (f : Pairing n → TLElem m) (x : TLElem n) :
    linExt g (linExt f x) = linExt (fun p => linExt g (f p)) x :=
  linExtTerms_comp g f x.terms

/-- Pointwise equal basis maps induce equal linear extensions. -/
theorem linExt_congr {n m : Nat} {f g : Pairing n → TLElem m} (h : ∀ p, f p = g p) (x : TLElem n) :
    linExt f x = linExt g x := by
  unfold linExt
  induction x.terms with
  | nil => rfl
  | cons hd tl ih =>
      unfold linExtTerms; rw [h hd.1, ih]

/-- Variable inversion `A ↦ A⁻¹` on sparse `TL` term lists. -/
@[expose] def invertTL {n : Nat} : List (Pairing n × LaurentInt) → TLElem n
  | [] => zero
  | (p, c) :: rest => add (single p (invertVar c)) (invertTL rest)

/-- Invert `A ↦ A⁻¹` in all coefficients of `x : TLElem n`. -/
@[expose] def conjVar {n : Nat} (x : TLElem n) : TLElem n := invertTL x.terms

private theorem invertTL_cons {n : Nat} (p : Pairing n) (c : LaurentInt)
    (rest : List (Pairing n × LaurentInt)) :
    invertTL ((p, c) :: rest) = add (single p (invertVar c)) (invertTL rest) := rfl

/-- `conjVar` maps `zero` to `zero`. -/
theorem conjVar_zero {n : Nat} : conjVar (zero (n := n)) = zero := rfl

/-- `conjVar` on a single basis term inverts its scalar coefficient. -/
theorem conjVar_single {n : Nat} (p : Pairing n) (c : LaurentInt) :
    conjVar (single p c) = single p (invertVar c) := by
  unfold conjVar
  by_cases hc : c = Integer.zero
  · have hS : single p c = zero := by unfold single; rw [dite_eq_left hc]
    have hI : single p (invertVar c) = zero := by unfold single; rw [hc, invertVar_zero, dite_eq_left rfl]
    rw [hS, hI]; rfl
  · have hT : (single p c).terms = [(p, c)] := by unfold single; rw [dite_eq_right hc]
    rw [hT, invertTL_cons]
    exact add_zero _

private theorem invertTL_add {n : Nat} {xs ys : List (Pairing n × LaurentInt)} :
    invertTL (addTLTerms xs ys) = add (invertTL xs) (invertTL ys) := by
  induction xs generalizing ys with
  | nil => rw [addTLTerms_nil_left]; change _ = add zero _; rw [zero_add]
  | cons hd₁ xs ihX =>
      rcases hd₁ with ⟨p₁, c₁⟩
      induction ys with
      | nil => rw [addTLTerms_nil_right]; change _ = add _ zero; rw [add_zero]
      | cons hd₂ ys ihY =>
          rcases hd₂ with ⟨p₂, c₂⟩
          rw [addTLTerms_cons_cons]
          by_cases h1 : listNatLt p₁.val p₂.val = true
          · rw [ite_eq_left h1, invertTL_cons, invertTL_cons, ihX, add_assoc]
          · rw [ite_eq_right h1]
            by_cases h2 : listNatLt p₂.val p₁.val = true
            · rw [ite_eq_left h2, invertTL_cons, invertTL_cons p₂,
                  ihY, ← add_assoc, add_comm (single p₂ (invertVar c₂)), add_assoc]
            · rw [ite_eq_right h2]
              have hEq : p₁ = p₂ := by
                rcases listNatLt_trichotomy p₁.val p₂.val with ha | hb | hc
                · exact False.elim (h1 ha)
                · exact Pairing.eq_of_val_eq hb
                · exact False.elim (h2 hc)
              subst hEq
              by_cases hZ : Integer.add c₁ c₂ = Integer.zero
              · rw [ite_eq_left hZ, ihX, invertTL_cons, invertTL_cons]
                have hCanc : add (single p₁ (invertVar c₁)) (single p₁ (invertVar c₂)) = zero := by
                  rw [add_single, ← invertVar_add, hZ, invertVar_zero]
                  unfold single; rw [dite_eq_left rfl]
                have hReord :
                    add (add (single p₁ (invertVar c₁)) (invertTL xs))
                        (add (single p₁ (invertVar c₂)) (invertTL ys)) =
                    add (add (single p₁ (invertVar c₁)) (single p₁ (invertVar c₂)))
                        (add (invertTL xs) (invertTL ys)) := by
                  rw [add_assoc, ← add_assoc (invertTL xs), add_comm (invertTL xs),
                      add_assoc (single p₁ (invertVar c₂)), ← add_assoc]
                rw [hReord, hCanc, zero_add]
              · rw [ite_eq_right hZ, invertTL_cons, invertTL_cons, invertTL_cons,
                    ihX, invertVar_add, ← add_single]
                rw [add_assoc, ← add_assoc (single p₁ (invertVar c₂)),
                    add_comm (single p₁ (invertVar c₂)) (invertTL xs),
                    add_assoc (invertTL xs), ← add_assoc, add_assoc,
                    ← add_assoc (invertTL xs),
                    add_comm (invertTL xs) (single p₁ (invertVar c₂)),
                    add_assoc (single p₁ (invertVar c₂)), ← add_assoc]

/-- `conjVar` is additive. -/
theorem conjVar_add {n : Nat} (x y : TLElem n) : conjVar (add x y) = add (conjVar x) (conjVar y) :=
  invertTL_add

private theorem invertTL_scale {n : Nat} (c : LaurentInt) :
    ∀ xs : List (Pairing n × LaurentInt),
      invertTL (scaleTLTerms c xs) = scale (invertVar c) (invertTL xs)
  | [] => by unfold scaleTLTerms invertTL; rw [scale_zero_right]
  | (p, v) :: rest => by
      unfold scaleTLTerms
      by_cases hZ : mul c v = Integer.zero
      · rw [ite_eq_left hZ, invertTL_scale c rest, invertTL_cons,
            scale_add, scale_single, ← invertVar_mul, hZ, invertVar_zero]
        have h0 : single p Integer.zero = zero := by unfold single; rw [dite_eq_left rfl]
        rw [h0, zero_add]
      · rw [ite_eq_right hZ, invertTL_cons, invertTL_cons,
            invertTL_scale c rest, scale_add, scale_single, invertVar_mul]

/-- `conjVar` is semilinear with respect to `invertVar`. -/
theorem conjVar_scale {n : Nat} (c : LaurentInt) (x : TLElem n) :
    conjVar (scale c x) = scale (invertVar c) (conjVar x) :=
  invertTL_scale c x.terms

/-- Markov trace on `TLElem n`, summing `c · d^{loopCount p - 1}` over all terms. -/
@[expose] def traceTerms {n : Nat} : List (Pairing n × LaurentInt) → LaurentInt
  | [] => Integer.zero
  | (p, c) :: rest => Integer.add (mul c p.tracePoly) (traceTerms rest)

/-- Markov trace `tr : TLElem n → LaurentInt`. -/
@[expose] def trace {n : Nat} (x : TLElem n) : LaurentInt := traceTerms x.terms

/-- Markov trace of `zero` is `0`. -/
theorem trace_zero {n : Nat} : trace (zero (n := n)) = Integer.zero := rfl

private theorem traceTerms_cons {n : Nat} (p : Pairing n) (c : LaurentInt)
    (rest : List (Pairing n × LaurentInt)) :
    traceTerms ((p, c) :: rest) = Integer.add (mul c p.tracePoly) (traceTerms rest) := rfl

/-- Markov trace of a single basis term `single p c`. -/
theorem trace_single {n : Nat} (p : Pairing n) (c : LaurentInt) :
    trace (single p c) = mul c p.tracePoly := by
  unfold trace single
  by_cases hc : c = Integer.zero
  · rw [dite_eq_left hc, hc, zero_mul]; rfl
  · rw [dite_eq_right hc, traceTerms_cons]
    change Integer.add (mul c p.tracePoly) Integer.zero = _
    rw [Integer.add_zero]

private theorem traceTerms_add {n : Nat} {xs ys : List (Pairing n × LaurentInt)} :
    traceTerms (addTLTerms xs ys) = Integer.add (traceTerms xs) (traceTerms ys) := by
  induction xs generalizing ys with
  | nil => rw [addTLTerms_nil_left]; change _ = Integer.add Integer.zero _; rw [Integer.zero_add]
  | cons hd₁ xs ihX =>
      rcases hd₁ with ⟨p₁, c₁⟩
      induction ys with
      | nil => rw [addTLTerms_nil_right]; change _ = Integer.add _ Integer.zero; rw [Integer.add_zero]
      | cons hd₂ ys ihY =>
          rcases hd₂ with ⟨p₂, c₂⟩
          rw [addTLTerms_cons_cons]
          by_cases h1 : listNatLt p₁.val p₂.val = true
          · rw [ite_eq_left h1, traceTerms_cons, traceTerms_cons, ihX, Integer.add_assoc]
          · rw [ite_eq_right h1]
            by_cases h2 : listNatLt p₂.val p₁.val = true
            · rw [ite_eq_left h2, traceTerms_cons, traceTerms_cons p₂, ihY, ← Integer.add_assoc,
                  Integer.add_comm (mul c₂ p₂.tracePoly), Integer.add_assoc]
            · rw [ite_eq_right h2]
              have hEq : p₁ = p₂ := by
                rcases listNatLt_trichotomy p₁.val p₂.val with ha | hb | hc
                · exact False.elim (h1 ha)
                · exact Pairing.eq_of_val_eq hb
                · exact False.elim (h2 hc)
              subst hEq
              by_cases hZ : Integer.add c₁ c₂ = Integer.zero
              · rw [ite_eq_left hZ, ihX, traceTerms_cons, traceTerms_cons]
                have hCanc :
                    Integer.add (mul c₁ p₁.tracePoly) (mul c₂ p₁.tracePoly) = Integer.zero := by
                  rw [← add_mul, hZ, zero_mul]
                refine Integer.ext (fun e => by
                  have hC := congrArg (fun r => Integer.coeff r e) hCanc
                  rw [Integer.coeff_add, Integer.coeff_zero] at hC
                  rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]
                  omega0)
              · rw [ite_eq_right hZ, traceTerms_cons, traceTerms_cons, traceTerms_cons,
                    ihX, add_mul]
                refine Integer.ext (fun e => by
                  rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
                      Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]
                  omega0)

/-- Markov trace is additive. -/
theorem trace_add {n : Nat} (x y : TLElem n) :
    trace (add x y) = Integer.add (trace x) (trace y) :=
  traceTerms_add

private theorem traceTerms_scale {n : Nat} (c : LaurentInt) :
    ∀ xs : List (Pairing n × LaurentInt),
      traceTerms (scaleTLTerms c xs) = mul c (traceTerms xs)
  | [] => by unfold scaleTLTerms traceTerms; rw [mul_zero]
  | (p, v) :: rest => by
      unfold scaleTLTerms
      by_cases hZ : mul c v = Integer.zero
      · rw [ite_eq_left hZ, traceTerms_scale c rest, traceTerms_cons,
            mul_add, ← mul_assoc, hZ, zero_mul, Integer.zero_add]
      · rw [ite_eq_right hZ, traceTerms_cons, traceTerms_cons,
            traceTerms_scale c rest, mul_add, mul_assoc]

/-- Markov trace is homogeneous under scalar multiplication. -/
theorem trace_scale {n : Nat} (c : LaurentInt) (x : TLElem n) :
    trace (scale c x) = mul c (trace x) :=
  traceTerms_scale c x.terms

/-- Basis maps with equal traces induce linear extensions with equal traces. -/
theorem trace_linExt_eq {n m : Nat} {f g : Pairing n → TLElem m}
    (h : ∀ p, trace (f p) = trace (g p)) (x : TLElem n) :
    trace (linExt f x) = trace (linExt g x) := by
  unfold linExt
  induction x.terms with
  | nil => rfl
  | cons hd tl ih =>
      rw [linExtTerms_cons, linExtTerms_cons, trace_add, trace_add, trace_scale, trace_scale, h hd.1, ih]

/-- Scaling law for traces of linear extensions whose basis values scale the trace uniformly. -/
theorem trace_linExt_scale {n m : Nat} (c : LaurentInt) {f : Pairing n → TLElem m}
    (h : ∀ p, trace (f p) = mul c p.tracePoly) (x : TLElem n) :
    trace (linExt f x) = mul c (trace x) := by
  change trace (linExtTerms f x.terms) = mul c (traceTerms x.terms)
  induction x.terms with
  | nil => change trace zero = mul c Integer.zero; rw [trace_zero, mul_zero]
  | cons hd tl ih =>
      rw [linExtTerms_cons, traceTerms_cons, trace_add, trace_scale, h hd.1, ih, mul_add,
          ← mul_assoc, mul_comm hd.2 c, mul_assoc]

/-- Markov trace commutes with variable inversion `A ↦ A⁻¹`. -/
theorem trace_conjVar {n : Nat} (x : TLElem n) :
    trace (conjVar x) = invertVar (trace x) := by
  change trace (invertTL x.terms) = invertVar (traceTerms x.terms)
  induction x.terms with
  | nil => rfl
  | cons hd tl ih =>
      rw [invertTL_cons, traceTerms_cons, trace_add, trace_single, ih, invertVar_add, invertVar_mul]
      have hTrInv : invertVar hd.1.tracePoly = hd.1.tracePoly := by
        unfold Pairing.tracePoly; rw [invertVar_pow, invertVar_kauffmanD]
      rw [hTrInv]

end TLElem

/-! ## Temperley–Lieb operators, Artin braid representation, and Markov invariance -/

/-- Lift a basis pair operator `(Pairing n → Pairing n × Bool)` linearly to `TLElem n → TLElem n`. -/
@[expose] def liftPairOp {n : Nat} (op : Pairing n → Pairing n × Bool) (x : TLElem n) : TLElem n :=
  TLElem.linExt (fun p =>
    let r := op p
    TLElem.single r.1 (if r.2 then kauffmanD else one)) x

/-- Linear top cap operator `e_i : TLElem n → TLElem n`. -/
@[expose] def tlCap {n : Nat} (i : Fin (n - 1)) : TLElem n → TLElem n :=
  liftPairOp (Pairing.capOp i)

/-- Linear bottom cup operator `e_i : TLElem n → TLElem n`. -/
@[expose] def tlCup {n : Nat} (i : Fin (n - 1)) : TLElem n → TLElem n :=
  liftPairOp (Pairing.cupOp i)

/-- Linear strand embedding `TLElem n → TLElem (n + 1)`. -/
@[expose] def tlEmbed {n : Nat} : TLElem n → TLElem (n + 1) :=
  TLElem.linExt (fun p => TLElem.single p.embed one)

/-- Action of a single signed Artin generator `σ_i^{±1}` on the top: `A^{±1}·1 + A^{∓1}·e_i`. -/
@[expose] def tlGen {n : Nat} (g : Generator n) (x : TLElem n) : TLElem n :=
  match g.sign with
  | .positive => TLElem.add (TLElem.scale (varPow 1) x) (TLElem.scale (varPow (-1)) (tlCap g.index x))
  | .negative => TLElem.add (TLElem.scale (varPow (-1)) x) (TLElem.scale (varPow 1) (tlCap g.index x))

/-- Action of a single signed Artin generator `σ_i^{±1}` on the bottom: `A^{±1}·1 + A^{∓1}·cup_i`. -/
@[expose] def tlCupGen {n : Nat} (g : Generator n) (x : TLElem n) : TLElem n :=
  match g.sign with
  | .positive => TLElem.add (TLElem.scale (varPow 1) x) (TLElem.scale (varPow (-1)) (tlCup g.index x))
  | .negative => TLElem.add (TLElem.scale (varPow (-1)) x) (TLElem.scale (varPow 1) (tlCup g.index x))

/-- Left-to-right braid word action on `TLElem n` (each generator applied via `tlGen`). -/
@[expose] def tlWord {n : Nat} : Word n → TLElem n → TLElem n
  | [], x => x
  | g :: rest, x => tlWord rest (tlGen g x)

/-- Temperley–Lieb representation of a braid word `w` starting from `TLElem.id n`. -/
@[expose] def braidTL {n : Nat} (w : Word n) : TLElem n :=
  tlWord w (TLElem.id n)

/-- Fast braid-closure Jones polynomial via the Temperley–Lieb Markov trace:
`braidJones c = (-A³)^{-writhe(c.word)} · tr(braidTL c.word)`. -/
@[expose] def braidJones (c : Closure) : LaurentInt :=
  mul (negA3Pow (-c.word.writhe)) (TLElem.trace (braidTL c.word))

private theorem tlWord_append {n : Nat} (w₁ w₂ : Word n) (x : TLElem n) :
    tlWord (w₁ ++ w₂) x = tlWord w₂ (tlWord w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons g rest ih => exact ih (tlGen g x)

/-- `tlCap i (tlCap i x) = kauffmanD · tlCap i x` (`e_i² = d · e_i`). -/
theorem tlCap_idem {n : Nat} (i : Fin (n - 1)) (x : TLElem n) :
    tlCap i (tlCap i x) = TLElem.scale kauffmanD (tlCap i x) := by
  unfold tlCap liftPairOp
  rw [TLElem.linExt_comp]
  have hS : ∀ (f : Pairing n → TLElem n),
      TLElem.scale kauffmanD (TLElem.linExt f x) =
        TLElem.linExt (fun p => TLElem.scale kauffmanD (f p)) x := by
    intro f; unfold TLElem.linExt
    induction x.terms with
    | nil => exact TLElem.scale_zero_right _
    | cons hd tl ih =>
        rw [TLElem.linExtTerms_cons, TLElem.linExtTerms_cons,
            TLElem.scale_add, ih, TLElem.scale_scale, TLElem.scale_scale, mul_comm kauffmanD hd.2]
  rw [hS]
  refine TLElem.linExt_congr (fun p => ?_) x
  dsimp only
  rw [TLElem.linExt_single]
  have hId := Pairing.pairOp_idem ⟨2 * i.val + 1, by have := i.isLt; omega0⟩
    ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
    (fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 3 at hv; omega0) p
  change TLElem.scale (if (Pairing.capOp i p).2 then kauffmanD else one)
      (TLElem.single (Pairing.capOp i (Pairing.capOp i p).1).1
        (if (Pairing.capOp i (Pairing.capOp i p).1).2 then kauffmanD else one)) = _
  change Pairing.capOp i (Pairing.capOp i p).1 = ((Pairing.capOp i p).1, true) at hId
  rw [hId]; dsimp only
  rw [ite_eq_left rfl, TLElem.scale_single, TLElem.scale_single, mul_comm _ kauffmanD]

/-- Zero-axiom congruence for `Pairing.pairOp` along endpoint equalities. -/
private theorem pairOp_congr {n : Nat} {a a' b b' : Fin (2 * n)}
    (ha : a = a') (hb : b = b') (hab : a ≠ b) (hab' : a' ≠ b') (p : Pairing n) :
    Pairing.pairOp a b hab p = Pairing.pairOp a' b' hab' p := by
  subst ha; subst hb; rfl

/-- `tlCap (lower) ∘ tlCap (upper) ∘ tlCap (lower) = tlCap (lower)` (and symmetrically). -/
theorem tlCap_braid {n : Nat} (i j : Fin (n - 1)) (hAdj : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (x : TLElem n) :
    tlCap i (tlCap j (tlCap i x)) = tlCap i x := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ n1 =>
      cases n1 with
      | zero => exact False.elim (Nat.not_lt_zero i.val i.isLt)
      | succ m =>
          unfold tlCap liftPairOp
          rw [TLElem.linExt_comp, TLElem.linExt_comp]
          refine TLElem.linExt_congr (fun p => ?_) x
          dsimp only
          rw [TLElem.linExt_single, TLElem.linExt_single]
          rcases hAdj with hIJ | hJI
          · have h2j1 : 2 * j.val + 1 = 2 * i.val + 3 := by omega0
            have h2j3 : 2 * j.val + 3 = 2 * i.val + 5 := by omega0
            have hLtJ1 : 2 * j.val + 1 < 2 * (m + 2) := by have := j.isLt; omega0
            have hLtJ3 : 2 * j.val + 3 < 2 * (m + 2) := by have := j.isLt; omega0
            let a : Fin (2 * (m + 2)) := ⟨2 * i.val + 1, by have := i.isLt; omega0⟩
            let b : Fin (2 * (m + 2)) := ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
            let c : Fin (2 * (m + 2)) := ⟨2 * i.val + 5, by have := j.isLt; omega0⟩
            have hab : a ≠ b := fun h => by
              have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 3 at hv; omega0
            have hbc : b ≠ c := fun h => by
              have hv := congrArg Fin.val h; change 2 * i.val + 3 = 2 * i.val + 5 at hv; omega0
            have hac : a ≠ c := fun h => by
              have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 5 at hv; omega0
            have hB := Pairing.pairOp_braid a b c hab hbc hac p
            have hCapJ : ∀ q, Pairing.capOp j q = Pairing.pairOp b c hbc q := fun q => by
              unfold Pairing.capOp
              have hbEq : (⟨2 * j.val + 1, hLtJ1⟩ : Fin (2 * (m + 2))) = b := Fin.ext h2j1
              have hcEq : (⟨2 * j.val + 3, hLtJ3⟩ : Fin (2 * (m + 2))) = c := Fin.ext h2j3
              exact pairOp_congr hbEq hcEq _ hbc q
            rw [hCapJ]
            change TLElem.scale (if (Pairing.pairOp a b hab p).2 then kauffmanD else one)
              (TLElem.scale (if (Pairing.pairOp b c hbc (Pairing.pairOp a b hab p).1).2 then kauffmanD else one)
                (TLElem.single (Pairing.pairOp a b hab (Pairing.pairOp b c hbc (Pairing.pairOp a b hab p).1).1).1
                  (if (Pairing.pairOp a b hab (Pairing.pairOp b c hbc (Pairing.pairOp a b hab p).1).1).2
                    then kauffmanD else one))) = _
            rw [hB.1, hB.2.1, hB.2.2]
            rw [ite_eq_right (fun h => Bool.noConfusion h : false ≠ true),
                TLElem.scale_single, TLElem.scale_single, one_mul, mul_one]; rfl
          · have h2i3 : 2 * i.val + 3 = 2 * j.val + 5 := by omega0
            have h2i1 : 2 * i.val + 1 = 2 * j.val + 3 := by omega0
            have hLtA : 2 * i.val + 3 < 2 * (m + 2) := by have := i.isLt; omega0
            have hLtB : 2 * i.val + 1 < 2 * (m + 2) := by have := i.isLt; omega0
            let c : Fin (2 * (m + 2)) := ⟨2 * j.val + 1, by have := j.isLt; omega0⟩
            let b : Fin (2 * (m + 2)) := ⟨2 * j.val + 3, by have := j.isLt; omega0⟩
            let a : Fin (2 * (m + 2)) := ⟨2 * j.val + 5, by have := i.isLt; omega0⟩
            have hab : a ≠ b := fun h => by
              have hv := congrArg Fin.val h; change 2 * j.val + 5 = 2 * j.val + 3 at hv; omega0
            have hbc : b ≠ c := fun h => by
              have hv := congrArg Fin.val h; change 2 * j.val + 3 = 2 * j.val + 1 at hv; omega0
            have hac : a ≠ c := fun h => by
              have hv := congrArg Fin.val h; change 2 * j.val + 5 = 2 * j.val + 1 at hv; omega0
            have hSym : ∀ (x y : Fin (2 * (m + 2))) (hxy : x ≠ y) (hyx : y ≠ x) (q : Pairing (m + 2)),
                Pairing.pairOp x y hxy q = Pairing.pairOp y x hyx q := by
              intro x y hxy hyx q; unfold Pairing.pairOp
              by_cases h : q.apply x = y
              · have h' : q.apply y = x := by rw [← h, q.apply_invol]
                rw [dite_eq_left h, dite_eq_left h']
              · have h' : q.apply y ≠ x := fun hEq => h (by rw [← hEq, q.apply_invol])
                rw [dite_eq_right h, dite_eq_right h']
                refine congrArg (·, false) (Pairing.ext fun k => ?_)
                by_cases k1 : k = x
                · subst k1; rw [Pairing.splice_a, Pairing.splice_b]
                · by_cases k2 : k = y
                  · subst k2; rw [Pairing.splice_b, Pairing.splice_a]
                  · by_cases k3 : k = q.apply x
                    · subst k3; rw [Pairing.splice_pa, Pairing.splice_pb]
                    · by_cases k4 : k = q.apply y
                      · subst k4; rw [Pairing.splice_pb, Pairing.splice_pa]
                      · rw [Pairing.splice_other q x y hxy h k1 k2 k3 k4,
                            Pairing.splice_other q y x hyx h' k2 k1 k4 k3]
            have hB := Pairing.pairOp_braid a b c hab hbc hac p
            have hCapI : ∀ q, Pairing.capOp i q = Pairing.pairOp a b hab q := fun q => by
              have haEq : (⟨2 * i.val + 3, hLtA⟩ : Fin (2 * (m + 2))) = a := Fin.ext h2i3
              have hbEq : (⟨2 * i.val + 1, hLtB⟩ : Fin (2 * (m + 2))) = b := Fin.ext h2i1
              have hBA : Pairing.capOp i q = Pairing.pairOp b a hab.symm q := by
                unfold Pairing.capOp; exact pairOp_congr hbEq haEq _ hab.symm q
              exact hBA.trans (hSym b a hab.symm hab q)
            have hCapJ : ∀ q, Pairing.capOp j q = Pairing.pairOp b c hbc q := fun q => by
              unfold Pairing.capOp
              exact hSym _ _ _ hbc q
            rw [hCapI, hCapJ, hCapI]
            dsimp only at hB ⊢
            rw [hB.1, hB.2.1, hB.2.2,
                ite_eq_right (fun h => Bool.noConfusion h : false ≠ true),
                TLElem.scale_single, TLElem.scale_single, one_mul, mul_one]

/-- Helper: equal counts of loop flags yield equal `kauffmanD`/`one` products. -/
private theorem bool_kauffmanD_mul_eq {b1 b2 b3 b4 : Bool}
    (h : (if b1 then (1 : Nat) else 0) + (if b2 then 1 else 0) =
         (if b3 then 1 else 0) + (if b4 then 1 else 0)) :
    mul (if b1 then kauffmanD else one) (if b2 then kauffmanD else one) =
      mul (if b3 then kauffmanD else one) (if b4 then kauffmanD else one) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    first | rfl | cases h

/-- Disjoint pair operators commute linearly (`liftPairOp`). -/
private theorem liftPairOp_comm_disjoint {n : Nat} (a b c d : Fin (2 * n))
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (x : TLElem n) :
    liftPairOp (Pairing.pairOp c d hcd) (liftPairOp (Pairing.pairOp a b hab) x) =
      liftPairOp (Pairing.pairOp a b hab) (liftPairOp (Pairing.pairOp c d hcd) x) := by
  unfold liftPairOp
  rw [TLElem.linExt_comp, TLElem.linExt_comp]
  refine TLElem.linExt_congr (fun p => ?_) x
  rw [TLElem.linExt_single, TLElem.linExt_single, TLElem.scale_single, TLElem.scale_single]
  have ⟨hP, hF⟩ := Pairing.pairOp_comm_disjoint a b c d hab hcd hac had hbc hbd p
  rw [hP]
  exact congrArg (TLElem.single _) (bool_kauffmanD_mul_eq hF)

/-- Far top cap operators commute: `tlCap j (tlCap i x) = tlCap i (tlCap j x)` for `|i - j| ≥ 2`. -/
theorem tlCap_far_comm {n : Nat} (i j : Fin (n - 1))
    (hFar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (x : TLElem n) :
    tlCap j (tlCap i x) = tlCap i (tlCap j x) :=
  liftPairOp_comm_disjoint
    ⟨2 * i.val + 1, by have := i.isLt; omega0⟩ ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
    ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ ⟨2 * j.val + 3, by have := j.isLt; omega0⟩
    (fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 3 at hv; omega0)
    (fun h => by have hv := congrArg Fin.val h; change 2 * j.val + 1 = 2 * j.val + 3 at hv; omega0)
    (fun h => by
      have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * j.val + 1 at hv
      rcases hFar with _ | _ <;> omega0)
    (fun h => by
      have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * j.val + 3 at hv
      rcases hFar with _ | _ <;> omega0)
    (fun h => by
      have hv := congrArg Fin.val h; change 2 * i.val + 3 = 2 * j.val + 1 at hv
      rcases hFar with _ | _ <;> omega0)
    (fun h => by
      have hv := congrArg Fin.val h; change 2 * i.val + 3 = 2 * j.val + 3 at hv
      rcases hFar with _ | _ <;> omega0)
    x

/-- Top cap `tlCap i` and bottom cup `tlCup j` commute for ALL `i, j` (odd vs even endpoints!). -/
theorem tlCap_tlCup_comm {n : Nat} (i j : Fin (n - 1)) (x : TLElem n) :
    tlCup j (tlCap i x) = tlCap i (tlCup j x) :=
  liftPairOp_comm_disjoint
    ⟨2 * i.val + 1, by have := i.isLt; omega0⟩ ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
    ⟨2 * j.val, by have := j.isLt; omega0⟩ ⟨2 * j.val + 2, by have := j.isLt; omega0⟩
    (fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 3 at hv; omega0)
    (fun h => by have hv := congrArg Fin.val h; change 2 * j.val = 2 * j.val + 2 at hv; omega0)
    (fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * j.val at hv; omega0)
    (fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * j.val + 2 at hv; omega0)
    (fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 3 = 2 * j.val at hv; omega0)
    (fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 3 = 2 * j.val + 2 at hv; omega0)
    x

/-- Additivity of `tlCap`. -/
theorem tlCap_add {n : Nat} (i : Fin (n - 1)) (x y : TLElem n) :
    tlCap i (TLElem.add x y) = TLElem.add (tlCap i x) (tlCap i y) :=
  TLElem.linExt_add _ x y

/-- Homogeneity of `tlCap` under scalar multiplication. -/
theorem tlCap_scale {n : Nat} (i : Fin (n - 1)) (c : LaurentInt) (x : TLElem n) :
    tlCap i (TLElem.scale c x) = TLElem.scale c (tlCap i x) :=
  TLElem.linExt_scale _ c x

/-- Additivity of `tlCup`. -/
theorem tlCup_add {n : Nat} (i : Fin (n - 1)) (x y : TLElem n) :
    tlCup i (TLElem.add x y) = TLElem.add (tlCup i x) (tlCup i y) :=
  TLElem.linExt_add _ x y

/-- Homogeneity of `tlCup` under scalar multiplication. -/
theorem tlCup_scale {n : Nat} (i : Fin (n - 1)) (c : LaurentInt) (x : TLElem n) :
    tlCup i (TLElem.scale c x) = TLElem.scale c (tlCup i x) :=
  TLElem.linExt_scale _ c x

/-! ### Artin braid relations for `tlGen` and `tlWord` -/

/-- Artin cancellation: `σ_i` followed by `σ_i⁻¹` (either sign) acts as the identity. -/
theorem tlGen_cancel {n : Nat} (g : Generator n) (x : TLElem n) :
    tlGen g.reverse (tlGen g x) = x := by
  unfold tlGen Generator.reverse
  have h1 : mul (varPow 1) (varPow (-1)) = one := by decide
  have h2 : mul (varPow (-1)) (varPow 1) = one := by decide
  have h3 : mul (varPow 1) (varPow 1) = varPow 2 := by decide
  have h4 : mul (varPow (-1)) (varPow (-1)) = varPow (-2) := by decide
  cases g.sign with
  | positive =>
      dsimp only [CrossingSign.reverse]
      rw [TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale,
          tlCap_add, tlCap_scale, tlCap_scale, tlCap_idem,
          TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale, TLElem.scale_scale,
          h2, h4, h3, h1, TLElem.scale_one, one_mul]
      refine TLElem.ext (fun q => ?_)
      rw [TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add,
          TLElem.coeff_scale, TLElem.coeff_scale, TLElem.coeff_scale]
      have hZ : Integer.add (Integer.add (varPow (-2)) (varPow 2)) kauffmanD = Integer.zero := by
        rw [Integer.add_comm (varPow (-2)) (varPow 2)]; exact kauffman_r2_cancel
      have hC : Integer.add (Integer.add (mul (varPow (-2)) ((tlCap g.index x).coeff q))
          (mul (varPow 2) ((tlCap g.index x).coeff q)))
          (mul kauffmanD ((tlCap g.index x).coeff q)) = Integer.zero := by
        rw [← Integer.add_mul, ← Integer.add_mul, hZ, zero_mul]
      rw [Integer.add_assoc, ← Integer.add_assoc (mul (varPow (-2)) _), hC, Integer.add_zero]
  | negative =>
      dsimp only [CrossingSign.reverse]
      rw [TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale,
          tlCap_add, tlCap_scale, tlCap_scale, tlCap_idem,
          TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale, TLElem.scale_scale,
          h1, h3, h4, h2, TLElem.scale_one, Integer.one_mul]
      refine TLElem.ext (fun q => ?_)
      rw [TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add,
          TLElem.coeff_scale, TLElem.coeff_scale, TLElem.coeff_scale]
      have hC : Integer.add (Integer.add (mul (varPow 2) ((tlCap g.index x).coeff q))
          (mul (varPow (-2)) ((tlCap g.index x).coeff q)))
          (mul kauffmanD ((tlCap g.index x).coeff q)) = Integer.zero := by
        rw [← add_mul, ← add_mul, kauffman_r2_cancel, zero_mul]
      rw [Integer.add_assoc, ← Integer.add_assoc (mul (varPow 2) _), hC, Integer.add_zero]

/-- Far commutativity: generators separated by `|i - j| ≥ 2` commute under `tlGen`. -/
theorem tlGen_far_comm {n : Nat} (g₁ g₂ : Generator n)
    (hFar : g₁.index.val + 1 < g₂.index.val ∨ g₂.index.val + 1 < g₁.index.val) (x : TLElem n) :
    tlGen g₂ (tlGen g₁ x) = tlGen g₁ (tlGen g₂ x) := by
  have hGen : ∀ (u₁ v₁ u₂ v₂ : LaurentInt) (i j : Fin (n - 1)),
      (i.val + 1 < j.val ∨ j.val + 1 < i.val) →
      TLElem.add (TLElem.scale u₂ (TLElem.add (TLElem.scale u₁ x) (TLElem.scale v₁ (tlCap i x))))
                 (TLElem.scale v₂ (tlCap j (TLElem.add (TLElem.scale u₁ x) (TLElem.scale v₁ (tlCap i x))))) =
      TLElem.add (TLElem.scale u₁ (TLElem.add (TLElem.scale u₂ x) (TLElem.scale v₂ (tlCap j x))))
                 (TLElem.scale v₁ (tlCap i (TLElem.add (TLElem.scale u₂ x) (TLElem.scale v₂ (tlCap j x))))) := by
    intro u₁ v₁ u₂ v₂ i j hF
    rw [TLElem.scale_add, TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale,
        TLElem.scale_scale, TLElem.scale_scale,
        tlCap_add, tlCap_add, tlCap_scale, tlCap_scale, tlCap_scale, tlCap_scale,
        TLElem.scale_add, TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale,
        TLElem.scale_scale, TLElem.scale_scale,
        tlCap_far_comm i j hF x, mul_comm u₂ u₁, mul_comm u₂ v₁, mul_comm v₂ u₁, mul_comm v₂ v₁]
    refine TLElem.ext (fun q => by
      rw [TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add,
          TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add]
      refine Integer.ext (fun e => by
        rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
            Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]
        omega0))
  unfold tlGen
  cases g₁.sign <;> cases g₂.sign <;> exact hGen _ _ _ _ g₁.index g₂.index hFar

/-- Adjacent Artin braid relation: `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}` (both signs). -/
theorem tlGen_artin {n : Nat} (idx : Fin (n - 2)) (s : CrossingSign) (x : TLElem n) :
    tlGen (Generator.lower idx s) (tlGen (Generator.upper idx s) (tlGen (Generator.lower idx s) x)) =
      tlGen (Generator.upper idx s) (tlGen (Generator.lower idx s) (tlGen (Generator.upper idx s) x)) := by
  let i : Fin (n - 1) := (Generator.lower idx s).index
  let j : Fin (n - 1) := (Generator.upper idx s).index
  have hAdj : i.val + 1 = j.val := rfl
  -- Symmetric expansion of `(u + v e_a)(u + v e_b)(u + v e_a) x` when `u*v = 1` and `u + v*d + v³ = 0`:
  have hExpand : ∀ (u v : LaurentInt) (a b : Fin (n - 1)),
      (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
      mul u v = one →
      Integer.add (Integer.add u (mul v kauffmanD)) (mul (mul v v) v) = Integer.zero →
      let step (k : Fin (n - 1)) (y : TLElem n) :=
        TLElem.add (TLElem.scale u y) (TLElem.scale v (tlCap k y))
      step a (step b (step a x)) =
        TLElem.add
          (TLElem.add (TLElem.scale (mul (mul u u) u) x)
            (TLElem.scale u (TLElem.add (tlCap a x) (tlCap b x))))
          (TLElem.scale v (TLElem.add (tlCap a (tlCap b x)) (tlCap b (tlCap a x)))) := by
    intro u v a b hAB huv hVanish
    dsimp only
    rw [TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale,
        tlCap_add, tlCap_scale, tlCap_scale,
        TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale]
    rw [TLElem.scale_add, TLElem.scale_add, TLElem.scale_add,
        TLElem.scale_scale, TLElem.scale_scale, TLElem.scale_scale, TLElem.scale_scale,
        tlCap_add, tlCap_add, tlCap_add,
        tlCap_scale, tlCap_scale, tlCap_scale, tlCap_scale, tlCap_scale, tlCap_scale,
        tlCap_idem, tlCap_braid a b hAB x,
        TLElem.scale_add, TLElem.scale_add, TLElem.scale_add,
        TLElem.scale_scale, TLElem.scale_scale, TLElem.scale_scale,
        TLElem.scale_scale, TLElem.scale_scale]
    have huv2 : mul u (mul u v) = u := by rw [huv, mul_one]
    have hvu2 : mul v (mul u u) = u := by rw [← mul_assoc, mul_comm v u, huv, one_mul]
    have huvu : mul u (mul v u) = u := by rw [mul_comm v u, huv2]
    have hvuv : mul v (mul u v) = v := by rw [huv, mul_one]
    have huvv : mul u (mul v v) = v := by rw [← mul_assoc, huv, one_mul]
    have hvvu : mul v (mul v u) = v := by rw [mul_comm v u, hvuv]
    have hvu : mul v u = one := by rw [mul_comm, huv]
    have hCancel :
        Integer.add (Integer.add (mul u (mul u v)) (mul (mul v (mul u v)) kauffmanD))
          (mul v (mul v v)) = Integer.zero := by
      rw [huv2, hvuv, ← mul_assoc v v v]; exact hVanish
    rw [TLElem.scale_add, TLElem.scale_add]
    refine TLElem.ext (fun q => ?_)
    have hCoeffC :
        Integer.add
          (Integer.add (mul (mul u (mul u v)) ((tlCap a x).coeff q))
            (mul (mul (mul v (mul u v)) kauffmanD) ((tlCap a x).coeff q)))
          (mul (mul v (mul v v)) ((tlCap a x).coeff q)) = Integer.zero := by
      rw [← add_mul, ← add_mul, hCancel, zero_mul]
    rw [TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add,
        TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add,
        TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add,
        TLElem.coeff_scale, TLElem.coeff_scale, TLElem.coeff_scale, TLElem.coeff_scale,
        TLElem.coeff_scale, TLElem.coeff_scale, TLElem.coeff_scale, TLElem.coeff_scale,
        TLElem.coeff_scale, TLElem.coeff_scale, TLElem.coeff_scale, TLElem.coeff_scale,
        TLElem.coeff_scale, TLElem.coeff_scale]
    rw [mul_assoc (mul u u) u, mul_assoc u u v, huv, mul_one,
        one_mul, one_mul, hvu2, mul_assoc v v u, mul_comm v u, huv, mul_one]
    have hV3 : mul v (mul v (mul v ((tlCap a x).coeff q))) =
        mul (mul v (mul v v)) ((tlCap a x).coeff q) := by
      rw [← mul_assoc v v, ← mul_assoc (mul v v) v, mul_assoc v v v]
    have hV1 : mul (mul v kauffmanD) ((tlCap a x).coeff q) =
        mul (mul (mul v (mul u v)) kauffmanD) ((tlCap a x).coeff q) := by
      rw [huv, mul_one]
    rw [hV3, hV1]
    refine Integer.ext (fun e => by
      have hZ := congrArg (fun r => Integer.coeff r e) hCoeffC
      rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_zero] at hZ
      rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
          Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
          Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]
      have hA0 : mul u ((tlCap a x).coeff q) = mul (mul u (mul u v)) ((tlCap a x).coeff q) := by
        rw [huv2]
      rw [hA0]
      omega0)
  unfold tlGen
  cases s with
  | positive =>
      have h1 := hExpand (varPow 1) (varPow (-1)) i j (Or.inl hAdj) (by decide) (by decide)
      have h2 := hExpand (varPow 1) (varPow (-1)) j i (Or.inr hAdj) (by decide) (by decide)
      dsimp only at h1 h2
      change _ = _
      exact h1.trans (by
        rw [TLElem.add_comm (tlCap i x) (tlCap j x),
            TLElem.add_comm (tlCap i (tlCap j x)) (tlCap j (tlCap i x))]
        exact h2.symm)
  | negative =>
      have h1 := hExpand (varPow (-1)) (varPow 1) i j (Or.inl hAdj) (by decide) (by decide)
      have h2 := hExpand (varPow (-1)) (varPow 1) j i (Or.inr hAdj) (by decide) (by decide)
      dsimp only at h1 h2
      exact h1.trans (by
        rw [TLElem.add_comm (tlCap i x) (tlCap j x),
            TLElem.add_comm (tlCap i (tlCap j x)) (tlCap j (tlCap i x))]
        exact h2.symm)

/-- Full Artin invariance of `tlWord` under every `Artin.Equivalent` rewrite sequence. -/
theorem tlWord_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) (x : TLElem n) :
    tlWord w₁ x = tlWord w₂ x := by
  induction hEq generalizing x with
  | refl _ => rfl
  | symm _ ih => exact (ih x).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)
  | step rwStep =>
      cases rwStep with
      | cancel before after g =>
          rw [tlWord_append, tlWord_append, tlWord_append]
          change tlWord after (tlGen g.reverse (tlGen g (tlWord before x))) = _
          rw [tlGen_cancel]
      | far before after g₁ g₂ hFar =>
          rw [tlWord_append, tlWord_append, tlWord_append, tlWord_append]
          change tlWord after (tlGen g₂ (tlGen g₁ (tlWord before x))) =
            tlWord after (tlGen g₁ (tlGen g₂ (tlWord before x)))
          rw [tlGen_far_comm g₁ g₂ hFar]
      | artin before after idx s =>
          rw [tlWord_append, tlWord_append, tlWord_append, tlWord_append]
          change tlWord after (tlGen (Generator.lower idx s)
              (tlGen (Generator.upper idx s) (tlGen (Generator.lower idx s) (tlWord before x)))) =
            tlWord after (tlGen (Generator.upper idx s)
              (tlGen (Generator.lower idx s) (tlGen (Generator.upper idx s) (tlWord before x))))
          rw [tlGen_artin idx s]

/-! ### Conjugation, stabilization, and mirror laws for the Markov trace -/

/-- `tlCupGen g` commutes with `tlGen h` for ALL generators `g, h`. -/
private theorem tlCupGen_tlGen_comm {n : Nat} (g h : Generator n) (x : TLElem n) :
    tlCupGen g (tlGen h x) = tlGen h (tlCupGen g x) := by
  have hStep : ∀ (u₁ v₁ u₂ v₂ : LaurentInt) (i j : Fin (n - 1)),
      TLElem.add (TLElem.scale u₂ (TLElem.add (TLElem.scale u₁ x) (TLElem.scale v₁ (tlCap i x))))
                 (TLElem.scale v₂ (tlCup j (TLElem.add (TLElem.scale u₁ x) (TLElem.scale v₁ (tlCap i x))))) =
      TLElem.add (TLElem.scale u₁ (TLElem.add (TLElem.scale u₂ x) (TLElem.scale v₂ (tlCup j x))))
                 (TLElem.scale v₁ (tlCap i (TLElem.add (TLElem.scale u₂ x) (TLElem.scale v₂ (tlCup j x))))) := by
    intro u₁ v₁ u₂ v₂ i j
    rw [TLElem.scale_add, TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale,
        TLElem.scale_scale, TLElem.scale_scale,
        tlCup_add, tlCap_add, tlCup_scale, tlCup_scale, tlCap_scale, tlCap_scale,
        TLElem.scale_add, TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale,
        TLElem.scale_scale, TLElem.scale_scale,
        tlCap_tlCup_comm i j x, mul_comm u₂ u₁, mul_comm u₂ v₁, mul_comm v₂ u₁, mul_comm v₂ v₁]
    refine TLElem.ext (fun q => by
      rw [TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add,
          TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add]
      refine Integer.ext (fun e => by
        rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
            Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]
        omega0))
  unfold tlCupGen tlGen
  cases h.sign <;> cases g.sign <;> exact hStep _ _ _ _ h.index g.index

/-- `tlCupGen g` commutes with arbitrary `tlWord w`. -/
private theorem tlCupGen_tlWord_comm {n : Nat} (g : Generator n) (w : Word n) (x : TLElem n) :
    tlCupGen g (tlWord w x) = tlWord w (tlCupGen g x) := by
  induction w generalizing x with
  | nil => rfl
  | cons h rest ih =>
      change tlCupGen g (tlWord rest (tlGen h x)) = tlWord rest (tlGen h (tlCupGen g x))
      rw [ih (tlGen h x), tlCupGen_tlGen_comm g h x]

/-- On `TLElem.id n`, `tlGen g` and `tlCupGen g` produce the exact same element. -/
private theorem tlGen_id_eq_tlCupGen_id {n : Nat} (g : Generator n) :
    tlGen g (TLElem.id n) = tlCupGen g (TLElem.id n) := by
  have hCapCup : tlCap g.index (TLElem.id n) = tlCup g.index (TLElem.id n) := by
    unfold tlCap tlCup liftPairOp TLElem.id
    rw [TLElem.linExt_single, TLElem.linExt_single, Pairing.capOp_idPairing_eq_cupOp]
  unfold tlGen tlCupGen
  cases g.sign <;> rw [hCapCup]

/-- `tlCap i` and `tlCup i` have identical Markov traces on every `x : TLElem n`. -/
theorem trace_tlCap_eq_tlCup {n : Nat} (i : Fin (n - 1)) (x : TLElem n) :
    TLElem.trace (tlCap i x) = TLElem.trace (tlCup i x) := by
  unfold tlCap tlCup liftPairOp
  refine TLElem.trace_linExt_eq (fun p => ?_) x
  rw [TLElem.trace_single, TLElem.trace_single]
  have h := Pairing.trace_capOp_eq_cupOp i p
  dsimp only at h
  cases h1 : (Pairing.capOp i p).2 <;> cases h2 : (Pairing.cupOp i p).2 <;> (
    rw [h1, h2] at h
    try rw [ite_eq_left rfl] at h ⊢
    try rw [ite_eq_right (by decide : false ≠ true)] at h ⊢
    try rw [one_mul]
    try rw [one_mul]
    exact h)

/-- Cyclic shift invariance of the Markov trace: `tr(braidTL (g :: w)) = tr(braidTL (w ++ [g]))`. -/
theorem trace_cyclic_step {n : Nat} (g : Generator n) (w : Word n) :
    TLElem.trace (braidTL (g :: w)) = TLElem.trace (braidTL (w ++ [g])) := by
  unfold braidTL
  rw [tlWord_append]
  change TLElem.trace (tlWord w (tlGen g (TLElem.id n))) =
    TLElem.trace (tlGen g (tlWord w (TLElem.id n)))
  rw [tlGen_id_eq_tlCupGen_id g, ← tlCupGen_tlWord_comm g w (TLElem.id n)]
  unfold tlCupGen tlGen
  cases g.sign <;>
    rw [TLElem.trace_add, TLElem.trace_add, TLElem.trace_scale, TLElem.trace_scale,
        TLElem.trace_scale, trace_tlCap_eq_tlCup]

/-- Conjugation invariance of the Markov trace: `tr(braidTL (c ++ w ++ c⁻¹)) = tr(braidTL w)`. -/
theorem trace_conjugate {n : Nat} (conj word : Word n) :
    TLElem.trace (braidTL (conj ++ word ++ Word.inverse conj)) = TLElem.trace (braidTL word) := by
  induction conj generalizing word with
  | nil =>
      change TLElem.trace (braidTL (word ++ [])) = _
      rw [List.append_nil]
  | cons g rest ih =>
      have hAssoc : (g :: rest) ++ word ++ Word.inverse (g :: rest) =
          g :: (rest ++ word ++ Word.inverse rest ++ [g.reverse]) := by
        rw [Word.inverse_cons]
        change g :: ((rest ++ word) ++ (Word.inverse rest ++ [g.reverse])) = _
        exact congrArg (g :: ·) (by rw [List.append_assoc, List.append_assoc, List.append_assoc])
      rw [hAssoc, trace_cyclic_step]
      have hRot : (rest ++ word ++ Word.inverse rest ++ [g.reverse]) ++ [g] =
          (rest ++ word ++ Word.inverse rest) ++ [g.reverse, g] ++ [] := by
        rw [List.append_nil, List.append_assoc]; rfl
      rw [hRot]
      have hCanc : Artin.Equivalent
          ((rest ++ word ++ Word.inverse rest) ++ [g.reverse, g] ++ [])
          (rest ++ word ++ Word.inverse rest) := by
        have hEq := Artin.Equivalent.step
          (Artin.Rewrite.cancel (rest ++ word ++ Word.inverse rest) [] g.reverse)
        rw [Generator.reverse_reverse] at hEq
        have hR : (rest ++ word ++ Word.inverse rest) ++ [] = rest ++ word ++ Word.inverse rest :=
          List.append_nil _
        rw [hR] at hEq
        exact hEq
      unfold braidTL
      rw [tlWord_artin hCanc (TLElem.id n)]
      exact ih word

/-- `tlEmbed` intertwines `tlWord w` with `tlWord (liftWord w)`. -/
private theorem tlWord_liftWord {n : Nat} (w : Word n) (x : TLElem n) :
    tlWord (liftWord w) (tlEmbed x) = tlEmbed (tlWord w x) := by
  have hCapLift : ∀ (i : Fin (n - 1)) (y : TLElem n),
      tlCap ⟨i.val, by have := i.isLt; omega0⟩ (tlEmbed y) = tlEmbed (tlCap i y) := by
    intro i y
    unfold tlCap liftPairOp tlEmbed
    rw [TLElem.linExt_comp, TLElem.linExt_comp]
    refine TLElem.linExt_congr (fun p => ?_) y
    rw [TLElem.linExt_single, TLElem.linExt_single, TLElem.scale_one, TLElem.scale_single, mul_one]
    have hE := Pairing.capOp_embed i p
    dsimp only at hE
    rw [hE]
  have hGenLift : ∀ (g : Generator n) (y : TLElem n),
      tlGen (liftGenerator g) (tlEmbed y) = tlEmbed (tlGen g y) := by
    intro g y
    unfold tlGen liftGenerator
    cases g.sign <;> (
      dsimp only
      unfold tlEmbed
      rw [TLElem.linExt_add, TLElem.linExt_scale, TLElem.linExt_scale]
      exact congrArg (TLElem.add _) (congrArg (TLElem.scale _) (hCapLift g.index y)))
  induction w generalizing x with
  | nil => rfl
  | cons g rest ih =>
      change tlWord (liftWord rest) (tlGen (liftGenerator g) (tlEmbed x)) =
        tlEmbed (tlWord rest (tlGen g x))
      rw [hGenLift g x, ih (tlGen g x)]

/-- Stabilization law for the Markov trace: adding one strand and `σ_{n-1}^{±1}` scales
the trace by `(-A³)^{±1}`. -/
theorem trace_stabilize {n : Nat} (hPos : 0 < n) (s : CrossingSign) (w : Word n) :
    TLElem.trace (braidTL (stabilizeWord hPos s w)) =
      mul (negA3Pow s.weight) (TLElem.trace (braidTL w)) := by
  unfold braidTL stabilizeWord
  rw [tlWord_append]
  have hIdEmb : TLElem.id (n + 1) = tlEmbed (TLElem.id n) := by
    unfold tlEmbed TLElem.id
    rw [TLElem.linExt_single, TLElem.scale_one, Pairing.embed_idPairing]
  rw [hIdEmb, tlWord_liftWord]
  let y := tlWord w (TLElem.id n)
  change TLElem.trace (tlGen (stabilizeGenerator n hPos s) (tlEmbed y)) =
    mul (negA3Pow s.weight) (TLElem.trace y)
  have hTrEmb : TLElem.trace (tlEmbed y) = mul kauffmanD (TLElem.trace y) := by
    unfold tlEmbed
    refine TLElem.trace_linExt_scale kauffmanD (fun p => ?_) y
    rw [TLElem.trace_single, one_mul]
    unfold Pairing.tracePoly
    rw [Pairing.loopCount_embed p]
    have hLP : 0 < p.loopCount := Pairing.loopCount_pos hPos p
    have hSub : p.loopCount + 1 - 1 = (p.loopCount - 1) + 1 := by omega0
    rw [hSub, pow_succ]
  have hTrCap : TLElem.trace (tlCap ⟨n - 1, by omega0⟩ (tlEmbed y)) = TLElem.trace y := by
    have h1 : TLElem.trace (tlCap ⟨n - 1, by omega0⟩ (tlEmbed y)) = mul one (TLElem.trace y) := by
      unfold tlCap liftPairOp tlEmbed
      rw [TLElem.linExt_comp]
      refine TLElem.trace_linExt_scale one (fun p => ?_) y
      rw [TLElem.linExt_single, TLElem.scale_one, TLElem.trace_single, one_mul]
      have ⟨hFlag, hLC⟩ := Pairing.capOp_embed_last_loopCount hPos p
      rw [hFlag, ite_eq_right (by decide : false ≠ true), one_mul]
      unfold Pairing.tracePoly
      rw [hLC]
    rw [h1, one_mul]
  unfold tlGen stabilizeGenerator
  cases s with
  | positive =>
      dsimp only [CrossingSign.weight]
      rw [TLElem.trace_add, TLElem.trace_scale, TLElem.trace_scale, hTrEmb, hTrCap,
          ← Integer.mul_assoc, ← Integer.add_mul, kauffman_r1_pos]
  | negative =>
      dsimp only [CrossingSign.weight]
      rw [TLElem.trace_add, TLElem.trace_scale, TLElem.trace_scale, hTrEmb, hTrCap,
          ← Integer.mul_assoc, ← Integer.add_mul, Integer.add_comm, kauffman_r1_neg]

/-- Mirror reflection on a braid word inverts the variable `A ↦ A⁻¹` in `braidTL`. -/
theorem braidTL_mirror {n : Nat} (w : Word n) :
    braidTL (mirrorWord w) = TLElem.conjVar (braidTL w) := by
  have hCapConj : ∀ (i : Fin (n - 1)) (x : TLElem n),
      tlCap i (TLElem.conjVar x) = TLElem.conjVar (tlCap i x) := by
    intro i x
    let f : Pairing n → TLElem n := fun p =>
      let r := Pairing.capOp i p
      TLElem.single r.1 (if r.2 then kauffmanD else one)
    change TLElem.linExt f (TLElem.invertTL x.terms) = TLElem.conjVar (TLElem.linExtTerms f x.terms)
    induction x.terms with
    | nil => rfl
    | cons hd tl ih =>
        rw [TLElem.invertTL_cons, TLElem.linExtTerms_cons,
            TLElem.linExt_add, TLElem.linExt_single, TLElem.conjVar_add,
            TLElem.conjVar_scale, ih]
        congr 1
        dsimp only [f]
        rw [TLElem.conjVar_single, TLElem.scale_single]
        cases (Pairing.capOp i hd.1).2
        · rw [ite_eq_right (by decide : false ≠ true), invertVar_one, TLElem.scale_single]
        · rw [ite_eq_left rfl, invertVar_kauffmanD, TLElem.scale_single]
  have hGenConj : ∀ (g : Generator n) (x : TLElem n),
      tlGen g.reverse (TLElem.conjVar x) = TLElem.conjVar (tlGen g x) := by
    intro g x
    unfold tlGen Generator.reverse
    have hInv1 : invertVar (varPow 1) = varPow (-1) := by decide
    have hInvNeg1 : invertVar (varPow (-1)) = varPow 1 := by decide
    cases g.sign with
    | positive =>
        dsimp only [CrossingSign.reverse]
        rw [TLElem.conjVar_add, TLElem.conjVar_scale, TLElem.conjVar_scale,
            hInv1, hInvNeg1, hCapConj]
    | negative =>
        dsimp only [CrossingSign.reverse]
        rw [TLElem.conjVar_add, TLElem.conjVar_scale, TLElem.conjVar_scale,
            hInv1, hInvNeg1, hCapConj]
  have hWord : ∀ (u : Word n) (x : TLElem n),
      tlWord (mirrorWord u) (TLElem.conjVar x) = TLElem.conjVar (tlWord u x) := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons g rest ih =>
        intro x
        change tlWord (mirrorWord rest) (tlGen g.reverse (TLElem.conjVar x)) =
          TLElem.conjVar (tlWord rest (tlGen g x))
        rw [hGenConj g x, ih (tlGen g x)]
  unfold braidTL
  have hIdConj : TLElem.conjVar (TLElem.id n) = TLElem.id n := by
    unfold TLElem.id; rw [TLElem.conjVar_single, invertVar_one]
  rw [← hIdConj, hWord w (TLElem.id n), hIdConj]

/-! ## Main theorems for `braidJones` -/

/-- The 1-strand empty braid closure (unknot) has `braidJones = 1`. -/
theorem braidJones_unknot : braidJones ⟨1, []⟩ = one := by
  decide

/-- The identity pairing on `n` strands closes to exactly `n` loops. -/
theorem Pairing.loopCount_idPairing : ∀ n : Nat, (Pairing.idPairing n).loopCount = n
  | 0 => rfl
  | n + 1 => by
      rw [← Pairing.embed_idPairing, Pairing.loopCount_embed, Pairing.loopCount_idPairing n]

/-- The `n`-strand empty braid closure (`n`-component unlink) has `braidJones = d^{n - 1}`. -/
theorem braidJones_unlink (n : Nat) :
    braidJones ⟨n, []⟩ = pow kauffmanD (n - 1) := by
  unfold braidJones braidTL tlWord TLElem.id
  rw [Word.writhe_nil]
  change mul (negA3Pow (-0)) (TLElem.trace (TLElem.single (Pairing.idPairing n) one)) = _
  rw [TLElem.trace_single, one_mul]
  change mul one (pow kauffmanD ((Pairing.idPairing n).loopCount - 1)) = _
  rw [one_mul, Pairing.loopCount_idPairing]

/-- Linearity of `tlWord w` with respect to addition. -/
theorem tlWord_add {n : Nat} (w : Word n) (x y : TLElem n) :
    tlWord w (TLElem.add x y) = TLElem.add (tlWord w x) (tlWord w y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons g rest ih =>
      change tlWord rest (tlGen g (TLElem.add x y)) =
        TLElem.add (tlWord rest (tlGen g x)) (tlWord rest (tlGen g y))
      have hGen : tlGen g (TLElem.add x y) = TLElem.add (tlGen g x) (tlGen g y) := by
        unfold tlGen
        cases g.sign <;> (
          dsimp only
          rw [TLElem.scale_add, tlCap_add, TLElem.scale_add]
          refine TLElem.ext (fun q => by
            rw [TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add,
                TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add]
            refine Integer.ext (fun e => by
              rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
                  Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]
              omega0)))
      rw [hGen, ih]

/-- Linearity of `tlWord w` with respect to scalar multiplication. -/
theorem tlWord_scale {n : Nat} (w : Word n) (c : LaurentInt) (x : TLElem n) :
    tlWord w (TLElem.scale c x) = TLElem.scale c (tlWord w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g rest ih =>
      change tlWord rest (tlGen g (TLElem.scale c x)) = TLElem.scale c (tlWord rest (tlGen g x))
      have hGen : tlGen g (TLElem.scale c x) = TLElem.scale c (tlGen g x) := by
        unfold tlGen
        cases g.sign <;> (
          dsimp only
          rw [TLElem.scale_add, TLElem.scale_scale, TLElem.scale_scale,
              tlCap_scale, TLElem.scale_scale, TLElem.scale_scale,
              mul_comm (varPow _) c, mul_comm (varPow _) c])
      rw [hGen, ih]

/-- **General Jones skein relation on arbitrary braid words**: for any `w₁ w₂ : Word n` and
generator index `i : Fin (n - 1)`, in Kauffman variable `A` (`t = A⁻⁴`),
`A⁴ · V(L₊) - A⁻⁴ · V(L₋) = (A⁻² - A²) · V(L₀)`. -/
theorem braidJones_skein {n : Nat} (w₁ w₂ : Word n) (i : Fin (n - 1)) :
    Integer.sub
      (mul (varPow 4) (braidJones ⟨n, w₁ ++ [⟨i, .positive⟩] ++ w₂⟩))
      (mul (varPow (-4)) (braidJones ⟨n, w₁ ++ [⟨i, .negative⟩] ++ w₂⟩)) =
    mul (Integer.sub (varPow (-2)) (varPow 2)) (braidJones ⟨n, w₁ ++ w₂⟩) := by
  let x : TLElem n := tlWord w₁ (TLElem.id n)
  let gP : Generator n := ⟨i, .positive⟩
  let gN : Generator n := ⟨i, .negative⟩
  have hLocal :
      TLElem.add
        (TLElem.scale (varPow 1) (tlGen gP x))
        (TLElem.scale (Integer.neg (varPow (-1))) (tlGen gN x)) =
      TLElem.scale (Integer.sub (varPow 2) (varPow (-2))) x := by
    unfold tlGen
    dsimp only [gP, gN]
    have h11 : mul (varPow 1) (varPow 1) = varPow 2 := by decide
    have h1m1 : mul (varPow 1) (varPow (-1)) = one := by decide
    have hm1m1 : mul (Integer.neg (varPow (-1))) (varPow (-1)) = Integer.neg (varPow (-2)) := by
      decide
    have hm11 : mul (Integer.neg (varPow (-1))) (varPow 1) = Integer.neg one := by decide
    rw [TLElem.scale_add, TLElem.scale_add,
        TLElem.scale_scale, TLElem.scale_scale, TLElem.scale_scale, TLElem.scale_scale,
        h11, h1m1, hm1m1, hm11]
    refine TLElem.ext (fun q => ?_)
    rw [TLElem.coeff_add, TLElem.coeff_add, TLElem.coeff_add,
        TLElem.coeff_scale, TLElem.coeff_scale, TLElem.coeff_scale,
        TLElem.coeff_scale, TLElem.coeff_scale]
    refine Integer.ext (fun e => ?_)
    rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
        one_mul, neg_mul, neg_mul, one_mul,
        Integer.sub_eq_add_neg, add_mul, neg_mul, Integer.coeff_add,
        Integer.coeff_neg, Integer.coeff_neg]
    omega0
  have hWord :
      TLElem.add
        (TLElem.scale (varPow 1) (braidTL (w₁ ++ [gP] ++ w₂)))
        (TLElem.scale (Integer.neg (varPow (-1))) (braidTL (w₁ ++ [gN] ++ w₂))) =
      TLElem.scale (Integer.sub (varPow 2) (varPow (-2))) (braidTL (w₁ ++ w₂)) := by
    unfold braidTL
    rw [tlWord_append, tlWord_append, tlWord_append, tlWord_append, tlWord_append]
    change TLElem.add
      (TLElem.scale (varPow 1) (tlWord w₂ (tlGen gP x)))
      (TLElem.scale (Integer.neg (varPow (-1))) (tlWord w₂ (tlGen gN x))) =
      TLElem.scale (Integer.sub (varPow 2) (varPow (-2))) (tlWord w₂ x)
    rw [← tlWord_scale, ← tlWord_scale, ← tlWord_add, hLocal, tlWord_scale]
  have hTr := congrArg TLElem.trace hWord
  rw [TLElem.trace_add, TLElem.trace_scale, TLElem.trace_scale, TLElem.trace_scale] at hTr
  let W : Int := (w₁ ++ w₂).writhe
  have hWP : (w₁ ++ [gP] ++ w₂).writhe = W + 1 := by
    dsimp only [W, gP]
    rw [Word.writhe_append, Word.writhe_append, Word.writhe_append, Word.writhe_cons, Word.writhe_nil]
    change w₁.writhe + (1 + 0) + w₂.writhe = w₁.writhe + w₂.writhe + 1
    omega0
  have hWN : (w₁ ++ [gN] ++ w₂).writhe = W - 1 := by
    dsimp only [W, gN]
    rw [Word.writhe_append, Word.writhe_append, Word.writhe_append, Word.writhe_cons, Word.writhe_nil]
    change w₁.writhe + (-1 + 0) + w₂.writhe = w₁.writhe + w₂.writhe - 1
    omega0
  unfold braidJones
  change Integer.sub
    (mul (varPow 4) (mul (negA3Pow (-(w₁ ++ [gP] ++ w₂).writhe)) (TLElem.trace (braidTL (w₁ ++ [gP] ++ w₂)))))
    (mul (varPow (-4)) (mul (negA3Pow (-(w₁ ++ [gN] ++ w₂).writhe)) (TLElem.trace (braidTL (w₁ ++ [gN] ++ w₂))))) =
    mul (Integer.sub (varPow (-2)) (varPow 2))
      (mul (negA3Pow (-W)) (TLElem.trace (braidTL (w₁ ++ w₂))))
  rw [hWP, hWN]
  have hNegP : negA3Pow (-(W + 1)) = mul (negA3Pow (-1)) (negA3Pow (-W)) := by
    rw [negA3Pow_add]; exact congrArg negA3Pow (by omega0)
  have hNegN : negA3Pow (-(W - 1)) = mul (negA3Pow 1) (negA3Pow (-W)) := by
    rw [negA3Pow_add]; exact congrArg negA3Pow (by omega0)
  have hC1 : mul (varPow 4) (negA3Pow (-1)) = Integer.neg (varPow 1) := by decide
  have hC2 : mul (varPow (-4)) (negA3Pow 1) = Integer.neg (varPow (-1)) := by decide
  have hNegSub : Integer.neg (Integer.sub (varPow 2) (varPow (-2))) =
      Integer.sub (varPow (-2)) (varPow 2) := by decide
  rw [hNegP, hNegN, ← mul_assoc (varPow 4), ← mul_assoc (varPow (-4)),
      ← mul_assoc (varPow 4) (negA3Pow (-1)), ← mul_assoc (varPow (-4)) (negA3Pow 1), hC1, hC2]
  have hNegTr := congrArg (fun r => mul (Integer.neg (negA3Pow (-W))) r) hTr
  rw [mul_add] at hNegTr
  have hL :
      Integer.sub
        (mul (mul (Integer.neg (varPow 1)) (negA3Pow (-W)))
          (TLElem.trace (braidTL (w₁ ++ [gP] ++ w₂))))
        (mul (mul (Integer.neg (varPow (-1))) (negA3Pow (-W)))
          (TLElem.trace (braidTL (w₁ ++ [gN] ++ w₂)))) =
      Integer.add
        (mul (Integer.neg (negA3Pow (-W))) (mul (varPow 1) (TLElem.trace (braidTL (w₁ ++ [gP] ++ w₂)))))
        (mul (Integer.neg (negA3Pow (-W)))
          (mul (Integer.neg (varPow (-1))) (TLElem.trace (braidTL (w₁ ++ [gN] ++ w₂))))) := by
    rw [Integer.sub_eq_add_neg]
    congr 1
    · rw [neg_mul, mul_comm (varPow 1) (negA3Pow (-W)), ← neg_mul, mul_assoc]
    · rw [mul_comm (Integer.neg (varPow (-1))) (negA3Pow (-W)), mul_assoc, ← neg_mul]
  have hR :
      mul (Integer.neg (negA3Pow (-W)))
        (mul (Integer.sub (varPow 2) (varPow (-2))) (TLElem.trace (braidTL (w₁ ++ w₂)))) =
      mul (Integer.sub (varPow (-2)) (varPow 2))
        (mul (negA3Pow (-W)) (TLElem.trace (braidTL (w₁ ++ w₂)))) := by
    rw [← mul_assoc, mul_comm (Integer.neg (negA3Pow (-W))), mul_neg, ← neg_mul, hNegSub, mul_assoc]
  exact hL.trans (hNegTr.trans hR)

/-- Linear vertical reflection `tlFlip : TLElem n → TLElem n` exchanging top and bottom endpoints. -/
private def tlFlip {n : Nat} : TLElem n → TLElem n :=
  TLElem.linExt (fun p => TLElem.single p.flip one)

private theorem trace_tlFlip {n : Nat} (x : TLElem n) :
    TLElem.trace (tlFlip x) = TLElem.trace x := by
  have h1 : TLElem.trace (tlFlip x) = mul one (TLElem.trace x) := by
    unfold tlFlip
    refine TLElem.trace_linExt_scale one (fun p => ?_) x
    rw [TLElem.trace_single, one_mul, one_mul]
    unfold Pairing.tracePoly
    rw [Pairing.flip_loopCount]
  rw [h1, one_mul]

private theorem tlFlip_tlCap {n : Nat} (i : Fin (n - 1)) (x : TLElem n) :
    tlFlip (tlCap i x) = tlCup i (tlFlip x) := by
  unfold tlFlip tlCap tlCup liftPairOp
  rw [TLElem.linExt_comp, TLElem.linExt_comp]
  refine TLElem.linExt_congr (fun p => ?_) x
  rw [TLElem.linExt_single, TLElem.linExt_single, TLElem.scale_one, TLElem.scale_single, mul_one]
  have hF := Pairing.flip_capOp i p
  dsimp only at hF
  rw [hF]

private theorem tlFlip_tlGen {n : Nat} (g : Generator n) (x : TLElem n) :
    tlFlip (tlGen g x) = tlCupGen g (tlFlip x) := by
  unfold tlGen tlCupGen tlFlip
  cases g.sign <;> (
    rw [TLElem.linExt_add, TLElem.linExt_scale, TLElem.linExt_scale]
    exact congrArg (TLElem.add _) (congrArg (TLElem.scale _) (tlFlip_tlCap g.index x)))

private theorem tlFlip_id {n : Nat} : tlFlip (TLElem.id n) = TLElem.id n := by
  unfold tlFlip TLElem.id
  rw [TLElem.linExt_single, TLElem.scale_one, Pairing.flip_idPairing]

private theorem reverse_cons_word {n : Nat} (g : Generator n) (w : Word n) :
    (g :: w).reverse = w.reverse ++ [g] := by
  have hAux : ∀ (xs acc tail : List (Generator n)),
      List.reverseAux xs (acc ++ tail) = List.reverseAux xs acc ++ tail := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons y ys ih => intro acc tail; exact ih (y :: acc) tail
  exact hAux w [] [g]

/-- Reversing a braid word reflects its Temperley–Lieb element vertically (`tlFlip`). -/
private theorem braidTL_reverse {n : Nat} (w : Word n) :
    tlFlip (braidTL w.reverse) = braidTL w := by
  induction w with
  | nil => exact tlFlip_id
  | cons g rest ih =>
      rw [reverse_cons_word]
      unfold braidTL
      rw [tlWord_append]
      change tlFlip (tlGen g (braidTL rest.reverse)) = tlWord rest (tlGen g (TLElem.id n))
      rw [tlFlip_tlGen, ih, tlGen_id_eq_tlCupGen_id, ← tlCupGen_tlWord_comm]
      rfl

/-- Reversing a braid word leaves its Markov trace unchanged. -/
theorem trace_braidTL_reverse {n : Nat} (w : Word n) :
    TLElem.trace (braidTL w.reverse) = TLElem.trace (braidTL w) := by
  rw [← trace_tlFlip (braidTL w.reverse), braidTL_reverse]

private theorem writhe_reverse {n : Nat} : ∀ w : Word n, Word.writhe w.reverse = Word.writhe w
  | [] => rfl
  | g :: rest => by
      rw [reverse_cons_word, Word.writhe_append, writhe_reverse rest, Word.writhe_cons,
          Word.writhe_cons, Word.writhe_nil]
      omega0

private theorem inverse_eq_mirrorWord_reverse {n : Nat} :
    ∀ w : Word n, Word.inverse w = mirrorWord w.reverse
  | [] => rfl
  | g :: rest => by
      rw [Word.inverse_cons, reverse_cons_word, mirrorWord_append,
          inverse_eq_mirrorWord_reverse rest]
      rfl

/-- Reversing a braid word (reversing all link component orientations) preserves `braidJones`. -/
theorem braidJones_reverse {n : Nat} (w : Word n) :
    braidJones ⟨n, w.reverse⟩ = braidJones ⟨n, w⟩ := by
  unfold braidJones
  rw [writhe_reverse, trace_braidTL_reverse]

/-- Mirroring a braid closure inverts `A ↦ A⁻¹` in `braidJones`. -/
theorem braidJones_mirror (c : Closure) :
    braidJones (Markov.mirror c) = invertVar (braidJones c) := by
  unfold braidJones Markov.mirror
  rw [mirrorWord_writhe, braidTL_mirror, TLElem.trace_conjVar,
      invertVar_mul, invertVar_negA3Pow]

/-- Inverting a braid closure (`Markov.invert c`, i.e., `w⁻¹ = mirror(w.reverse)`) inverts the
variable `A ↦ A⁻¹` in `braidJones`, matching mirror reflection. -/
theorem braidJones_invert (c : Closure) :
    braidJones (Markov.invert c) = invertVar (braidJones c) := by
  have hEq : Markov.invert c = Markov.mirror ⟨c.strands, c.word.reverse⟩ := by
    unfold Markov.invert Markov.mirror
    exact congrArg (Closure.mk c.strands) (inverse_eq_mirrorWord_reverse c.word)
  rw [hEq, braidJones_mirror, braidJones_reverse]

/-- Every elementary Markov move (`artin`, `conjugate`, `stabilize`) preserves `braidJones`. -/
theorem braidJones_move {c₁ c₂ : Closure} (m : Markov.Move c₁ c₂) :
    braidJones c₁ = braidJones c₂ := by
  cases m with
  | artin hEq =>
      unfold braidJones braidTL
      rw [Artin.Equivalent.writhe_eq hEq, tlWord_artin hEq (TLElem.id _)]
  | conjugate conj word =>
      unfold braidJones
      have hW : (conj ++ word ++ conj.inverse).writhe = word.writhe := by
        rw [Word.writhe_append, Word.writhe_append, inverse_writhe]; omega0
      rw [hW, trace_conjugate]
  | stabilize _ hPos sign =>
      symm
      unfold braidJones Markov.stabilize
      have hW : Word.writhe (stabilizeWord hPos sign c₁.word) = Word.writhe c₁.word + sign.weight := by
        unfold stabilizeWord
        have hLiftW : ∀ w : Word c₁.strands, Word.writhe (liftWord w) = Word.writhe w := by
          intro w
          induction w with
          | nil => rfl
          | cons g rest ih =>
              change g.weight + Word.writhe (liftWord rest) = g.weight + Word.writhe rest
              rw [ih]
        rw [Word.writhe_append, hLiftW, Word.writhe_cons, Word.writhe_nil]
        change Word.writhe c₁.word + (sign.weight + 0) = _
        omega0
      rw [hW, trace_stabilize hPos sign c₁.word, ← mul_assoc, negA3Pow_add]
      have hExp : -(Word.writhe c₁.word + sign.weight) + sign.weight = -Word.writhe c₁.word := by
        omega0
      rw [hExp]

/-- Full Markov equivalence invariance of `braidJones`: Markov-equivalent braid closures have
identical Jones polynomials. -/
theorem braidJones_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    braidJones c₁ = braidJones c₂ := by
  induction hEq with
  | refl _ => rfl
  | step m => exact braidJones_move m
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Distinct `braidJones` values constructively certify Markov non-equivalence. -/
theorem not_markov_equivalent_of_braidJones_ne {c₁ c₂ : Closure}
    (hNe : braidJones c₁ ≠ braidJones c₂) : ¬ Markov.Equivalent c₁ c₂ :=
  fun hEq => hNe (braidJones_markov hEq)

/-- Constructive Markov chirality obstruction: if `braidJones c ≠ invertVar (braidJones c)`,
then `c` is NOT Markov-equivalent to its mirror image `Markov.mirror c`. -/
theorem not_markov_amphichiral_of_braidJones_ne_invertVar {c : Closure}
    (hNe : braidJones c ≠ invertVar (braidJones c)) :
    ¬ Markov.Equivalent c (Markov.mirror c) := by
  intro hEq
  have hJ := braidJones_markov hEq
  rw [braidJones_mirror] at hJ
  exact hNe hJ

end

end Purelib.Topology.Knot.Braid.TemperleyLieb
