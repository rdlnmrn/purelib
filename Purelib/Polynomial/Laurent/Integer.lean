module

import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Canonical integral Laurent polynomials

Executable, canonical, zero-axiom univariate integral Laurent polynomials `ℤ[A, A⁻¹]`
represented as strictly exponent-sorted lists of nonzero `(exponent, coefficient)` pairs.
Equality is structural and decidable, with proved commutative ring laws, variable
inversion `A ↦ A⁻¹`, support bounds, and span estimates.
-/

namespace Purelib.Polynomial.Laurent.Integer

open Purelib.Data.Int

public section

/-- Checks that a list of `(exponent, coefficient)` pairs is strictly ascending above `prev`
with all coefficients nonzero. -/
@[expose] def isCanonicalFrom (prev : Int) : List (Int × Int) → Bool
  | [] => true
  | (e, c) :: rest => decide (prev < e) && decide (c ≠ 0) && isCanonicalFrom e rest

/-- Checks that a list of `(exponent, coefficient)` pairs is strictly ascending with all
coefficients nonzero. -/
@[expose] def isCanonical : List (Int × Int) → Bool
  | [] => true
  | (e, c) :: rest => decide (c ≠ 0) && isCanonicalFrom e rest

set_option genInjectivity false in
/-- Canonical univariate integral Laurent polynomial in `ℤ[A, A⁻¹]`, stored as a strictly
ascending list of `(exponent, coefficient)` pairs with nonzero coefficients. -/
structure LaurentInt where
  /-- Strictly ascending list of `(exponent, nonzero coefficient)` terms. -/
  terms : List (Int × Int)
  /-- Proof that `terms` is strictly sorted with all coefficients nonzero. -/
  canonical : isCanonical terms = true

/-- Structural extensionality from equality of underlying term lists. -/
theorem LaurentInt.ext_terms {p q : LaurentInt} (h : p.terms = q.terms) : p = q := by
  cases p
  cases q
  dsimp only at h
  subst h
  rfl

/-- Constructive decidable equality on canonical integral Laurent polynomials. -/
instance : DecidableEq LaurentInt := fun p q =>
  match decEq p.terms q.terms with
  | isTrue h => isTrue (LaurentInt.ext_terms h)
  | isFalse h => isFalse (fun hEq => h (congrArg LaurentInt.terms hEq))

/-- Boolean conjunction truth characterization. -/
theorem and_true_iff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | false => exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | true =>
      cases b with
      | false => exact ⟨fun h => (by cases h), fun h => (by cases h.2)⟩
      | true => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem isCanonicalFrom_weaken {a b : Int} (hab : a < b) :
    ∀ {xs : List (Int × Int)}, isCanonicalFrom b xs = true → isCanonicalFrom a xs = true
  | [], _ => rfl
  | (e, _) :: _, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, hNe⟩ := and_true_iff.mp h1
      have hbe : b < e := of_decide_eq_true hLt
      have hae : a < e := by omega0
      exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨decide_eq_true hae, hNe⟩, hRest⟩

/-- Dropping the lower-bound guard of a canonical tail preserves canonical form. -/
theorem isCanonical_of_from {a : Int} :
    ∀ {xs : List (Int × Int)}, isCanonicalFrom a xs = true → isCanonical xs = true
  | [], _ => rfl
  | (_, _) :: _, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨_, hNe⟩ := and_true_iff.mp h1
      exact and_true_iff.mpr ⟨hNe, hRest⟩

private theorem toNat_le_toNat {a b : Int} (hab : a ≤ b) : a.toNat ≤ b.toNat := by
  cases a with
  | ofNat na =>
      cases b with
      | ofNat nb =>
          have hCast : (na : Int) ≤ (nb : Int) := hab
          change na ≤ nb
          omega0
      | negSucc nb =>
          have hCast : (na : Int) ≤ -((nb + 1 : Nat) : Int) := hab
          exact False.elim (by omega0)
  | negSucc na =>
      change 0 ≤ b.toNat
      exact Nat.zero_le _

/-! ## Term-list lookup and algebraic operations -/

/-- Extracts the coefficient of `A^e` from a term list (first matching entry, or `0`). -/
@[expose] def coeffList (e : Int) : List (Int × Int) → Int
  | [] => 0
  | (e', c) :: rest => if e' = e then c else coeffList e rest

private theorem coeffList_cons (e e' c : Int) (rest : List (Int × Int)) :
    coeffList e ((e', c) :: rest) = if e' = e then c else coeffList e rest := rfl

/-- Extracts the coefficient of `A^e` in a canonical Laurent polynomial. -/
@[expose] def coeff (p : LaurentInt) (e : Int) : Int :=
  coeffList e p.terms

private theorem coeffList_eq_zero_of_from_le {prev e : Int} (hle : e ≤ prev) :
    ∀ {xs : List (Int × Int)}, isCanonicalFrom prev xs = true → coeffList e xs = 0
  | [], _ => rfl
  | (e', _) :: rest, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, _⟩ := and_true_iff.mp h1
      have hprev : prev < e' := of_decide_eq_true hLt
      have hNe : e' ≠ e := fun _ => by omega0
      rw [coeffList_cons, ite_eq_right hNe]
      exact coeffList_eq_zero_of_from_le (by omega0) hRest

/-- Coefficient-wise extensionality for canonical term lists. -/
theorem terms_ext_of_coeffList :
    ∀ {xs ys : List (Int × Int)}, isCanonical xs = true → isCanonical ys = true →
      (∀ e : Int, coeffList e xs = coeffList e ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], (e, c) :: _, _, hy, h => by
      have ⟨hNe, _⟩ := and_true_iff.mp hy
      have hc : c ≠ 0 := of_decide_eq_true hNe
      have hAt := h e
      rw [coeffList_cons, ite_eq_left rfl] at hAt
      exact False.elim (hc hAt.symm)
  | (e, c) :: _, [], hx, _, h => by
      have ⟨hNe, _⟩ := and_true_iff.mp hx
      have hc : c ≠ 0 := of_decide_eq_true hNe
      have hAt := h e
      rw [coeffList_cons, ite_eq_left rfl] at hAt
      exact False.elim (hc hAt)
  | (e1, c1) :: r1, (e2, c2) :: r2, hx, hy, h => by
      have ⟨hNe1, hFrom1⟩ := and_true_iff.mp hx
      have ⟨hNe2, hFrom2⟩ := and_true_iff.mp hy
      have hc1 : c1 ≠ 0 := of_decide_eq_true hNe1
      have hc2 : c2 ≠ 0 := of_decide_eq_true hNe2
      by_cases h12 : e1 < e2
      · have hAt := h e1
        rw [coeffList_cons, ite_eq_left rfl, coeffList_cons, ite_eq_right (by omega0 : e2 ≠ e1)] at hAt
        have hZero := coeffList_eq_zero_of_from_le (by omega0 : e1 ≤ e2) hFrom2
        rw [hZero] at hAt
        exact False.elim (hc1 hAt)
      · by_cases h21 : e2 < e1
        · have hAt := h e2
          rw [coeffList_cons, ite_eq_right (by omega0 : e1 ≠ e2), coeffList_cons, ite_eq_left rfl] at hAt
          have hZero := coeffList_eq_zero_of_from_le (by omega0 : e2 ≤ e1) hFrom1
          rw [hZero] at hAt
          exact False.elim (hc2 hAt.symm)
        · have hEqE : e1 = e2 := by omega0
          subst hEqE
          have hAt := h e1
          rw [coeffList_cons, ite_eq_left rfl, coeffList_cons, ite_eq_left rfl] at hAt
          subst hAt
          have hRest : r1 = r2 := terms_ext_of_coeffList (isCanonical_of_from hFrom1)
            (isCanonical_of_from hFrom2) (fun e => by
              by_cases he : e1 = e
              · subst he
                rw [coeffList_eq_zero_of_from_le (by omega0 : e1 ≤ e1) hFrom1,
                    coeffList_eq_zero_of_from_le (by omega0 : e1 ≤ e1) hFrom2]
              · have hE := h e
                rw [coeffList_cons, ite_eq_right he, coeffList_cons, ite_eq_right he] at hE
                exact hE)
          rw [hRest]

/-- Coefficient-wise extensionality for canonical integral Laurent polynomials. -/
theorem ext {p q : LaurentInt} (h : ∀ e : Int, coeff p e = coeff q e) : p = q :=
  LaurentInt.ext_terms (terms_ext_of_coeffList p.canonical q.canonical h)

/-! ## Constants, monomials, negation, scaling, and shifting -/

/-- The zero Laurent polynomial `0`. -/
@[expose] def zero : LaurentInt := ⟨[], rfl⟩

/-- The unit Laurent polynomial `1 = A^0`. -/
@[expose] def one : LaurentInt := ⟨[(0, 1)], rfl⟩

/-- The monomial `c · A^e`. -/
@[expose] def monomial (c e : Int) : LaurentInt :=
  if hc : c = 0 then zero
  else ⟨[(e, c)], and_true_iff.mpr ⟨decide_eq_true hc, rfl⟩⟩

/-- The Laurent monomial `A^e`. -/
@[expose] def varPow (e : Int) : LaurentInt :=
  ⟨[(e, 1)], rfl⟩

/-- Embeds an integer `c` as the constant Laurent polynomial `c · A^0`. -/
@[expose] def ofInt (c : Int) : LaurentInt :=
  monomial c 0

/-- Returns `true` iff the polynomial is zero. -/
@[expose] def isZero (p : LaurentInt) : Bool :=
  p.terms.isEmpty

/-- Coefficient of `zero`. -/
theorem coeff_zero (e : Int) : coeff zero e = 0 := rfl

/-- Coefficient of `one`. -/
theorem coeff_one (e : Int) : coeff one e = if (0 : Int) = e then 1 else 0 := rfl

/-- Coefficient of `monomial c e`. -/
theorem coeff_monomial (c e k : Int) : coeff (monomial c e) k = if e = k then c else 0 := by
  unfold monomial
  split
  · rename_i hc
    subst hc
    change (0 : Int) = if e = k then 0 else 0
    by_cases h : e = k
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
  · rfl

/-- Coefficient of `varPow e`. -/
theorem coeff_varPow (e k : Int) : coeff (varPow e) k = if e = k then 1 else 0 := rfl

/-- Negates every coefficient in a term list. -/
@[expose] def negTerms : List (Int × Int) → List (Int × Int)
  | [] => []
  | (e, c) :: rest => (e, -c) :: negTerms rest

private theorem negTerms_canonicalFrom (prev : Int) :
    ∀ {xs : List (Int × Int)}, isCanonicalFrom prev xs = true → isCanonicalFrom prev (negTerms xs) = true
  | [], _ => rfl
  | (e, c) :: rest, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, hNe⟩ := and_true_iff.mp h1
      have hc : c ≠ 0 := of_decide_eq_true hNe
      have hNeg : -c ≠ 0 := fun h0 => hc (by omega0)
      exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hLt, decide_eq_true hNeg⟩, negTerms_canonicalFrom e hRest⟩

/-- `negTerms` preserves canonical form. -/
theorem negTerms_canonical :
    ∀ {xs : List (Int × Int)}, isCanonical xs = true → isCanonical (negTerms xs) = true
  | [], _ => rfl
  | (e, c) :: rest, h => by
      have ⟨hNe, hRest⟩ := and_true_iff.mp h
      have hc : c ≠ 0 := of_decide_eq_true hNe
      have hNeg : -c ≠ 0 := fun h0 => hc (by omega0)
      exact and_true_iff.mpr ⟨decide_eq_true hNeg, negTerms_canonicalFrom e hRest⟩

private theorem coeffList_negTerms (e : Int) :
    ∀ xs : List (Int × Int), coeffList e (negTerms xs) = -(coeffList e xs)
  | [] => rfl
  | (e', c) :: rest => by
      change coeffList e ((e', -c) :: negTerms rest) = -(coeffList e ((e', c) :: rest))
      rw [coeffList_cons, coeffList_cons]
      by_cases h : e' = e
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]; exact coeffList_negTerms e rest

/-- Additive inverse `-p`. -/
@[expose] def neg (p : LaurentInt) : LaurentInt :=
  ⟨negTerms p.terms, negTerms_canonical p.canonical⟩

/-- Coefficient of `-p`. -/
theorem coeff_neg (p : LaurentInt) (e : Int) : coeff (neg p) e = -(coeff p e) :=
  coeffList_negTerms e p.terms

/-- Multiplies every term `(e', c')` by `(c, e)` producing `(e + e', c * c')`, assuming `c ≠ 0`. -/
@[expose] def mulMonomialTerms (c e : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | (e', c') :: rest => (e + e', c * c') :: mulMonomialTerms c e rest

private theorem mulMonomialTerms_canonicalFrom {c e : Int} (hc : c ≠ 0) (prev : Int) :
    ∀ {xs : List (Int × Int)}, isCanonicalFrom prev xs = true →
      isCanonicalFrom (e + prev) (mulMonomialTerms c e xs) = true
  | [], _ => rfl
  | (e', c') :: rest, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, hNe⟩ := and_true_iff.mp h1
      have hP : prev < e' := of_decide_eq_true hLt
      have hc' : c' ≠ 0 := of_decide_eq_true hNe
      exact and_true_iff.mpr ⟨and_true_iff.mpr
        ⟨decide_eq_true (by omega0 : e + prev < e + e'), decide_eq_true (Arithmetic.mul_ne_zero hc hc')⟩,
        mulMonomialTerms_canonicalFrom hc e' hRest⟩

/-- `mulMonomialTerms` preserves canonical form for nonzero scalars. -/
theorem mulMonomialTerms_canonical {c e : Int} (hc : c ≠ 0) :
    ∀ {xs : List (Int × Int)}, isCanonical xs = true → isCanonical (mulMonomialTerms c e xs) = true
  | [], _ => rfl
  | (e', c') :: rest, h => by
      have ⟨hNe, hRest⟩ := and_true_iff.mp h
      have hc' : c' ≠ 0 := of_decide_eq_true hNe
      exact and_true_iff.mpr ⟨decide_eq_true (Arithmetic.mul_ne_zero hc hc'),
        mulMonomialTerms_canonicalFrom hc e' hRest⟩

private theorem coeffList_mulMonomialTerms (c e k : Int) :
    ∀ xs : List (Int × Int), coeffList k (mulMonomialTerms c e xs) = c * coeffList (k - e) xs
  | [] => by change (0 : Int) = c * 0; exact (Int.mul_zero c).symm
  | (e', c') :: rest => by
      change coeffList k ((e + e', c * c') :: mulMonomialTerms c e rest) = _
      rw [coeffList_cons, coeffList_cons]
      by_cases h : e' = k - e
      · have h2 : e + e' = k := by omega0
        rw [ite_eq_left h2, ite_eq_left h]
      · have h2 : e + e' ≠ k := by omega0
        rw [ite_eq_right h2, ite_eq_right h]
        exact coeffList_mulMonomialTerms c e k rest

/-- Multiplies `p` by the monomial `c · A^e`. -/
@[expose] def mulMonomial (c e : Int) (p : LaurentInt) : LaurentInt :=
  if hc : c = 0 then zero
  else ⟨mulMonomialTerms c e p.terms, mulMonomialTerms_canonical hc p.canonical⟩

/-- Coefficient of `mulMonomial c e p`. -/
theorem coeff_mulMonomial (c e : Int) (p : LaurentInt) (k : Int) :
    coeff (mulMonomial c e p) k = c * coeff p (k - e) := by
  unfold mulMonomial
  split
  · rename_i hc; subst hc; exact (Arithmetic.zero_mul _).symm
  · exact coeffList_mulMonomialTerms c e k p.terms

/-- Scales `p` by an integer `c`. -/
@[expose] def scale (c : Int) (p : LaurentInt) : LaurentInt :=
  mulMonomial c 0 p

/-- Shifts exponents of `p` by `d` (multiplication by `A^d`). -/
@[expose] def shift (d : Int) (p : LaurentInt) : LaurentInt :=
  mulMonomial 1 d p

/-- Coefficient of `scale c p`. -/
theorem coeff_scale (c : Int) (p : LaurentInt) (k : Int) :
    coeff (scale c p) k = c * coeff p k := by
  unfold scale
  rw [coeff_mulMonomial, Arithmetic.sub_zero]

/-- Coefficient of `shift d p`. -/
theorem coeff_shift (d : Int) (p : LaurentInt) (k : Int) :
    coeff (shift d p) k = coeff p (k - d) := by
  unfold shift
  rw [coeff_mulMonomial, Int.one_mul]

/-! ## Addition via structurally recursive sorted merge -/

/-- Structural inner merge inserting head `(e1, c1)` with tail continuation `recTail` into `ys`. -/
@[expose] def addTermsInsert (e1 c1 : Int) (r1 : List (Int × Int))
    (recTail : List (Int × Int) → List (Int × Int)) : List (Int × Int) → List (Int × Int)
  | [] => (e1, c1) :: r1
  | (e2, c2) :: r2 =>
      if e1 < e2 then
        (e1, c1) :: recTail ((e2, c2) :: r2)
      else if e2 < e1 then
        (e2, c2) :: addTermsInsert e1 c1 r1 recTail r2
      else
        let s := c1 + c2
        if s = 0 then recTail r2 else (e1, s) :: recTail r2

private theorem addTermsInsert_cons (e1 c1 : Int) (r1 : List (Int × Int))
    (recTail : List (Int × Int) → List (Int × Int)) (e2 c2 : Int) (r2 : List (Int × Int)) :
    addTermsInsert e1 c1 r1 recTail ((e2, c2) :: r2) =
      if e1 < e2 then
        (e1, c1) :: recTail ((e2, c2) :: r2)
      else if e2 < e1 then
        (e2, c2) :: addTermsInsert e1 c1 r1 recTail r2
      else
        let s := c1 + c2
        if s = 0 then recTail r2 else (e1, s) :: recTail r2 := rfl

/-- Structurally recursive sorted merge of two canonical term lists. -/
@[expose] def addTerms : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], ys => ys
  | (e1, c1) :: r1, ys => addTermsInsert e1 c1 r1 (addTerms r1) ys

private theorem addTerms_canonicalFrom :
    ∀ (xs ys : List (Int × Int)) (prev : Int),
      isCanonicalFrom prev xs = true → isCanonicalFrom prev ys = true →
      isCanonicalFrom prev (addTerms xs ys) = true
  | [], _, _, _, hy => hy
  | (e1, c1) :: r1, ys, prev, hx, hy => by
      induction ys generalizing prev with
      | nil => exact hx
      | cons t2 r2 ihY =>
          rcases t2 with ⟨e2, c2⟩
          have ⟨hx1, hxR⟩ := and_true_iff.mp hx
          have ⟨hLt1, hNe1⟩ := and_true_iff.mp hx1
          have hp1 : prev < e1 := of_decide_eq_true hLt1
          have ⟨hy1, hyR⟩ := and_true_iff.mp hy
          have ⟨hLt2, hNe2⟩ := and_true_iff.mp hy1
          change isCanonicalFrom prev (addTermsInsert e1 c1 r1 (addTerms r1) ((e2, c2) :: r2)) = true
          rw [addTermsInsert_cons]
          by_cases h12 : e1 < e2
          · rw [ite_eq_left h12]
            have hyFrom1 : isCanonicalFrom e1 ((e2, c2) :: r2) = true :=
              and_true_iff.mpr ⟨and_true_iff.mpr ⟨decide_eq_true h12, hNe2⟩, hyR⟩
            exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hLt1, hNe1⟩,
              addTerms_canonicalFrom r1 ((e2, c2) :: r2) e1 hxR hyFrom1⟩
          · rw [ite_eq_right h12]
            by_cases h21 : e2 < e1
            · rw [ite_eq_left h21]
              have hxFrom2 : isCanonicalFrom e2 ((e1, c1) :: r1) = true :=
                and_true_iff.mpr ⟨and_true_iff.mpr ⟨decide_eq_true h21, hNe1⟩, hxR⟩
              exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hLt2, hNe2⟩,
                ihY e2 hxFrom2 hyR⟩
            · rw [ite_eq_right h21]
              have hEqE : e1 = e2 := by omega0
              subst hEqE
              dsimp only
              by_cases hSum : c1 + c2 = 0
              · rw [ite_eq_left hSum]
                exact isCanonicalFrom_weaken hp1 (addTerms_canonicalFrom r1 r2 e1 hxR hyR)
              · rw [ite_eq_right hSum]
                exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hLt1, decide_eq_true hSum⟩,
                  addTerms_canonicalFrom r1 r2 e1 hxR hyR⟩

/-- `addTerms` preserves canonical form. -/
theorem addTerms_canonical :
    ∀ (xs ys : List (Int × Int)),
      isCanonical xs = true → isCanonical ys = true → isCanonical (addTerms xs ys) = true
  | [], _, _, hy => hy
  | (e1, c1) :: r1, ys, hx, hy => by
      have ⟨hNe1, hxR⟩ := and_true_iff.mp hx
      cases ys with
      | nil => exact hx
      | cons t2 r2 =>
          rcases t2 with ⟨e2, c2⟩
          have ⟨hNe2, hyR⟩ := and_true_iff.mp hy
          change isCanonical (addTermsInsert e1 c1 r1 (addTerms r1) ((e2, c2) :: r2)) = true
          rw [addTermsInsert_cons]
          by_cases h12 : e1 < e2
          · rw [ite_eq_left h12]
            have hyFrom1 : isCanonicalFrom e1 ((e2, c2) :: r2) = true :=
              and_true_iff.mpr ⟨and_true_iff.mpr ⟨decide_eq_true h12, hNe2⟩, hyR⟩
            exact and_true_iff.mpr ⟨hNe1, addTerms_canonicalFrom r1 ((e2, c2) :: r2) e1 hxR hyFrom1⟩
          · rw [ite_eq_right h12]
            by_cases h21 : e2 < e1
            · rw [ite_eq_left h21]
              have hxFrom2 : isCanonicalFrom e2 ((e1, c1) :: r1) = true :=
                and_true_iff.mpr ⟨and_true_iff.mpr ⟨decide_eq_true h21, hNe1⟩, hxR⟩
              exact and_true_iff.mpr ⟨hNe2, addTerms_canonicalFrom ((e1, c1) :: r1) r2 e2 hxFrom2 hyR⟩
            · rw [ite_eq_right h21]
              have hEqE : e1 = e2 := by omega0
              subst hEqE
              dsimp only
              by_cases hSum : c1 + c2 = 0
              · rw [ite_eq_left hSum]
                exact isCanonical_of_from (addTerms_canonicalFrom r1 r2 e1 hxR hyR)
              · rw [ite_eq_right hSum]
                exact and_true_iff.mpr ⟨decide_eq_true hSum, addTerms_canonicalFrom r1 r2 e1 hxR hyR⟩

private theorem coeffList_addTerms (e : Int) :
    ∀ (xs ys : List (Int × Int)),
      isCanonical xs = true → isCanonical ys = true →
      coeffList e (addTerms xs ys) = coeffList e xs + coeffList e ys
  | [], ys, _, _ => by change coeffList e ys = 0 + coeffList e ys; exact (Arithmetic.zero_add _).symm
  | (e1, c1) :: r1, ys, hx, hy => by
      have ⟨_, hxR⟩ := and_true_iff.mp hx
      induction ys with
      | nil =>
          change coeffList e ((e1, c1) :: r1) = coeffList e ((e1, c1) :: r1) + 0
          omega0
      | cons t2 r2 ihY =>
          rcases t2 with ⟨e2, c2⟩
          have ⟨_, hyR⟩ := and_true_iff.mp hy
          change coeffList e (addTermsInsert e1 c1 r1 (addTerms r1) ((e2, c2) :: r2)) = _
          rw [addTermsInsert_cons]
          by_cases h12 : e1 < e2
          · rw [ite_eq_left h12, coeffList_cons, coeffList_cons]
            by_cases he : e1 = e
            · subst he
              rw [ite_eq_left rfl, ite_eq_left rfl, coeffList_cons, ite_eq_right (by omega0 : e2 ≠ e1),
                  coeffList_eq_zero_of_from_le (by omega0 : e1 ≤ e2) hyR]
              omega0
            · rw [ite_eq_right he, ite_eq_right he]
              exact coeffList_addTerms e r1 ((e2, c2) :: r2) (isCanonical_of_from hxR) hy
          · rw [ite_eq_right h12]
            by_cases h21 : e2 < e1
            · rw [ite_eq_left h21, coeffList_cons, coeffList_cons e e2 c2 r2]
              by_cases he : e2 = e
              · subst he
                rw [ite_eq_left rfl, ite_eq_left rfl, coeffList_cons, ite_eq_right (by omega0 : e1 ≠ e2),
                    coeffList_eq_zero_of_from_le (by omega0 : e2 ≤ e1) hxR]
                omega0
              · rw [ite_eq_right he, ite_eq_right he]
                exact ihY (isCanonical_of_from hyR)
            · rw [ite_eq_right h21]
              have hEqE : e1 = e2 := by omega0
              subst hEqE
              dsimp only
              by_cases hSum : c1 + c2 = 0
              · rw [ite_eq_left hSum, coeffList_cons e e1 c1 r1, coeffList_cons e e1 c2 r2]
                by_cases he : e1 = e
                · subst he
                  rw [ite_eq_left rfl, ite_eq_left rfl, hSum]
                  exact coeffList_eq_zero_of_from_le (by omega0 : e1 ≤ e1)
                    (addTerms_canonicalFrom r1 r2 e1 hxR hyR)
                · rw [ite_eq_right he, ite_eq_right he]
                  exact coeffList_addTerms e r1 r2 (isCanonical_of_from hxR) (isCanonical_of_from hyR)
              · rw [ite_eq_right hSum, coeffList_cons, coeffList_cons e e1 c1 r1, coeffList_cons e e1 c2 r2]
                by_cases he : e1 = e
                · rw [ite_eq_left he, ite_eq_left he, ite_eq_left he]
                · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he]
                  exact coeffList_addTerms e r1 r2 (isCanonical_of_from hxR) (isCanonical_of_from hyR)

/-- Addition of two canonical integral Laurent polynomials. -/
@[expose] def add (p q : LaurentInt) : LaurentInt :=
  ⟨addTerms p.terms q.terms, addTerms_canonical p.terms q.terms p.canonical q.canonical⟩

/-- Subtraction `p - q`. -/
@[expose] def sub (p q : LaurentInt) : LaurentInt :=
  add p (neg q)

/-- Coefficient of `add p q`. -/
theorem coeff_add (p q : LaurentInt) (e : Int) : coeff (add p q) e = coeff p e + coeff q e :=
  coeffList_addTerms e p.terms q.terms p.canonical q.canonical

/-- Coefficient of `sub p q`. -/
theorem coeff_sub (p q : LaurentInt) (e : Int) : coeff (sub p q) e = coeff p e - coeff q e := by
  unfold sub
  rw [coeff_add, coeff_neg]
  omega0

/-! ## Multiplication and exponentiation -/

/-- Term-list convolution producing a canonical Laurent polynomial. -/
@[expose] def mulAux : List (Int × Int) → LaurentInt → LaurentInt
  | [], _ => zero
  | (e, c) :: rest, q => add (mulMonomial c e q) (mulAux rest q)

/-- Multiplication of two canonical integral Laurent polynomials. -/
@[expose] def mul (p q : LaurentInt) : LaurentInt :=
  mulAux p.terms q

/-- Integer sum of `f` over a list. -/
@[expose] def sumList {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumList f xs

private theorem sumList_cons {α : Type} (f : α → Int) (x : α) (xs : List α) :
    sumList f (x :: xs) = f x + sumList f xs := rfl

private theorem sumList_add {α : Type} (f g : α → Int) :
    ∀ xs : List α, sumList (fun x => f x + g x) xs = sumList f xs + sumList g xs
  | [] => rfl
  | x :: xs => by
      rw [sumList_cons, sumList_cons, sumList_cons, sumList_add f g xs]
      omega0

private theorem sumList_mul_left {α : Type} (k : Int) (f : α → Int) :
    ∀ xs : List α, sumList (fun x => k * f x) xs = k * sumList f xs
  | [] => (Int.mul_zero k).symm
  | x :: xs => by
      rw [sumList_cons, sumList_cons, sumList_mul_left k f xs, Arithmetic.mul_add]

private theorem sumList_congr {α : Type} {f g : α → Int} (h : ∀ x, f x = g x) :
    ∀ xs : List α, sumList f xs = sumList g xs
  | [] => rfl
  | x :: xs => by rw [sumList_cons, sumList_cons, h x, sumList_congr h xs]

private theorem sumList_append {α : Type} (f : α → Int) :
    ∀ (as bs : List α), sumList f (as ++ bs) = sumList f as + sumList f bs
  | [], bs => (Arithmetic.zero_add _).symm
  | a :: as, bs => by
      change sumList f (a :: (as ++ bs)) = _
      rw [sumList_cons, sumList_cons, sumList_append f as bs]
      omega0

private theorem sumList_swap {α β : Type} (f : α → β → Int) :
    ∀ (xs : List α) (ys : List β),
      sumList (fun x => sumList (fun y => f x y) ys) xs =
      sumList (fun y => sumList (fun x => f x y) xs) ys
  | [], ys => by
      change (0 : Int) = sumList (fun _ => 0) ys
      induction ys with
      | nil => rfl
      | cons y ys ih => rw [sumList_cons, ← ih]; rfl
  | x :: xs, ys => by
      rw [sumList_cons, sumList_swap f xs ys, ← sumList_add]
      exact sumList_congr (fun _ => rfl) ys

private theorem coeffList_eq_sumList (e : Int) :
    ∀ {xs : List (Int × Int)}, isCanonical xs = true →
      coeffList e xs = sumList (fun t => if t.1 = e then t.2 else 0) xs
  | [], _ => rfl
  | (e', c') :: rest, h => by
      have ⟨_, hFrom⟩ := and_true_iff.mp h
      rw [coeffList_cons, sumList_cons]
      by_cases he : e' = e
      · subst he
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hRest := coeffList_eq_sumList e' (isCanonical_of_from hFrom)
        rw [coeffList_eq_zero_of_from_le (by omega0 : e' ≤ e') hFrom] at hRest
        rw [← hRest]
        omega0
      · rw [ite_eq_right he, ite_eq_right he, Arithmetic.zero_add]
        exact coeffList_eq_sumList e (isCanonical_of_from hFrom)

private theorem coeff_mulAux (q : LaurentInt) (e : Int) :
    ∀ xs : List (Int × Int),
      coeff (mulAux xs q) e = sumList (fun t => t.2 * coeff q (e - t.1)) xs
  | [] => rfl
  | (ep, cp) :: rest => by
      change coeff (add (mulMonomial cp ep q) (mulAux rest q)) e = _
      rw [sumList_cons, coeff_add, coeff_mulMonomial, coeff_mulAux q e rest]

/-- Coefficient formula for `mul p q` as a finite convolution over `p.terms`. -/
theorem coeff_mul (p q : LaurentInt) (e : Int) :
    coeff (mul p q) e = sumList (fun t => t.2 * coeff q (e - t.1)) p.terms :=
  coeff_mulAux q e p.terms

/-- Double-sum coefficient formula for `mul p q`. -/
theorem coeff_mul_doubleSum (p q : LaurentInt) (e : Int) :
    coeff (mul p q) e =
      sumList (fun tp => sumList (fun tq => if tp.1 + tq.1 = e then tp.2 * tq.2 else 0) q.terms) p.terms := by
  rw [coeff_mul]
  refine sumList_congr (fun tp => ?_) p.terms
  change tp.2 * coeffList (e - tp.1) q.terms = _
  rw [coeffList_eq_sumList (e - tp.1) q.canonical, ← sumList_mul_left]
  refine sumList_congr (fun tq => ?_) q.terms
  by_cases h : tq.1 = e - tp.1
  · have h2 : tp.1 + tq.1 = e := by omega0
    rw [ite_eq_left h, ite_eq_left h2]
  · have h2 : tp.1 + tq.1 ≠ e := by omega0
    rw [ite_eq_right h, ite_eq_right h2, Int.mul_zero]

/-- Natural-number power `p^n`. -/
@[expose] def pow (p : LaurentInt) : Nat → LaurentInt
  | 0 => one
  | n + 1 => mul p (pow p n)

/-! ## Ring instances and algebraic laws -/

instance : Zero LaurentInt := ⟨zero⟩
instance : One LaurentInt := ⟨one⟩
instance : Neg LaurentInt := ⟨neg⟩
instance : Add LaurentInt := ⟨add⟩
instance : Sub LaurentInt := ⟨sub⟩
instance : Mul LaurentInt := ⟨mul⟩
instance : Pow LaurentInt Nat := ⟨pow⟩

/-- Commutativity of addition. -/
theorem add_comm (p q : LaurentInt) : add p q = add q p :=
  ext (fun e => by rw [coeff_add, coeff_add, Arithmetic.add_comm])

/-- Associativity of addition. -/
theorem add_assoc (p q r : LaurentInt) : add (add p q) r = add p (add q r) :=
  ext (fun e => by rw [coeff_add, coeff_add, coeff_add, coeff_add]; omega0)

/-- Left identity of addition. -/
theorem zero_add (p : LaurentInt) : add zero p = p :=
  ext (fun e => by rw [coeff_add, coeff_zero, Arithmetic.zero_add])

/-- Right identity of addition. -/
theorem add_zero (p : LaurentInt) : add p zero = p :=
  ext (fun e => by rw [coeff_add, coeff_zero]; omega0)

/-- Right additive inverse. -/
theorem add_neg (p : LaurentInt) : add p (neg p) = zero :=
  ext (fun e => by rw [coeff_add, coeff_neg, coeff_zero]; omega0)

/-- Left additive inverse. -/
theorem neg_add_cancel (p : LaurentInt) : add (neg p) p = zero :=
  ext (fun e => by rw [coeff_add, coeff_neg, coeff_zero]; omega0)

/-- Double negation. -/
theorem neg_neg (p : LaurentInt) : neg (neg p) = p :=
  ext (fun e => by rw [coeff_neg, coeff_neg]; omega0)

/-- Negation distributes over addition. -/
theorem neg_add (p q : LaurentInt) : neg (add p q) = add (neg p) (neg q) :=
  ext (fun e => by rw [coeff_neg, coeff_add, coeff_add, coeff_neg, coeff_neg]; omega0)

/-- Subtraction expressed as addition with negation. -/
theorem sub_eq_add_neg (p q : LaurentInt) : sub p q = add p (neg q) := rfl

/-- Commutativity of multiplication. -/
theorem mul_comm (p q : LaurentInt) : mul p q = mul q p := by
  refine ext (fun e => ?_)
  rw [coeff_mul_doubleSum p q e, coeff_mul_doubleSum q p e, sumList_swap]
  refine sumList_congr (fun tq => sumList_congr (fun tp => ?_) p.terms) q.terms
  by_cases h : tp.1 + tq.1 = e
  · have h2 : tq.1 + tp.1 = e := by omega0
    rw [ite_eq_left h, ite_eq_left h2, Arithmetic.mul_comm]
  · have h2 : tq.1 + tp.1 ≠ e := by omega0
    rw [ite_eq_right h, ite_eq_right h2]

/-- Left zero of multiplication. -/
theorem zero_mul (p : LaurentInt) : mul zero p = zero := rfl

/-- Right zero of multiplication. -/
theorem mul_zero (p : LaurentInt) : mul p zero = zero :=
  (mul_comm p zero).trans (zero_mul p)

/-- Left identity of multiplication. -/
theorem one_mul (p : LaurentInt) : mul one p = p :=
  ext (fun e => by
    rw [coeff_mul]
    change 1 * coeff p (e - 0) + 0 = coeff p e
    rw [Arithmetic.sub_zero, Int.one_mul]
    omega0)

/-- Right identity of multiplication. -/
theorem mul_one (p : LaurentInt) : mul p one = p :=
  (mul_comm p one).trans (one_mul p)

/-- Left distributivity of multiplication over addition. -/
theorem mul_add (p q r : LaurentInt) : mul p (add q r) = add (mul p q) (mul p r) := by
  refine ext (fun e => ?_)
  rw [coeff_mul, coeff_add, coeff_mul, coeff_mul, ← sumList_add]
  refine sumList_congr (fun t => ?_) p.terms
  rw [coeff_add, Arithmetic.mul_add]

/-- Right distributivity of multiplication over addition. -/
theorem add_mul (p q r : LaurentInt) : mul (add p q) r = add (mul p r) (mul q r) := by
  rw [mul_comm (add p q) r, mul_add, mul_comm r p, mul_comm r q]

/-- Multiplication by a monomial commutes with multiplication on the right. -/
theorem mulMonomial_mul (c e : Int) (q r : LaurentInt) :
    mul (mulMonomial c e q) r = mulMonomial c e (mul q r) := by
  refine ext (fun k => ?_)
  rw [mul_comm (mulMonomial c e q) r, mul_comm q r, coeff_mul, coeff_mulMonomial, coeff_mul, ← sumList_mul_left]
  refine sumList_congr (fun t => ?_) r.terms
  rw [coeff_mulMonomial]
  have hSub : k - t.1 - e = k - e - t.1 := by omega0
  rw [hSub, ← Arithmetic.mul_assoc, Arithmetic.mul_comm t.2 c, Arithmetic.mul_assoc]

private theorem mul_mulAux_assoc (q r : LaurentInt) :
    ∀ xs : List (Int × Int), mul (mulAux xs q) r = mulAux xs (mul q r)
  | [] => zero_mul r
  | (e, c) :: rest => by
      change mul (add (mulMonomial c e q) (mulAux rest q)) r =
        add (mulMonomial c e (mul q r)) (mulAux rest (mul q r))
      rw [add_mul, mulMonomial_mul, mul_mulAux_assoc q r rest]

/-- Associativity of multiplication. -/
theorem mul_assoc (p q r : LaurentInt) : mul (mul p q) r = mul p (mul q r) :=
  mul_mulAux_assoc q r p.terms

/-- Multiplication by `monomial c e` equals `mulMonomial c e`. -/
theorem monomial_mul (c e : Int) (p : LaurentInt) : mul (monomial c e) p = mulMonomial c e p := by
  refine ext (fun k => ?_)
  rw [coeff_mulMonomial, mul_comm, coeff_mul]
  change sumList (fun t => t.2 * coeff (monomial c e) (k - t.1)) p.terms = c * coeffList (k - e) p.terms
  rw [coeffList_eq_sumList (k - e) p.canonical, ← sumList_mul_left]
  refine sumList_congr (fun t => ?_) p.terms
  rw [coeff_monomial]
  by_cases h : e = k - t.1
  · have h2 : t.1 = k - e := by omega0
    rw [ite_eq_left h, ite_eq_left h2, Arithmetic.mul_comm]
  · have h2 : t.1 ≠ k - e := by omega0
    rw [ite_eq_right h, ite_eq_right h2, Int.mul_zero, Int.mul_zero]

/-- Negation on the left of a product. -/
theorem neg_mul (p q : LaurentInt) : mul (neg p) q = neg (mul p q) := by
  refine ext (fun e => ?_)
  rw [mul_comm (neg p) q, mul_comm p q, coeff_mul, coeff_neg, coeff_mul]
  have hEq : sumList (fun t => t.2 * coeff (neg p) (e - t.1)) q.terms =
      sumList (fun t => (-1) * (t.2 * coeff p (e - t.1))) q.terms :=
    sumList_congr (fun t => by
      rw [coeff_neg, Arithmetic.mul_neg, Arithmetic.neg_one_mul]) q.terms
  rw [hEq, sumList_mul_left, Arithmetic.neg_one_mul]

/-- Negation on the right of a product. -/
theorem mul_neg (p q : LaurentInt) : mul p (neg q) = neg (mul p q) := by
  rw [mul_comm p (neg q), neg_mul, mul_comm q p]

/-- Product of two monomials. -/
theorem monomial_mul_monomial (c1 e1 c2 e2 : Int) :
    mul (monomial c1 e1) (monomial c2 e2) = monomial (c1 * c2) (e1 + e2) := by
  refine ext (fun k => ?_)
  rw [monomial_mul, coeff_mulMonomial, coeff_monomial, coeff_monomial]
  by_cases h : e2 = k - e1
  · have h2 : e1 + e2 = k := by omega0
    rw [ite_eq_left h, ite_eq_left h2]
  · have h2 : e1 + e2 ≠ k := by omega0
    rw [ite_eq_right h, ite_eq_right h2, Int.mul_zero]

/-- Product of two powers of `A`. -/
theorem varPow_mul (e1 e2 : Int) : mul (varPow e1) (varPow e2) = varPow (e1 + e2) := by
  refine ext (fun k => ?_)
  have h1 : varPow e1 = monomial 1 e1 := ext (fun _ => rfl)
  have h2 : varPow e2 = monomial 1 e2 := ext (fun _ => rfl)
  have h3 : varPow (e1 + e2) = monomial 1 (e1 + e2) := ext (fun _ => rfl)
  rw [h1, h2, h3, monomial_mul_monomial, Int.one_mul]

/-- Zero power equals `one`. -/
theorem pow_zero (p : LaurentInt) : pow p 0 = one := rfl

/-- Successor power formula. -/
theorem pow_succ (p : LaurentInt) (n : Nat) : pow p (n + 1) = mul p (pow p n) := rfl

/-- Additive law for natural powers. -/
theorem pow_add (p : LaurentInt) (a b : Nat) : pow p (a + b) = mul (pow p a) (pow p b) := by
  induction a with
  | zero => rw [Nat.zero_add, pow_zero, one_mul]
  | succ a ih => rw [Nat.succ_add, pow_succ, pow_succ, ih, mul_assoc]

/-- Power of `one` is `one`. -/
theorem one_pow (n : Nat) : pow one n = one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, one_mul]

/-! ## Variable inversion `A ↦ A⁻¹` (mirror symmetry) -/

/-- Reverses and negates exponents of a term list by direct structural recursion. -/
@[expose] def invertTerms : List (Int × Int) → List (Int × Int)
  | [] => []
  | (e, c) :: rest => invertTerms rest ++ [(-e, c)]

private theorem mem_append_elim {α : Type} {x : α} :
    ∀ {as bs : List α}, x ∈ as ++ bs → x ∈ as ∨ x ∈ bs
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
      cases h with
      | head => exact Or.inl List.mem_cons_self
      | tail _ hIn =>
          rcases mem_append_elim hIn with hL | hR
          · exact Or.inl (List.mem_cons_of_mem _ hL)
          · exact Or.inr hR

private theorem isCanonicalFrom_append_singleton {prev e c : Int} {xs : List (Int × Int)}
    (hxs : isCanonicalFrom prev xs = true) (hNe : c ≠ 0)
    (hGt : ∀ t, t ∈ xs → t.1 < e) (hPrev : prev < e) :
    isCanonicalFrom prev (xs ++ [(e, c)]) = true := by
  induction xs generalizing prev with
  | nil =>
      exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨decide_eq_true hPrev, decide_eq_true hNe⟩, rfl⟩
  | cons t rest ih =>
      rcases t with ⟨e', c'⟩
      have ⟨h1, hRest⟩ := and_true_iff.mp hxs
      have hRestGt : ∀ u, u ∈ rest → u.1 < e := fun u hu => hGt u (List.mem_cons_of_mem _ hu)
      have he'Lt : e' < e := hGt (e', c') List.mem_cons_self
      exact and_true_iff.mpr ⟨h1, ih hRest hRestGt he'Lt⟩

private theorem isCanonical_append_singleton {e c : Int} {xs : List (Int × Int)}
    (hxs : isCanonical xs = true) (hNe : c ≠ 0)
    (hGt : ∀ t, t ∈ xs → t.1 < e) :
    isCanonical (xs ++ [(e, c)]) = true := by
  cases xs with
  | nil => exact and_true_iff.mpr ⟨decide_eq_true hNe, rfl⟩
  | cons t rest =>
      rcases t with ⟨e', c'⟩
      have ⟨hNe', hRest⟩ := and_true_iff.mp hxs
      have hRestGt : ∀ u, u ∈ rest → u.1 < e := fun u hu => hGt u (List.mem_cons_of_mem _ hu)
      have he'Lt : e' < e := hGt (e', c') List.mem_cons_self
      exact and_true_iff.mpr ⟨hNe', isCanonicalFrom_append_singleton hRest hNe hRestGt he'Lt⟩

private theorem mem_of_isCanonicalFrom_gt {prev : Int} :
    ∀ {xs : List (Int × Int)}, isCanonicalFrom prev xs = true → ∀ t, t ∈ xs → prev < t.1
  | [], _, _, hMem => by cases hMem
  | (e', _) :: rest, h, t, hMem => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, _⟩ := and_true_iff.mp h1
      have hp : prev < e' := of_decide_eq_true hLt
      cases hMem with
      | head => exact hp
      | tail _ hIn =>
          have hNext := mem_of_isCanonicalFrom_gt hRest t hIn
          omega0

private theorem mem_invertTerms_lt :
    ∀ {e : Int} {xs : List (Int × Int)}, isCanonicalFrom e xs = true →
      ∀ t, t ∈ invertTerms xs → t.1 < -e
  | _, [], _, _, hMem => by cases hMem
  | e, (e', c') :: rest, hFrom, t, hMem => by
      have ⟨h1, hRest⟩ := and_true_iff.mp hFrom
      have ⟨hLt, _⟩ := and_true_iff.mp h1
      have hGt : e < e' := of_decide_eq_true hLt
      rcases mem_append_elim hMem with hL | hR
      · have hRestLt := mem_invertTerms_lt hRest t hL
        omega0
      · cases hR with
        | head => change -e' < -e; omega0
        | tail _ hEmpty => cases hEmpty

/-- `invertTerms` preserves canonical form. -/
theorem invertTerms_canonical :
    ∀ {xs : List (Int × Int)}, isCanonical xs = true → isCanonical (invertTerms xs) = true
  | [], _ => rfl
  | (e, c) :: rest, h => by
      have ⟨hNe, hFrom⟩ := and_true_iff.mp h
      have hc : c ≠ 0 := of_decide_eq_true hNe
      exact isCanonical_append_singleton
        (invertTerms_canonical (isCanonical_of_from hFrom))
        hc
        (mem_invertTerms_lt hFrom)

private theorem coeffList_append_singleton_of_lt {e0 c0 e : Int} {xs : List (Int × Int)}
    (hGt : ∀ t, t ∈ xs → t.1 < e0) :
    coeffList e (xs ++ [(e0, c0)]) = if e0 = e then c0 else coeffList e xs := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
      rcases t with ⟨e', c'⟩
      have he'Lt : e' < e0 := hGt (e', c') List.mem_cons_self
      have hRestGt : ∀ u, u ∈ rest → u.1 < e0 := fun u hu => hGt u (List.mem_cons_of_mem _ hu)
      change coeffList e ((e', c') :: (rest ++ [(e0, c0)])) = _
      rw [coeffList_cons, coeffList_cons]
      by_cases he : e' = e
      · subst he
        have hNe : e0 ≠ e' := by omega0
        rw [ite_eq_left rfl, ite_eq_right hNe, ite_eq_left rfl]
      · rw [ite_eq_right he, ih hRestGt]
        by_cases h0 : e0 = e
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right he]

private theorem coeffList_invertTerms (e : Int) :
    ∀ {xs : List (Int × Int)}, isCanonical xs = true →
      coeffList e (invertTerms xs) = coeffList (-e) xs
  | [], _ => rfl
  | (e', c') :: rest, h => by
      have ⟨_, hFrom⟩ := and_true_iff.mp h
      change coeffList e (invertTerms rest ++ [(-e', c')]) = _
      rw [coeffList_append_singleton_of_lt (mem_invertTerms_lt hFrom), coeffList_cons]
      by_cases he : e' = -e
      · have hNeg : -e' = e := by omega0
        rw [ite_eq_left hNeg, ite_eq_left he]
      · have hNeg : -e' ≠ e := by omega0
        rw [ite_eq_right hNeg, ite_eq_right he]
        exact coeffList_invertTerms e (isCanonical_of_from hFrom)

/-- Variable inversion `A ↦ A⁻¹` on `ℤ[A, A⁻¹]`. -/
@[expose] def invertVar (p : LaurentInt) : LaurentInt :=
  ⟨invertTerms p.terms, invertTerms_canonical p.canonical⟩

/-- Coefficient of `invertVar p`. -/
theorem coeff_invertVar (p : LaurentInt) (e : Int) : coeff (invertVar p) e = coeff p (-e) :=
  coeffList_invertTerms e p.canonical

/-- `invertVar` is an involution. -/
theorem invertVar_involutive (p : LaurentInt) : invertVar (invertVar p) = p :=
  ext (fun e => by rw [coeff_invertVar, coeff_invertVar]; exact congrArg (coeff p) (by omega0))

/-- `invertVar` preserves `zero`. -/
theorem invertVar_zero : invertVar zero = zero := rfl

/-- `invertVar` preserves `one`. -/
theorem invertVar_one : invertVar one = one := rfl

/-- `invertVar` negates monomial exponents. -/
theorem invertVar_monomial (c e : Int) : invertVar (monomial c e) = monomial c (-e) :=
  ext (fun k => by
    rw [coeff_invertVar, coeff_monomial, coeff_monomial]
    by_cases h : e = -k
    · have h2 : -e = k := by omega0
      rw [ite_eq_left h, ite_eq_left h2]
    · have h2 : -e ≠ k := by omega0
      rw [ite_eq_right h, ite_eq_right h2])

/-- `invertVar` commutes with negation. -/
theorem invertVar_neg (p : LaurentInt) : invertVar (neg p) = neg (invertVar p) :=
  ext (fun e => by rw [coeff_invertVar, coeff_neg, coeff_neg, coeff_invertVar])

/-- `invertVar` preserves addition. -/
theorem invertVar_add (p q : LaurentInt) : invertVar (add p q) = add (invertVar p) (invertVar q) :=
  ext (fun e => by rw [coeff_invertVar, coeff_add, coeff_add, coeff_invertVar, coeff_invertVar])

private theorem sumList_invertTerms (f : Int × Int → Int) :
    ∀ xs : List (Int × Int), sumList f (invertTerms xs) = sumList (fun t => f (-t.1, t.2)) xs
  | [] => rfl
  | (e', c') :: rest => by
      change sumList f (invertTerms rest ++ [(-e', c')]) = _
      rw [sumList_append, sumList_cons, sumList_cons]
      change sumList f (invertTerms rest) + (f (-e', c') + 0) = f (-e', c') + sumList (fun t => f (-t.1, t.2)) rest
      rw [sumList_invertTerms f rest]
      omega0

/-- `invertVar` preserves multiplication. -/
theorem invertVar_mul (p q : LaurentInt) : invertVar (mul p q) = mul (invertVar p) (invertVar q) := by
  refine ext (fun e => ?_)
  rw [coeff_invertVar, coeff_mul_doubleSum p q (-e), coeff_mul_doubleSum (invertVar p) (invertVar q) e]
  change sumList _ p.terms = sumList _ (invertTerms p.terms)
  rw [sumList_invertTerms]
  refine sumList_congr (fun tp => ?_) p.terms
  change sumList _ q.terms = sumList _ (invertTerms q.terms)
  rw [sumList_invertTerms]
  refine sumList_congr (fun tq => ?_) q.terms
  by_cases h : tp.1 + tq.1 = -e
  · have h2 : -tp.1 + -tq.1 = e := by omega0
    rw [ite_eq_left h, ite_eq_left h2]
  · have h2 : -tp.1 + -tq.1 ≠ e := by omega0
    rw [ite_eq_right h, ite_eq_right h2]

/-- `invertVar` preserves natural powers. -/
theorem invertVar_pow (p : LaurentInt) (n : Nat) : invertVar (pow p n) = pow (invertVar p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, invertVar_mul, ih]

/-! ## Support bounds and Laurent span -/

/-- Minimum exponent of a nonzero Laurent polynomial (`none` for `0`). -/
@[expose] def minExp? (p : LaurentInt) : Option Int :=
  match p.terms with
  | [] => none
  | (e, _) :: _ => some e

/-- Last element of a list, if nonempty. -/
@[expose] def lastTerm? : List (Int × Int) → Option (Int × Int)
  | [] => none
  | [x] => some x
  | _ :: rest => lastTerm? rest

/-- Maximum exponent of a nonzero Laurent polynomial (`none` for `0`). -/
@[expose] def maxExp? (p : LaurentInt) : Option Int :=
  match lastTerm? p.terms with
  | none => none
  | some (e, _) => some e

/-- Laurent span `maxExp - minExp` (`0` for the zero polynomial). -/
@[expose] def span (p : LaurentInt) : Nat :=
  match minExp? p, maxExp? p with
  | some lo, some hi => (hi - lo).toNat
  | _, _ => 0

private theorem lastTerm?_negTerms :
    ∀ xs : List (Int × Int),
      lastTerm? (negTerms xs) =
        match lastTerm? xs with
        | none => none
        | some (e, c) => some (e, -c)
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => lastTerm?_negTerms (y :: rest)

/-- Negation preserves the Laurent span: `span (-p) = span p`. -/
theorem span_neg (p : LaurentInt) : span (neg p) = span p := by
  cases p with
  | mk terms can =>
      unfold span minExp? maxExp? neg
      dsimp only
      have hLast := lastTerm?_negTerms terms
      cases terms with
      | nil => rfl
      | cons hd tl =>
          rcases hd with ⟨e0, c0⟩
          change (match some e0,
              (match lastTerm? ((e0, -c0) :: negTerms tl) with
               | none => none | some (e, _) => some e) with
            | some lo, some hi => (hi - lo).toNat | _, _ => 0) = _
          change lastTerm? ((e0, -c0) :: negTerms tl) = _ at hLast
          rw [hLast]
          cases lastTerm? ((e0, c0) :: tl) with
          | none => rfl
          | some _ => rfl

private theorem lastTerm?_mulMonomialTerms (c e : Int) :
    ∀ xs : List (Int × Int),
      lastTerm? (mulMonomialTerms c e xs) =
        match lastTerm? xs with
        | none => none
        | some (e', c') => some (e + e', c * c')
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => lastTerm?_mulMonomialTerms c e (y :: rest)

/-- Multiplying by a nonzero monomial `c · A^e` preserves the Laurent span. -/
theorem span_mulMonomial {c : Int} (hc : c ≠ 0) (e : Int) (p : LaurentInt) :
    span (mulMonomial c e p) = span p := by
  cases p with
  | mk terms can =>
      unfold span minExp? maxExp? mulMonomial
      rw [dite_eq_right hc]
      dsimp only
      have hLast := lastTerm?_mulMonomialTerms c e terms
      cases terms with
      | nil => rfl
      | cons hd tl =>
          rcases hd with ⟨e0, c0⟩
          change (match some (e + e0),
              (match lastTerm? ((e + e0, c * c0) :: mulMonomialTerms c e tl) with
               | none => none | some (ek, _) => some ek) with
            | some lo, some hi => (hi - lo).toNat | _, _ => 0) = _
          change lastTerm? ((e + e0, c * c0) :: mulMonomialTerms c e tl) = _ at hLast
          rw [hLast]
          cases lastTerm? ((e0, c0) :: tl) with
          | none => rfl
          | some t =>
              rcases t with ⟨e1, c1⟩
              change ((e + e1) - (e + e0)).toNat = (e1 - e0).toNat
              exact congrArg Int.toNat (by omega0)

/-- Exponent shifting preserves the Laurent span: `span (shift d p) = span p`. -/
theorem span_shift (d : Int) (p : LaurentInt) : span (shift d p) = span p :=
  span_mulMonomial (by decide : (1 : Int) ≠ 0) d p

/-- Multiplying by a nonzero monomial `monomial c e` preserves the Laurent span. -/
theorem span_mul_monomial {c : Int} (hc : c ≠ 0) (e : Int) (p : LaurentInt) :
    span (mul (monomial c e) p) = span p := by
  rw [monomial_mul]
  exact span_mulMonomial hc e p

private theorem lastTerm?_append_singleton (x : Int × Int) :
    ∀ xs : List (Int × Int), lastTerm? (xs ++ [x]) = some x
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => lastTerm?_append_singleton x (y :: rest)

private theorem head_invertTerms_eq_last :
    ∀ xs : List (Int × Int),
      (match invertTerms xs with
       | [] => (none : Option Int)
       | (e, _) :: _ => some e) =
      (match lastTerm? xs with
       | none => none
       | some (e, _) => some (-e))
  | [] => rfl
  | [(e, c)] => rfl
  | (e, c) :: y :: rest => by
      have ih := head_invertTerms_eq_last (y :: rest)
      change (match invertTerms (y :: rest) ++ [(-e, c)] with
        | [] => (none : Option Int)
        | (ek, _) :: _ => some ek) = _
      cases hInv : invertTerms (y :: rest) with
      | nil =>
          rw [hInv] at ih
          -- `lastTerm? (y :: rest)` is always `some _`, contradicting `ih`
          have hSome : ∀ (u : Int × Int) (us : List (Int × Int)),
              ∃ z, lastTerm? (u :: us) = some z := by
            intro u us
            induction us generalizing u with
            | nil => exact ⟨u, rfl⟩
            | cons v vs ihU => exact ihU v
          rcases hSome y rest with ⟨⟨ez, cz⟩, hLz⟩
          rw [hLz] at ih
          cases ih
      | cons hd tl =>
          rcases hd with ⟨eh, ch⟩
          rw [hInv] at ih
          exact ih

/-- Variable inversion `A ↦ A⁻¹` preserves the Laurent span: `span (invertVar p) = span p`. -/
theorem span_invertVar (p : LaurentInt) : span (invertVar p) = span p := by
  cases p with
  | mk terms can =>
      unfold span minExp? maxExp? invertVar
      dsimp only
      have hHead := head_invertTerms_eq_last terms
      cases terms with
      | nil => rfl
      | cons hd tl =>
          rcases hd with ⟨e0, c0⟩
          change (match (match invertTerms ((e0, c0) :: tl) with
              | [] => (none : Option Int) | (e, _) :: _ => some e),
              (match lastTerm? (invertTerms tl ++ [(-e0, c0)]) with
               | none => none | some (e, _) => some e) with
            | some lo, some hi => (hi - lo).toNat | _, _ => 0) = _
          rw [hHead, lastTerm?_append_singleton (-e0, c0) (invertTerms tl)]
          cases lastTerm? ((e0, c0) :: tl) with
          | none => rfl
          | some t =>
              rcases t with ⟨e1, c1⟩
              change ((-e0) - (-e1)).toNat = (e1 - e0).toNat
              exact congrArg Int.toNat (by omega0)

/-- Evaluates a Laurent polynomial at `A = 1` (sum of all coefficients). -/
@[expose] def evalOne (p : LaurentInt) : Int :=
  sumList (fun t => t.2) p.terms

/-- Evaluates a Laurent polynomial at `A = -1`. -/
@[expose] def evalNegOne (p : LaurentInt) : Int :=
  sumList (fun t => if t.1 % 2 = 0 then t.2 else -t.2) p.terms

/-- Proposition asserting all nonzero coefficients of `p` lie in `[lo, hi]`. -/
@[expose] def HasSupportIn (p : LaurentInt) (lo hi : Int) : Prop :=
  ∀ e : Int, coeff p e ≠ 0 → lo ≤ e ∧ e ≤ hi

/-- `zero` has support in any interval. -/
theorem hasSupportIn_zero (lo hi : Int) : HasSupportIn zero lo hi :=
  fun _ h => False.elim (h rfl)

/-- A monomial `c · A^e` has support in `[lo, hi]` whenever `c ≠ 0 → lo ≤ e ≤ hi`. -/
theorem hasSupportIn_monomial {c e lo hi : Int} (hLo : c ≠ 0 → lo ≤ e) (hHi : c ≠ 0 → e ≤ hi) :
    HasSupportIn (monomial c e) lo hi := by
  intro k hk
  rw [coeff_monomial] at hk
  by_cases he : e = k
  · subst he
    rw [ite_eq_left rfl] at hk
    exact ⟨hLo hk, hHi hk⟩
  · rw [ite_eq_right he] at hk; exact False.elim (hk rfl)

/-- Support bounds are preserved by addition. -/
theorem hasSupportIn_add {p q : LaurentInt} {lo hi : Int}
    (hp : HasSupportIn p lo hi) (hq : HasSupportIn q lo hi) :
    HasSupportIn (add p q) lo hi := by
  intro e he
  rw [coeff_add] at he
  by_cases h0 : coeff p e = 0
  · rw [h0, Arithmetic.zero_add] at he; exact hq e he
  · exact hp e h0

/-- Support bounds add under multiplication. -/
theorem hasSupportIn_mul {p q : LaurentInt} {lo1 hi1 lo2 hi2 : Int}
    (hp : HasSupportIn p lo1 hi1) (hq : HasSupportIn q lo2 hi2) :
    HasSupportIn (mul p q) (lo1 + lo2) (hi1 + hi2) := by
  intro e he
  rw [coeff_mul] at he
  have hExist : ∀ {xs : List (Int × Int)},
      (∀ t, t ∈ xs → coeff p t.1 = t.2 ∧ t.2 ≠ 0) →
      sumList (fun t => t.2 * coeff q (e - t.1)) xs ≠ 0 →
      lo1 + lo2 ≤ e ∧ e ≤ hi1 + hi2 := by
    intro xs hMem hSum
    induction xs with
    | nil => exact False.elim (hSum rfl)
    | cons t rest ih =>
        rw [sumList_cons] at hSum
        by_cases hTerm : t.2 * coeff q (e - t.1) = 0
        · rw [hTerm, Arithmetic.zero_add] at hSum
          exact ih (fun u hu => hMem u (List.mem_cons_of_mem _ hu)) hSum
        · have ⟨hCt, hNeT⟩ := hMem t List.mem_cons_self
          have hP : lo1 ≤ t.1 ∧ t.1 ≤ hi1 := hp t.1 (by rw [hCt]; exact hNeT)
          have hNeQ : coeff q (e - t.1) ≠ 0 := fun h0 => hTerm (by rw [h0, Int.mul_zero])
          have hQ : lo2 ≤ e - t.1 ∧ e - t.1 ≤ hi2 := hq (e - t.1) hNeQ
          exact ⟨by omega0, by omega0⟩
  have hCanonicalMem : ∀ {xs : List (Int × Int)}, isCanonical xs = true →
      ∀ t, t ∈ xs → coeffList t.1 xs = t.2 ∧ t.2 ≠ 0 := by
    intro xs hCan
    induction xs with
    | nil => intro _ hIn; cases hIn
    | cons u rest ih =>
        rcases u with ⟨eu, cu⟩
        have ⟨hNeU, hFromU⟩ := and_true_iff.mp hCan
        intro t ht
        cases ht with
        | head =>
            rw [coeffList_cons, ite_eq_left rfl]
            exact ⟨rfl, of_decide_eq_true hNeU⟩
        | tail _ hIn =>
            have hGt := mem_of_isCanonicalFrom_gt hFromU t hIn
            rw [coeffList_cons, ite_eq_right (by omega0 : eu ≠ t.1)]
            exact ih (isCanonical_of_from hFromU) t hIn
  exact hExist (hCanonicalMem p.canonical) he

/-- Any polynomial supported in `[lo, hi]` has `span ≤ (hi - lo).toNat`. -/
theorem span_le_of_hasSupportIn {p : LaurentInt} {lo hi : Int}
    (hSup : HasSupportIn p lo hi) :
    span p ≤ (hi - lo).toNat := by
  unfold span minExp? maxExp?
  cases hT : p.terms with
  | nil => exact Nat.zero_le _
  | cons t rest =>
      rcases t with ⟨e0, c0⟩
      have hCan : isCanonical ((e0, c0) :: rest) = true := by rw [← hT]; exact p.canonical
      have ⟨hNe0, hFrom0⟩ := and_true_iff.mp hCan
      have hCoeff0 : coeff p e0 = c0 := by
        unfold coeff; rw [hT, coeffList_cons, ite_eq_left rfl]
      have hBounds0 : lo ≤ e0 ∧ e0 ≤ hi := hSup e0 (by rw [hCoeff0]; exact of_decide_eq_true hNe0)
      have hLast : ∀ (xs : List (Int × Int)) (a b : Int),
          isCanonical ((a, b) :: xs) = true →
          ∃ e1 c1, lastTerm? ((a, b) :: xs) = some (e1, c1) ∧ coeffList e1 ((a, b) :: xs) = c1 ∧ c1 ≠ 0 := by
        intro xs
        induction xs with
        | nil =>
            intro a b hC
            have ⟨hNe, _⟩ := and_true_iff.mp hC
            exact ⟨a, b, rfl, by rw [coeffList_cons, ite_eq_left rfl], of_decide_eq_true hNe⟩
        | cons u us ih =>
            intro a b hC
            rcases u with ⟨eu, cu⟩
            have ⟨_, hFr⟩ := and_true_iff.mp hC
            have ⟨e1, c1, hL, hCL, hNe1⟩ := ih eu cu (isCanonical_of_from hFr)
            have hIn : (e1, c1) ∈ (eu, cu) :: us := by
              have last_mem : ∀ {zs : List (Int × Int)} {x}, lastTerm? zs = some x → x ∈ zs := by
                intro zs x hLx
                induction zs with
                | nil => cases hLx
                | cons z zs ihZ =>
                    cases zs with
                    | nil =>
                        unfold lastTerm? at hLx
                        cases hLx
                        exact List.mem_cons_self
                    | cons z2 zs2 =>
                        exact List.mem_cons_of_mem _ (ihZ hLx)
              exact last_mem hL
            have hGt : a < e1 := mem_of_isCanonicalFrom_gt hFr (e1, c1) hIn
            refine ⟨e1, c1, hL, ?_, hNe1⟩
            rw [coeffList_cons, ite_eq_right (by omega0 : a ≠ e1)]
            exact hCL
      rcases hLast rest e0 c0 hCan with ⟨e1, c1, hL, hCL, hNe1⟩
      rw [hL]
      have hCoeff1 : coeff p e1 = c1 := by unfold coeff; rw [hT]; exact hCL
      have hBounds1 : lo ≤ e1 ∧ e1 ≤ hi := hSup e1 (by rw [hCoeff1]; exact hNe1)
      change (e1 - e0).toNat ≤ (hi - lo).toNat
      exact toNat_le_toNat (by omega0)

/-! ## `evalNegOne` homomorphism laws and exact monic division -/

private def evalNegOneList : List (Int × Int) → Int :=
  sumList (fun t => if t.1 % 2 = 0 then t.2 else -t.2)

private theorem evalNegOneList_append :
    ∀ xs ys : List (Int × Int),
      evalNegOneList (xs ++ ys) = evalNegOneList xs + evalNegOneList ys
  | [], ys => by
      change evalNegOneList ys = 0 + evalNegOneList ys
      omega0
  | (e, c) :: rest, ys => by
      change (if e % 2 = 0 then c else -c) + evalNegOneList (rest ++ ys) =
        ((if e % 2 = 0 then c else -c) + evalNegOneList rest) + evalNegOneList ys
      rw [evalNegOneList_append rest ys]
      omega0

private theorem evalNegOneList_addTerms (xs : List (Int × Int)) :
    ∀ ys : List (Int × Int),
      evalNegOneList (addTerms xs ys) = evalNegOneList xs + evalNegOneList ys := by
  induction xs with
  | nil =>
      intro ys
      change evalNegOneList ys = 0 + evalNegOneList ys
      omega0
  | cons x r1 ihX =>
      rcases x with ⟨e1, c1⟩
      intro ys
      induction ys with
      | nil =>
          change evalNegOneList ((e1, c1) :: r1) = evalNegOneList ((e1, c1) :: r1) + 0
          omega0
      | cons y r2 ihY =>
          rcases y with ⟨e2, c2⟩
          change evalNegOneList (
            if e1 < e2 then (e1, c1) :: addTerms r1 ((e2, c2) :: r2)
            else if e2 < e1 then (e2, c2) :: addTerms ((e1, c1) :: r1) r2
            else
              let s := c1 + c2
              if s = 0 then addTerms r1 r2 else (e1, s) :: addTerms r1 r2) = _
          by_cases h12 : e1 < e2
          · rw [ite_eq_left h12]
            change (if e1 % 2 = 0 then c1 else -c1) +
                evalNegOneList (addTerms r1 ((e2, c2) :: r2)) =
              ((if e1 % 2 = 0 then c1 else -c1) + evalNegOneList r1) +
                evalNegOneList ((e2, c2) :: r2)
            rw [ihX ((e2, c2) :: r2)]
            omega0
          · rw [ite_eq_right h12]
            by_cases h21 : e2 < e1
            · rw [ite_eq_left h21]
              change (if e2 % 2 = 0 then c2 else -c2) +
                  evalNegOneList (addTerms ((e1, c1) :: r1) r2) =
                evalNegOneList ((e1, c1) :: r1) +
                  ((if e2 % 2 = 0 then c2 else -c2) + evalNegOneList r2)
              rw [ihY]
              omega0
            · rw [ite_eq_right h21]
              have hEqE : e1 = e2 := by omega0
              subst hEqE
              dsimp only
              by_cases hSum : c1 + c2 = 0
              · rw [ite_eq_left hSum]
                change evalNegOneList (addTerms r1 r2) =
                  ((if e1 % 2 = 0 then c1 else -c1) + evalNegOneList r1) +
                    ((if e1 % 2 = 0 then c2 else -c2) + evalNegOneList r2)
                rw [ihX r2]
                by_cases hMod : e1 % 2 = 0
                · rw [ite_eq_left hMod, ite_eq_left hMod]; omega0
                · rw [ite_eq_right hMod, ite_eq_right hMod]; omega0
              · rw [ite_eq_right hSum]
                change (if e1 % 2 = 0 then c1 + c2 else -(c1 + c2)) +
                    evalNegOneList (addTerms r1 r2) =
                  ((if e1 % 2 = 0 then c1 else -c1) + evalNegOneList r1) +
                    ((if e1 % 2 = 0 then c2 else -c2) + evalNegOneList r2)
                rw [ihX r2]
                by_cases hMod : e1 % 2 = 0
                · rw [ite_eq_left hMod, ite_eq_left hMod, ite_eq_left hMod]; omega0
                · rw [ite_eq_right hMod, ite_eq_right hMod, ite_eq_right hMod]; omega0

/-- `evalNegOne` is additive on `LaurentInt`. -/
theorem evalNegOne_add (p q : LaurentInt) :
    evalNegOne (add p q) = evalNegOne p + evalNegOne q :=
  evalNegOneList_addTerms p.terms q.terms

/-- `evalNegOne` on a monomial `c · A^e`. -/
theorem evalNegOne_monomial (c e : Int) :
    evalNegOne (monomial c e) = if e % 2 = 0 then c else -c := by
  unfold evalNegOne monomial
  split
  · rename_i hc
    subst hc
    change (0 : Int) = if e % 2 = 0 then 0 else -0
    by_cases hm : e % 2 = 0
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]; rfl
  · change (if e % 2 = 0 then c else -c) + 0 = if e % 2 = 0 then c else -c
    omega0

private theorem evalNegOneList_invertTerms :
    ∀ xs : List (Int × Int), evalNegOneList (invertTerms xs) = evalNegOneList xs
  | [] => rfl
  | (e, c) :: rest => by
      change evalNegOneList (invertTerms rest ++ [(-e, c)]) =
        (if e % 2 = 0 then c else -c) + evalNegOneList rest
      rw [evalNegOneList_append, evalNegOneList_invertTerms rest]
      change evalNegOneList rest + ((if (-e) % 2 = 0 then c else -c) + 0) =
        (if e % 2 = 0 then c else -c) + evalNegOneList rest
      by_cases hm : e % 2 = 0
      · have hnm : (-e) % 2 = 0 := by omega0
        rw [ite_eq_left hm, ite_eq_left hnm]; omega0
      · have hnm : (-e) % 2 ≠ 0 := by omega0
        rw [ite_eq_right hm, ite_eq_right hnm]; omega0

/-- Evaluating `invertVar p` at `-1` equals evaluating `p` at `-1` (`(-1)⁻¹ = -1`). -/
theorem evalNegOne_invertVar (p : LaurentInt) :
    evalNegOne (invertVar p) = evalNegOne p :=
  evalNegOneList_invertTerms p.terms

private theorem evalNegOneList_negTerms :
    ∀ xs : List (Int × Int), evalNegOneList (negTerms xs) = -(evalNegOneList xs)
  | [] => rfl
  | (e, c) :: rest => by
      change (if e % 2 = 0 then -c else -(-c)) + evalNegOneList (negTerms rest) =
        -((if e % 2 = 0 then c else -c) + evalNegOneList rest)
      rw [evalNegOneList_negTerms rest]
      by_cases hm : e % 2 = 0
      · rw [ite_eq_left hm, ite_eq_left hm]; omega0
      · rw [ite_eq_right hm, ite_eq_right hm]; omega0

/-- `evalNegOne` commutes with negation. -/
theorem evalNegOne_neg (p : LaurentInt) :
    evalNegOne (neg p) = -(evalNegOne p) :=
  evalNegOneList_negTerms p.terms

private theorem evalNegOneList_mulMonomialTerms (c e : Int) :
    ∀ xs : List (Int × Int),
      evalNegOneList (mulMonomialTerms c e xs) =
        (if e % 2 = 0 then c else -c) * evalNegOneList xs
  | [] => by
      change (0 : Int) = (if e % 2 = 0 then c else -c) * 0
      rw [Arithmetic.mul_comm, Arithmetic.zero_mul]
  | (e', c') :: rest => by
      change (if (e + e') % 2 = 0 then c * c' else -(c * c')) +
          evalNegOneList (mulMonomialTerms c e rest) =
        (if e % 2 = 0 then c else -c) *
          ((if e' % 2 = 0 then c' else -c') + evalNegOneList rest)
      rw [evalNegOneList_mulMonomialTerms c e rest, Arithmetic.mul_add]
      by_cases he : e % 2 = 0 <;> by_cases he' : e' % 2 = 0
      · have hSum : (e + e') % 2 = 0 := by omega0
        rw [ite_eq_left he, ite_eq_left he', ite_eq_left hSum]
      · have hSum : (e + e') % 2 ≠ 0 := by omega0
        rw [ite_eq_left he, ite_eq_right he', ite_eq_right hSum, Arithmetic.mul_neg]
      · have hSum : (e + e') % 2 ≠ 0 := by omega0
        rw [ite_eq_right he, ite_eq_left he', ite_eq_right hSum, Arithmetic.neg_mul,
            Arithmetic.neg_mul]
      · have hSum : (e + e') % 2 = 0 := by omega0
        rw [ite_eq_right he, ite_eq_right he', ite_eq_left hSum,
            Arithmetic.neg_mul, Arithmetic.neg_mul, Arithmetic.mul_neg]
        omega0

/-- `evalNegOne` on `mulMonomial c e q`. -/
theorem evalNegOne_mulMonomial (c e : Int) (q : LaurentInt) :
    evalNegOne (mulMonomial c e q) = (if e % 2 = 0 then c else -c) * evalNegOne q := by
  unfold mulMonomial
  split
  · rename_i hc
    subst hc
    change (0 : Int) = (if e % 2 = 0 then 0 else -0) * evalNegOne q
    by_cases he : e % 2 = 0
    · rw [ite_eq_left he, Arithmetic.zero_mul]
    · rw [ite_eq_right he]
      change (0 : Int) = 0 * evalNegOne q
      rw [Arithmetic.zero_mul]
  · exact evalNegOneList_mulMonomialTerms c e q.terms

/-- Shifting exponents by `d` multiplies `evalNegOne` by `(-1)^d`. -/
theorem evalNegOne_shift (d : Int) (p : LaurentInt) :
    evalNegOne (shift d p) = if d % 2 = 0 then evalNegOne p else -(evalNegOne p) := by
  unfold shift
  rw [evalNegOne_mulMonomial]
  by_cases hd : d % 2 = 0
  · rw [ite_eq_left hd, ite_eq_left hd, Int.one_mul]
  · rw [ite_eq_right hd, ite_eq_right hd, Arithmetic.neg_one_mul]

/-- `evalNegOne zero = 0`. -/
theorem evalNegOne_zero : evalNegOne zero = 0 := rfl

/-- `evalNegOne one = 1`. -/
theorem evalNegOne_one : evalNegOne one = 1 := rfl

private theorem evalNegOne_mulAux (q : LaurentInt) :
    ∀ xs : List (Int × Int),
      evalNegOne (mulAux xs q) = evalNegOneList xs * evalNegOne q
  | [] => by
      change (0 : Int) = 0 * evalNegOne q
      rw [Arithmetic.zero_mul]
  | (e, c) :: rest => by
      change evalNegOne (add (mulMonomial c e q) (mulAux rest q)) =
        ((if e % 2 = 0 then c else -c) + evalNegOneList rest) * evalNegOne q
      rw [evalNegOne_add, evalNegOne_mulMonomial, evalNegOne_mulAux q rest, Arithmetic.add_mul]

/-- `evalNegOne` is multiplicative: `evalNegOne (p * q) = evalNegOne p * evalNegOne q`. -/
theorem evalNegOne_mul (p q : LaurentInt) :
    evalNegOne (mul p q) = evalNegOne p * evalNegOne q :=
  evalNegOne_mulAux q p.terms

/-- Evaluating `f(t) · f(t⁻¹)` at `t = -1` is the exact square `(f(-1))²`. -/
theorem evalNegOne_mul_invertVar (f : LaurentInt) :
    evalNegOne (mul f (invertVar f)) = evalNegOne f * evalNegOne f := by
  rw [evalNegOne_mul, evalNegOne_invertVar]

/-- Fuel-bounded exact long division of `rem` by a monic polynomial `d` whose lowest term is
`1 · A^0`. Cancels the lowest remaining term `(e, c)` of `rem` at each step, returning
`(quotient, remainder)`. -/
@[expose] def divMonicLoop (d : LaurentInt) : Nat → LaurentInt → LaurentInt → LaurentInt × LaurentInt
  | 0, q, rem => (q, rem)
  | fuel + 1, q, rem =>
      match rem.terms with
      | [] => (q, zero)
      | (e, c) :: _ =>
          let term := monomial c e
          divMonicLoop d fuel (add q term) (sub rem (mul term d))

/-- Correctness invariant of `divMonicLoop`: `add (mul q d) rem` is preserved at every step. -/
theorem divMonicLoop_invariant (d : LaurentInt) :
    ∀ (fuel : Nat) (q rem : LaurentInt),
      let res := divMonicLoop d fuel q rem
      add (mul res.1 d) res.2 = add (mul q d) rem
  | 0, _, _ => rfl
  | fuel + 1, q, rem => by
      unfold divMonicLoop
      cases hTerms : rem.terms with
      | nil =>
          have hRemZero : rem = zero := LaurentInt.ext_terms hTerms
          rw [hRemZero]
      | cons hd tl =>
          rcases hd with ⟨e, c⟩
          dsimp only
          rw [divMonicLoop_invariant d fuel (add q (monomial c e)) (sub rem (mul (monomial c e) d))]
          rw [add_mul, sub_eq_add_neg]
          refine ext (fun k => by
            rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_neg]
            omega0)

/-- Divide `p` by a monic polynomial `d` with trailing term `1 · A^0` using `span p + 1` steps.
Returns `(quotient, remainder)`. -/
@[expose] def divMonic (p d : LaurentInt) : LaurentInt × LaurentInt :=
  divMonicLoop d (span p + 1) zero p

/-- Fundamental Euclidean identity for `divMonic`: `q * d + r = p`. -/
theorem divMonic_spec (p d : LaurentInt) :
    let res := divMonic p d
    add (mul res.1 d) res.2 = p := by
  dsimp only [divMonic]
  have hInv := divMonicLoop_invariant d (span p + 1) zero p
  rw [zero_mul, zero_add] at hInv
  exact hInv

/-- Exactness predicate for `divMonic`: the remainder vanishes. -/
@[expose] def divMonicExact (p d : LaurentInt) : Bool :=
  (divMonic p d).2 == zero

/-- If `divMonicExact p d = true`, then `(divMonic p d).1 * d = p`. -/
theorem mul_divMonic_eq_of_exact {p d : LaurentInt} (h : divMonicExact p d = true) :
    mul (divMonic p d).1 d = p := by
  unfold divMonicExact at h
  have hR : (divMonic p d).2 = zero := beq_iff_eq.mp h
  have hSpec := divMonic_spec p d
  dsimp only at hSpec
  rw [hR, add_zero] at hSpec
  exact hSpec

/-- Build a canonical `LaurentInt` from an arbitrary list of `(exponent, coefficient)` pairs. -/
@[expose] def ofPairs : List (Int × Int) → LaurentInt
  | [] => zero
  | (e, c) :: rest => add (monomial c e) (ofPairs rest)

/-- Every term in a canonical tail `isCanonicalFrom prev xs` has exponent strictly above `prev`. -/
theorem isCanonicalFrom_mem_gt {prev : Int} :
    ∀ {xs : List (Int × Int)}, isCanonicalFrom prev xs = true → ∀ t, t ∈ xs → prev < t.1
  | [], _, _, h => by cases h
  | (e, _) :: rest, hCan, t, hMem => by
      have ⟨h1, hRest⟩ := and_true_iff.mp hCan
      have ⟨hLt, _⟩ := and_true_iff.mp h1
      have hp : prev < e := of_decide_eq_true hLt
      cases hMem with
      | head => exact hp
      | tail _ hIn => have := isCanonicalFrom_mem_gt hRest t hIn; omega0

/-- Any exponent `e ≤ prev` has coefficient `0` in a canonical tail `isCanonicalFrom prev xs`. -/
theorem coeffList_eq_zero_of_isCanonicalFrom_le {prev e : Int} :
    ∀ {xs : List (Int × Int)}, isCanonicalFrom prev xs = true → e ≤ prev → coeffList e xs = 0
  | [], _, _ => rfl
  | (e', _) :: rest, hCan, hLe => by
      have ⟨h1, hRest⟩ := and_true_iff.mp hCan
      have ⟨hLt, _⟩ := and_true_iff.mp h1
      have hPrevLt : prev < e' := of_decide_eq_true hLt
      change (if e' = e then _ else coeffList e rest) = 0
      rw [ite_eq_right (by omega0 : e' ≠ e)]
      exact coeffList_eq_zero_of_isCanonicalFrom_le hRest (by omega0)

/-- Head term characterization of a nonempty canonical term list. -/
theorem isCanonicalFrom_head_spec {e c : Int} {rest : List (Int × Int)}
    (hCan : isCanonical ((e, c) :: rest) = true) :
    c ≠ 0 ∧ coeffList e ((e, c) :: rest) = c ∧
      (∀ k : Int, k < e → coeffList k ((e, c) :: rest) = 0) := by
  have ⟨hNe, hRest⟩ := and_true_iff.mp hCan
  have hc : c ≠ 0 := of_decide_eq_true hNe
  refine ⟨hc, ?_, fun k hk => ?_⟩
  · change (if e = e then c else coeffList e rest) = c
    rw [ite_eq_left rfl]
  · change (if e = k then c else coeffList k rest) = 0
    rw [ite_eq_right (by omega0 : e ≠ k)]
    exact coeffList_eq_zero_of_isCanonicalFrom_le hRest (by omega0)

/-- The minimum-exponent nonzero term of `p` is the head of `p.terms`. -/
theorem terms_head_of_minCoeff {p : LaurentInt} {e c : Int} (hc : c ≠ 0)
    (hAt : coeff p e = c) (hBelow : ∀ k : Int, k < e → coeff p k = 0) :
    ∃ rest, p.terms = (e, c) :: rest := by
  cases hT : p.terms with
  | nil =>
      have h0 : coeff p e = 0 := by unfold coeff; rw [hT]; rfl
      rw [h0] at hAt; exact False.elim (hc hAt.symm)
  | cons hd tl =>
      rcases hd with ⟨e', c'⟩
      have hCan : isCanonical ((e', c') :: tl) = true := by rw [← hT]; exact p.canonical
      have ⟨hc', hAt', hBelow'⟩ := isCanonicalFrom_head_spec hCan
      have hCoeffAt' : coeff p e' = c' := by unfold coeff; rw [hT]; exact hAt'
      have hEqE : e' = e := by
        by_cases h1 : e' < e
        · have h0 := hBelow e' h1; rw [hCoeffAt'] at h0; exact False.elim (hc' h0)
        · by_cases h2 : e < e'
          · have h0 : coeff p e = 0 := by unfold coeff; rw [hT]; exact hBelow' e h2
            rw [h0] at hAt; exact False.elim (hc hAt.symm)
          · omega0
      subst hEqE
      have hEqC : c' = c := hCoeffAt'.symm.trans hAt
      subst hEqC
      exact ⟨tl, rfl⟩

/-- Every nonempty term list has a last term. -/
theorem lastTerm?_cons_exists :
    ∀ (x : Int × Int) (xs : List (Int × Int)), ∃ z, lastTerm? (x :: xs) = some z
  | x, [] => ⟨x, rfl⟩
  | _, y :: rest => lastTerm?_cons_exists y rest

/-- Last term characterization of a canonical tail `isCanonicalFrom prev xs`. -/
theorem lastTerm?_isCanonicalFrom_spec :
    ∀ {prev : Int} {xs : List (Int × Int)} {E C : Int},
      isCanonicalFrom prev xs = true → lastTerm? xs = some (E, C) →
      C ≠ 0 ∧ coeffList E xs = C ∧ (∀ k : Int, E < k → coeffList k xs = 0) ∧
      (∀ t, t ∈ xs → t.1 ≤ E)
  | _, [], _, _, _, hL => by cases hL
  | _, [(e, c)], _, _, hCan, hL => by
      cases hL
      have ⟨h1, _⟩ := and_true_iff.mp hCan
      have ⟨_, hNe⟩ := and_true_iff.mp h1
      refine ⟨of_decide_eq_true hNe, ?_, fun k hk => ?_, fun t ht => ?_⟩
      · change (if e = e then c else 0) = c; rw [ite_eq_left rfl]
      · change (if e = k then c else 0) = 0; rw [ite_eq_right (by omega0)]
      · cases ht with | head => exact Int.le_refl e | tail _ h => cases h
  | _, (e, c) :: y :: rest, E, C, hCan, hL => by
      have ⟨_, hRest⟩ := and_true_iff.mp hCan
      have hLast : lastTerm? (y :: rest) = some (E, C) := hL
      have ⟨hC, hAt, hAbove, hMem⟩ := lastTerm?_isCanonicalFrom_spec hRest hLast
      have ⟨h1y, _⟩ := and_true_iff.mp hRest
      have ⟨hLtY, _⟩ := and_true_iff.mp h1y
      have heLtY : e < y.1 := of_decide_eq_true hLtY
      have hyLeE : y.1 ≤ E := hMem y List.mem_cons_self
      refine ⟨hC, ?_, fun k hk => ?_, fun t ht => ?_⟩
      · change (if e = E then c else coeffList E (y :: rest)) = C
        rw [ite_eq_right (by omega0 : e ≠ E)]; exact hAt
      · change (if e = k then c else coeffList k (y :: rest)) = 0
        rw [ite_eq_right (by omega0 : e ≠ k)]; exact hAbove k hk
      · cases ht with
        | head => omega0
        | tail _ hIn => exact hMem t hIn

/-- Last term characterization of a canonical term list `isCanonical xs`. -/
theorem lastTerm?_isCanonical_spec {xs : List (Int × Int)} {E C : Int}
    (hCan : isCanonical xs = true) (hL : lastTerm? xs = some (E, C)) :
    C ≠ 0 ∧ coeffList E xs = C ∧ (∀ k : Int, E < k → coeffList k xs = 0) ∧
    (∀ t, t ∈ xs → t.1 ≤ E) := by
  cases xs with
  | nil => cases hL
  | cons hd tl =>
      rcases hd with ⟨e, c⟩
      have ⟨hNe, hRest⟩ := and_true_iff.mp hCan
      cases tl with
      | nil =>
          cases hL
          refine ⟨of_decide_eq_true hNe, ?_, fun k hk => ?_, fun t ht => ?_⟩
          · change (if E = E then C else 0) = C; rw [ite_eq_left rfl]
          · change (if E = k then C else 0) = 0; rw [ite_eq_right (by omega0)]
          · cases ht with | head => exact Int.le_refl E | tail _ h => cases h
      | cons y rest =>
          have hLast : lastTerm? (y :: rest) = some (E, C) := hL
          have ⟨hC, hAt, hAbove, hMem⟩ := lastTerm?_isCanonicalFrom_spec hRest hLast
          have ⟨h1y, _⟩ := and_true_iff.mp hRest
          have ⟨hLtY, _⟩ := and_true_iff.mp h1y
          have heLtY : e < y.1 := of_decide_eq_true hLtY
          have hyLeE : y.1 ≤ E := hMem y List.mem_cons_self
          refine ⟨hC, ?_, fun k hk => ?_, fun t ht => ?_⟩
          · change (if e = E then c else coeffList E (y :: rest)) = C
            rw [ite_eq_right (by omega0 : e ≠ E)]; exact hAt
          · change (if e = k then c else coeffList k (y :: rest)) = 0
            rw [ite_eq_right (by omega0 : e ≠ k)]; exact hAbove k hk
          · cases ht with
            | head => omega0
            | tail _ hIn => exact hMem t hIn

/-- The maximum-exponent nonzero term of `p` is `lastTerm? p.terms`. -/
theorem lastTerm?_of_maxCoeff {p : LaurentInt} {E C : Int} (hC : C ≠ 0)
    (hAt : coeff p E = C) (hAbove : ∀ k : Int, E < k → coeff p k = 0) :
    lastTerm? p.terms = some (E, C) := by
  cases hT : p.terms with
  | nil =>
      have h0 : coeff p E = 0 := by unfold coeff; rw [hT]; rfl
      rw [h0] at hAt; exact False.elim (hC hAt.symm)
  | cons hd tl =>
      rcases lastTerm?_cons_exists hd tl with ⟨⟨E', C'⟩, hL⟩
      have hCan : isCanonical (hd :: tl) = true := by rw [← hT]; exact p.canonical
      have ⟨hC', hAt', hAbove', _⟩ := lastTerm?_isCanonical_spec hCan hL
      have hCoeffAt' : coeff p E' = C' := by unfold coeff; rw [hT]; exact hAt'
      have hEqE : E' = E := by
        by_cases h1 : E < E'
        · have h0 := hAbove E' h1; rw [hCoeffAt'] at h0; exact False.elim (hC' h0)
        · by_cases h2 : E' < E
          · have h0 : coeff p E = 0 := by unfold coeff; rw [hT]; exact hAbove' E h2
            rw [h0] at hAt; exact False.elim (hC hAt.symm)
          · omega0
      subst hEqE
      have hEqC : C' = C := hCoeffAt'.symm.trans hAt
      subst hEqC
      exact hL

/-- `sumList f xs = 0` whenever `f` vanishes on every element of `xs`. -/
theorem sumList_eq_zero {f : Int × Int → Int} :
    ∀ {xs : List (Int × Int)}, (∀ t, t ∈ xs → f t = 0) → sumList f xs = 0
  | [], _ => rfl
  | x :: rest, h => by
      change f x + sumList f rest = 0
      rw [h x List.mem_cons_self, sumList_eq_zero (fun t ht => h t (List.mem_cons_of_mem _ ht))]
      rfl

end

end Purelib.Polynomial.Laurent.Integer
