module

public import Purelib.Polynomial.Laurent.Integer
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Canonical bivariate integral Laurent polynomials

Executable, canonical, zero-axiom bivariate integral Laurent polynomials `ℤ[v^{±1}, z^{±1}]`
represented as strictly lexicographically sorted lists of nonzero `((ev, ez), c)` terms.
Provides decidable structural equality, proved commutative ring laws, `v`-inversion
`v ↦ v⁻¹`, Conway specialization `v = 1`, and Jones specialization
`v = A⁻⁴, z = A⁻² - A²` (with exact division by `A⁻² - A²` for negative `z`-powers).
-/

namespace Purelib.Polynomial.Laurent.BivariateInt

open Purelib.Data.Int
open Purelib.Polynomial.Laurent.Integer

public section

/-- Strict lexicographic ordering on bivariate exponent pairs `(ev, ez) : Int × Int`. -/
@[expose] def expLt (a b : Int × Int) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 < b.2))

/-- Boolean disjunction truth characterization. -/
private theorem or_true_iff {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a with
  | true => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | false => exact ⟨fun h => Or.inr h, fun h => h.elim (fun hc => by cases hc) id⟩

/-- Propositional characterization of `expLt`. -/
theorem expLt_iff (a b : Int × Int) :
    expLt a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  unfold expLt
  constructor
  · intro h
    cases or_true_iff.mp h with
    | inl h1 => exact Or.inl (of_decide_eq_true h1)
    | inr h2 =>
        have ⟨hEq, hLt⟩ := and_true_iff.mp h2
        exact Or.inr ⟨of_decide_eq_true hEq, of_decide_eq_true hLt⟩
  · intro h
    cases h with
    | inl h1 => exact or_true_iff.mpr (Or.inl (decide_eq_true h1))
    | inr h2 =>
        exact or_true_iff.mpr (Or.inr (and_true_iff.mpr ⟨decide_eq_true h2.1, decide_eq_true h2.2⟩))

/-- `expLt` is irreflexive. -/
theorem expLt_irrefl (a : Int × Int) : expLt a a = false := by
  cases h : expLt a a with
  | false => rfl
  | true =>
      cases (expLt_iff a a).mp h with
      | inl h1 => omega0
      | inr h2 => have := h2.2; omega0

/-- `expLt` is transitive. -/
theorem expLt_trans {a b c : Int × Int} (hab : expLt a b = true) (hbc : expLt b c = true) :
    expLt a c = true := by
  cases (expLt_iff a b).mp hab with
  | inl h1 =>
      cases (expLt_iff b c).mp hbc with
      | inl h2 => exact (expLt_iff a c).mpr (Or.inl (by omega0))
      | inr h2 => have := h2.1; exact (expLt_iff a c).mpr (Or.inl (by omega0))
  | inr h1 =>
      have h1a := h1.1; have h1b := h1.2
      cases (expLt_iff b c).mp hbc with
      | inl h2 => exact (expLt_iff a c).mpr (Or.inl (by omega0))
      | inr h2 =>
          have h2a := h2.1; have h2b := h2.2
          exact (expLt_iff a c).mpr (Or.inr ⟨by omega0, by omega0⟩)

/-- `expLt` is asymmetric. -/
theorem expLt_asymm {a b : Int × Int} (hab : expLt a b = true) : expLt b a = false := by
  cases h : expLt b a with
  | false => rfl
  | true =>
      have hSelf := expLt_trans hab h
      rw [expLt_irrefl] at hSelf
      cases hSelf

/-- `expLt` is trichotomous: for distinct `a ≠ b`, either `expLt a b` or `expLt b a`. -/
theorem expLt_trichotomy (a b : Int × Int) :
    expLt a b = true ∨ a = b ∨ expLt b a = true := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  by_cases h1 : a1 < b1
  · exact Or.inl ((expLt_iff _ _).mpr (Or.inl h1))
  · by_cases h2 : b1 < a1
    · exact Or.inr (Or.inr ((expLt_iff _ _).mpr (Or.inl h2)))
    · have hEq1 : a1 = b1 := by omega0
      by_cases h3 : a2 < b2
      · exact Or.inl ((expLt_iff _ _).mpr (Or.inr ⟨hEq1, h3⟩))
      · by_cases h4 : b2 < a2
        · exact Or.inr (Or.inr ((expLt_iff _ _).mpr (Or.inr ⟨hEq1.symm, h4⟩)))
        · have hEq2 : a2 = b2 := by omega0
          exact Or.inr (Or.inl (by rw [hEq1, hEq2]))

/-- `expLt` is invariant under additive translation `(dv, dz)`. -/
theorem expLt_shift (a b : Int × Int) (dv dz : Int) :
    expLt (a.1 + dv, a.2 + dz) (b.1 + dv, b.2 + dz) = expLt a b := by
  cases h : expLt a b with
  | true =>
      cases (expLt_iff a b).mp h with
      | inl h1 => exact (expLt_iff _ _).mpr (Or.inl (by omega0))
      | inr h2 =>
          have h2a := h2.1; have h2b := h2.2
          exact (expLt_iff _ _).mpr (Or.inr ⟨by omega0, by omega0⟩)
  | false =>
      cases h2 : expLt (a.1 + dv, a.2 + dz) (b.1 + dv, b.2 + dz) with
      | false => rfl
      | true =>
          have hAB : expLt a b = true := by
            cases (expLt_iff _ _).mp h2 with
            | inl h1 => exact (expLt_iff a b).mpr (Or.inl (by omega0))
            | inr h3 =>
                have h3a := h3.1; have h3b := h3.2
                exact (expLt_iff a b).mpr (Or.inr ⟨by omega0, by omega0⟩)
          rw [h] at hAB
          cases hAB

/-- Checks that a list of `((ev, ez), coeff)` terms is strictly ascending above `prev`
with all coefficients nonzero. -/
@[expose] def isCanonicalFrom (prev : Int × Int) : List ((Int × Int) × Int) → Bool
  | [] => true
  | (e, c) :: rest => expLt prev e && decide (c ≠ 0) && isCanonicalFrom e rest

/-- Checks that a list of `((ev, ez), coeff)` terms is strictly ascending with all
coefficients nonzero. -/
@[expose] def isCanonical : List ((Int × Int) × Int) → Bool
  | [] => true
  | (e, c) :: rest => decide (c ≠ 0) && isCanonicalFrom e rest

set_option genInjectivity false in
/-- Canonical bivariate integral Laurent polynomial in `ℤ[v^{±1}, z^{±1}]`, stored as a
strictly lexicographically sorted list of `((ev, ez), nonzero coeff)` terms. -/
structure BivLaurentInt where
  /-- Strictly sorted list of `((v-exponent, z-exponent), nonzero coefficient)` terms. -/
  terms : List ((Int × Int) × Int)
  /-- Proof that `terms` is strictly sorted with all coefficients nonzero. -/
  canonical : isCanonical terms = true

/-- Structural extensionality from equality of underlying term lists. -/
theorem BivLaurentInt.ext_terms {p q : BivLaurentInt} (h : p.terms = q.terms) : p = q := by
  cases p
  cases q
  dsimp only at h
  subst h
  rfl

/-- Constructive decidable equality on canonical bivariate Laurent polynomials. -/
instance : DecidableEq BivLaurentInt := fun p q =>
  match decEq p.terms q.terms with
  | isTrue h => isTrue (BivLaurentInt.ext_terms h)
  | isFalse h => isFalse (fun hEq => h (congrArg BivLaurentInt.terms hEq))

private theorem isCanonicalFrom_weaken {a b : Int × Int} (hab : expLt a b = true) :
    ∀ {xs : List ((Int × Int) × Int)}, isCanonicalFrom b xs = true → isCanonicalFrom a xs = true
  | [], _ => rfl
  | (e, _) :: _, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, hNe⟩ := and_true_iff.mp h1
      exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨expLt_trans hab hLt, hNe⟩, hRest⟩

private theorem isCanonical_of_from {a : Int × Int} :
    ∀ {xs : List ((Int × Int) × Int)}, isCanonicalFrom a xs = true → isCanonical xs = true
  | [], _ => rfl
  | (_, _) :: _, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨_, hNe⟩ := and_true_iff.mp h1
      exact and_true_iff.mpr ⟨hNe, hRest⟩

/-! ## Raw term operations and canonical preservation -/

/-- Insert a single `(e, c)` term into a canonical term list, combining or canceling matching
exponents. Structurally recursive on the target list. -/
@[expose] def addTermsInsert (e : Int × Int) (c : Int) :
    List ((Int × Int) × Int) → List ((Int × Int) × Int)
  | [] => if c = 0 then [] else [(e, c)]
  | (e2, c2) :: rest =>
      match expLt e e2 with
      | true => if c = 0 then (e2, c2) :: rest else (e, c) :: (e2, c2) :: rest
      | false =>
          if e = e2 then
            let s := c + c2
            if s = 0 then rest else (e, s) :: rest
          else
            (e2, c2) :: addTermsInsert e c rest

/-- Sum two canonical term lists by structurally inserting each term of the first list
into the second. -/
@[expose] def addTerms :
    List ((Int × Int) × Int) → List ((Int × Int) × Int) → List ((Int × Int) × Int)
  | [], ys => ys
  | (e, c) :: xs, ys => addTerms xs (addTermsInsert e c ys)

/-- Negate every coefficient in a term list. -/
@[expose] def negTerms : List ((Int × Int) × Int) → List ((Int × Int) × Int)
  | [] => []
  | (e, c) :: rest => (e, -c) :: negTerms rest

/-- Shift every exponent `(ev, ez)` by `(dv, dz)`. -/
@[expose] def shiftTerms (dv dz : Int) : List ((Int × Int) × Int) → List ((Int × Int) × Int)
  | [] => []
  | ((ev, ez), c) :: rest => ((ev + dv, ez + dz), c) :: shiftTerms dv dz rest

/-- Scale every coefficient by a nonzero integer `k` (returns `[]` for `k = 0`). -/
@[expose] def scaleTerms (k : Int) : List ((Int × Int) × Int) → List ((Int × Int) × Int)
  | [] => []
  | (e, c) :: rest =>
      if k = 0 then [] else (e, k * c) :: scaleTerms k rest

/-- Multiply two canonical term lists. -/
@[expose] def mulTerms :
    List ((Int × Int) × Int) → List ((Int × Int) × Int) → List ((Int × Int) × Int)
  | [], _ => []
  | ((ev, ez), c) :: xs, ys =>
      addTerms (scaleTerms c (shiftTerms ev ez ys)) (mulTerms xs ys)

/-- Coefficient lookup at exponent `e` in a term list. -/
@[expose] def coeffTerms (e : Int × Int) : List ((Int × Int) × Int) → Int
  | [] => 0
  | (e1, c1) :: rest => if e = e1 then c1 else coeffTerms e rest

private theorem isCanonicalFrom_addTermsInsert (e : Int × Int) (c : Int) :
    ∀ {prev : Int × Int} {ys : List ((Int × Int) × Int)},
      expLt prev e = true → isCanonicalFrom prev ys = true →
      isCanonicalFrom prev (addTermsInsert e c ys) = true
  | _, [], hPrevE, _ => by
      rw [addTermsInsert.eq_1]
      by_cases hc : c = 0
      · rw [ite_eq_left hc]; rfl
      · rw [ite_eq_right hc]
        exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hPrevE, decide_eq_true hc⟩, rfl⟩
  | prev, (e2, c2) :: rest, hPrevE, hCan => by
      have ⟨h1, hRest⟩ := and_true_iff.mp hCan
      have ⟨hPrevE2, hNe2⟩ := and_true_iff.mp h1
      rw [addTermsInsert.eq_2]
      cases hLt : expLt e e2 with
      | true =>
          by_cases hc : c = 0
          · rw [ite_eq_left hc]; exact hCan
          · rw [ite_eq_right hc]
            refine and_true_iff.mpr ⟨and_true_iff.mpr ⟨hPrevE, decide_eq_true hc⟩, ?_⟩
            exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hLt, hNe2⟩, hRest⟩
      | false =>
          by_cases hEq : e = e2
          · rw [ite_eq_left hEq]
            dsimp only
            by_cases hs : c + c2 = 0
            · rw [ite_eq_left hs]
              exact isCanonicalFrom_weaken hPrevE2 hRest
            · rw [ite_eq_right hs]
              rw [hEq]
              exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hPrevE2, decide_eq_true hs⟩, hRest⟩
          · rw [ite_eq_right hEq]
            have hE2E : expLt e2 e = true := by
              rcases expLt_trichotomy e e2 with hT | hT | hT
              · rw [hT] at hLt; cases hLt
              · exact False.elim (hEq hT)
              · exact hT
            exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hPrevE2, hNe2⟩,
              isCanonicalFrom_addTermsInsert e c hE2E hRest⟩

private theorem isCanonical_addTermsInsert (e : Int × Int) (c : Int) :
    ∀ {ys : List ((Int × Int) × Int)}, isCanonical ys = true →
      isCanonical (addTermsInsert e c ys) = true
  | [], _ => by
      rw [addTermsInsert.eq_1]
      by_cases hc : c = 0
      · rw [ite_eq_left hc]; rfl
      · rw [ite_eq_right hc]
        exact and_true_iff.mpr ⟨decide_eq_true hc, rfl⟩
  | (e2, c2) :: rest, hCan => by
      have ⟨hNe2, hRest⟩ := and_true_iff.mp hCan
      rw [addTermsInsert.eq_2]
      cases hLt : expLt e e2 with
      | true =>
          by_cases hc : c = 0
          · rw [ite_eq_left hc]; exact hCan
          · rw [ite_eq_right hc]
            refine and_true_iff.mpr ⟨decide_eq_true hc, ?_⟩
            exact and_true_iff.mpr ⟨and_true_iff.mpr ⟨hLt, hNe2⟩, hRest⟩
      | false =>
          by_cases hEq : e = e2
          · rw [ite_eq_left hEq]
            dsimp only
            by_cases hs : c + c2 = 0
            · rw [ite_eq_left hs]
              exact isCanonical_of_from hRest
            · rw [ite_eq_right hs]
              rw [hEq]
              exact and_true_iff.mpr ⟨decide_eq_true hs, hRest⟩
          · rw [ite_eq_right hEq]
            have hE2E : expLt e2 e = true := by
              rcases expLt_trichotomy e e2 with hT | hT | hT
              · rw [hT] at hLt; cases hLt
              · exact False.elim (hEq hT)
              · exact hT
            exact and_true_iff.mpr ⟨hNe2, isCanonicalFrom_addTermsInsert e c hE2E hRest⟩

/-- `addTerms` preserves canonical form. -/
theorem isCanonical_addTerms :
    ∀ (xs ys : List ((Int × Int) × Int)), isCanonical ys = true →
      isCanonical (addTerms xs ys) = true
  | [], _, hY => hY
  | (e, c) :: xs, ys, hY =>
      isCanonical_addTerms xs (addTermsInsert e c ys) (isCanonical_addTermsInsert e c hY)

private theorem isCanonicalFrom_negTerms :
    ∀ {prev : Int × Int} {xs : List ((Int × Int) × Int)},
      isCanonicalFrom prev xs = true → isCanonicalFrom prev (negTerms xs) = true
  | _, [], _ => rfl
  | prev, (e, c) :: rest, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, hNe⟩ := and_true_iff.mp h1
      have hc : c ≠ 0 := of_decide_eq_true hNe
      have hNegNe : -c ≠ 0 := by omega0
      exact and_true_iff.mpr
        ⟨and_true_iff.mpr ⟨hLt, decide_eq_true hNegNe⟩, isCanonicalFrom_negTerms hRest⟩

/-- `negTerms` preserves canonical form. -/
theorem isCanonical_negTerms :
    ∀ {xs : List ((Int × Int) × Int)}, isCanonical xs = true → isCanonical (negTerms xs) = true
  | [], _ => rfl
  | (_, c) :: rest, h => by
      have ⟨hNe, hRest⟩ := and_true_iff.mp h
      have hc : c ≠ 0 := of_decide_eq_true hNe
      have hNegNe : -c ≠ 0 := by omega0
      exact and_true_iff.mpr ⟨decide_eq_true hNegNe, isCanonicalFrom_negTerms hRest⟩

private theorem isCanonicalFrom_shiftTerms (dv dz : Int) :
    ∀ {prev : Int × Int} {xs : List ((Int × Int) × Int)},
      isCanonicalFrom prev xs = true →
      isCanonicalFrom (prev.1 + dv, prev.2 + dz) (shiftTerms dv dz xs) = true
  | _, [], _ => rfl
  | prev, ((ev, ez), c) :: rest, h => by
      have ⟨h1, hRest⟩ := and_true_iff.mp h
      have ⟨hLt, hNe⟩ := and_true_iff.mp h1
      have hShiftLt : expLt (prev.1 + dv, prev.2 + dz) (ev + dv, ez + dz) = true := by
        rw [expLt_shift prev (ev, ez) dv dz]; exact hLt
      exact and_true_iff.mpr
        ⟨and_true_iff.mpr ⟨hShiftLt, hNe⟩, isCanonicalFrom_shiftTerms dv dz hRest⟩

/-- `shiftTerms` preserves canonical form. -/
theorem isCanonical_shiftTerms (dv dz : Int) :
    ∀ {xs : List ((Int × Int) × Int)}, isCanonical xs = true →
      isCanonical (shiftTerms dv dz xs) = true
  | [], _ => rfl
  | ((_, _), _) :: rest, h => by
      have ⟨hNe, hRest⟩ := and_true_iff.mp h
      exact and_true_iff.mpr ⟨hNe, isCanonicalFrom_shiftTerms dv dz hRest⟩

private theorem isCanonicalFrom_scaleTerms (k : Int) :
    ∀ {prev : Int × Int} {xs : List ((Int × Int) × Int)},
      isCanonicalFrom prev xs = true → isCanonicalFrom prev (scaleTerms k xs) = true
  | _, [], _ => rfl
  | prev, (e, c) :: rest, h => by
      unfold scaleTerms
      by_cases hk : k = 0
      · rw [ite_eq_left hk]; rfl
      · rw [ite_eq_right hk]
        have ⟨h1, hRest⟩ := and_true_iff.mp h
        have ⟨hLt, hNe⟩ := and_true_iff.mp h1
        have hc : c ≠ 0 := of_decide_eq_true hNe
        exact and_true_iff.mpr
          ⟨and_true_iff.mpr ⟨hLt, decide_eq_true (Arithmetic.mul_ne_zero hk hc)⟩,
           isCanonicalFrom_scaleTerms k hRest⟩

/-- `scaleTerms` preserves canonical form. -/
theorem isCanonical_scaleTerms (k : Int) :
    ∀ {xs : List ((Int × Int) × Int)}, isCanonical xs = true →
      isCanonical (scaleTerms k xs) = true
  | [], _ => rfl
  | (_, c) :: rest, h => by
      unfold scaleTerms
      by_cases hk : k = 0
      · rw [ite_eq_left hk]; rfl
      · rw [ite_eq_right hk]
        have ⟨hNe, hRest⟩ := and_true_iff.mp h
        have hc : c ≠ 0 := of_decide_eq_true hNe
        exact and_true_iff.mpr
          ⟨decide_eq_true (Arithmetic.mul_ne_zero hk hc), isCanonicalFrom_scaleTerms k hRest⟩

/-- `mulTerms` preserves canonical form. -/
theorem isCanonical_mulTerms :
    ∀ (xs ys : List ((Int × Int) × Int)), isCanonical ys = true →
      isCanonical (mulTerms xs ys) = true
  | [], _, _ => rfl
  | ((_, _), _) :: xs, ys, hY =>
      isCanonical_addTerms _ _ (isCanonical_mulTerms xs ys hY)

/-! ## Coefficient extraction and extensionality -/

private theorem coeffTerms_eq_zero_of_lt {prev e : Int × Int} (hLe : expLt prev e = false) :
    ∀ {xs : List ((Int × Int) × Int)}, isCanonicalFrom prev xs = true → coeffTerms e xs = 0
  | [], _ => rfl
  | (e1, _) :: rest, hCan => by
      have ⟨h1, hRest⟩ := and_true_iff.mp hCan
      have ⟨hPrevE1, _⟩ := and_true_iff.mp h1
      have hNe : e ≠ e1 := by
        intro hEq
        rw [hEq, hPrevE1] at hLe
        cases hLe
      unfold coeffTerms
      rw [ite_eq_right hNe]
      have hNotLt : expLt e1 e = false := by
        cases h2 : expLt e1 e with
        | false => rfl
        | true =>
            have hPE := expLt_trans hPrevE1 h2
            rw [hPE] at hLe
            cases hLe
      exact coeffTerms_eq_zero_of_lt hNotLt hRest

private theorem canonical_terms_eq_of_coeff_eq :
    ∀ {xs ys : List ((Int × Int) × Int)},
      isCanonical xs = true → isCanonical ys = true →
      (∀ e, coeffTerms e xs = coeffTerms e ys) → xs = ys
  | [], [], _, _, _ => rfl
  | (e1, c1) :: rest1, [], hX, _, hCoeff => by
      have ⟨hNe1, _⟩ := and_true_iff.mp hX
      have hc1 : c1 ≠ 0 := of_decide_eq_true hNe1
      have h0 := hCoeff e1
      unfold coeffTerms at h0
      rw [ite_eq_left rfl] at h0
      exact False.elim (hc1 h0)
  | [], (e2, c2) :: rest2, _, hY, hCoeff => by
      have ⟨hNe2, _⟩ := and_true_iff.mp hY
      have hc2 : c2 ≠ 0 := of_decide_eq_true hNe2
      have h0 := hCoeff e2
      unfold coeffTerms at h0
      rw [ite_eq_left rfl] at h0
      exact False.elim (hc2 h0.symm)
  | (e1, c1) :: rest1, (e2, c2) :: rest2, hX, hY, hCoeff => by
      have ⟨hNe1, hRest1⟩ := and_true_iff.mp hX
      have ⟨hNe2, hRest2⟩ := and_true_iff.mp hY
      have hc1 : c1 ≠ 0 := of_decide_eq_true hNe1
      have hc2 : c2 ≠ 0 := of_decide_eq_true hNe2
      rcases expLt_trichotomy e1 e2 with hLt | hEq | hGt
      · have h0 := hCoeff e1
        unfold coeffTerms at h0
        have hNe12 : e1 ≠ e2 := fun h => by rw [h, expLt_irrefl] at hLt; cases hLt
        rw [ite_eq_left rfl, ite_eq_right hNe12] at h0
        have hZero := coeffTerms_eq_zero_of_lt (expLt_asymm hLt) hRest2
        rw [hZero] at h0
        exact False.elim (hc1 h0)
      · subst hEq
        have hHead : c1 = c2 := by
          have h0 := hCoeff e1
          unfold coeffTerms at h0
          rw [ite_eq_left rfl, ite_eq_left rfl] at h0
          exact h0
        subst hHead
        have hTail : rest1 = rest2 :=
          canonical_terms_eq_of_coeff_eq (isCanonical_of_from hRest1) (isCanonical_of_from hRest2)
            (fun e => by
              by_cases he : e = e1
              · subst he
                rw [coeffTerms_eq_zero_of_lt (expLt_irrefl e) hRest1,
                    coeffTerms_eq_zero_of_lt (expLt_irrefl e) hRest2]
              · have h0 := hCoeff e
                unfold coeffTerms at h0
                rw [ite_eq_right he, ite_eq_right he] at h0
                exact h0)
        rw [hTail]
      · have h0 := hCoeff e2
        unfold coeffTerms at h0
        have hNe21 : e2 ≠ e1 := fun h => by rw [h, expLt_irrefl] at hGt; cases hGt
        rw [ite_eq_right hNe21, ite_eq_left rfl] at h0
        have hZero := coeffTerms_eq_zero_of_lt (expLt_asymm hGt) hRest1
        rw [hZero] at h0
        exact False.elim (hc2 h0.symm)

private theorem coeffTerms_addTermsInsert (e0 : Int × Int) (c0 : Int) (e : Int × Int) :
    ∀ {ys : List ((Int × Int) × Int)}, isCanonical ys = true →
      coeffTerms e (addTermsInsert e0 c0 ys) = (if e = e0 then c0 else 0) + coeffTerms e ys
  | [], _ => by
      rw [addTermsInsert.eq_1]
      by_cases hc0 : c0 = 0
      · rw [ite_eq_left hc0]
        unfold coeffTerms
        by_cases he : e = e0
        · rw [ite_eq_left he, hc0]; rfl
        · rw [ite_eq_right he]; rfl
      · rw [ite_eq_right hc0]
        unfold coeffTerms
        by_cases he : e = e0
        · rw [ite_eq_left he, ite_eq_left he]; omega0
        · rw [ite_eq_right he, ite_eq_right he]; rfl
  | (e2, c2) :: rest, hCan => by
      have ⟨_, hRest⟩ := and_true_iff.mp hCan
      rw [addTermsInsert.eq_2]
      cases hLt : expLt e0 e2 with
      | true =>
          dsimp only
          by_cases hc0 : c0 = 0
          · rw [ite_eq_left hc0]
            by_cases he : e = e0
            · rw [ite_eq_left he, hc0]; omega0
            · rw [ite_eq_right he]; omega0
          · rw [ite_eq_right hc0]
            change (if e = e0 then c0 else if e = e2 then c2 else coeffTerms e rest) =
              (if e = e0 then c0 else 0) + (if e = e2 then c2 else coeffTerms e rest)
            by_cases he : e = e0
            · have hNe2 : e ≠ e2 := fun h => by
                rw [he] at h; rw [h, expLt_irrefl] at hLt; cases hLt
              rw [ite_eq_left he, ite_eq_left he, ite_eq_right hNe2]
              have hRestZero : coeffTerms e rest = 0 := by
                rw [he]; exact coeffTerms_eq_zero_of_lt (expLt_asymm hLt) hRest
              rw [hRestZero]; omega0
            · rw [ite_eq_right he, ite_eq_right he]; omega0
      | false =>
          dsimp only
          by_cases hEq : e0 = e2
          · rw [ite_eq_left hEq]
            by_cases hs : c0 + c2 = 0
            · rw [ite_eq_left hs]
              change coeffTerms e rest =
                (if e = e0 then c0 else 0) + (if e = e2 then c2 else coeffTerms e rest)
              by_cases he : e = e0
              · rw [ite_eq_left he]
                have hHe2 : e = e2 := he.trans hEq
                rw [ite_eq_left hHe2]
                have hRestZero : coeffTerms e rest = 0 := by
                  rw [hHe2]; exact coeffTerms_eq_zero_of_lt (expLt_irrefl e2) hRest
                rw [hRestZero]; omega0
              · have hNe2 : e ≠ e2 := fun h => he (h.trans hEq.symm)
                rw [ite_eq_right he, ite_eq_right hNe2]; omega0
            · rw [ite_eq_right hs]
              change (if e = e0 then c0 + c2 else coeffTerms e rest) =
                (if e = e0 then c0 else 0) + (if e = e2 then c2 else coeffTerms e rest)
              by_cases he : e = e0
              · have hHe2 : e = e2 := he.trans hEq
                rw [ite_eq_left he, ite_eq_left he, ite_eq_left hHe2]
              · have hNe2 : e ≠ e2 := fun h => he (h.trans hEq.symm)
                rw [ite_eq_right he, ite_eq_right he, ite_eq_right hNe2]; omega0
          · rw [ite_eq_right hEq]
            change (if e = e2 then c2 else coeffTerms e (addTermsInsert e0 c0 rest)) =
              (if e = e0 then c0 else 0) + (if e = e2 then c2 else coeffTerms e rest)
            by_cases hE2 : e = e2
            · have hNe0 : e ≠ e0 := fun h => hEq (h.symm.trans hE2)
              rw [ite_eq_left hE2, ite_eq_right hNe0, ite_eq_left hE2]; omega0
            · rw [ite_eq_right hE2, ite_eq_right hE2]
              exact coeffTerms_addTermsInsert e0 c0 e (isCanonical_of_from hRest)

private theorem coeffTerms_addTerms (e : Int × Int) :
    ∀ (xs ys : List ((Int × Int) × Int)), isCanonical xs = true → isCanonical ys = true →
      coeffTerms e (addTerms xs ys) = coeffTerms e xs + coeffTerms e ys
  | [], ys, _, _ => by
      change coeffTerms e ys = 0 + coeffTerms e ys; omega0
  | (e1, c1) :: xs, ys, hX, hY => by
      have ⟨_, hRestX⟩ := and_true_iff.mp hX
      change coeffTerms e (addTerms xs (addTermsInsert e1 c1 ys)) =
        (if e = e1 then c1 else coeffTerms e xs) + coeffTerms e ys
      rw [coeffTerms_addTerms e xs (addTermsInsert e1 c1 ys) (isCanonical_of_from hRestX)
            (isCanonical_addTermsInsert e1 c1 hY)]
      rw [coeffTerms_addTermsInsert e1 c1 e hY]
      by_cases he : e = e1
      · rw [ite_eq_left he, ite_eq_left he]
        have hZero : coeffTerms e xs = 0 := by
          rw [he]; exact coeffTerms_eq_zero_of_lt (expLt_irrefl e1) hRestX
        rw [hZero]; omega0
      · rw [ite_eq_right he, ite_eq_right he]; omega0

private theorem coeffTerms_negTerms (e : Int × Int) :
    ∀ (xs : List ((Int × Int) × Int)), coeffTerms e (negTerms xs) = -coeffTerms e xs
  | [] => rfl
  | (e1, c1) :: rest => by
      unfold negTerms coeffTerms
      by_cases he : e = e1
      · rw [ite_eq_left he, ite_eq_left he]
      · rw [ite_eq_right he, ite_eq_right he]
        exact coeffTerms_negTerms e rest

private theorem coeffTerms_shiftTerms (dv dz : Int) (e : Int × Int) :
    ∀ (xs : List ((Int × Int) × Int)),
      coeffTerms e (shiftTerms dv dz xs) = coeffTerms (e.1 - dv, e.2 - dz) xs
  | [] => rfl
  | ((ev, ez), c) :: rest => by
      unfold shiftTerms coeffTerms
      by_cases he : e = (ev + dv, ez + dz)
      · have he' : (e.1 - dv, e.2 - dz) = (ev, ez) := by
          rw [he]; exact Prod.ext (by omega0) (by omega0)
        rw [ite_eq_left he, ite_eq_left he']
      · have he' : (e.1 - dv, e.2 - dz) ≠ (ev, ez) := fun h => he (by
          rcases e with ⟨e1, e2⟩
          have h1 : e1 - dv = ev := congrArg Prod.fst h
          have h2 : e2 - dz = ez := congrArg Prod.snd h
          exact Prod.ext (by omega0) (by omega0))
        rw [ite_eq_right he, ite_eq_right he']
        exact coeffTerms_shiftTerms dv dz e rest

private theorem coeffTerms_scaleTerms (k : Int) (e : Int × Int) :
    ∀ (xs : List ((Int × Int) × Int)), coeffTerms e (scaleTerms k xs) = k * coeffTerms e xs
  | [] => (Int.mul_zero k).symm
  | (e1, c1) :: rest => by
      unfold scaleTerms
      by_cases hk : k = 0
      · rw [ite_eq_left hk, hk, Arithmetic.zero_mul]; rfl
      · rw [ite_eq_right hk]
        unfold coeffTerms
        by_cases he : e = e1
        · rw [ite_eq_left he, ite_eq_left he]
        · rw [ite_eq_right he, ite_eq_right he]
          exact coeffTerms_scaleTerms k e rest

/-- Convolution formula for `coeffTerms e (mulTerms xs ys)`. -/
private def convTerms (e : Int × Int) :
    List ((Int × Int) × Int) → List ((Int × Int) × Int) → Int
  | [], _ => 0
  | ((ev, ez), c) :: xs, ys =>
      c * coeffTerms (e.1 - ev, e.2 - ez) ys + convTerms e xs ys

private theorem coeffTerms_mulTerms (e : Int × Int) :
    ∀ (xs ys : List ((Int × Int) × Int)), isCanonical ys = true →
      coeffTerms e (mulTerms xs ys) = convTerms e xs ys
  | [], _, _ => rfl
  | ((ev, ez), c) :: xs, ys, hY => by
      unfold mulTerms convTerms
      have hCanScale : isCanonical (scaleTerms c (shiftTerms ev ez ys)) = true :=
        isCanonical_scaleTerms c (isCanonical_shiftTerms ev ez hY)
      have hCanMul : isCanonical (mulTerms xs ys) = true := isCanonical_mulTerms xs ys hY
      rw [coeffTerms_addTerms e _ _ hCanScale hCanMul,
          coeffTerms_scaleTerms c e, coeffTerms_shiftTerms ev ez e,
          coeffTerms_mulTerms e xs ys hY]

private theorem convTerms_right_nil (e : Int × Int) :
    ∀ (xs : List ((Int × Int) × Int)), convTerms e xs [] = 0
  | [] => rfl
  | ((_, _), c) :: xs => by
      unfold convTerms coeffTerms
      rw [Int.mul_zero, convTerms_right_nil e xs]; rfl

private theorem convTerms_addTermsInsert (e e0 : Int × Int) (c0 : Int)
    (ys : List ((Int × Int) × Int)) :
    ∀ (xs : List ((Int × Int) × Int)),
      convTerms e (addTermsInsert e0 c0 xs) ys =
        c0 * coeffTerms (e.1 - e0.1, e.2 - e0.2) ys + convTerms e xs ys
  | [] => by
      rw [addTermsInsert.eq_1]
      by_cases hc : c0 = 0
      · rw [ite_eq_left hc, hc, Arithmetic.zero_mul]; rfl
      · rw [ite_eq_right hc]; rfl
  | (e2, c2) :: rest => by
      rw [addTermsInsert.eq_2]
      cases hLt : expLt e0 e2 with
      | true =>
          dsimp only
          by_cases hc : c0 = 0
          · rw [ite_eq_left hc, hc, Arithmetic.zero_mul]; omega0
          · rw [ite_eq_right hc]; rfl
      | false =>
          dsimp only
          by_cases hEq : e0 = e2
          · rw [ite_eq_left hEq]
            by_cases hs : c0 + c2 = 0
            · rw [ite_eq_left hs]
              change convTerms e rest ys =
                c0 * coeffTerms (e.1 - e0.1, e.2 - e0.2) ys +
                (c2 * coeffTerms (e.1 - e2.1, e.2 - e2.2) ys + convTerms e rest ys)
              rw [hEq]
              have hDist : c0 * coeffTerms (e.1 - e2.1, e.2 - e2.2) ys +
                  c2 * coeffTerms (e.1 - e2.1, e.2 - e2.2) ys = 0 := by
                rw [← Arithmetic.add_mul, hs, Arithmetic.zero_mul]
              omega0
            · rw [ite_eq_right hs]
              change (c0 + c2) * coeffTerms (e.1 - e0.1, e.2 - e0.2) ys + convTerms e rest ys =
                c0 * coeffTerms (e.1 - e0.1, e.2 - e0.2) ys +
                (c2 * coeffTerms (e.1 - e2.1, e.2 - e2.2) ys + convTerms e rest ys)
              rw [hEq, Arithmetic.add_mul]
              omega0
          · rw [ite_eq_right hEq]
            change c2 * coeffTerms (e.1 - e2.1, e.2 - e2.2) ys +
                convTerms e (addTermsInsert e0 c0 rest) ys =
              c0 * coeffTerms (e.1 - e0.1, e.2 - e0.2) ys +
              (c2 * coeffTerms (e.1 - e2.1, e.2 - e2.2) ys + convTerms e rest ys)
            rw [convTerms_addTermsInsert e e0 c0 ys rest]
            omega0

private theorem convTerms_addTerms (e : Int × Int) (zs : List ((Int × Int) × Int)) :
    ∀ (xs ys : List ((Int × Int) × Int)),
      convTerms e (addTerms xs ys) zs = convTerms e xs zs + convTerms e ys zs
  | [], ys => by change convTerms e ys zs = 0 + convTerms e ys zs; omega0
  | (e1, c1) :: xs, ys => by
      change convTerms e (addTerms xs (addTermsInsert e1 c1 ys)) zs =
        (c1 * coeffTerms (e.1 - e1.1, e.2 - e1.2) zs + convTerms e xs zs) + convTerms e ys zs
      rw [convTerms_addTerms e zs xs (addTermsInsert e1 c1 ys),
          convTerms_addTermsInsert e e1 c1 zs ys]
      omega0

private theorem convTerms_comm_head (e : Int × Int) (ev ez c : Int) :
    ∀ {ys : List ((Int × Int) × Int)}, isCanonical ys = true →
      c * coeffTerms (e.1 - ev, e.2 - ez) ys =
        ys.foldr (fun t acc =>
          (if (e.1 - t.1.1, e.2 - t.1.2) = (ev, ez) then t.2 * c else 0) + acc) 0
  | [], _ => Int.mul_zero c
  | ((yv, yz), yc) :: rest, hY => by
      have ⟨_, hRest⟩ := and_true_iff.mp hY
      dsimp only [List.foldr, coeffTerms]
      by_cases hEq : (e.1 - ev, e.2 - ez) = (yv, yz)
      · have hEq' : (e.1 - yv, e.2 - yz) = (ev, ez) := by
          have h1 : e.1 - ev = yv := congrArg Prod.fst hEq
          have h2 : e.2 - ez = yz := congrArg Prod.snd hEq
          exact Prod.ext (by omega0) (by omega0)
        rw [ite_eq_left hEq, ite_eq_left hEq']
        have hTail := convTerms_comm_head e ev ez c (isCanonical_of_from hRest)
        have hZero : coeffTerms (e.1 - ev, e.2 - ez) rest = 0 := by
          rw [hEq]; exact coeffTerms_eq_zero_of_lt (expLt_irrefl (yv, yz)) hRest
        rw [hZero, Int.mul_zero] at hTail
        rw [← hTail, Int.add_zero, Arithmetic.mul_comm]
      · have hNe' : (e.1 - yv, e.2 - yz) ≠ (ev, ez) := fun h => hEq (by
          have h1 : e.1 - yv = ev := congrArg Prod.fst h
          have h2 : e.2 - yz = ez := congrArg Prod.snd h
          exact Prod.ext (by omega0) (by omega0))
        rw [ite_eq_right hEq, ite_eq_right hNe', Int.zero_add]
        exact convTerms_comm_head e ev ez c (isCanonical_of_from hRest)

private theorem convTerms_cons_right (e : Int × Int) (ev ez c : Int)
    (rest : List ((Int × Int) × Int)) (hRest : isCanonicalFrom (ev, ez) rest = true) :
    ∀ (ys : List ((Int × Int) × Int)),
      convTerms e ys (((ev, ez), c) :: rest) =
        ys.foldr (fun t acc =>
          (if (e.1 - t.1.1, e.2 - t.1.2) = (ev, ez) then t.2 * c else 0) + acc) 0 +
        convTerms e ys rest
  | [] => rfl
  | ((yv, yz), yc) :: ys => by
      dsimp only [List.foldr, convTerms, coeffTerms]
      rw [convTerms_cons_right e ev ez c rest hRest ys]
      by_cases hEq : (e.1 - yv, e.2 - yz) = (ev, ez)
      · rw [ite_eq_left hEq, ite_eq_left hEq]
        have hZero : coeffTerms (e.1 - yv, e.2 - yz) rest = 0 := by
          rw [hEq]; exact coeffTerms_eq_zero_of_lt (expLt_irrefl (ev, ez)) hRest
        rw [hZero, Int.mul_zero]; omega0
      · rw [ite_eq_right hEq, ite_eq_right hEq]; omega0

private theorem convTerms_comm (e : Int × Int) :
    ∀ {xs ys : List ((Int × Int) × Int)},
      isCanonical xs = true → isCanonical ys = true →
      convTerms e xs ys = convTerms e ys xs
  | [], ys, _, _ => (convTerms_right_nil e ys).symm
  | ((ev, ez), c) :: rest, ys, hX, hY => by
      have ⟨_, hRest⟩ := and_true_iff.mp hX
      change c * coeffTerms (e.1 - ev, e.2 - ez) ys + convTerms e rest ys =
        convTerms e ys (((ev, ez), c) :: rest)
      rw [convTerms_cons_right e ev ez c rest hRest ys,
          convTerms_comm_head e ev ez c hY,
          convTerms_comm e (isCanonical_of_from hRest) hY]

private theorem convTerms_scaleTerms (k : Int) (e : Int × Int) (ys : List ((Int × Int) × Int)) :
    ∀ (xs : List ((Int × Int) × Int)),
      convTerms e (scaleTerms k xs) ys = k * convTerms e xs ys
  | [] => (Int.mul_zero k).symm
  | ((ev, ez), c) :: rest => by
      unfold scaleTerms
      by_cases hk : k = 0
      · rw [ite_eq_left hk, hk, Arithmetic.zero_mul]; rfl
      · rw [ite_eq_right hk]
        unfold convTerms
        rw [convTerms_scaleTerms k e ys rest, Arithmetic.mul_add, Arithmetic.mul_assoc]

private theorem convTerms_shiftTerms (dv dz : Int) (e : Int × Int)
    (ys : List ((Int × Int) × Int)) :
    ∀ (xs : List ((Int × Int) × Int)),
      convTerms e (shiftTerms dv dz xs) ys = convTerms (e.1 - dv, e.2 - dz) xs ys
  | [] => rfl
  | ((ev, ez), c) :: rest => by
      unfold shiftTerms convTerms
      have hSub : (e.1 - (ev + dv), e.2 - (ez + dz)) = (e.1 - dv - ev, e.2 - dz - ez) :=
        Prod.ext (by omega0) (by omega0)
      rw [hSub, convTerms_shiftTerms dv dz e ys rest]

private theorem convTerms_mulTerms (e : Int × Int) (zs : List ((Int × Int) × Int)) :
    ∀ (xs ys : List ((Int × Int) × Int)),
      convTerms e (mulTerms xs ys) zs =
        xs.foldr (fun t acc => t.2 * convTerms (e.1 - t.1.1, e.2 - t.1.2) ys zs + acc) 0
  | [], _ => rfl
  | ((ev, ez), c) :: xs, ys => by
      unfold mulTerms
      dsimp only [List.foldr]
      rw [convTerms_addTerms e zs, convTerms_scaleTerms c e zs,
          convTerms_shiftTerms ev ez e zs ys, convTerms_mulTerms e zs xs ys]

private theorem convTerms_right_mulTerms (e : Int × Int)
    (ys zs : List ((Int × Int) × Int)) (hZ : isCanonical zs = true) :
    ∀ (xs : List ((Int × Int) × Int)),
      convTerms e xs (mulTerms ys zs) =
        xs.foldr (fun t acc => t.2 * convTerms (e.1 - t.1.1, e.2 - t.1.2) ys zs + acc) 0
  | [] => rfl
  | ((ev, ez), c) :: xs => by
      change c * coeffTerms (e.1 - ev, e.2 - ez) (mulTerms ys zs) +
          convTerms e xs (mulTerms ys zs) =
        c * convTerms (e.1 - ev, e.2 - ez) ys zs +
          xs.foldr (fun t acc => t.2 * convTerms (e.1 - t.1.1, e.2 - t.1.2) ys zs + acc) 0
      rw [coeffTerms_mulTerms _ ys zs hZ, convTerms_right_mulTerms e ys zs hZ xs]

/-! ## Public `BivLaurentInt` constructors and operations -/

/-- Zero polynomial `0 ∈ ℤ[v^{±1}, z^{±1}]`. -/
@[expose] def zero : BivLaurentInt := ⟨[], rfl⟩

/-- Unit polynomial `1 ∈ ℤ[v^{±1}, z^{±1}]`. -/
@[expose] def one : BivLaurentInt := ⟨[((0, 0), 1)], rfl⟩

/-- Single monomial `c · v^{ev} z^{ez}` (returns `zero` if `c = 0`). -/
@[expose] def monomial (c ev ez : Int) : BivLaurentInt :=
  if h : c = 0 then zero
  else ⟨[((ev, ez), c)], and_true_iff.mpr ⟨decide_eq_true h, rfl⟩⟩

/-- Integer constant polynomial `c`. -/
@[expose] def const (c : Int) : BivLaurentInt := monomial c 0 0

/-- Pure power `v^e`. -/
@[expose] def vPow (e : Int) : BivLaurentInt := ⟨[((e, 0), 1)], rfl⟩

/-- Pure power `z^e`. -/
@[expose] def zPow (e : Int) : BivLaurentInt := ⟨[((0, e), 1)], rfl⟩

/-- Coefficient of `v^{ev} z^{ez}` in `p`. -/
@[expose] def coeff (ev ez : Int) (p : BivLaurentInt) : Int :=
  coeffTerms (ev, ez) p.terms

/-- Coefficient-wise extensionality for `BivLaurentInt`. -/
theorem ext {p q : BivLaurentInt} (h : ∀ ev ez, coeff ev ez p = coeff ev ez q) : p = q :=
  BivLaurentInt.ext_terms
    (canonical_terms_eq_of_coeff_eq p.canonical q.canonical (fun ⟨ev, ez⟩ => h ev ez))

/-- Addition in `ℤ[v^{±1}, z^{±1}]`. -/
@[expose] def add (p q : BivLaurentInt) : BivLaurentInt :=
  ⟨addTerms p.terms q.terms, isCanonical_addTerms p.terms q.terms q.canonical⟩

/-- Additive inverse in `ℤ[v^{±1}, z^{±1}]`. -/
@[expose] def neg (p : BivLaurentInt) : BivLaurentInt :=
  ⟨negTerms p.terms, isCanonical_negTerms p.canonical⟩

/-- Subtraction `p - q` in `ℤ[v^{±1}, z^{±1}]`. -/
@[expose] def sub (p q : BivLaurentInt) : BivLaurentInt := add p (neg q)

/-- Monomial shift `v^{dv} z^{dz} · p`. -/
@[expose] def shift (dv dz : Int) (p : BivLaurentInt) : BivLaurentInt :=
  ⟨shiftTerms dv dz p.terms, isCanonical_shiftTerms dv dz p.canonical⟩

/-- Integer scalar multiplication `k · p`. -/
@[expose] def scale (k : Int) (p : BivLaurentInt) : BivLaurentInt :=
  ⟨scaleTerms k p.terms, isCanonical_scaleTerms k p.canonical⟩

/-- Multiplication in `ℤ[v^{±1}, z^{±1}]`. -/
@[expose] def mul (p q : BivLaurentInt) : BivLaurentInt :=
  ⟨mulTerms p.terms q.terms, isCanonical_mulTerms p.terms q.terms q.canonical⟩

/-- Mirror reflection `v ↦ v⁻¹` (keeping `z` fixed). -/
@[expose] def invertV (p : BivLaurentInt) : BivLaurentInt :=
  p.terms.foldl (fun acc t => add acc (monomial t.2 (-t.1.1) t.1.2)) zero

/-- Signed mirror reflection `v ↦ -v⁻¹` (keeping `z` fixed), matching HOMFLY-PT mirroring
`P(L^*)(v, z) = P(L)(-v⁻¹, z)` for arbitrary knots and multi-component links. -/
@[expose] def invertNegV (p : BivLaurentInt) : BivLaurentInt :=
  p.terms.foldl (fun acc t =>
    let c' := if t.1.1 % 2 = 0 then t.2 else -t.2
    add acc (monomial c' (-t.1.1) t.1.2)) zero

/-! ## Coefficient laws and ring axioms -/

/-- Coefficient of `zero` is `0`. -/
theorem coeff_zero (ev ez : Int) : coeff ev ez zero = 0 := rfl

/-- Coefficient of `one` is `1` at `(0, 0)` and `0` elsewhere. -/
theorem coeff_one (ev ez : Int) :
    coeff ev ez one = if ev = 0 ∧ ez = 0 then 1 else 0 := by
  unfold coeff one coeffTerms
  by_cases h : (ev, ez) = (0, 0)
  · have hP : ev = 0 ∧ ez = 0 := ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    rw [ite_eq_left h, ite_eq_left hP]
  · have hP : ¬(ev = 0 ∧ ez = 0) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
    rw [ite_eq_right h, ite_eq_right hP]; rfl

/-- Coefficient of `add p q` is the sum of coefficients. -/
theorem coeff_add (ev ez : Int) (p q : BivLaurentInt) :
    coeff ev ez (add p q) = coeff ev ez p + coeff ev ez q :=
  coeffTerms_addTerms (ev, ez) p.terms q.terms p.canonical q.canonical

/-- Coefficient of `neg p` is the negated coefficient. -/
theorem coeff_neg (ev ez : Int) (p : BivLaurentInt) :
    coeff ev ez (neg p) = -coeff ev ez p :=
  coeffTerms_negTerms (ev, ez) p.terms

/-- Coefficient of `sub p q` is the difference of coefficients. -/
theorem coeff_sub (ev ez : Int) (p q : BivLaurentInt) :
    coeff ev ez (sub p q) = coeff ev ez p - coeff ev ez q := by
  unfold sub
  rw [coeff_add, coeff_neg]
  omega0

/-- Coefficient of `shift dv dz p` is shifted by `(-dv, -dz)`. -/
theorem coeff_shift (dv dz ev ez : Int) (p : BivLaurentInt) :
    coeff ev ez (shift dv dz p) = coeff (ev - dv) (ez - dz) p :=
  coeffTerms_shiftTerms dv dz (ev, ez) p.terms

/-- Coefficient of `scale k p` is scaled by `k`. -/
theorem coeff_scale (k ev ez : Int) (p : BivLaurentInt) :
    coeff ev ez (scale k p) = k * coeff ev ez p :=
  coeffTerms_scaleTerms k (ev, ez) p.terms

/-- Commutativity of addition. -/
theorem add_comm (p q : BivLaurentInt) : add p q = add q p :=
  ext (fun ev ez => by rw [coeff_add, coeff_add]; omega0)

/-- Associativity of addition. -/
theorem add_assoc (p q r : BivLaurentInt) : add (add p q) r = add p (add q r) :=
  ext (fun ev ez => by rw [coeff_add, coeff_add, coeff_add, coeff_add]; omega0)

/-- Left additive identity. -/
theorem zero_add (p : BivLaurentInt) : add zero p = p :=
  ext (fun ev ez => by rw [coeff_add, coeff_zero]; omega0)

/-- Right additive identity. -/
theorem add_zero (p : BivLaurentInt) : add p zero = p :=
  ext (fun ev ez => by rw [coeff_add, coeff_zero]; omega0)

/-- Right additive inverse. -/
theorem add_neg (p : BivLaurentInt) : add p (neg p) = zero :=
  ext (fun ev ez => by rw [coeff_add, coeff_neg, coeff_zero]; omega0)

/-- Subtraction equals addition of negation. -/
theorem sub_eq_add_neg (p q : BivLaurentInt) : sub p q = add p (neg q) := rfl

/-- Double negation cancels. -/
theorem neg_neg (p : BivLaurentInt) : neg (neg p) = p :=
  ext (fun ev ez => by rw [coeff_neg, coeff_neg]; omega0)

/-- Negation distributes over addition. -/
theorem neg_add (p q : BivLaurentInt) : neg (add p q) = add (neg p) (neg q) :=
  ext (fun ev ez => by rw [coeff_neg, coeff_add, coeff_add, coeff_neg, coeff_neg]; omega0)

/-- Left zero multiplication. -/
theorem zero_mul (p : BivLaurentInt) : mul zero p = zero := rfl

/-- Right zero multiplication. -/
theorem mul_zero (p : BivLaurentInt) : mul p zero = zero :=
  ext (fun ev ez => by
    unfold coeff mul
    rw [coeffTerms_mulTerms _ _ _ zero.canonical]
    exact convTerms_right_nil (ev, ez) p.terms)

/-- Left multiplicative identity. -/
theorem one_mul (p : BivLaurentInt) : mul one p = p :=
  ext (fun ev ez => by
    unfold coeff mul one
    rw [coeffTerms_mulTerms _ _ _ p.canonical]
    unfold convTerms
    change 1 * coeffTerms (ev - 0, ez - 0) p.terms + 0 = coeffTerms (ev, ez) p.terms
    have hSub : (ev - 0, ez - 0) = (ev, ez) := Prod.ext (by omega0) (by omega0)
    rw [hSub, Int.one_mul, Int.add_zero])

/-- Commutativity of multiplication. -/
theorem mul_comm (p q : BivLaurentInt) : mul p q = mul q p :=
  ext (fun ev ez => by
    unfold coeff mul
    rw [coeffTerms_mulTerms _ _ _ q.canonical,
        coeffTerms_mulTerms _ _ _ p.canonical,
        convTerms_comm _ p.canonical q.canonical])

/-- Right multiplicative identity. -/
theorem mul_one (p : BivLaurentInt) : mul p one = p :=
  (mul_comm p one).trans (one_mul p)

/-- Associativity of multiplication. -/
theorem mul_assoc (p q r : BivLaurentInt) : mul (mul p q) r = mul p (mul q r) :=
  ext (fun ev ez => by
    unfold coeff mul
    rw [coeffTerms_mulTerms _ _ _ r.canonical,
        coeffTerms_mulTerms _ _ _ (isCanonical_mulTerms q.terms r.terms r.canonical),
        convTerms_mulTerms _ r.terms p.terms q.terms,
        convTerms_right_mulTerms _ q.terms r.terms r.canonical p.terms])

/-- Right distributivity of multiplication over addition. -/
theorem add_mul (p q r : BivLaurentInt) : mul (add p q) r = add (mul p r) (mul q r) :=
  ext (fun ev ez => by
    unfold coeff mul add
    rw [coeffTerms_mulTerms _ _ _ r.canonical,
        coeffTerms_addTerms _ _ _ (isCanonical_mulTerms p.terms r.terms r.canonical)
          (isCanonical_mulTerms q.terms r.terms r.canonical),
        coeffTerms_mulTerms _ _ _ r.canonical,
        coeffTerms_mulTerms _ _ _ r.canonical,
        convTerms_addTerms _ r.terms p.terms q.terms])

/-- Left distributivity of multiplication over addition. -/
theorem mul_add (p q r : BivLaurentInt) : mul p (add q r) = add (mul p q) (mul p r) := by
  rw [mul_comm, add_mul, mul_comm q p, mul_comm r p]

/-- Multiplication of negated left factor. -/
theorem neg_mul (p q : BivLaurentInt) : mul (neg p) q = neg (mul p q) := by
  have h : add (mul p q) (mul (neg p) q) = zero := by
    rw [← add_mul, add_neg, zero_mul]
  refine ext (fun ev ez => ?_)
  have hc := congrArg (coeff ev ez) h
  rw [coeff_add, coeff_zero] at hc
  rw [coeff_neg]
  omega0

/-- Multiplication of negated right factor. -/
theorem mul_neg (p q : BivLaurentInt) : mul p (neg q) = neg (mul p q) := by
  rw [mul_comm, neg_mul, mul_comm]

/-! ## Specializations to Conway and Jones polynomials -/

/-- Specialize `v = 1` in `p ∈ ℤ[v^{±1}, z^{±1}]` to obtain the univariate Conway
Laurent polynomial in `ℤ[z^{±1}]`. -/
@[expose] def toConway (p : BivLaurentInt) : LaurentInt :=
  p.terms.foldl (fun acc t => Integer.add acc (Integer.monomial t.2 t.1.2)) Integer.zero

/-- Exact quotient of `q` by `A⁻² - A² = A⁻² (1 - A⁴)`, shifted by `+2`. -/
@[expose] def divByJonesZ (q : LaurentInt) : LaurentInt :=
  let d := Integer.sub Integer.one (Integer.varPow 4)
  Integer.shift 2 (Integer.divMonic q d).1

/-- Iterate `divByJonesZ` `k` times. -/
@[expose] def divByJonesZPow : Nat → LaurentInt → LaurentInt
  | 0, q => q
  | k + 1, q => divByJonesZPow k (divByJonesZ q)

/-- Minimum `z`-exponent of `p`, capped above at `0`. -/
@[expose] def minZExp (p : BivLaurentInt) : Int :=
  p.terms.foldl (fun acc t => if t.1.2 < acc then t.1.2 else acc) 0

/-- Specialize `v = A⁻⁴, z = A⁻² - A²` in `p ∈ ℤ[v^{±1}, z^{±1}]` to obtain the
univariate Jones polynomial in `ℤ[A, A⁻¹]`, handling negative `z`-powers (for
multi-component links) by exact division by `A⁻² - A²`. -/
@[expose] def toJones (p : BivLaurentInt) : LaurentInt :=
  let minZ := minZExp p
  let shiftZ := (-minZ).toNat
  let zBase := Integer.sub (Integer.varPow (-2)) (Integer.varPow 2)
  let num := p.terms.foldl (fun acc t =>
    let ev := t.1.1
    let ez := t.1.2
    let c := t.2
    let zDeg := (ez - minZ).toNat
    let term := Integer.mul (Integer.monomial c (-4 * ev)) (Integer.pow zBase zDeg)
    Integer.add acc term) Integer.zero
  divByJonesZPow shiftZ num

/-! ## Powers, monomial identities, `v`-support bounds, and `toConway` ring laws -/

/-- Natural-number power `p^n` in `ℤ[v^{±1}, z^{±1}]`. -/
@[expose] def pow (p : BivLaurentInt) : Nat → BivLaurentInt
  | 0 => one
  | n + 1 => mul p (pow p n)

/-- Zeroth power equals `one`. -/
theorem pow_zero (p : BivLaurentInt) : pow p 0 = one := rfl

/-- Successor power satisfies `p^{n + 1} = p · p^n`. -/
theorem pow_succ (p : BivLaurentInt) (n : Nat) : pow p (n + 1) = mul p (pow p n) := rfl

/-- Right distributivity of multiplication over subtraction. -/
theorem sub_mul (p q r : BivLaurentInt) : mul (sub p q) r = sub (mul p r) (mul q r) := by
  unfold sub
  rw [add_mul, neg_mul]

/-- Left distributivity of multiplication over subtraction. -/
theorem mul_sub (p q r : BivLaurentInt) : mul p (sub q r) = sub (mul p q) (mul p r) := by
  unfold sub
  rw [mul_add, mul_neg]

/-- Coefficient of `vPow d` is `1` at `(d, 0)` and `0` elsewhere. -/
theorem coeff_vPow (d ev ez : Int) :
    coeff ev ez (vPow d) = if ev = d ∧ ez = 0 then 1 else 0 := by
  unfold coeff vPow coeffTerms
  by_cases h : (ev, ez) = (d, 0)
  · have hP : ev = d ∧ ez = 0 := ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    rw [ite_eq_left h, ite_eq_left hP]
  · have hP : ¬(ev = d ∧ ez = 0) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
    rw [ite_eq_right h, ite_eq_right hP]; rfl

/-- Coefficient of `zPow d` is `1` at `(0, d)` and `0` elsewhere. -/
theorem coeff_zPow (d ev ez : Int) :
    coeff ev ez (zPow d) = if ev = 0 ∧ ez = d then 1 else 0 := by
  unfold coeff zPow coeffTerms
  by_cases h : (ev, ez) = (0, d)
  · have hP : ev = 0 ∧ ez = d := ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    rw [ite_eq_left h, ite_eq_left hP]
  · have hP : ¬(ev = 0 ∧ ez = d) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
    rw [ite_eq_right h, ite_eq_right hP]; rfl

/-- Multiplying by `vPow d` shifts the `v`-exponent by `d`. -/
theorem mul_vPow_eq_shift (d : Int) (p : BivLaurentInt) :
    mul (vPow d) p = shift d 0 p := by
  refine ext (fun ev ez => ?_)
  unfold coeff mul vPow
  rw [coeffTerms_mulTerms _ _ _ p.canonical]
  change 1 * coeffTerms (ev - d, ez - 0) p.terms + 0 = coeff ev ez (shift d 0 p)
  rw [coeff_shift]
  have hSub : (ev - d, ez - 0) = (ev - d, ez - 0) := rfl
  rw [Int.one_mul, Int.add_zero]
  rfl

/-- Multiplying two powers of `v` adds their exponents. -/
theorem vPow_mul (a b : Int) : mul (vPow a) (vPow b) = vPow (a + b) := by
  refine ext (fun ev ez => ?_)
  rw [mul_vPow_eq_shift, coeff_shift, coeff_vPow, coeff_vPow]
  by_cases h : ev = a + b ∧ ez = 0
  · have h' : ev - a = b ∧ ez - 0 = 0 := ⟨by omega0, by omega0⟩
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬(ev - a = b ∧ ez - 0 = 0) := fun ⟨h1, h2⟩ => h ⟨by omega0, by omega0⟩
    rw [ite_eq_right h', ite_eq_right h]

/-- `vPow 0` equals `one`. -/
theorem vPow_zero : vPow 0 = one := rfl

/-- Multiplying by `zPow d` shifts the `z`-exponent by `d`. -/
theorem mul_zPow_eq_shift (d : Int) (p : BivLaurentInt) :
    mul (zPow d) p = shift 0 d p := by
  refine ext (fun ev ez => ?_)
  unfold coeff mul zPow
  rw [coeffTerms_mulTerms _ _ _ p.canonical]
  change 1 * coeffTerms (ev - 0, ez - d) p.terms + 0 = coeff ev ez (shift 0 d p)
  rw [coeff_shift, Int.one_mul, Int.add_zero]
  rfl

/-- Multiplying two powers of `z` adds their exponents. -/
theorem zPow_mul (a b : Int) : mul (zPow a) (zPow b) = zPow (a + b) := by
  refine ext (fun ev ez => ?_)
  rw [mul_zPow_eq_shift, coeff_shift, coeff_zPow, coeff_zPow]
  by_cases h : ev = 0 ∧ ez = a + b
  · have h' : ev - 0 = 0 ∧ ez - a = b := ⟨by omega0, by omega0⟩
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬(ev - 0 = 0 ∧ ez - a = b) := fun ⟨h1, h2⟩ => h ⟨by omega0, by omega0⟩
    rw [ite_eq_right h', ite_eq_right h]

/-- `zPow 0` equals `one`. -/
theorem zPow_zero : zPow 0 = one := rfl

private theorem coeffTerms_mem_of_isCanonical :
    ∀ {xs : List ((Int × Int) × Int)} {e : Int × Int} {c : Int},
      isCanonical xs = true → (e, c) ∈ xs → coeffTerms e xs = c ∧ c ≠ 0
  | [], _, _, _, hMem => False.elim (by cases hMem)
  | (e1, c1) :: rest, e, c, hCan, hMem => by
      have ⟨hNe1, hRest⟩ := and_true_iff.mp hCan
      cases hMem with
      | head =>
          change (if e1 = e1 then c1 else coeffTerms e1 rest) = c1 ∧ c1 ≠ 0
          rw [ite_eq_left rfl]
          exact ⟨rfl, of_decide_eq_true hNe1⟩
      | tail _ hIn =>
          have hGt : expLt e1 e = true := by
            have hAux : ∀ {prev : Int × Int} {ys : List ((Int × Int) × Int)},
                isCanonicalFrom prev ys = true → (e, c) ∈ ys → expLt prev e = true := by
              intro prev ys
              induction ys generalizing prev with
              | nil => intro _ hm; cases hm
              | cons hd tl ih =>
                  intro hF hm
                  have ⟨h1, hTl⟩ := and_true_iff.mp hF
                  have ⟨hLt, _⟩ := and_true_iff.mp h1
                  cases hm with
                  | head => exact hLt
                  | tail _ hIn' => exact expLt_trans hLt (ih hTl hIn')
            exact hAux hRest hIn
          have hNe : e ≠ e1 := fun hEq => by rw [hEq, expLt_irrefl] at hGt; cases hGt
          change (if e = e1 then c1 else coeffTerms e rest) = c ∧ c ≠ 0
          rw [ite_eq_right hNe]
          exact coeffTerms_mem_of_isCanonical (isCanonical_of_from hRest) hIn

/-- Every stored term `((ev, ez), c)` of a canonical `BivLaurentInt` satisfies
`coeff ev ez p = c` and `c ≠ 0`. -/
theorem coeff_eq_of_mem_terms {p : BivLaurentInt} {ev ez c : Int}
    (hMem : ((ev, ez), c) ∈ p.terms) :
    coeff ev ez p = c ∧ c ≠ 0 :=
  coeffTerms_mem_of_isCanonical p.canonical hMem

/-- Predicate asserting that every nonzero monomial `v^{ev} z^{ez}` of `p` satisfies `lo ≤ ev ≤ hi`. -/
@[expose] def HasVSupportIn (p : BivLaurentInt) (lo hi : Int) : Prop :=
  ∀ ev ez, coeff ev ez p ≠ 0 → lo ≤ ev ∧ ev ≤ hi

/-- `zero` has `v`-support inside any interval `[lo, hi]`. -/
theorem hasVSupportIn_zero (lo hi : Int) : HasVSupportIn zero lo hi :=
  fun _ _ h => False.elim (h rfl)

/-- `one` has `v`-support in `[0, 0]`. -/
theorem hasVSupportIn_one : HasVSupportIn one 0 0 := fun ev ez h => by
  rw [coeff_one] at h
  by_cases h0 : ev = 0 ∧ ez = 0
  · exact ⟨by omega0, by omega0⟩
  · rw [ite_eq_right h0] at h; exact False.elim (h rfl)

/-- `vPow d` has `v`-support in `[d, d]`. -/
theorem hasVSupportIn_vPow (d : Int) : HasVSupportIn (vPow d) d d := fun ev ez h => by
  rw [coeff_vPow] at h
  by_cases h0 : ev = d ∧ ez = 0
  · exact ⟨by omega0, by omega0⟩
  · rw [ite_eq_right h0] at h; exact False.elim (h rfl)

/-- `zPow d` has `v`-support in `[0, 0]`. -/
theorem hasVSupportIn_zPow (d : Int) : HasVSupportIn (zPow d) 0 0 := fun ev ez h => by
  rw [coeff_zPow] at h
  by_cases h0 : ev = 0 ∧ ez = d
  · exact ⟨by omega0, by omega0⟩
  · rw [ite_eq_right h0] at h; exact False.elim (h rfl)

/-- Weakening a `v`-support interval `[lo, hi] ⊆ [lo', hi']`. -/
theorem hasVSupportIn_weaken {p : BivLaurentInt} {lo hi lo' hi' : Int}
    (h : HasVSupportIn p lo hi) (hLo : lo' ≤ lo) (hHi : hi ≤ hi') :
    HasVSupportIn p lo' hi' := fun ev ez hNe => by
  have ⟨h1, h2⟩ := h ev ez hNe
  exact ⟨by omega0, by omega0⟩

/-- Addition preserves `HasVSupportIn`. -/
theorem hasVSupportIn_add {p q : BivLaurentInt} {lo hi : Int}
    (hp : HasVSupportIn p lo hi) (hq : HasVSupportIn q lo hi) :
    HasVSupportIn (add p q) lo hi := fun ev ez hNe => by
  rw [coeff_add] at hNe
  by_cases h1 : coeff ev ez p = 0
  · rw [h1, Int.zero_add] at hNe
    exact hq ev ez hNe
  · exact hp ev ez h1

/-- Negation preserves `HasVSupportIn`. -/
theorem hasVSupportIn_neg {p : BivLaurentInt} {lo hi : Int}
    (hp : HasVSupportIn p lo hi) : HasVSupportIn (neg p) lo hi := fun ev ez hNe => by
  rw [coeff_neg] at hNe
  exact hp ev ez (fun h0 => hNe (by rw [h0]; rfl))

/-- Subtraction preserves `HasVSupportIn`. -/
theorem hasVSupportIn_sub {p q : BivLaurentInt} {lo hi : Int}
    (hp : HasVSupportIn p lo hi) (hq : HasVSupportIn q lo hi) :
    HasVSupportIn (sub p q) lo hi :=
  hasVSupportIn_add hp (hasVSupportIn_neg hq)

private theorem convTerms_vSupport {lo1 hi1 lo2 hi2 : Int}
    {ys : List ((Int × Int) × Int)}
    (hys : ∀ ev ez, coeffTerms (ev, ez) ys ≠ 0 → lo2 ≤ ev ∧ ev ≤ hi2) :
    ∀ {xs : List ((Int × Int) × Int)},
      (∀ t, t ∈ xs → lo1 ≤ t.1.1 ∧ t.1.1 ≤ hi1) →
      ∀ ev ez, convTerms (ev, ez) xs ys ≠ 0 → lo1 + lo2 ≤ ev ∧ ev ≤ hi1 + hi2
  | [], _, _, _, hNe => False.elim (hNe rfl)
  | ((ev1, ez1), c1) :: rest, hxs, ev, ez, hNe => by
      change c1 * coeffTerms (ev - ev1, ez - ez1) ys + convTerms (ev, ez) rest ys ≠ 0 at hNe
      by_cases h2 : coeffTerms (ev - ev1, ez - ez1) ys = 0
      · rw [h2, Int.mul_zero, Int.zero_add] at hNe
        exact convTerms_vSupport hys (fun t ht => hxs t (List.mem_cons_of_mem _ ht)) ev ez hNe
      · have ⟨ha1, hb1⟩ := hxs ((ev1, ez1), c1) List.mem_cons_self
        dsimp only at ha1 hb1
        have ⟨ha2, hb2⟩ := hys (ev - ev1) (ez - ez1) h2
        exact ⟨by omega0, by omega0⟩

/-- Multiplication adds `v`-support intervals:
`HasVSupportIn p lo1 hi1 → HasVSupportIn q lo2 hi2 → HasVSupportIn (mul p q) (lo1 + lo2) (hi1 + hi2)`. -/
theorem hasVSupportIn_mul {p q : BivLaurentInt} {lo1 hi1 lo2 hi2 : Int}
    (hp : HasVSupportIn p lo1 hi1) (hq : HasVSupportIn q lo2 hi2) :
    HasVSupportIn (mul p q) (lo1 + lo2) (hi1 + hi2) := fun ev ez hNe => by
  unfold coeff mul at hNe
  rw [coeffTerms_mulTerms _ _ _ q.canonical] at hNe
  exact convTerms_vSupport hq (fun t ht => by
    rcases t with ⟨⟨ev1, ez1⟩, c1⟩
    have ⟨hEq, hNe1⟩ := coeff_eq_of_mem_terms ht
    exact hp ev1 ez1 (by rw [hEq]; exact hNe1)) ev ez hNe

private def toConwayList : List ((Int × Int) × Int) → LaurentInt
  | [] => Integer.zero
  | ((_, ez), c) :: rest => Integer.add (Integer.monomial c ez) (toConwayList rest)

private theorem toConway_foldl_eq (xs : List ((Int × Int) × Int)) (init : LaurentInt) :
    xs.foldl (fun acc t => Integer.add acc (Integer.monomial t.2 t.1.2)) init =
      Integer.add init (toConwayList xs) := by
  induction xs generalizing init with
  | nil => exact (Integer.add_zero init).symm
  | cons hd tl ih =>
      rcases hd with ⟨⟨ev, ez⟩, c⟩
      change tl.foldl (fun acc t => Integer.add acc (Integer.monomial t.2 t.1.2))
          (Integer.add init (Integer.monomial c ez)) =
        Integer.add init (Integer.add (Integer.monomial c ez) (toConwayList tl))
      rw [ih, Integer.add_assoc]

private theorem toConway_eq_list (p : BivLaurentInt) : toConway p = toConwayList p.terms := by
  unfold toConway
  rw [toConway_foldl_eq, Integer.zero_add]

private theorem toConwayList_addTermsInsert (e : Int × Int) (c : Int) :
    ∀ (ys : List ((Int × Int) × Int)),
      toConwayList (addTermsInsert e c ys) =
        Integer.add (Integer.monomial c e.2) (toConwayList ys)
  | [] => by
      rw [addTermsInsert.eq_1]
      by_cases hc : c = 0
      · rw [ite_eq_left hc, hc]
        change Integer.zero = Integer.add (Integer.monomial 0 e.2) Integer.zero
        rw [Integer.add_zero]; rfl
      · rw [ite_eq_right hc]; rfl
  | (e2, c2) :: rest => by
      rw [addTermsInsert.eq_2]
      cases expLt e e2 with
      | true =>
          dsimp only
          by_cases hc : c = 0
          · rw [ite_eq_left hc, hc]
            change toConwayList ((e2, c2) :: rest) = Integer.add Integer.zero _
            rw [Integer.zero_add]
          · rw [ite_eq_right hc]; rfl
      | false =>
          dsimp only
          by_cases hEq : e = e2
          · rw [ite_eq_left hEq]
            have hMonoAdd : Integer.add (Integer.monomial c e.2) (Integer.monomial c2 e2.2) =
                Integer.monomial (c + c2) e.2 := by
              rw [hEq]
              refine Integer.ext (fun k => ?_)
              rw [Integer.coeff_add, Integer.coeff_monomial, Integer.coeff_monomial,
                  Integer.coeff_monomial]
              by_cases hk : e2.2 = k
              · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]
              · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]; rfl
            by_cases hs : c + c2 = 0
            · rw [ite_eq_left hs]
              change toConwayList rest =
                Integer.add (Integer.monomial c e.2)
                  (Integer.add (Integer.monomial c2 e2.2) (toConwayList rest))
              rw [← Integer.add_assoc, hMonoAdd, hs]
              change toConwayList rest = Integer.add Integer.zero (toConwayList rest)
              rw [Integer.zero_add]
            · rw [ite_eq_right hs]
              change Integer.add (Integer.monomial (c + c2) e.2) (toConwayList rest) =
                Integer.add (Integer.monomial c e.2)
                  (Integer.add (Integer.monomial c2 e2.2) (toConwayList rest))
              rw [← Integer.add_assoc, hMonoAdd]
          · rw [ite_eq_right hEq]
            change Integer.add (Integer.monomial c2 e2.2) (toConwayList (addTermsInsert e c rest)) =
              Integer.add (Integer.monomial c e.2)
                (Integer.add (Integer.monomial c2 e2.2) (toConwayList rest))
            rw [toConwayList_addTermsInsert e c rest, ← Integer.add_assoc,
                Integer.add_comm (Integer.monomial c2 e2.2) (Integer.monomial c e.2),
                Integer.add_assoc]

private theorem toConwayList_addTerms :
    ∀ (xs ys : List ((Int × Int) × Int)),
      toConwayList (addTerms xs ys) = Integer.add (toConwayList xs) (toConwayList ys)
  | [], ys => (Integer.zero_add _).symm
  | (e, c) :: xs, ys => by
      change toConwayList (addTerms xs (addTermsInsert e c ys)) =
        Integer.add (Integer.add (Integer.monomial c e.2) (toConwayList xs)) (toConwayList ys)
      rw [toConwayList_addTerms xs (addTermsInsert e c ys), toConwayList_addTermsInsert e c ys,
          ← Integer.add_assoc, Integer.add_comm (toConwayList xs) (Integer.monomial c e.2),
          Integer.add_assoc]

private theorem toConwayList_negTerms :
    ∀ (xs : List ((Int × Int) × Int)),
      toConwayList (negTerms xs) = Integer.neg (toConwayList xs)
  | [] => rfl
  | ((_, ez), c) :: rest => by
      change Integer.add (Integer.monomial (-c) ez) (toConwayList (negTerms rest)) =
        Integer.neg (Integer.add (Integer.monomial c ez) (toConwayList rest))
      rw [toConwayList_negTerms rest, Integer.neg_add]
      have hNegM : Integer.monomial (-c) ez = Integer.neg (Integer.monomial c ez) := by
        refine Integer.ext (fun k => ?_)
        rw [Integer.coeff_neg, Integer.coeff_monomial, Integer.coeff_monomial]
        by_cases hk : ez = k
        · rw [ite_eq_left hk, ite_eq_left hk]
        · rw [ite_eq_right hk, ite_eq_right hk]; rfl
      rw [hNegM]

private theorem toConwayList_shiftTerms (dv dz : Int) :
    ∀ (xs : List ((Int × Int) × Int)),
      toConwayList (shiftTerms dv dz xs) = Integer.shift dz (toConwayList xs)
  | [] => (Integer.ext (fun k => by rw [Integer.coeff_shift]; rfl)).symm
  | ((_, ez), c) :: rest => by
      change Integer.add (Integer.monomial c (ez + dz)) (toConwayList (shiftTerms dv dz rest)) =
        Integer.shift dz (Integer.add (Integer.monomial c ez) (toConwayList rest))
      rw [toConwayList_shiftTerms dv dz rest]
      refine Integer.ext (fun k => ?_)
      rw [Integer.coeff_add, Integer.coeff_shift, Integer.coeff_shift, Integer.coeff_add,
          Integer.coeff_monomial, Integer.coeff_monomial]
      by_cases hk : ez + dz = k
      · have hk' : ez = k - dz := by omega0
        rw [ite_eq_left hk, ite_eq_left hk']
      · have hk' : ez ≠ k - dz := fun h => hk (by omega0)
        rw [ite_eq_right hk, ite_eq_right hk']

private theorem toConwayList_scaleTerms (k : Int) :
    ∀ (xs : List ((Int × Int) × Int)),
      toConwayList (scaleTerms k xs) = Integer.scale k (toConwayList xs)
  | [] => (Integer.ext (fun e => by
      change Integer.coeff (Integer.scale k Integer.zero) e = Integer.coeff Integer.zero e
      rw [Integer.coeff_scale, Integer.coeff_zero, Int.mul_zero])).symm
  | ((_, ez), c) :: rest => by
      change toConwayList (if k = 0 then [] else ((_, ez), k * c) :: scaleTerms k rest) =
        Integer.scale k (Integer.add (Integer.monomial c ez) (toConwayList rest))
      by_cases hk : k = 0
      · rw [ite_eq_left hk, hk]
        refine Integer.ext (fun e => ?_)
        change Integer.coeff Integer.zero e =
          Integer.coeff (Integer.scale 0 (Integer.add (Integer.monomial c ez) (toConwayList rest))) e
        rw [Integer.coeff_scale, Integer.coeff_zero, Arithmetic.zero_mul]
      · rw [ite_eq_right hk]
        change Integer.add (Integer.monomial (k * c) ez) (toConwayList (scaleTerms k rest)) =
          Integer.scale k (Integer.add (Integer.monomial c ez) (toConwayList rest))
        rw [toConwayList_scaleTerms k rest]
        refine Integer.ext (fun e => ?_)
        rw [Integer.coeff_add, Integer.coeff_scale, Integer.coeff_scale, Integer.coeff_add,
            Integer.coeff_monomial, Integer.coeff_monomial, Arithmetic.mul_add]
        by_cases he : ez = e
        · rw [ite_eq_left he, ite_eq_left he]
        · rw [ite_eq_right he, ite_eq_right he, Int.mul_zero]

private theorem toConwayList_mulTerms :
    ∀ (xs ys : List ((Int × Int) × Int)),
      toConwayList (mulTerms xs ys) = Integer.mul (toConwayList xs) (toConwayList ys)
  | [], ys => rfl
  | ((ev, ez), c) :: xs, ys => by
      change toConwayList (addTerms (scaleTerms c (shiftTerms ev ez ys)) (mulTerms xs ys)) =
        Integer.mul (Integer.add (Integer.monomial c ez) (toConwayList xs)) (toConwayList ys)
      rw [toConwayList_addTerms, toConwayList_scaleTerms, toConwayList_shiftTerms,
          toConwayList_mulTerms xs ys, Integer.add_mul, Integer.monomial_mul]
      have hMulM : Integer.scale c (Integer.shift ez (toConwayList ys)) =
          Integer.mulMonomial c ez (toConwayList ys) := by
        refine Integer.ext (fun k => ?_)
        rw [Integer.coeff_scale, Integer.coeff_shift, Integer.coeff_mulMonomial]
      rw [hMulM]

/-- `toConway` maps `zero` to `Integer.zero`. -/
theorem toConway_zero : toConway zero = Integer.zero := rfl

/-- `toConway` maps `one` to `Integer.one`. -/
theorem toConway_one : toConway one = Integer.one := by
  decide

/-- `toConway` maps every `vPow e` to `Integer.one` (specializing `v = 1`). -/
theorem toConway_vPow (e : Int) : toConway (vPow e) = Integer.one := by
  rw [toConway_eq_list]
  change Integer.add (Integer.monomial 1 0) Integer.zero = Integer.one
  rw [Integer.add_zero]
  rfl

/-- `toConway` maps `zPow e` to `Integer.varPow e`. -/
theorem toConway_zPow (e : Int) : toConway (zPow e) = Integer.varPow e := by
  rw [toConway_eq_list]
  change Integer.add (Integer.monomial 1 e) Integer.zero = Integer.varPow e
  rw [Integer.add_zero]
  refine Integer.ext (fun k => ?_)
  rw [Integer.coeff_monomial, Integer.coeff_varPow]

/-- `toConway` is additive. -/
theorem toConway_add (p q : BivLaurentInt) :
    toConway (add p q) = Integer.add (toConway p) (toConway q) := by
  rw [toConway_eq_list, toConway_eq_list, toConway_eq_list]
  exact toConwayList_addTerms p.terms q.terms

/-- `toConway` preserves negation. -/
theorem toConway_neg (p : BivLaurentInt) :
    toConway (neg p) = Integer.neg (toConway p) := by
  rw [toConway_eq_list, toConway_eq_list]
  exact toConwayList_negTerms p.terms

/-- `toConway` preserves subtraction. -/
theorem toConway_sub (p q : BivLaurentInt) :
    toConway (sub p q) = Integer.sub (toConway p) (toConway q) := by
  unfold sub
  rw [toConway_add, toConway_neg]
  rfl

/-- `toConway` is multiplicative. -/
theorem toConway_mul (p q : BivLaurentInt) :
    toConway (mul p q) = Integer.mul (toConway p) (toConway q) := by
  rw [toConway_eq_list, toConway_eq_list, toConway_eq_list]
  exact toConwayList_mulTerms p.terms q.terms

/-- `toConway` preserves natural-number powers. -/
theorem toConway_pow (p : BivLaurentInt) :
    ∀ n : Nat, toConway (pow p n) = Integer.pow (toConway p) n
  | 0 => toConway_one
  | n + 1 => by
      rw [pow_succ, toConway_mul, toConway_pow p n, Integer.pow_succ]

/-- Build a canonical `BivLaurentInt` from an arbitrary list of `((ev, ez), coefficient)` terms. -/
@[expose] def ofPairs : List ((Int × Int) × Int) → BivLaurentInt
  | [] => zero
  | ((ev, ez), c) :: rest => add (monomial c ev ez) (ofPairs rest)

/-- Simultaneous variable inversion `(v, z) ↦ (v⁻¹, z⁻¹)` on bivariate Laurent polynomials. -/
@[expose] def invertBoth (p : BivLaurentInt) : BivLaurentInt :=
  p.terms.foldl (fun acc t => add acc (monomial t.2 (-t.1.1) (-t.1.2))) zero

end

end Purelib.Polynomial.Laurent.BivariateInt
