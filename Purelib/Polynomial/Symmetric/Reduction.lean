module

public import Purelib.Algebra.Ring.Int
public import Purelib.Polynomial.Multivariate.Composition
public import Purelib.Polynomial.Multivariate.Monomial
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Multivariate.Sparse.Coefficients
public import Purelib.Polynomial.Multivariate.Sparse.Ring
public import Purelib.Polynomial.Symmetric.Basic
import Purelib.Data.List.Membership
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive Fundamental Theorem of Symmetric Polynomials over `ℤ`

Given any symmetric polynomial `p : Sparse Int m` of maximum total degree `D`,
`symmetricToElem p` constructs an explicit integer polynomial `G : Sparse Int m`
of total degree at most `D` such that `Sparse.compose G (elemBasis m) = p`
(hence `G(e_1(X), ..., e_m(X)) = p(X)` in every commutative ring `K`).
Termination is certified structurally by fuel `(D + 1) ^ m` using the
base-`(D + 1)` lexicographic rank `lexRank D`.
-/

namespace Purelib.Polynomial.Symmetric.Reduction

open Purelib.Data.List.Membership (mem_cons)
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Symmetric.Basic

/-! ## Elementary basis and leading-monomial products -/

public section

/-- The `m`-tuple of elementary symmetric polynomials `(e_1, ..., e_m)` in `m` variables. -/
@[expose] def elemBasis (m : Nat) : Fin m → Sparse Int m :=
  fun k => elemSym m (k.val + 1)

/-- Convert a non-increasing monomial `α = (α_0 ≥ ... ≥ α_{m-1})` into the exponent vector
`(α_0 - α_1, α_1 - α_2, ..., α_{m-1})` for the elementary symmetric monomial `∏ e_k^{d_k}`. -/
@[expose] def diffMonomial : {m : Nat} → Monomial m → Monomial m
  | 0, .nil => .nil
  | 1, .cons a .nil => .cons a .nil
  | _ + 2, .cons a (.cons b tail) => .cons (a - b) (diffMonomial (.cons b tail))

/-- The elementary symmetric polynomial product `∏_{k=0}^{m-1} e_{k+1}^{d_k}`. -/
@[expose] def elemProduct {m : Nat} (d : Monomial m) : Sparse Int m :=
  Monomial.compose d (elemBasis m)

/-- Maximum total degree of all terms in a sparse polynomial. -/
@[expose] def maxTotalDegree {m : Nat} (p : Sparse Int m) : Nat :=
  p.terms.foldl (fun acc t => if acc ≤ totalDegree t.monomial then totalDegree t.monomial else acc) 0

/-- Lexicographic leading-monomial reduction loop with explicit natural fuel. -/
@[expose] def reduceFuel {m : Nat} : Nat → Sparse Int m → Sparse Int m → Sparse Int m
  | 0, _, acc => acc
  | fuel + 1, p, acc =>
      match leadingTerm? p.terms with
      | none => acc
      | some t =>
          let d := diffMonomial t.monomial
          let stepPoly := Sparse.ofTerms [⟨d, t.coefficient⟩]
          let p' := Sparse.sub p (Sparse.mul (Sparse.constant t.coefficient) (elemProduct d))
          reduceFuel fuel p' (Sparse.add acc stepPoly)

/-- Constructive Fundamental Theorem of Symmetric Polynomials over `ℤ`:
express a symmetric polynomial `p` as a polynomial in `e_1, ..., e_m`. -/
@[expose] def symmetricToElem {m : Nat} (p : Sparse Int m) : Sparse Int m :=
  let D := maxTotalDegree p
  reduceFuel ((D + 1) ^ m) p Sparse.zero

end

/-! ## Term-membership helpers for `Terms.MonomialsSatisfy` -/

private theorem monomialsSatisfy_iff_forall {m : Nat} (P : Monomial m → Prop) :
    ∀ terms : List (Term Int m), Terms.MonomialsSatisfy P terms ↔ ∀ t ∈ terms, P t.monomial
  | [] => ⟨fun _ _ h => (by cases h), fun _ => True.intro⟩
  | a :: rest => by
      constructor
      · intro h t ht
        cases mem_cons.mp ht with
        | inl heq => rw [heq]; exact h.1
        | inr hrest => exact (monomialsSatisfy_iff_forall P rest).mp h.2 t hrest
      · intro h
        exact ⟨h a (List.mem_cons_self ..),
          (monomialsSatisfy_iff_forall P rest).mpr (fun t ht => h t (List.mem_cons_of_mem a ht))⟩

private theorem neg_monomialsSatisfy {m : Nat} (P : Monomial m → Prop) (p : Sparse Int m)
    (hp : ∀ t ∈ p.terms, P t.monomial) : ∀ t ∈ (Sparse.neg p).terms, P t.monomial := by
  unfold Sparse.neg
  apply (monomialsSatisfy_iff_forall P _).mp
  apply Sparse.ofTerms_monomialsSatisfy
  apply (monomialsSatisfy_iff_forall P _).mpr
  have haux : ∀ terms : List (Term Int m), (∀ t ∈ terms, P t.monomial) →
      ∀ u ∈ terms.map (fun t : Term Int m => (⟨t.monomial, -t.coefficient⟩ : Term Int m)), P u.monomial := by
    intro terms
    induction terms with
    | nil => intro _ _ hu; cases hu
    | cons a rest ih =>
        intro ha u hu
        cases mem_cons.mp hu with
        | inl heq => rw [heq]; exact ha a (List.mem_cons_self ..)
        | inr hr => exact ih (fun t ht => ha t (List.mem_cons_of_mem a ht)) u hr
  exact haux p.terms hp

private theorem add_terms_satisfy {m : Nat} (P : Monomial m → Prop) {p q : Sparse Int m}
    (hp : ∀ t ∈ p.terms, P t.monomial) (hq : ∀ t ∈ q.terms, P t.monomial) :
    ∀ t ∈ (Sparse.add p q).terms, P t.monomial :=
  (monomialsSatisfy_iff_forall P _).mp
    (Sparse.add_monomialsSatisfy P p q
      ((monomialsSatisfy_iff_forall P _).mpr hp)
      ((monomialsSatisfy_iff_forall P _).mpr hq))

private theorem sub_terms_satisfy {m : Nat} (P : Monomial m → Prop) {p q : Sparse Int m}
    (hp : ∀ t ∈ p.terms, P t.monomial) (hq : ∀ t ∈ q.terms, P t.monomial) :
    ∀ t ∈ (Sparse.sub p q).terms, P t.monomial :=
  add_terms_satisfy P hp (neg_monomialsSatisfy P q hq)

private theorem mul_terms_satisfy {m : Nat} (P : Monomial m → Prop) {p q : Sparse Int m}
    (hpq : ∀ a ∈ p.terms, ∀ b ∈ q.terms, P (Monomial.add a.monomial b.monomial)) :
    ∀ t ∈ (Sparse.mul p q).terms, P t.monomial := by
  apply (monomialsSatisfy_iff_forall P _).mp
  apply Sparse.mul_monomialsSatisfy P p q
  apply (monomialsSatisfy_iff_forall _ _).mpr
  intro a ha
  apply (monomialsSatisfy_iff_forall _ _).mpr
  intro b hb
  exact hpq a ha b hb

/-! ## Leading-monomial upper bound and product rule -/

private def MonLe {m : Nat} (a b : Monomial m) : Prop :=
  a = b ∨ Monomial.Less a b

private theorem monLe_refl {m : Nat} (a : Monomial m) : MonLe a a := Or.inl rfl

private theorem monLe_add {m : Nat} {a a' b b' : Monomial m}
    (ha : MonLe a a') (hb : MonLe b b') : MonLe (Monomial.add a b) (Monomial.add a' b') := by
  cases ha with
  | inl hae =>
      subst hae
      cases hb with
      | inl hbe => subst hbe; exact Or.inl rfl
      | inr hbl => exact Or.inr (less_add_left a hbl)
  | inr hal =>
      cases hb with
      | inl hbe => subst hbe; exact Or.inr (less_add_right b hal)
      | inr hbl => exact Or.inr (Monomial.less_trans (less_add_right b hal) (less_add_left a' hbl))

private theorem monLe_add_eq_iff {m : Nat} {a a' b b' : Monomial m}
    (ha : MonLe a a') (hb : MonLe b b') :
    Monomial.add a b = Monomial.add a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro heq
    cases ha with
    | inl hae =>
        subst hae
        cases hb with
        | inl hbe => exact ⟨rfl, hbe⟩
        | inr hbl =>
            have hlt := less_add_left a hbl
            exact False.elim (Monomial.less_irrefl _ (heq ▸ hlt))
    | inr hal =>
        cases hb with
        | inl hbe =>
            subst hbe
            have hlt := less_add_right b hal
            exact False.elim (Monomial.less_irrefl _ (heq ▸ hlt))
        | inr hbl =>
            have hlt := Monomial.less_trans (less_add_right b hal) (less_add_left a' hbl)
            exact False.elim (Monomial.less_irrefl _ (heq ▸ hlt))
  · intro ⟨hae, hbe⟩
    rw [hae, hbe]

private theorem weightedSum_congr_mem {m : Nat} (terms : List (Term Int m)) (w1 w2 : Monomial m → Int)
    (h : ∀ t ∈ terms, w1 t.monomial = w2 t.monomial) :
    Terms.weightedSum w1 terms = Terms.weightedSum w2 terms := by
  induction terms with
  | nil => rfl
  | cons a rest ih =>
      change a.coefficient * w1 a.monomial + Terms.weightedSum w1 rest =
        a.coefficient * w2 a.monomial + Terms.weightedSum w2 rest
      rw [h a (List.mem_cons_self ..), ih (fun t ht => h t (List.mem_cons_of_mem a ht))]

private theorem weightedSum_zero_of_all_zero {m : Nat} (terms : List (Term Int m)) (w : Monomial m → Int)
    (h : ∀ t ∈ terms, w t.monomial = 0) : Terms.weightedSum w terms = 0 := by
  induction terms with
  | nil => rfl
  | cons a rest ih =>
      change a.coefficient * w a.monomial + Terms.weightedSum w rest = 0
      rw [h a (List.mem_cons_self ..), ih (fun t ht => h t (List.mem_cons_of_mem a ht))]
      ring1

private theorem mul_leading_spec {m : Nat} {p q : Sparse Int m} {α β : Monomial m} {c d : Int}
    (hpC : p.coefficient α = c) (hpLe : ∀ t ∈ p.terms, MonLe t.monomial α)
    (hqC : q.coefficient β = d) (hqLe : ∀ t ∈ q.terms, MonLe t.monomial β) :
    (Sparse.mul p q).coefficient (Monomial.add α β) = c * d ∧
      ∀ t ∈ (Sparse.mul p q).terms, MonLe t.monomial (Monomial.add α β) := by
  constructor
  · rw [Sparse.coefficient_eq_weightedSum, Sparse.weightedSum_mul]
    have hinner : ∀ a ∈ p.terms,
        q.weightedSum (fun b => if Monomial.add α β = Monomial.add a.monomial b then (1 : Int) else 0) =
          (if α = a.monomial then (1 : Int) else 0) * q.coefficient β := by
      intro a ha
      cases decEq α a.monomial with
      | isTrue hae =>
          rw [ite_eq_left hae, Sparse.coefficient_eq_weightedSum]
          have hone : (1 : Int) * q.weightedSum (fun mon => if β = mon then 1 else 0) =
              q.weightedSum (fun mon => if β = mon then 1 else 0) := by ring1
          rw [hone]
          apply weightedSum_congr_mem q.terms
          intro b hb
          cases decEq β b.monomial with
          | isTrue hbe =>
              rw [ite_eq_left hbe, ← hae, ← hbe, ite_eq_left rfl]
          | isFalse hne =>
              have hneSum : Monomial.add α β ≠ Monomial.add a.monomial b.monomial := by
                intro heq
                have := (monLe_add_eq_iff (hpLe a ha) (hqLe b hb)).mp heq.symm
                exact hne this.2.symm
              rw [ite_eq_right hneSum, ite_eq_right hne]
      | isFalse hne =>
          rw [ite_eq_right hne]
          have h0 : (0 : Int) * q.coefficient β = 0 := by ring1
          rw [h0]
          apply weightedSum_zero_of_all_zero q.terms
          intro b hb
          have hneSum : Monomial.add α β ≠ Monomial.add a.monomial b.monomial := by
            intro heq
            have := (monLe_add_eq_iff (hpLe a ha) (hqLe b hb)).mp heq.symm
            exact hne this.1.symm
          rw [ite_eq_right hneSum]
    change Terms.weightedSum _ p.terms = c * d
    rw [weightedSum_congr_mem p.terms _ (fun first => (if α = first then (1 : Int) else 0) * q.coefficient β) hinner]
    have hpull : ∀ terms : List (Term Int m),
        Terms.weightedSum (fun a => (if α = a then (1 : Int) else 0) * q.coefficient β) terms =
          Terms.weightedSum (fun a => if α = a then (1 : Int) else 0) terms * q.coefficient β := by
      intro terms
      induction terms with
      | nil => change (0 : Int) = 0 * q.coefficient β; ring1
      | cons a rest ih =>
          change a.coefficient * ((if α = a.monomial then (1 : Int) else 0) * q.coefficient β) +
              Terms.weightedSum _ rest =
            (a.coefficient * (if α = a.monomial then (1 : Int) else 0) +
              Terms.weightedSum (fun m => if α = m then 1 else 0) rest) * q.coefficient β
          rw [ih]
          ring1
    rw [hpull p.terms]
    change p.weightedSum (fun a => if α = a then 1 else 0) * q.coefficient β = c * d
    rw [← Sparse.coefficient_eq_weightedSum, hpC, hqC]
  · exact mul_terms_satisfy (fun mon => MonLe mon (Monomial.add α β))
      (fun a ha b hb => monLe_add (hpLe a ha) (hqLe b hb))

private theorem pow_leading_spec {m : Nat} {p : Sparse Int m} {α : Monomial m}
    (hpC : p.coefficient α = 1) (hpLe : ∀ t ∈ p.terms, MonLe t.monomial α) :
    ∀ n : Nat,
      (Sparse.pow p n).coefficient (Monomial.power α n) = 1 ∧
        ∀ t ∈ (Sparse.pow p n).terms, MonLe t.monomial (Monomial.power α n)
  | 0 => by
      constructor
      · change (Sparse.constant (1 : Int) : Sparse Int m).coefficient (Monomial.zero m) = 1
        rw [Sparse.coefficient_eq_weightedSum, Sparse.weightedSum_constant, ite_eq_left rfl]
        ring1
      · intro t ht
        change t ∈ (Sparse.constant (1 : Int) : Sparse Int m).terms at ht
        have hspec : (Sparse.constant (1 : Int) : Sparse Int m).terms = [⟨Monomial.zero m, 1⟩] := rfl
        rw [hspec] at ht
        cases mem_cons.mp ht with
        | inl heq => rw [heq]; exact Or.inl rfl
        | inr hnil => cases hnil
  | n + 1 => by
      obtain ⟨ihC, ihLe⟩ := pow_leading_spec hpC hpLe n
      have hmul := mul_leading_spec hpC hpLe ihC ihLe
      have hcomm : Monomial.add α (Monomial.power α n) = Monomial.power α (n + 1) := by
        change Monomial.add α (Monomial.power α n) = Monomial.add (Monomial.power α n) α
        exact Monomial.add_comm _ _
      rw [hcomm] at hmul
      have h1 : (1 : Int) * 1 = 1 := rfl
      rw [h1] at hmul
      exact hmul

private theorem pow_totalDegree_le {m : Nat} {p : Sparse Int m} {D : Nat}
    (hp : ∀ t ∈ p.terms, totalDegree t.monomial ≤ D) :
    ∀ n : Nat, ∀ t ∈ (Sparse.pow p n).terms, totalDegree t.monomial ≤ n * D
  | 0, t, ht => by
      change t ∈ (Sparse.constant (1 : Int) : Sparse Int m).terms at ht
      have hspec : (Sparse.constant (1 : Int) : Sparse Int m).terms = [⟨Monomial.zero m, 1⟩] := rfl
      rw [hspec] at ht
      cases mem_cons.mp ht with
      | inl heq => rw [heq, totalDegree_zero]; exact Nat.zero_le _
      | inr hnil => cases hnil
  | n + 1, t, ht => by
      apply mul_terms_satisfy (fun mon => totalDegree mon ≤ (n + 1) * D) _ t ht
      intro a ha b hb
      rw [totalDegree_add]
      have h1 := hp a ha
      have h2 := pow_totalDegree_le hp n b hb
      have h3 : D + n * D = (n + 1) * D := by
        rw [Nat.mul_comm (n + 1) D, Nat.mul_succ, Nat.mul_comm D n, Nat.add_comm]
      rw [← h3]
      exact Nat.add_le_add h1 h2

/-! ## Properties of `diffMonomial` and `elemProduct` -/

private theorem totalDegree_diffMonomial :
    ∀ {m : Nat} (α : Monomial (m + 1)),
      NonIncreasing α → totalDegree (diffMonomial α) = monGet α 0
  | 0, .cons a .nil, _ => by
      change a + 0 = a
      omega0
  | m + 1, .cons a (.cons b tail), hni => by
      change (a - b) + totalDegree (diffMonomial (.cons b tail)) = a
      have hniTail : NonIncreasing (.cons b tail) := fun i j hij =>
        hni i.succ j.succ (Nat.succ_le_succ hij)
      have hba : b ≤ a := hni 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ (Nat.zero_le 1)
      rw [totalDegree_diffMonomial (.cons b tail) hniTail]
      change (a - b) + b = a
      exact Nat.sub_add_cancel hba

private theorem totalDegree_diffMonomial_le {m : Nat} (α : Monomial m) (hni : NonIncreasing α) :
    totalDegree (diffMonomial α) ≤ totalDegree α := by
  cases α with
  | nil => exact Nat.le_refl 0
  | cons a tail =>
      rw [totalDegree_diffMonomial (.cons a tail) hni]
      exact monGet_le_totalDegree (.cons a tail) 0

private def weightedOnesSum : {m : Nat} → (k : Nat) → Monomial k → Monomial m
  | m, 0, .nil => Monomial.zero m
  | m, k + 1, .cons e tail =>
      Monomial.add (Monomial.power (onesPrefix m (m - k)) e) (weightedOnesSum k tail)

private theorem compose_monomial_congr {m : Nat} :
    ∀ {k : Nat} (d : Monomial k) {f g : Fin k → Sparse Int m},
      (∀ i, f i = g i) → Monomial.compose d f = Monomial.compose d g
  | 0, .nil, _, _, _ => rfl
  | _ + 1, .cons e tail, f, g, hfg => by
      change Sparse.mul (Sparse.pow (f 0) e) (Monomial.compose tail (fun j => f j.succ)) =
        Sparse.mul (Sparse.pow (g 0) e) (Monomial.compose tail (fun j => g j.succ))
      rw [hfg 0, compose_monomial_congr tail (fun j => hfg j.succ)]

private theorem elemProduct_aux_spec {m : Nat} :
    ∀ {k : Nat}, k ≤ m → ∀ (d : Monomial k),
      let coords : Fin k → Sparse Int m := fun i => elemSym m (m - k + i.val + 1)
      let poly := Monomial.compose d coords
      let lead := weightedOnesSum (m := m) k d
      IsSymmetric poly ∧
        poly.coefficient lead = 1 ∧
        (∀ t ∈ poly.terms, MonLe t.monomial lead) ∧
        (∀ t ∈ poly.terms, totalDegree t.monomial ≤ totalDegree lead)
  | 0, _, .nil => by
      refine ⟨isSymmetric_constant 1, ?_, ?_, ?_⟩
      · change (Sparse.constant (1 : Int) : Sparse Int m).coefficient (Monomial.zero m) = 1
        rw [Sparse.coefficient_eq_weightedSum, Sparse.weightedSum_constant, ite_eq_left rfl]
        ring1
      · intro t ht
        change t ∈ (Sparse.constant (1 : Int) : Sparse Int m).terms at ht
        have hspec : (Sparse.constant (1 : Int) : Sparse Int m).terms = [⟨Monomial.zero m, 1⟩] := rfl
        rw [hspec] at ht
        cases mem_cons.mp ht with
        | inl heq => rw [heq]; exact Or.inl rfl
        | inr hnil => cases hnil
      · intro t ht
        change t ∈ (Sparse.constant (1 : Int) : Sparse Int m).terms at ht
        have hspec : (Sparse.constant (1 : Int) : Sparse Int m).terms = [⟨Monomial.zero m, 1⟩] := rfl
        rw [hspec] at ht
        cases mem_cons.mp ht with
        | inl heq => rw [heq]; exact Nat.le_refl _
        | inr hnil => cases hnil
  | k + 1, hk, .cons e tail => by
      have hk' : k ≤ m := Nat.le_trans (Nat.le_succ k) hk
      obtain ⟨ihSym, ihC, ihLe, ihDeg⟩ := elemProduct_aux_spec hk' tail
      have hidxEq : m - (k + 1) + 0 + 1 = m - k := by omega0
      have hidxLe : m - k ≤ m := Nat.sub_le m k
      have htailEq : Monomial.compose tail (fun j : Fin k => elemSym m (m - (k + 1) + j.succ.val + 1)) =
          Monomial.compose tail (fun j : Fin k => elemSym m (m - k + j.val + 1)) := by
        apply compose_monomial_congr tail
        intro j
        have h : m - (k + 1) + j.succ.val + 1 = m - k + j.val + 1 := by
          change m - (k + 1) + (j.val + 1) + 1 = m - k + j.val + 1
          omega0
        rw [h]
      have hheadSym : IsSymmetric (Sparse.pow (elemSym m (m - k)) e) :=
        isSymmetric_pow (elemSym_isSymmetric m (m - k)) e
      have hheadLead := pow_leading_spec (elemSym_leading_coeff m (m - k) hidxLe)
        (elemSym_monomials_le m (m - k)) e
      have hheadDeg : ∀ t ∈ (Sparse.pow (elemSym m (m - k)) e).terms,
          totalDegree t.monomial ≤ totalDegree (Monomial.power (onesPrefix m (m - k)) e) := by
        rw [totalDegree_power, totalDegree_onesPrefix m (m - k) hidxLe]
        exact pow_totalDegree_le (fun t ht => Nat.le_of_eq (elemSym_terms_spec m (m - k) t ht).2.1) e
      have hpolyEq : Monomial.compose (.cons e tail) (fun i : Fin (k + 1) => elemSym m (m - (k + 1) + i.val + 1)) =
          Sparse.mul (Sparse.pow (elemSym m (m - k)) e)
            (Monomial.compose tail (fun j : Fin k => elemSym m (m - k + j.val + 1))) := by
        change Sparse.mul (Sparse.pow (elemSym m (m - (k + 1) + 0 + 1)) e)
          (Monomial.compose tail (fun j : Fin k => elemSym m (m - (k + 1) + j.succ.val + 1))) = _
        rw [hidxEq, htailEq]
      dsimp only
      rw [hpolyEq]
      have hmulLead := mul_leading_spec hheadLead.1 hheadLead.2 ihC ihLe
      have h1 : (1 : Int) * 1 = 1 := rfl
      rw [h1] at hmulLead
      refine ⟨isSymmetric_mul hheadSym ihSym, hmulLead.1, hmulLead.2, ?_⟩
      apply mul_terms_satisfy (fun mon => totalDegree mon ≤
        totalDegree (Monomial.add (Monomial.power (onesPrefix m (m - k)) e) (weightedOnesSum k tail)))
      intro a ha b hb
      rw [totalDegree_add, totalDegree_add]
      exact Nat.add_le_add (hheadDeg a ha) (ihDeg b hb)

private theorem monGet_onesPrefix : ∀ (m k : Nat) (i : Fin m),
    monGet (onesPrefix m k) i = if i.val < k then 1 else 0
  | 0, _, i => Fin.elim0 i
  | m + 1, 0, i => by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        change monGet (onesPrefix m 0) j = if j.val + 1 < 0 then 1 else 0
        rw [monGet_onesPrefix m 0 j, ite_eq_right (Nat.not_lt_zero _), ite_eq_right (Nat.not_lt_zero _)]
  | m + 1, k + 1, i => by
      refine Fin.cases ?_ ?_ i
      · change 1 = if 0 < k + 1 then 1 else 0
        rw [ite_eq_left (Nat.zero_lt_succ k)]
      · intro j
        change monGet (onesPrefix m k) j = if j.val + 1 < k + 1 then 1 else 0
        rw [monGet_onesPrefix m k j]
        cases Nat.decLt j.val k with
        | isTrue h =>
            rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]
        | isFalse h =>
            have h' : ¬ (j.val + 1 < k + 1) := fun hlt => h (Nat.lt_of_succ_lt_succ hlt)
            rw [ite_eq_right h, ite_eq_right h']

private theorem weightedOnesSum_cons_step {m : Nat} :
    ∀ {k : Nat}, k ≤ m → ∀ (d : Monomial k),
      weightedOnesSum (m := m + 1) k d =
        Monomial.cons (totalDegree d) (weightedOnesSum (m := m) k d)
  | 0, _, .nil => rfl
  | k + 1, hk, .cons e tail => by
      have hk' : k ≤ m := Nat.le_trans (Nat.le_succ k) hk
      have hsub : m + 1 - k = (m - k) + 1 := by omega0
      change Monomial.add (Monomial.power (onesPrefix (m + 1) (m + 1 - k)) e)
          (weightedOnesSum (m := m + 1) k tail) =
        Monomial.cons (e + totalDegree tail)
          (Monomial.add (Monomial.power (onesPrefix m (m - k)) e) (weightedOnesSum (m := m) k tail))
      rw [hsub, weightedOnesSum_cons_step hk' tail]
      apply monomial_ext_get
      intro i
      refine Fin.cases ?_ ?_ i
      · rw [monGet_add, monGet_power]
        change e * 1 + totalDegree tail = e + totalDegree tail
        rw [Nat.mul_one]
      · intro j
        rw [monGet_add, monGet_power]
        change e * monGet (onesPrefix m (m - k)) j + monGet (weightedOnesSum (m := m) k tail) j =
          monGet (Monomial.add (Monomial.power (onesPrefix m (m - k)) e) (weightedOnesSum (m := m) k tail)) j
        rw [monGet_add, monGet_power]

private theorem weightedOnesSum_diffMonomial :
    ∀ {m : Nat} (α : Monomial m), NonIncreasing α →
      weightedOnesSum (m := m) m (diffMonomial α) = α
  | 0, .nil, _ => rfl
  | 1, .cons a .nil, _ => by
      apply monomial_ext_get
      intro i
      refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      change monGet (Monomial.add (Monomial.power (onesPrefix 1 1) a) (Monomial.zero 1)) 0 = a
      rw [monGet_add, monGet_power, monGet_onesPrefix, monGet_zero]
      change a * 1 + 0 = a
      omega0
  | m + 2, .cons a (.cons b tail), hni => by
      have hniTail : NonIncreasing (.cons b tail) := fun i j hij =>
        hni i.succ j.succ (Nat.succ_le_succ hij)
      have hba : b ≤ a := hni 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ (Nat.zero_le 1)
      change Monomial.add (Monomial.power (onesPrefix (m + 2) (m + 2 - (m + 1))) (a - b))
          (weightedOnesSum (m := m + 2) (m + 1) (diffMonomial (.cons b tail))) =
        .cons a (.cons b tail)
      have hsub1 : m + 2 - (m + 1) = 1 := by omega0
      rw [hsub1, weightedOnesSum_cons_step (Nat.le_refl (m + 1)) (diffMonomial (.cons b tail)),
        weightedOnesSum_diffMonomial (.cons b tail) hniTail,
        totalDegree_diffMonomial (.cons b tail) hniTail]
      apply monomial_ext_get
      intro i
      refine Fin.cases ?_ ?_ i
      · rw [monGet_add, monGet_power, monGet_onesPrefix]
        change (a - b) * 1 + b = a
        rw [Nat.mul_one]
        exact Nat.sub_add_cancel hba
      · intro j
        rw [monGet_add, monGet_power, monGet_onesPrefix]
        have hnotlt : ¬ (j.succ.val < 1) := by change ¬ (j.val + 1 < 1); omega0
        rw [ite_eq_right hnotlt, Nat.mul_zero, Nat.zero_add]
        rfl

private theorem elemProduct_diffMonomial_spec {m : Nat} (α : Monomial m) (hni : NonIncreasing α) :
    IsSymmetric (elemProduct (diffMonomial α)) ∧
      (elemProduct (diffMonomial α)).coefficient α = 1 ∧
      (∀ t ∈ (elemProduct (diffMonomial α)).terms, MonLe t.monomial α) ∧
      (∀ t ∈ (elemProduct (diffMonomial α)).terms, totalDegree t.monomial ≤ totalDegree α) := by
  have haux := elemProduct_aux_spec (Nat.le_refl m) (diffMonomial α)
  have hcoords : Monomial.compose (diffMonomial α) (fun i : Fin m => elemSym m (m - m + i.val + 1)) =
      elemProduct (diffMonomial α) := by
    apply compose_monomial_congr (diffMonomial α)
    intro i
    unfold elemBasis
    rw [Nat.sub_self, Nat.zero_add]
  have hlead : weightedOnesSum (m := m) m (diffMonomial α) = α :=
    weightedOnesSum_diffMonomial α hni
  change IsSymmetric (Monomial.compose (diffMonomial α) (fun i : Fin m => elemSym m (m - m + i.val + 1))) ∧ _ at haux
  rw [hcoords, hlead] at haux
  exact haux

/-! ## Composition linearity for `reduceFuel` -/

private theorem compose_zero {m : Nat} (coords : Fin m → Sparse Int m) :
    Sparse.compose (Sparse.zero : Sparse Int m) coords = Sparse.zero := by
  apply Sparse.ext_weightedSum
  intro w
  change (Sparse.constant (0 : Int) : Sparse Int m).weightedSum w = 0
  rw [Sparse.weightedSum_constant]
  ring1

private theorem compose_add {m : Nat} (p q : Sparse Int m) (coords : Fin m → Sparse Int m) :
    Sparse.compose (Sparse.add p q) coords =
      Sparse.add (Sparse.compose p coords) (Sparse.compose q coords) := by
  have hterms : ∀ (terms : List (Term Int m)) (t : Term Int m),
      Terms.compose coords (Terms.insert t terms) =
        Sparse.add (Term.compose t coords) (Terms.compose coords terms) := by
    intro terms t
    induction terms with
    | nil =>
        unfold Terms.insert
        cases decEq t.coefficient 0 with
        | isTrue h0 =>
            rw [ite_eq_left h0]
            apply Sparse.ext_weightedSum
            intro w
            change (Sparse.constant (0 : Int)).weightedSum w =
              (Sparse.add (Sparse.mul (Sparse.constant t.coefficient) (t.monomial.compose coords))
                (Sparse.constant 0)).weightedSum w
            rw [Sparse.weightedSum_add, Sparse.weightedSum_mul, Sparse.weightedSum_constant,
              Sparse.weightedSum_constant, h0]
            ring1
        | isFalse hne =>
            rw [ite_eq_right hne]
            rfl
    | cons a rest ih =>
        unfold Terms.insert
        cases decEq t.coefficient 0 with
        | isTrue h0 =>
            rw [ite_eq_left h0]
            apply Sparse.ext_weightedSum
            intro w
            rw [Sparse.weightedSum_add]
            change (Terms.compose coords (a :: rest)).weightedSum w =
              (Sparse.mul (Sparse.constant t.coefficient) (t.monomial.compose coords)).weightedSum w +
                (Terms.compose coords (a :: rest)).weightedSum w
            rw [Sparse.weightedSum_mul, Sparse.weightedSum_constant, h0]
            ring1
        | isFalse hne =>
            rw [ite_eq_right hne]
            cases (inferInstance : Decidable (Monomial.Less t.monomial a.monomial)) with
            | isTrue hlt =>
                rw [ite_eq_left hlt]
                rfl
            | isFalse hnlt =>
                rw [ite_eq_right hnlt]
                cases decEq t.monomial a.monomial with
                | isTrue heq =>
                    rw [ite_eq_left heq]
                    cases decEq (t.coefficient + a.coefficient) 0 with
                    | isTrue hsum0 =>
                        rw [ite_eq_left hsum0]
                        apply Sparse.ext_weightedSum
                        intro w
                        change (Terms.compose coords rest).weightedSum w =
                          (Sparse.add (Term.compose t coords)
                            (Sparse.add (Term.compose a coords) (Terms.compose coords rest))).weightedSum w
                        rw [Sparse.weightedSum_add, Sparse.weightedSum_add]
                        unfold Term.compose
                        rw [heq, Sparse.weightedSum_mul, Sparse.weightedSum_mul,
                          Sparse.weightedSum_constant, Sparse.weightedSum_constant]
                        have hdist : t.coefficient * (a.monomial.compose coords).weightedSum
                              (fun mon => w (Monomial.add (Monomial.zero m) mon)) +
                            a.coefficient * (a.monomial.compose coords).weightedSum
                              (fun mon => w (Monomial.add (Monomial.zero m) mon)) =
                            (t.coefficient + a.coefficient) * (a.monomial.compose coords).weightedSum
                              (fun mon => w (Monomial.add (Monomial.zero m) mon)) := by ring1
                        calc (Terms.compose coords rest).weightedSum w
                            = 0 * (a.monomial.compose coords).weightedSum
                                (fun mon => w (Monomial.add (Monomial.zero m) mon)) +
                                (Terms.compose coords rest).weightedSum w := by ring1
                          _ = (t.coefficient + a.coefficient) * (a.monomial.compose coords).weightedSum
                                (fun mon => w (Monomial.add (Monomial.zero m) mon)) +
                                (Terms.compose coords rest).weightedSum w := by rw [hsum0]
                          _ = t.coefficient * (a.monomial.compose coords).weightedSum
                                (fun mon => w (Monomial.add (Monomial.zero m) mon)) +
                              (a.coefficient * (a.monomial.compose coords).weightedSum
                                (fun mon => w (Monomial.add (Monomial.zero m) mon)) +
                                (Terms.compose coords rest).weightedSum w) := by rw [← hdist]; ring1
                    | isFalse hsumNe =>
                        rw [ite_eq_right hsumNe]
                        apply Sparse.ext_weightedSum
                        intro w
                        change (Sparse.add
                            (Sparse.mul (Sparse.constant (t.coefficient + a.coefficient)) (a.monomial.compose coords))
                            (Terms.compose coords rest)).weightedSum w =
                          (Sparse.add (Term.compose t coords)
                            (Sparse.add (Term.compose a coords) (Terms.compose coords rest))).weightedSum w
                        rw [Sparse.weightedSum_add, Sparse.weightedSum_add, Sparse.weightedSum_add]
                        unfold Term.compose
                        rw [heq, Sparse.weightedSum_mul, Sparse.weightedSum_mul, Sparse.weightedSum_mul,
                          Sparse.weightedSum_constant, Sparse.weightedSum_constant, Sparse.weightedSum_constant]
                        ring1
                | isFalse hneq =>
                    rw [ite_eq_right hneq]
                    change Sparse.add (Term.compose a coords) (Terms.compose coords (Terms.insert t rest)) =
                      Sparse.add (Term.compose t coords)
                        (Sparse.add (Term.compose a coords) (Terms.compose coords rest))
                    rw [ih]
                    apply Sparse.ext_weightedSum
                    intro w
                    rw [Sparse.weightedSum_add, Sparse.weightedSum_add, Sparse.weightedSum_add, Sparse.weightedSum_add]
                    ring1
  have hacc : ∀ input acc : List (Term Int m),
      Terms.compose coords (Terms.accumulate input acc) =
        Sparse.add (Terms.compose coords input) (Terms.compose coords acc) := by
    intro input
    induction input with
    | nil =>
        intro acc
        apply Sparse.ext_weightedSum
        intro w
        change (Terms.compose coords acc).weightedSum w =
          (Sparse.add (Sparse.constant 0) (Terms.compose coords acc)).weightedSum w
        rw [Sparse.weightedSum_add, Sparse.weightedSum_constant]
        ring1
    | cons a rest ih =>
        intro acc
        change Terms.compose coords (Terms.accumulate rest (Terms.insert a acc)) =
          Sparse.add (Sparse.add (Term.compose a coords) (Terms.compose coords rest))
            (Terms.compose coords acc)
        rw [ih, hterms]
        apply Sparse.ext_weightedSum
        intro w
        rw [Sparse.weightedSum_add, Sparse.weightedSum_add, Sparse.weightedSum_add, Sparse.weightedSum_add]
        ring1
  change Terms.compose coords (Terms.merge p.terms q.terms) = _
  rw [Terms.merge_eq_accumulate p.canonical q.canonical]
  exact hacc p.terms q.terms

private theorem compose_singleton {m : Nat} (d : Monomial m) (c : Int) (coords : Fin m → Sparse Int m) :
    Sparse.compose (Sparse.ofTerms [⟨d, c⟩]) coords =
      Sparse.mul (Sparse.constant c) (Monomial.compose d coords) := by
  unfold Sparse.ofTerms
  change Terms.compose coords (Terms.insert ⟨d, c⟩ []) = _
  unfold Terms.insert
  cases decEq c 0 with
  | isTrue h0 =>
      rw [ite_eq_left h0, h0]
      apply Sparse.ext_weightedSum
      intro w
      change (Sparse.constant (0 : Int)).weightedSum w =
        (Sparse.mul (Sparse.constant 0) (Monomial.compose d coords)).weightedSum w
      rw [Sparse.weightedSum_mul, Sparse.weightedSum_constant, Sparse.weightedSum_constant]
      ring1
  | isFalse hne =>
      rw [ite_eq_right hne]
      apply Sparse.ext_weightedSum
      intro w
      change (Sparse.add (Sparse.mul (Sparse.constant c) (Monomial.compose d coords))
          (Sparse.constant 0)).weightedSum w = _
      rw [Sparse.weightedSum_add, Sparse.weightedSum_constant]
      ring1

/-! ## Main induction on fuel and Fundamental Theorem of Symmetric Polynomials -/

private theorem reduceFuel_spec {m : Nat} (D : Nat) :
    ∀ (fuel : Nat) (p acc : Sparse Int m),
      IsSymmetric p →
      (∀ u ∈ p.terms, totalDegree u.monomial ≤ D) →
      (∀ u ∈ acc.terms, totalDegree u.monomial ≤ D) →
      (p.terms = [] ∨ ∃ t, leadingTerm? p.terms = some t ∧ lexRank D t.monomial < fuel) →
      Sparse.compose (reduceFuel fuel p acc) (elemBasis m) =
        Sparse.add (Sparse.compose acc (elemBasis m)) p ∧
      (∀ u ∈ (reduceFuel fuel p acc).terms, totalDegree u.monomial ≤ D)
  | 0, p, acc, _, _, haccDeg, hrank => by
      have hnil : p.terms = [] := by
        cases hrank with
        | inl h => exact h
        | inr hex =>
            obtain ⟨_, _, hlt⟩ := hex
            exact False.elim (Nat.not_lt_zero _ hlt)
      have hpZero : p = Sparse.zero := by
        cases p with
        | mk terms can =>
            cases hnil
            rfl
      refine ⟨?_, haccDeg⟩
      rw [hpZero]
      apply Sparse.ext_weightedSum
      intro w
      change (Sparse.compose acc (elemBasis m)).weightedSum w =
        (Sparse.add (Sparse.compose acc (elemBasis m)) Sparse.zero).weightedSum w
      rw [Sparse.weightedSum_add]
      change _ = _ + 0
      ring1
  | fuel + 1, p, acc, hsym, hpDeg, haccDeg, hrank => by
      have hsplit : ∀ res : Option (Term Int m), leadingTerm? p.terms = res →
          Sparse.compose (reduceFuel (fuel + 1) p acc) (elemBasis m) =
            Sparse.add (Sparse.compose acc (elemBasis m)) p ∧
          (∀ u ∈ (reduceFuel (fuel + 1) p acc).terms, totalDegree u.monomial ≤ D) := by
        intro res hlead
        cases res with
        | none =>
            have hred : reduceFuel (fuel + 1) p acc = acc := by
              unfold reduceFuel
              rw [hlead]
            have hnil : p.terms = [] := (leadingTerm?_eq_none_iff p.terms).mp hlead
            have hpZero : p = Sparse.zero := by
              cases p with
              | mk terms can =>
                  cases hnil
                  rfl
            refine ⟨?_, fun u hu => haccDeg u (hred ▸ hu)⟩
            rw [hred, hpZero]
            apply Sparse.ext_weightedSum
            intro w
            change (Sparse.compose acc (elemBasis m)).weightedSum w =
              (Sparse.add (Sparse.compose acc (elemBasis m)) Sparse.zero).weightedSum w
            rw [Sparse.weightedSum_add]
            change _ = _ + 0
            ring1
        | some t =>
            obtain ⟨htMem, htNe, htMax⟩ := leadingTerm?_spec p.canonical hlead
            have hni : NonIncreasing t.monomial := isSymmetric_leadingTerm_nonIncreasing hsym hlead
            have htDeg : totalDegree t.monomial ≤ D := hpDeg t htMem
            have hdDeg : totalDegree (diffMonomial t.monomial) ≤ D :=
              Nat.le_trans (totalDegree_diffMonomial_le t.monomial hni) htDeg
            obtain ⟨heSym, heC, heLe, heDeg⟩ := elemProduct_diffMonomial_spec t.monomial hni
            let d := diffMonomial t.monomial
            let stepPoly := Sparse.ofTerms [⟨d, t.coefficient⟩]
            let scaledElem := Sparse.mul (Sparse.constant t.coefficient) (elemProduct d)
            let p' := Sparse.sub p scaledElem
            have hred : reduceFuel (fuel + 1) p acc = reduceFuel fuel p' (Sparse.add acc stepPoly) := by
              conv_lhs => unfold reduceFuel
              rw [hlead]
            have hscaledSym : IsSymmetric scaledElem :=
              isSymmetric_mul (isSymmetric_constant t.coefficient) heSym
            have hp'Sym : IsSymmetric p' := isSymmetric_sub hsym hscaledSym
            have hscaledDeg : ∀ u ∈ scaledElem.terms, totalDegree u.monomial ≤ D := by
              apply mul_terms_satisfy (fun mon => totalDegree mon ≤ D)
              intro a ha b hb
              have hconst : (Sparse.constant t.coefficient : Sparse Int m).terms =
                  [⟨Monomial.zero m, t.coefficient⟩] := by
                unfold Sparse.constant Sparse.ofTerms
                change Terms.insert ⟨Monomial.zero m, t.coefficient⟩ [] = _
                unfold Terms.insert
                rw [ite_eq_right htNe]
              rw [hconst] at ha
              cases mem_cons.mp ha with
              | inl hae =>
                  rw [hae, Monomial.zero_add]
                  exact Nat.le_trans (heDeg b hb) htDeg
              | inr hnil => cases hnil
            have hp'Deg : ∀ u ∈ p'.terms, totalDegree u.monomial ≤ D :=
              sub_terms_satisfy (fun mon => totalDegree mon ≤ D) hpDeg hscaledDeg
            have hstepDeg : ∀ u ∈ stepPoly.terms, totalDegree u.monomial ≤ D := by
              apply (monomialsSatisfy_iff_forall (fun mon => totalDegree mon ≤ D) _).mp
              apply Sparse.ofTerms_monomialsSatisfy
              exact ⟨hdDeg, True.intro⟩
            have hacc'Deg : ∀ u ∈ (Sparse.add acc stepPoly).terms, totalDegree u.monomial ≤ D :=
              add_terms_satisfy (fun mon => totalDegree mon ≤ D) haccDeg hstepDeg
            have hscaledLe : ∀ u ∈ scaledElem.terms, MonLe u.monomial t.monomial := by
              apply mul_terms_satisfy (fun mon => MonLe mon t.monomial)
              intro a ha b hb
              have hconst : (Sparse.constant t.coefficient : Sparse Int m).terms =
                  [⟨Monomial.zero m, t.coefficient⟩] := by
                unfold Sparse.constant Sparse.ofTerms
                change Terms.insert ⟨Monomial.zero m, t.coefficient⟩ [] = _
                unfold Terms.insert
                rw [ite_eq_right htNe]
              rw [hconst] at ha
              cases mem_cons.mp ha with
              | inl hae =>
                  rw [hae, Monomial.zero_add]
                  exact heLe b hb
              | inr hnil => cases hnil
            have hpLe : ∀ u ∈ p.terms, MonLe u.monomial t.monomial := fun u hu => by
              cases htMax u hu with
              | inl heq => rw [heq]; exact Or.inl rfl
              | inr hlt => exact Or.inr hlt
            have hp'Le : ∀ u ∈ p'.terms, MonLe u.monomial t.monomial :=
              sub_terms_satisfy (fun mon => MonLe mon t.monomial) hpLe hscaledLe
            have hp'CoeffZero : p'.coefficient t.monomial = 0 := by
              dsimp only [p']
              rw [coefficient_sub]
              change Terms.coefficient t.monomial p.terms - scaledElem.coefficient t.monomial = 0
              rw [coefficient_of_mem_canonical p.canonical htMem]
              have hsc : scaledElem.coefficient t.monomial = t.coefficient := by
                dsimp only [scaledElem]
                rw [Sparse.coefficient_eq_weightedSum, Sparse.weightedSum_mul, Sparse.weightedSum_constant]
                rw [(elemProduct d).weightedSum_congr _ (fun mon => if t.monomial = mon then (1 : Int) else 0)
                  (fun mon => by rw [Monomial.zero_add]), ← Sparse.coefficient_eq_weightedSum, heC]
                ring1
              rw [hsc]
              ring1
            have htRankLt : lexRank D t.monomial < fuel + 1 := by
              cases hrank with
              | inl hnil =>
                  rw [hnil] at hlead
                  cases hlead
              | inr hex =>
                  obtain ⟨t0, ht0, hlt⟩ := hex
                  rw [hlead] at ht0
                  have heq : t = t0 := Option.some.inj ht0
                  rw [heq]
                  exact hlt
            have hp'Rank : p'.terms = [] ∨ ∃ t', leadingTerm? p'.terms = some t' ∧ lexRank D t'.monomial < fuel := by
              cases hlead' : leadingTerm? p'.terms with
              | none => exact Or.inl ((leadingTerm?_eq_none_iff p'.terms).mp hlead')
              | some t' =>
                  refine Or.inr ⟨t', rfl, ?_⟩
                  obtain ⟨ht'Mem, ht'Ne, _⟩ := leadingTerm?_spec p'.canonical hlead'
                  have hltMon : Monomial.Less t'.monomial t.monomial := by
                    cases hp'Le t' ht'Mem with
                    | inl heq =>
                        have hc := coefficient_of_mem_canonical p'.canonical ht'Mem
                        change p'.coefficient t'.monomial = t'.coefficient at hc
                        rw [heq, hp'CoeffZero] at hc
                        exact False.elim (ht'Ne hc.symm)
                    | inr hlt => exact hlt
                  have hcoordLe : ∀ i : Fin m, monGet t'.monomial i ≤ D := fun i =>
                    Nat.le_trans (monGet_le_totalDegree t'.monomial i) (hp'Deg t' ht'Mem)
                  have hrankStrict : lexRank D t'.monomial < lexRank D t.monomial :=
                    lexRank_lt_of_less D hcoordLe hltMon
                  exact Nat.lt_of_lt_of_le hrankStrict (Nat.le_of_lt_succ htRankLt)
            obtain ⟨ihComp, ihDeg⟩ := reduceFuel_spec D fuel p' (Sparse.add acc stepPoly)
              hp'Sym hp'Deg hacc'Deg hp'Rank
            refine ⟨?_, fun u hu => ihDeg u (hred ▸ hu)⟩
            rw [hred, ihComp, compose_add, compose_singleton]
            apply Sparse.ext_weightedSum
            intro w
            dsimp only [p', scaledElem, elemProduct]
            unfold Sparse.sub
            rw [Sparse.weightedSum_add, Sparse.weightedSum_add, Sparse.weightedSum_add, Sparse.weightedSum_add,
              Sparse.weightedSum_neg]
            ring1
      exact hsplit (leadingTerm? p.terms) rfl

private theorem maxTotalDegree_ge_aux {m : Nat} :
    ∀ (terms : List (Term Int m)) (init : Nat),
      init ≤ terms.foldl (fun acc t => if acc ≤ totalDegree t.monomial then totalDegree t.monomial else acc) init ∧
      ∀ t ∈ terms, totalDegree t.monomial ≤
        terms.foldl (fun acc t => if acc ≤ totalDegree t.monomial then totalDegree t.monomial else acc) init
  | [], init => ⟨Nat.le_refl init, fun _ h => (by cases h)⟩
  | a :: rest, init => by
      let step := if init ≤ totalDegree a.monomial then totalDegree a.monomial else init
      have hinitLe : init ≤ step := by
        dsimp only [step]
        cases Nat.decLe init (totalDegree a.monomial) with
        | isTrue h => rw [ite_eq_left h]; exact h
        | isFalse h => rw [ite_eq_right h]
      have haLe : totalDegree a.monomial ≤ step := by
        dsimp only [step]
        cases Nat.decLe init (totalDegree a.monomial) with
        | isTrue h => rw [ite_eq_left h]
        | isFalse h => rw [ite_eq_right h]; omega0
      obtain ⟨h1, h2⟩ := maxTotalDegree_ge_aux rest step
      refine ⟨Nat.le_trans hinitLe h1, fun t ht => ?_⟩
      cases mem_cons.mp ht with
      | inl heq => rw [heq]; exact Nat.le_trans haLe h1
      | inr hrest => exact h2 t hrest

public theorem totalDegree_le_maxTotalDegree {m : Nat} (p : Sparse Int m) :
    ∀ t ∈ p.terms, totalDegree t.monomial ≤ maxTotalDegree p :=
  (maxTotalDegree_ge_aux p.terms 0).2

/-- **Constructive Fundamental Theorem of Symmetric Polynomials (polynomial identity):**
for every symmetric integer polynomial `p`, composing `symmetricToElem p` with
`(e_1, ..., e_m)` recovers `p` identically. -/
public theorem symmetricToElem_compose {m : Nat} (p : Sparse Int m) (hsym : IsSymmetric p) :
    Sparse.compose (symmetricToElem p) (elemBasis m) = p := by
  let D := maxTotalDegree p
  have hpDeg : ∀ t ∈ p.terms, totalDegree t.monomial ≤ D := totalDegree_le_maxTotalDegree p
  have haccDeg : ∀ t ∈ (Sparse.zero : Sparse Int m).terms, totalDegree t.monomial ≤ D := fun _ h => by cases h
  have hrank : p.terms = [] ∨ ∃ t, leadingTerm? p.terms = some t ∧ lexRank D t.monomial < (D + 1) ^ m := by
    cases hlead : leadingTerm? p.terms with
    | none => exact Or.inl ((leadingTerm?_eq_none_iff p.terms).mp hlead)
    | some t =>
        obtain ⟨htMem, _, _⟩ := leadingTerm?_spec p.canonical hlead
        refine Or.inr ⟨t, rfl, lexRank_lt_pow D t.monomial (fun i =>
          Nat.le_trans (monGet_le_totalDegree t.monomial i) (hpDeg t htMem))⟩
  have hres := (reduceFuel_spec D ((D + 1) ^ m) p Sparse.zero hsym hpDeg haccDeg hrank).1
  unfold symmetricToElem
  rw [hres, compose_zero]
  apply Sparse.ext_weightedSum
  intro w
  rw [Sparse.weightedSum_add]
  change (0 : Int) + p.weightedSum w = p.weightedSum w
  ring1

/-- Every term of `symmetricToElem p` has total degree at most `maxTotalDegree p`. -/
public theorem symmetricToElem_totalDegree_le {m : Nat} (p : Sparse Int m) (hsym : IsSymmetric p) :
    ∀ t ∈ (symmetricToElem p).terms, totalDegree t.monomial ≤ maxTotalDegree p := by
  let D := maxTotalDegree p
  have hpDeg : ∀ t ∈ p.terms, totalDegree t.monomial ≤ D := totalDegree_le_maxTotalDegree p
  have haccDeg : ∀ t ∈ (Sparse.zero : Sparse Int m).terms, totalDegree t.monomial ≤ D := fun _ h => by cases h
  have hrank : p.terms = [] ∨ ∃ t, leadingTerm? p.terms = some t ∧ lexRank D t.monomial < (D + 1) ^ m := by
    cases hlead : leadingTerm? p.terms with
    | none => exact Or.inl ((leadingTerm?_eq_none_iff p.terms).mp hlead)
    | some t =>
        obtain ⟨htMem, _, _⟩ := leadingTerm?_spec p.canonical hlead
        refine Or.inr ⟨t, rfl, lexRank_lt_pow D t.monomial (fun i =>
          Nat.le_trans (monGet_le_totalDegree t.monomial i) (hpDeg t htMem))⟩
  exact (reduceFuel_spec D ((D + 1) ^ m) p Sparse.zero hsym hpDeg haccDeg hrank).2

/-- Cross-ring evaluation form of the Fundamental Theorem of Symmetric Polynomials:
in any commutative ring `K`, evaluating `symmetricToElem p` at `(e_1(β), ..., e_m(β))`
equals `evalCast p β`. -/
public theorem symmetricToElem_evalCast {K : Type} [CommRing K] {m : Nat}
    (p : Sparse Int m) (hsym : IsSymmetric p) (env : Fin m → K) :
    evalCast (symmetricToElem p) (fun k => evalCast (elemSym m (k.val + 1)) env) = evalCast p env := by
  have hc := congrArg (fun q : Sparse Int m => evalCast q env) (symmetricToElem_compose p hsym)
  rw [evalCast_compose] at hc
  exact hc

end Purelib.Polynomial.Symmetric.Reduction
