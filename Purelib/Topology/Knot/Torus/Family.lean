module

public import Purelib.Data.Nat.GCD.Extended
public import Purelib.NumberTheory.NumericalSemigroup.TwoGenerator
public import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Polynomial.Ascending.Integer.Comparison
public import Purelib.Topology.Knot.Torus.Basic
public import Purelib.Topology.Knot.Torus.Invariants
public import Purelib.Topology.Knot.Torus.Surface
import Purelib.Topology.Knot.Torus.Alexander
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Range.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.GCD.Coprime
import Purelib.Data.Nat.GCD.Scalar
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Family-level torus-knot semigroup, Alexander, and genus theorems

Extends `Torus.Alexander`, `Torus.Surface`, and `Torus.Invariants` to arbitrary
coprime pairs `(p, q)` (including degenerate `(0, 1)` and `(1, 0)`), and proves
commutativity `Δ_{p,q}(t) = Δ_{q,p}(t)`, Sylvester's gap-count theorem
`semigroupGapCount p q = conductor p q / 2`, and the normalization `Δ_{p,q}(1) = 1`.
-/

namespace Purelib.Topology.Knot.Torus.Family

open Purelib.Data.List.OfFn.Basic
open Purelib.Data.List.Range.Basic
open Purelib.Data.Nat
open Purelib.Data.Nat.GCD
open Purelib.NumberTheory.NumericalSemigroup
open Purelib.Polynomial.Ascending.Integer
open Purelib.Polynomial.Ascending.Integer.Basic
open Purelib.Topology.Knot.Torus
open Purelib.Topology.Knot.Torus.Alexander
open Purelib.Topology.Knot.Torus.Basic
open Purelib.Topology.Knot.Torus.Invariants
open Purelib.Topology.Knot.Torus.Surface

public section

private theorem extended_gcd_zero_left (q : Nat) : (Extended.compute 0 q).gcd = q := by
  rw [← Scalar.gcd_eq_compute 0 q, Scalar.gcd_eq_gcdAux 0 q]
  cases q with
  | zero => rfl
  | succ q' => rfl

private theorem extended_gcd_zero_right (p : Nat) : (Extended.compute p 0).gcd = p := by
  rw [← Scalar.gcd_eq_compute p 0, Scalar.gcd_eq_gcdAux p 0]
  rfl

private theorem any_eq_true_of_mem_tf {α : Type*} (pred : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs → pred x = true → xs.any pred = true
  | [], _, hMem, _ => nomatch hMem
  | head :: tail, x, hMem, hPred => by
      cases hMem with
      | head => change (pred head || tail.any pred) = true; rw [hPred]; rfl
      | tail _ hTail =>
          change (pred head || tail.any pred) = true
          rw [any_eq_true_of_mem_tf pred hTail hPred]
          cases pred head <;> rfl

private theorem exists_of_any_eq_true_tf {α : Type*} (pred : α → Bool) :
    ∀ {xs : List α}, xs.any pred = true → ∃ x, x ∈ xs ∧ pred x = true
  | [], hAny => nomatch hAny
  | head :: tail, hAny => by
      change (pred head || tail.any pred) = true at hAny
      cases hHead : pred head with
      | true => exact ⟨head, List.Mem.head tail, hHead⟩
      | false =>
          rw [hHead] at hAny
          obtain ⟨x, hMem, hPred⟩ := exists_of_any_eq_true_tf pred hAny
          exact ⟨x, List.Mem.tail head hMem, hPred⟩

/-- For any generators `p` and `q`, `semigroupMember p q n = true` iff `n = a * p + b * q`. -/
theorem semigroupMember_eq_true_iff {p q : Nat} (n : Nat) :
    TwoGenerator.semigroupMember p q n = true ↔ ∃ a b : Nat, a * p + b * q = n := by
  constructor
  · intro hMem
    obtain ⟨a, _, hInner⟩ := exists_of_any_eq_true_tf _ hMem
    obtain ⟨b, _, hDec⟩ := exists_of_any_eq_true_tf _ hInner
    exact ⟨a, b, of_decide_eq_true hDec⟩
  · rintro ⟨a, b, hEq⟩
    let a' : Nat := if p = 0 then 0 else a
    let b' : Nat := if q = 0 then 0 else b
    have hEq' : a' * p + b' * q = n := by
      have haP : a' * p = a * p := by
        dsimp only [a']
        cases p with
        | zero => rw [ite_eq_left rfl, Nat.mul_zero, Nat.mul_zero]
        | succ p' => rw [ite_eq_right (Nat.succ_ne_zero p')]
      have hbQ : b' * q = b * q := by
        dsimp only [b']
        cases q with
        | zero => rw [ite_eq_left rfl, Nat.mul_zero, Nat.mul_zero]
        | succ q' => rw [ite_eq_right (Nat.succ_ne_zero q')]
      rw [haP, hbQ]; exact hEq
    have haLt : a' < n + 1 := by
      dsimp only [a']
      cases p with
      | zero => rw [ite_eq_left rfl]; exact Nat.zero_lt_succ n
      | succ p' =>
          rw [ite_eq_right (Nat.succ_ne_zero p')]
          have hLe : a ≤ a * (p' + 1) := Nat.le_mul_of_pos_right a (Nat.zero_lt_succ p')
          omega0
    have hbLt : b' < n + 1 := by
      dsimp only [b']
      cases q with
      | zero => rw [ite_eq_left rfl]; exact Nat.zero_lt_succ n
      | succ q' =>
          rw [ite_eq_right (Nat.succ_ne_zero q')]
          have hLe : b ≤ b * (q' + 1) := Nat.le_mul_of_pos_right b (Nat.zero_lt_succ q')
          omega0
    unfold TwoGenerator.semigroupMember
    exact any_eq_true_of_mem_tf _ (mem_range.mpr haLt)
      (any_eq_true_of_mem_tf _ (mem_range.mpr hbLt) (decide_eq_true hEq'))

/-- Every natural number `n ≥ (p - 1)(q - 1)` lies in the coprime numerical semigroup `⟨p, q⟩`. -/
theorem semigroupMember_of_ge_conductor {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) {n : Nat} (hGe : conductor p q ≤ n) :
    TwoGenerator.semigroupMember p q n = true := by
  cases p with
  | zero =>
      rw [extended_gcd_zero_left] at hCoprime
      rw [hCoprime]
      exact (semigroupMember_eq_true_iff n).mpr ⟨0, n, by omega0⟩
  | succ p' =>
      cases q with
      | zero =>
          rw [extended_gcd_zero_right] at hCoprime
          rw [hCoprime]
          exact (semigroupMember_eq_true_iff n).mpr ⟨n, 0, by omega0⟩
      | succ q' =>
          have hGe' : (conductor (p' + 1) (q' + 1) : Int) ≤ (n : Int) := by
            have hGeNat : conductor (p' + 1) (q' + 1) ≤ n := hGe
            omega0
          have hInd := Alexander.signedIndicator_eq_one_of_ge_conductor
            (Nat.zero_lt_succ p') (Nat.zero_lt_succ q')
            (Coprime.coprimeCertificateOfGcdOne (p' + 1) (q' + 1) hCoprime) hGe'
          rw [Alexander.signedIndicator_ofNat] at hInd
          unfold TwoGenerator.semigroupIndicator at hInd
          cases hM : TwoGenerator.semigroupMember (p' + 1) (q' + 1) n with
          | true => rfl
          | false => rw [hM] at hInd; cases hInd

/-- **Sylvester Symmetry Theorem**: below the conductor `c = (p - 1)(q - 1)`,
`n ∈ ⟨p, q⟩` iff `c - 1 - n ∉ ⟨p, q⟩`. -/
theorem semigroupMember_sylvester {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) {n : Nat} (hLt : n < conductor p q) :
    TwoGenerator.semigroupMember p q (conductor p q - 1 - n) =
      !(TwoGenerator.semigroupMember p q n) := by
  cases p with
  | zero =>
      unfold conductor at hLt
      simp only [Nat.zero_sub, Nat.zero_mul] at hLt
      exact False.elim (Nat.not_lt_zero _ hLt)
  | succ p' =>
      cases q with
      | zero =>
          unfold conductor at hLt
          simp only [Nat.zero_sub, Nat.mul_zero] at hLt
          exact False.elim (Nat.not_lt_zero _ hLt)
      | succ q' =>
          have hDual := Alexander.signedIndicator_duality (Nat.zero_lt_succ p') (Nat.zero_lt_succ q')
            (Coprime.coprimeCertificateOfGcdOne (p' + 1) (q' + 1) hCoprime) (n : Int)
          have hLt' : n < conductor (p' + 1) (q' + 1) := hLt
          have hCast : ((conductor (p' + 1) (q' + 1) - 1 - n : Nat) : Int) =
              (conductor (p' + 1) (q' + 1) : Int) - 1 - (n : Int) := by omega0
          rw [← hCast, Alexander.signedIndicator_ofNat, Alexander.signedIndicator_ofNat] at hDual
          unfold TwoGenerator.semigroupIndicator at hDual
          cases h1 : TwoGenerator.semigroupMember (p' + 1) (q' + 1) (conductor (p' + 1) (q' + 1) - 1 - n) <;>
            cases h2 : TwoGenerator.semigroupMember (p' + 1) (q' + 1) n <;>
            (rw [h1, h2] at hDual; first | rfl | omega0)

/-- Indicator form of Sylvester symmetry: `s(c - 1 - n) = 1 - s(n)` for `n < c`. -/
theorem semigroupIndicator_sylvester {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) {n : Nat} (hLt : n < conductor p q) :
    TwoGenerator.semigroupIndicator p q (conductor p q - 1 - n) =
      1 - TwoGenerator.semigroupIndicator p q n := by
  unfold TwoGenerator.semigroupIndicator
  rw [semigroupMember_sylvester hCoprime hLt]
  cases TwoGenerator.semigroupMember p q n <;> rfl

/-- Zero always belongs to the two-generator semigroup (`s(0) = 1`). -/
theorem semigroupIndicator_zero (p q : Nat) :
    TwoGenerator.semigroupIndicator p q 0 = 1 := by
  unfold TwoGenerator.semigroupIndicator
  have hMem : TwoGenerator.semigroupMember p q 0 = true :=
    (semigroupMember_eq_true_iff 0).mpr ⟨0, 0, by omega0⟩
  rw [hMem]; rfl

/-- For `n ≥ c`, the semigroup indicator equals `1`. -/
theorem semigroupIndicator_of_ge_conductor {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) {n : Nat} (hGe : conductor p q ≤ n) :
    TwoGenerator.semigroupIndicator p q n = 1 := by
  unfold TwoGenerator.semigroupIndicator
  rw [semigroupMember_of_ge_conductor hCoprime hGe]; rfl

/-- Two ascending integer polynomials with equal coefficients at every degree are `Comparison.Same`. -/
theorem same_of_coefficient_eq (left right : CoefficientList)
    (hEq : ∀ n, Basic.coefficient left n = Basic.coefficient right n) :
    Comparison.Same left right :=
  Alexander.same_of_coefficient_eq left right hEq

/-- Coefficient extraction for the torus Alexander polynomial. -/
theorem alexanderPolynomial_coefficient {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) (n : Nat) :
    Basic.coefficient (TorusInvariants.alexanderPolynomial p q) n =
      if n = 0 then 1
      else TwoGenerator.semigroupIndicator p q n - TwoGenerator.semigroupIndicator p q (n - 1) := by
  unfold TorusInvariants.alexanderPolynomial
  rw [Alexander.coefficient_ofFn]
  by_cases hLt : n < conductor p q + 1
  · rw [dite_eq_left hLt]
    unfold alexanderCoefficient
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, ite_eq_left h0, semigroupIndicator_zero]
    · rw [ite_eq_right h0, ite_eq_right h0]
  · rw [dite_eq_right hLt]
    have hNe0 : n ≠ 0 := by omega0
    rw [ite_eq_right hNe0,
        semigroupIndicator_of_ge_conductor hCoprime (by omega0),
        semigroupIndicator_of_ge_conductor hCoprime (by omega0)]
    rfl

/-- Constant coefficient of `Δ_{p,q}(t)` is `1` for every `(p, q)`. -/
theorem alexanderPolynomial_constantOne (p q : Nat) :
    Basic.coefficient (TorusInvariants.alexanderPolynomial p q) 0 = 1 := by
  unfold TorusInvariants.alexanderPolynomial
  rw [Alexander.coefficient_ofFn, dite_eq_left (Nat.zero_lt_succ _)]
  unfold alexanderCoefficient
  rw [ite_eq_left rfl, semigroupIndicator_zero]

/-- Leading (conductor-degree) coefficient of `Δ_{p,q}(t)` is `1` for every coprime `(p, q)`. -/
theorem alexanderPolynomial_leadingOne {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) :
    Basic.coefficient (TorusInvariants.alexanderPolynomial p q) (conductor p q) = 1 := by
  cases p with
  | zero =>
      rw [extended_gcd_zero_left] at hCoprime; rw [hCoprime]; exact alexanderPolynomial_constantOne 0 1
  | succ p' =>
      cases q with
      | zero =>
          rw [extended_gcd_zero_right] at hCoprime; rw [hCoprime]; exact alexanderPolynomial_constantOne 1 0
      | succ q' =>
          exact Alexander.alexanderPolynomial_leadingOne (p' + 1) (q' + 1)
            (Nat.zero_lt_succ p') (Nat.zero_lt_succ q')
            (Coprime.coprimeCertificateOfGcdOne (p' + 1) (q' + 1) hCoprime)

/-- Palindrome symmetry of `Δ_{p,q}(t)` for every coprime `(p, q)`. -/
theorem alexanderPolynomial_symmetric {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) :
    Comparison.Symmetric (TorusInvariants.alexanderPolynomial p q) := by
  cases p with
  | zero => rw [extended_gcd_zero_left] at hCoprime; rw [hCoprime]; rfl
  | succ p' =>
      cases q with
      | zero => rw [extended_gcd_zero_right] at hCoprime; rw [hCoprime]; rfl
      | succ q' =>
          exact Alexander.alexanderPolynomial_symmetric (p' + 1) (q' + 1)
            (Nat.zero_lt_succ p') (Nat.zero_lt_succ q')
            (Coprime.coprimeCertificateOfGcdOne (p' + 1) (q' + 1) hCoprime)

/-- Quotient identity `Δ(t)(1 - t^p)(1 - t^q) = (1 - t^{pq})(1 - t)` for every coprime `(p, q)`. -/
theorem alexanderPolynomial_quotientIdentity {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) :
    Comparison.Same
      (TorusInvariants.mul (TorusInvariants.alexanderPolynomial p q) (alexanderDenominator p q))
      (alexanderNumerator p q) := by
  cases p with
  | zero => rw [extended_gcd_zero_left] at hCoprime; rw [hCoprime]; rfl
  | succ p' =>
      cases q with
      | zero => rw [extended_gcd_zero_right] at hCoprime; rw [hCoprime]; rfl
      | succ q' =>
          exact Alexander.alexanderPolynomial_quotientIdentity (p' + 1) (q' + 1)
            (Nat.zero_lt_succ p') (Nat.zero_lt_succ q')
            (Coprime.coprimeCertificateOfGcdOne (p' + 1) (q' + 1) hCoprime)

/-- Family-level torus Alexander certificate for any coprime `(p, q)`. -/
def alexanderCertificateOfCoprime {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) : AlexanderCertificate p q :=
  alexanderCertificate p q
    (alexanderPolynomial_constantOne p q)
    (alexanderPolynomial_leadingOne hCoprime)
    (alexanderPolynomial_symmetric hCoprime)
    (alexanderPolynomial_quotientIdentity hCoprime)

/-- Whenever `p` and `q` are not both even, the conductor `(p - 1)(q - 1)` is even. -/
theorem conductor_even_of_not_both_even {p q : Nat} (hNotBothEven : ¬ (p % 2 = 0 ∧ q % 2 = 0)) :
    2 * (conductor p q / 2) = conductor p q := by
  have hDvd : 2 ∣ conductor p q := by
    unfold conductor
    by_cases hpOdd : p % 2 = 1
    · obtain ⟨k, hk⟩ : 2 ∣ p - 1 := ⟨p / 2, by have h := Division.mod_add_div p 2; omega0⟩
      exact ⟨k * (q - 1), by rw [hk]; ring1⟩
    · have hpEven : p % 2 = 0 := by omega0
      have hqOdd : q % 2 = 1 := by
        by_cases hqEven : q % 2 = 0
        · exact False.elim (hNotBothEven ⟨hpEven, hqEven⟩)
        · omega0
      obtain ⟨k, hk⟩ : 2 ∣ q - 1 := ⟨q / 2, by have h := Division.mod_add_div q 2; omega0⟩
      exact ⟨(p - 1) * k, by rw [hk]; ring1⟩
  have hCancel := Division.div_mul_cancel hDvd
  rw [Nat.mul_comm] at hCancel
  exact hCancel

/-- For coprime `(p, q)`, the conductor `(p - 1)(q - 1)` is even. -/
theorem conductor_even_of_coprime {p q : Nat} (hCoprime : (Extended.compute p q).gcd = 1) :
    2 * (conductor p q / 2) = conductor p q :=
  (Surface.conductor_eq_twice_canonicalGenus_of_gcdOne p q hCoprime).symm

/-- Family-level canonical positive-braid Seifert surface certificate for any coprime `PowerSingularity`. -/
def canonicalSurfaceCertificateOfCoprime (singularity : PowerSingularity)
    (hCoprime : (Extended.compute singularity.p singularity.q).gcd = 1) :
    CanonicalSurfaceCertificate singularity :=
  Surface.canonicalSurfaceCertificateOfGcdOne singularity hCoprime

/-- Family-level complete invariant certificate for every coprime torus singularity `(p, q)`. -/
def torusKnotInvariantCertificateOfGcdOne (singularity : PowerSingularity)
    (hCoprime : (Extended.compute singularity.p singularity.q).gcd = 1) :
    TorusKnotInvariantCertificate singularity :=
  Invariants.torusKnotInvariantCertificateOfGcdOne singularity hCoprime

/-! ## Commutativity, Sylvester gap count, and `Δ(1) = 1` -/

/-- Symmetry of two-generator semigroup membership in `(p, q)`. -/
theorem semigroupMember_comm (p q n : Nat) :
    TwoGenerator.semigroupMember p q n = TwoGenerator.semigroupMember q p n := by
  cases h1 : TwoGenerator.semigroupMember p q n with
  | true =>
      rcases (semigroupMember_eq_true_iff (p := p) (q := q) n).mp h1 with ⟨a, b, hEq⟩
      have hSwap : b * q + a * p = n := by omega0
      exact ((semigroupMember_eq_true_iff (p := q) (q := p) n).mpr ⟨b, a, hSwap⟩).symm
  | false =>
      cases h2 : TwoGenerator.semigroupMember q p n with
      | false => rfl
      | true =>
          rcases (semigroupMember_eq_true_iff (p := q) (q := p) n).mp h2 with ⟨b, a, hEq⟩
          have hSwap : a * p + b * q = n := by omega0
          have hT := (semigroupMember_eq_true_iff (p := p) (q := q) n).mpr ⟨a, b, hSwap⟩
          rw [h1] at hT; cases hT

/-- Symmetry of the two-generator semigroup indicator in `(p, q)`. -/
theorem semigroupIndicator_comm (p q n : Nat) :
    TwoGenerator.semigroupIndicator p q n = TwoGenerator.semigroupIndicator q p n := by
  unfold TwoGenerator.semigroupIndicator
  rw [semigroupMember_comm]

/-- Symmetry of the conductor `(p - 1)(q - 1)` in `(p, q)`. -/
theorem conductor_comm (p q : Nat) : conductor p q = conductor q p :=
  Nat.mul_comm (p - 1) (q - 1)

/-- Symmetry of the torus Alexander polynomial: `Δ_{p,q}(t) = Δ_{q,p}(t)`. -/
theorem alexanderPolynomial_comm (p q : Nat) :
    TorusInvariants.alexanderPolynomial p q = TorusInvariants.alexanderPolynomial q p := by
  unfold TorusInvariants.alexanderPolynomial
  have hCond : conductor p q = conductor q p := conductor_comm p q
  have hCast : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (f : Fin m₁ → Int) (g : Fin m₂ → Int),
      (∀ (k : Nat) (h1 : k < m₁) (h2 : k < m₂), f ⟨k, h1⟩ = g ⟨k, h2⟩) →
      List.ofFn f = List.ofFn g := by
    intro m₁ m₂ h
    subst h
    intro f g hFg
    exact ofFn_congr (fun i => hFg i.val i.isLt i.isLt)
  refine hCast (congrArg (· + 1) hCond) _ _ (fun k _ _ => ?_)
  unfold alexanderCoefficient
  dsimp only
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk, semigroupIndicator_comm]
  · rw [ite_eq_right hk, ite_eq_right hk, semigroupIndicator_comm p q k,
        semigroupIndicator_comm p q (k - 1)]

/-- Number of semigroup gaps (`n < bound` with `n ∉ ⟨p, q⟩`). -/
@[expose] def semigroupGapCountAux (p q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => semigroupGapCountAux p q n + if TwoGenerator.semigroupMember p q n then 0 else 1

/-- Total number of gaps (the genus `g(⟨p, q⟩)`) of the two-generator numerical semigroup
below the conductor `c = (p - 1)(q - 1)`. -/
@[expose] def semigroupGapCount (p q : Nat) : Nat :=
  semigroupGapCountAux p q (conductor p q)

/-- Sum of `f(k)` for `0 ≤ k < m`. -/
private def sumNatBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNatBelow f m + f m

private theorem semigroupGapCountAux_eq_sum (p q : Nat) :
    ∀ m : Nat, semigroupGapCountAux p q m =
      sumNatBelow (fun n => if TwoGenerator.semigroupMember p q n then 0 else 1) m
  | 0 => rfl
  | m + 1 => by
      change semigroupGapCountAux p q m + _ = sumNatBelow _ m + _
      rw [semigroupGapCountAux_eq_sum p q m]

private theorem sumNatBelow_add (f g : Nat → Nat) :
    ∀ m : Nat, sumNatBelow (fun k => f k + g k) m = sumNatBelow f m + sumNatBelow g m
  | 0 => rfl
  | m + 1 => by
      change sumNatBelow (fun k => f k + g k) m + (f m + g m) = _
      rw [sumNatBelow_add f g m]
      change (sumNatBelow f m + sumNatBelow g m) + (f m + g m) =
        (sumNatBelow f m + f m) + (sumNatBelow g m + g m)
      omega0

private theorem sumNatBelow_const_one : ∀ m : Nat, sumNatBelow (fun _ => 1) m = m
  | 0 => rfl
  | m + 1 => by
      change sumNatBelow (fun _ => 1) m + 1 = m + 1
      rw [sumNatBelow_const_one m]

private theorem sumNatBelow_congr {f g : Nat → Nat} :
    ∀ (m : Nat), (∀ k, k < m → f k = g k) → sumNatBelow f m = sumNatBelow g m
  | 0, _ => rfl
  | m + 1, h => by
      change sumNatBelow f m + f m = sumNatBelow g m + g m
      rw [sumNatBelow_congr m (fun k hk => h k (by omega0)), h m (by omega0)]

private theorem sumNatBelow_shift (f : Nat → Nat) :
    ∀ m : Nat, sumNatBelow f (m + 1) = f 0 + sumNatBelow (fun k => f (k + 1)) m
  | 0 => by change 0 + f 0 = f 0 + 0; omega0
  | m + 1 => by
      change sumNatBelow f (m + 1) + f (m + 1) =
        f 0 + (sumNatBelow (fun k => f (k + 1)) m + f (m + 1))
      rw [sumNatBelow_shift f m]; omega0

private theorem sumNatBelow_rev (f : Nat → Nat) :
    ∀ m : Nat, sumNatBelow (fun k => f (m - 1 - k)) m = sumNatBelow f m
  | 0 => rfl
  | m + 1 => by
      rw [sumNatBelow_shift (fun k => f (m + 1 - 1 - k)) m]
      have h0 : m + 1 - 1 - 0 = m := by omega0
      rw [h0]
      have hTail : sumNatBelow (fun k => f (m + 1 - 1 - (k + 1))) m =
          sumNatBelow (fun k => f (m - 1 - k)) m :=
        sumNatBelow_congr m (fun k hk => congrArg f (by omega0))
      rw [hTail, sumNatBelow_rev f m]
      change f m + sumNatBelow f m = sumNatBelow f m + f m
      omega0

/-- **Sylvester Gap-Count Theorem**: for every coprime `(p, q)`, the number of gaps in the
two-generator numerical semigroup `⟨p, q⟩` equals `(p - 1)(q - 1) / 2`. -/
theorem semigroupGapCount_eq_half_conductor {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) :
    semigroupGapCount p q = conductor p q / 2 := by
  unfold semigroupGapCount
  rw [semigroupGapCountAux_eq_sum]
  let g : Nat → Nat := fun n => if TwoGenerator.semigroupMember p q n then 0 else 1
  have hPair : ∀ k, k < conductor p q → g k + g (conductor p q - 1 - k) = 1 := by
    intro k hk
    dsimp only [g]
    rw [semigroupMember_sylvester hCoprime hk]
    cases TwoGenerator.semigroupMember p q k <;> rfl
  have hDouble : sumNatBelow g (conductor p q) + sumNatBelow g (conductor p q) = conductor p q := by
    have hRev := sumNatBelow_rev g (conductor p q)
    calc
      sumNatBelow g (conductor p q) + sumNatBelow g (conductor p q) =
          sumNatBelow g (conductor p q) +
            sumNatBelow (fun k => g (conductor p q - 1 - k)) (conductor p q) :=
        congrArg (sumNatBelow g (conductor p q) + ·) hRev.symm
      _ = sumNatBelow (fun k => g k + g (conductor p q - 1 - k)) (conductor p q) :=
        (sumNatBelow_add g (fun k => g (conductor p q - 1 - k)) (conductor p q)).symm
      _ = sumNatBelow (fun _ => 1) (conductor p q) :=
        sumNatBelow_congr (conductor p q) hPair
      _ = conductor p q := sumNatBelow_const_one (conductor p q)
  have hEven := conductor_even_of_coprime hCoprime
  dsimp only [g] at hDouble
  omega0

/-- Sum of integer coefficients of an ascending polynomial (evaluation at `t = 1`). -/
@[expose] def evalAtOne : CoefficientList → Int
  | [] => 0
  | c :: rest => c + evalAtOne rest

private theorem evalAtOne_append :
    ∀ (xs ys : CoefficientList), evalAtOne (xs ++ ys) = evalAtOne xs + evalAtOne ys
  | [], ys => by change evalAtOne ys = 0 + evalAtOne ys; omega0
  | c :: rest, ys => by
      change c + evalAtOne (rest ++ ys) = (c + evalAtOne rest) + evalAtOne ys
      rw [evalAtOne_append rest ys]; omega0

private theorem evalAtOne_ofFn_diff (s : Nat → Int) :
    ∀ n : Nat,
      evalAtOne (List.ofFn (fun i : Fin (n + 1) =>
        if i.val = 0 then s 0 else s i.val - s (i.val - 1))) = s n
  | 0 => by
      rw [ofFn_succ, List.ofFn_zero]
      change (if (0 : Nat) = 0 then s 0 else _) + 0 = s 0
      rw [ite_eq_left rfl]; omega0
  | n + 1 => by
      rw [ofFn_succ_last, evalAtOne_append]
      have hPrev := evalAtOne_ofFn_diff s n
      have hLeft :
          List.ofFn (fun i : Fin (n + 1) =>
            if i.castSucc.val = 0 then s 0 else s i.castSucc.val - s (i.castSucc.val - 1)) =
          List.ofFn (fun i : Fin (n + 1) =>
            if i.val = 0 then s 0 else s i.val - s (i.val - 1)) :=
        ofFn_congr (fun _ => rfl)
      rw [hLeft, hPrev]
      change s n + ((if n + 1 = 0 then s 0 else s (n + 1) - s (n + 1 - 1)) + 0) = s (n + 1)
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      have hSub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      rw [hSub]
      omega0

/-- **Alexander normalization at `t = 1`**: for every coprime `(p, q)`, the torus Alexander
polynomial satisfies `Δ_{p,q}(1) = 1`. -/
theorem alexanderPolynomial_evalAtOne {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) :
    evalAtOne (TorusInvariants.alexanderPolynomial p q) = 1 := by
  unfold TorusInvariants.alexanderPolynomial alexanderCoefficient
  rw [evalAtOne_ofFn_diff (TwoGenerator.semigroupIndicator p q) (conductor p q)]
  exact semigroupIndicator_of_ge_conductor hCoprime (Nat.le_refl _)

/-- Polymorphic commutative-ring evaluation of `Δ_{p,q}(t)` at `t = 1` equals `1`. -/
theorem alexanderPolynomial_eval_one {K : Type*} [CommRing K] {p q : Nat}
    (hCoprime : (Extended.compute p q).gcd = 1) :
    Basic.eval (TorusInvariants.alexanderPolynomial p q) (1 : K) = 1 := by
  have hEvalEq : ∀ xs : CoefficientList, Basic.eval xs (1 : K) = ((evalAtOne xs : Int) : K) := by
    intro xs
    induction xs with
    | nil =>
        change (0 : K) = ((0 : Int) : K)
        exact (Purelib.Algebra.Ring.IntCast.cast_zero).symm
    | cons c rest ih =>
        rw [eval_cons, ih]
        change (c : K) + 1 * ((evalAtOne rest : Int) : K) = ((c + evalAtOne rest : Int) : K)
        rw [Purelib.Algebra.Ring.IntCast.add]
        ring1
  rw [hEvalEq, alexanderPolynomial_evalAtOne hCoprime]
  exact Int.cast_one

end

end Purelib.Topology.Knot.Torus.Family
