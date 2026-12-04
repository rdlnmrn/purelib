module

public import Purelib.Algebra.Ring.Int
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.NumberTheory.Transcendence.HermiteDivisibility
public import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Polynomial.Multivariate.Monomial
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Symmetric.Basic
public import Purelib.Polynomial.Symmetric.Reduction
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.NumberTheory.Transcendence.TruncatedExpBounds
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact integer Vieta evaluation and continuous approximate Vieta laws

Given an ascending integer polynomial `Q(X) = ∑_{j=0}^m c_j X^j` of degree `≤ m`
with leading coefficient `a₀ = coeff Q m` and any symmetric integer polynomial
`S ∈ ℤ[X_0, ..., X_{m-1}]` of total degree `≤ D`:
- `vietaSymInt Q m D S : Int` computes the exact integer `a₀^D · S(β_0, ..., β_{m-1})`
  directly from `symmetricToElem S` and the coefficients of `Q`;
- `evalCast_vietaSymInt` certifies the exact algebraic identity in every
  commutative ring `K` satisfying the scaled Vieta relations;
- `finProd_sub_eq_elemSym` proves `∏ (x - β_i) = ∑ (-1)^k e_k(β) x^{m - k}`;
- `exists_approx_vieta_close` and `exists_eval_close_lead_mul_finProd` provide
  quantitative finite continuity in `Canonical` for approximate root tuples.
-/

namespace Purelib.Polynomial.Symmetric.Vieta

open Purelib.Algebra.Ring
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Transcendence.HermiteDivisibility (coeff)
open Purelib.NumberTheory.Transcendence.TruncatedExpBounds (normSq_add_le_sq_nonneg)
open Purelib.Polynomial.Ascending.Integer.Basic (eval eval_cons)
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Symmetric.Basic
open Purelib.Polynomial.Symmetric.Reduction

/-! ## Finite products and sums over `Fin m` -/

public section

/-- Finite product `∏_{i : Fin m} f i` in any commutative ring `K`. -/
@[expose] def finProd {K : Type} [CommRing K] : {m : Nat} → (Fin m → K) → K
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun j => f j.succ)

/-- Finite sum `∑_{i : Fin m} f i` in any commutative ring `K`. -/
@[expose] def finSum {K : Type} [CommRing K] : {m : Nat} → (Fin m → K) → K
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun j => f j.succ)

/-- Signed Vieta target `(-1)^{k+1} * coeff Q (m - (k + 1))` for `k : Fin m`. -/
@[expose] def vietaSign (Q : List Int) (m : Nat) (k : Fin m) : Int :=
  let c := coeff Q (m - (k.val + 1))
  if (k.val + 1) % 2 = 0 then c else -c

/-- Exact integer Vieta evaluation of a term list `terms` in `e_1, ..., e_m`, scaled by `a0^D`. -/
@[expose] def termsVietaInt {m : Nat} (a0 : Int) (vals : Fin m → Int) (D : Nat) :
    List (Term Int m) → Int
  | [] => 0
  | t :: rest =>
      t.coefficient * Int.pow a0 (D - totalDegree t.monomial) * t.monomial.eval vals +
        termsVietaInt a0 vals D rest

/-- Exact integer Vieta evaluation `a0^D · G(e_1, ..., e_m)` for `G` in the elementary basis. -/
@[expose] def vietaElemInt (Q : List Int) (m D : Nat) (G : Sparse Int m) : Int :=
  termsVietaInt (coeff Q m) (vietaSign Q m) D G.terms

/-- Exact integer Vieta evaluation `a0^D · S(β_0, ..., β_{m-1})` for symmetric `S`. -/
@[expose] def vietaSymInt (Q : List Int) (m D : Nat) (S : Sparse Int m) : Int :=
  vietaElemInt Q m D (symmetricToElem S)

/-- Alternating sign `(-1)^k * v` in any commutative ring `K`. -/
@[expose] def signedTerm {K : Type} [CommRing K] (k : Nat) (v : K) : K :=
  if k % 2 = 0 then v else -v

end

/-! ## Elementary axiom-free integer cast helpers -/

private theorem int_negOfNat_eq (k : Nat) : Int.negOfNat k = -((k : Int)) := by
  cases k with
  | zero => rfl
  | succ k => rfl

private theorem int_pow_zero (a : Int) : Int.pow a 0 = 1 := by
  cases a with
  | ofNat _ => rfl
  | negSucc _ => rfl

private theorem int_pow_succ (a : Int) (n : Nat) : Int.pow a (n + 1) = Int.pow a n * a := by
  cases a with
  | ofNat _ => rfl
  | negSucc m =>
      have hneg : Int.negSucc m = -(((m + 1 : Nat) : Int)) := rfl
      change (if (n + 1) % 2 = 0 then Int.ofNat ((m + 1) ^ (n + 1)) else Int.negOfNat ((m + 1) ^ (n + 1))) =
        (if n % 2 = 0 then Int.ofNat ((m + 1) ^ n) else Int.negOfNat ((m + 1) ^ n)) * Int.negSucc m
      have hpow : (((m + 1) ^ (n + 1) : Nat) : Int) = (((m + 1) ^ n : Nat) : Int) * ((m + 1 : Nat) : Int) := rfl
      cases Nat.decEq (n % 2) 0 with
      | isTrue h0 =>
          have h1 : ¬ ((n + 1) % 2 = 0) := by omega0
          rw [ite_eq_right h1, ite_eq_left h0, int_negOfNat_eq, hneg]
          change -((((m + 1) ^ (n + 1) : Nat) : Int)) = (((m + 1) ^ n : Nat) : Int) * -((m + 1 : Nat) : Int)
          rw [hpow]
          ring0
      | isFalse h0 =>
          have h1 : (n + 1) % 2 = 0 := by omega0
          rw [ite_eq_left h1, ite_eq_right h0, int_negOfNat_eq, hneg]
          change (((m + 1) ^ (n + 1) : Nat) : Int) = -((((m + 1) ^ n : Nat) : Int)) * -((m + 1 : Nat) : Int)
          rw [hpow]
          ring0

private theorem intCast_one {K : Type} [CommRing K] : ((1 : Int) : K) = 1 :=
  (AddGroupWithOne.intCast_ofNat 1).trans
    ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))

private theorem intCast_neg_val {K : Type} [CommRing K] (a : Int) : ((-a : Int) : K) = -(a : K) := by
  change ((Int.neg a : Int) : K) = -(a : K)
  exact IntCast.neg a

private theorem intCast_pow {K : Type} [CommRing K] (a : Int) :
    ∀ n : Nat, ((Int.pow a n : Int) : K) = (a : K) ^ n
  | 0 => by rw [int_pow_zero, pow_zero]; exact intCast_one
  | n + 1 => by
      rw [int_pow_succ, IntCast.intCast_mul, intCast_pow a n, pow_succ]

private theorem intCast_monomial_eval {K : Type} [CommRing K] :
    ∀ {m : Nat} (mon : Monomial m) (vals : Fin m → Int),
      ((mon.eval vals : Int) : K) = mon.eval (fun i => (vals i : K))
  | 0, .nil, _ => intCast_one
  | _ + 1, .cons e tail, vals => by
      change ((vals 0 ^ e * tail.eval (fun j => vals j.succ) : Int) : K) =
        (vals 0 : K) ^ e * tail.eval (fun j => (vals j.succ : K))
      rw [IntCast.intCast_mul, intCast_monomial_eval tail (fun j => vals j.succ)]
      congr 1
      have hpow : ∀ n : Nat, ((vals 0 ^ n : Int) : K) = (vals 0 : K) ^ n := by
        intro n
        induction n with
        | zero => rw [pow_zero, pow_zero]; exact intCast_one
        | succ n ih => rw [pow_succ, pow_succ, IntCast.intCast_mul, ih]
      exact hpow e

/-! ## Exact scaled Vieta identity in any commutative ring `K` -/

private theorem pow_mul_monomial_eval {K : Type} [CommRing K] (s : K) :
    ∀ {m : Nat} (mon : Monomial m) (vals : Fin m → K),
      s ^ totalDegree mon * mon.eval vals = mon.eval (fun i => s * vals i)
  | 0, .nil, _ => by
      change s ^ 0 * 1 = 1
      rw [pow_zero]
      ring0
  | _ + 1, .cons e tail, vals => by
      change s ^ (e + totalDegree tail) * (vals 0 ^ e * tail.eval (fun j => vals j.succ)) =
        (s * vals 0) ^ e * tail.eval (fun j => s * vals j.succ)
      rw [pow_add, ← pow_mul_monomial_eval s tail (fun j => vals j.succ)]
      have hmulPow : ∀ n : Nat, s ^ n * vals 0 ^ n = (s * vals 0) ^ n := by
        intro n
        induction n with
        | zero => rw [pow_zero, pow_zero, pow_zero]; ring0
        | succ n ih => rw [pow_succ, pow_succ, pow_succ, ← ih]; ring0
      calc s ^ e * s ^ totalDegree tail * (vals 0 ^ e * tail.eval (fun j => vals j.succ))
          = (s ^ e * vals 0 ^ e) * (s ^ totalDegree tail * tail.eval (fun j => vals j.succ)) := by ring0
        _ = (s * vals 0) ^ e * (s ^ totalDegree tail * tail.eval (fun j => vals j.succ)) := by rw [hmulPow e]

/-- Exact scaled evaluation of a term list `terms` with all degrees `≤ D`:
`s^D · termsEvalCast vals terms = ∑ t.coeff * s^{D - deg t} * t.monomial.eval (s * vals)`. -/
public theorem pow_mul_termsEvalCast {K : Type} [CommRing K] {m : Nat} (s : K) (D : Nat)
    (vals : Fin m → K) :
    ∀ terms : List (Term Int m), (∀ t ∈ terms, totalDegree t.monomial ≤ D) →
      s ^ D * termsEvalCast vals terms =
        terms.foldr (fun t acc =>
          (t.coefficient : K) * s ^ (D - totalDegree t.monomial) *
            t.monomial.eval (fun i => s * vals i) + acc) 0
  | [], _ => by
      change s ^ D * 0 = 0
      ring0
  | t :: rest, hdeg => by
      have htLe : totalDegree t.monomial ≤ D := hdeg t (List.mem_cons_self ..)
      have hrest := pow_mul_termsEvalCast s D vals rest (fun u hu => hdeg u (List.mem_cons_of_mem t hu))
      change s ^ D * ((t.coefficient : K) * t.monomial.eval vals + termsEvalCast vals rest) =
        (t.coefficient : K) * s ^ (D - totalDegree t.monomial) *
          t.monomial.eval (fun i => s * vals i) + _
      have hsplit : s ^ D = s ^ (D - totalDegree t.monomial) * s ^ totalDegree t.monomial := by
        rw [← pow_add, Nat.sub_add_cancel htLe]
      calc s ^ D * ((t.coefficient : K) * t.monomial.eval vals + termsEvalCast vals rest)
          = (t.coefficient : K) * (s ^ D * t.monomial.eval vals) + s ^ D * termsEvalCast vals rest := by ring0
        _ = (t.coefficient : K) * (s ^ (D - totalDegree t.monomial) *
              (s ^ totalDegree t.monomial * t.monomial.eval vals)) + s ^ D * termsEvalCast vals rest := by
            rw [hsplit]; ring0
        _ = (t.coefficient : K) * s ^ (D - totalDegree t.monomial) *
              t.monomial.eval (fun i => s * vals i) + _ := by
            rw [pow_mul_monomial_eval s t.monomial vals, hrest]; ring0

/-- **Exact integer Vieta evaluation theorem:** in any commutative ring `K`, if `β : Fin m → K`
satisfies the scaled Vieta relations for `Q`, then `(coeff Q m)^D · S(β) = vietaSymInt Q m D S`. -/
public theorem evalCast_vietaSymInt {K : Type} [CommRing K] (Q : List Int) (m D : Nat)
    (S : Sparse Int m) (hsym : IsSymmetric S) (hD : maxTotalDegree S ≤ D) (β : Fin m → K)
    (hvieta : ∀ k : Fin m, (coeff Q m : K) * evalCast (elemSym m (k.val + 1)) β = (vietaSign Q m k : K)) :
    (coeff Q m : K) ^ D * evalCast S β = (vietaSymInt Q m D S : K) := by
  let G := symmetricToElem S
  have hGdeg : ∀ t ∈ G.terms, totalDegree t.monomial ≤ D := fun t ht =>
    Nat.le_trans (symmetricToElem_totalDegree_le S hsym t ht) hD
  rw [← symmetricToElem_evalCast S hsym β]
  change (coeff Q m : K) ^ D * termsEvalCast (fun k => evalCast (elemSym m (k.val + 1)) β) G.terms =
    (termsVietaInt (coeff Q m) (vietaSign Q m) D G.terms : K)
  rw [pow_mul_termsEvalCast (coeff Q m : K) D _ G.terms hGdeg]
  have haux : ∀ terms : List (Term Int m),
      terms.foldr (fun t acc =>
        (t.coefficient : K) * (coeff Q m : K) ^ (D - totalDegree t.monomial) *
          t.monomial.eval (fun k => (coeff Q m : K) * evalCast (elemSym m (k.val + 1)) β) + acc) 0 =
        (termsVietaInt (coeff Q m) (vietaSign Q m) D terms : K) := by
    intro terms
    induction terms with
    | nil => exact IntCast.cast_zero.symm
    | cons t rest ih =>
        change (t.coefficient : K) * (coeff Q m : K) ^ (D - totalDegree t.monomial) *
            t.monomial.eval (fun k => (coeff Q m : K) * evalCast (elemSym m (k.val + 1)) β) + _ =
          ((t.coefficient * Int.pow (coeff Q m) (D - totalDegree t.monomial) *
              t.monomial.eval (vietaSign Q m) +
            termsVietaInt (coeff Q m) (vietaSign Q m) D rest : Int) : K)
        rw [IntCast.add, IntCast.intCast_mul, IntCast.intCast_mul, intCast_pow, intCast_monomial_eval,
          Monomial.eval_congr t.monomial _ (fun k => (vietaSign Q m k : K)) hvieta, ih]
  exact haux G.terms

/-! ## Vieta product expansion `∏ (x - β_i) = ∑ (-1)^k e_k(β) x^{m - k}` -/

private theorem signedTerm_succ {K : Type} [CommRing K] (k : Nat) (v : K) :
    signedTerm (k + 1) v = -(signedTerm k v) := by
  unfold signedTerm
  cases Nat.decEq (k % 2) 0 with
  | isTrue h0 =>
      have h1 : ¬ ((k + 1) % 2 = 0) := by omega0
      rw [ite_eq_right h1, ite_eq_left h0]
  | isFalse h0 =>
      have h1 : (k + 1) % 2 = 0 := by omega0
      rw [ite_eq_left h1, ite_eq_right h0]
      ring0

private theorem finSum_add {K : Type} [CommRing K] :
    ∀ {n : Nat} (f g : Fin n → K), finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => by change (0 : K) = 0 + 0; ring0
  | _ + 1, f, g => by
      change (f 0 + g 0) + finSum (fun j => f j.succ + g j.succ) =
        (f 0 + finSum (fun j => f j.succ)) + (g 0 + finSum (fun j => g j.succ))
      rw [finSum_add (fun j => f j.succ) (fun j => g j.succ)]
      ring0

private theorem finSum_mul_left {K : Type} [CommRing K] (c : K) :
    ∀ {n : Nat} (f : Fin n → K), c * finSum f = finSum (fun i => c * f i)
  | 0, _ => by change c * 0 = 0; ring0
  | _ + 1, f => by
      change c * (f 0 + finSum (fun j => f j.succ)) = c * f 0 + finSum (fun j => c * f j.succ)
      rw [← finSum_mul_left c (fun j => f j.succ)]
      ring0

private theorem finSum_congr {K : Type} [CommRing K] :
    ∀ {n : Nat} {f g : Fin n → K}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f 0 + finSum (fun j => f j.succ) = g 0 + finSum (fun j => g j.succ)
      rw [h 0, finSum_congr (fun j => h j.succ)]

private theorem finSum_split_last {K : Type} [CommRing K] :
    ∀ {n : Nat} (f : Fin (n + 1) → K),
      finSum f = finSum (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩
  | 0, f => by
      change f 0 + 0 = 0 + f 0
      ring0
  | n + 1, f => by
      change f 0 + finSum (fun j : Fin (n + 1) => f j.succ) =
        (f 0 + finSum (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩)) +
          f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      rw [finSum_split_last (fun j : Fin (n + 1) => f j.succ)]
      have h1 : finSum (fun j : Fin n => f (Fin.succ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
          finSum (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩) :=
        finSum_congr (fun _ => rfl)
      have h2 : f (Fin.succ ⟨n, Nat.lt_succ_self n⟩) = f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
      rw [h1, h2]
      ring0

private theorem elemSym_gt_zero : ∀ (m k : Nat), m < k → elemSym m k = Sparse.zero
  | 0, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | m + 1, k + 1, h => by
      apply Sparse.ext
      intro mon
      rw [coefficient_elemSym]
      change (if isZeroOne mon && decide (totalDegree mon = k + 1) then (1 : Int) else 0) = 0
      cases hzo : isZeroOne mon with
      | false => rfl
      | true =>
          have hle : totalDegree mon ≤ m + 1 := by
            have haux : ∀ {n : Nat} (u : Monomial n), isZeroOne u = true → totalDegree u ≤ n := by
              intro n u
              induction u with
              | nil => intro _; exact Nat.le_refl 0
              | cons a tail ih =>
                  intro h1
                  have ha : a ≤ 1 := (isZeroOne_iff (.cons a tail)).mp h1 0
                  have ht : isZeroOne tail = true :=
                    (isZeroOne_iff tail).mpr (fun j => (isZeroOne_iff (.cons a tail)).mp h1 j.succ)
                  change a + totalDegree tail ≤ _ + 1
                  have iht := ih ht
                  omega0
            exact haux mon hzo
          have hne : totalDegree mon ≠ k + 1 := by omega0
          rw [decide_eq_false hne]
          rfl

private theorem evalCast_elemSym_zero {K : Type} [CommRing K] {m : Nat} (β : Fin m → K) :
    evalCast (elemSym m 0) β = 1 := by
  cases m with
  | zero => exact (evalCast_constant 1 β).trans intCast_one
  | succ _ => exact (evalCast_constant 1 β).trans intCast_one

/-- **Exact Vieta expansion:** `∏_{i=0}^{m-1} (x - β_i) = ∑_{k=0}^{m} (-1)^k e_k(β) x^{m - k}`. -/
public theorem finProd_sub_eq_elemSym {K : Type} [CommRing K] :
    ∀ {m : Nat} (β : Fin m → K) (x : K),
      finProd (fun i : Fin m => x - β i) =
        finSum (fun k : Fin (m + 1) => signedTerm k.val (evalCast (elemSym m k.val) β * x ^ (m - k.val)))
  | 0, β, x => by
      change (1 : K) = signedTerm 0 (evalCast (Sparse.constant 1) β * x ^ 0) + 0
      unfold signedTerm
      rw [evalCast_constant, intCast_one, pow_zero, ite_eq_left rfl]
      ring0
  | m + 1, β, x => by
      let β' : Fin m → K := fun j => β j.succ
      change (x - β 0) * finProd (fun j : Fin m => x - β' j) = _
      rw [finProd_sub_eq_elemSym β' x]
      have hdist : (x - β 0) * finSum (fun k : Fin (m + 1) =>
            signedTerm k.val (evalCast (elemSym m k.val) β' * x ^ (m - k.val))) =
          finSum (fun k : Fin (m + 1) =>
            signedTerm k.val (evalCast (elemSym m k.val) β' * x ^ (m + 1 - k.val))) +
          finSum (fun k : Fin (m + 1) =>
            signedTerm (k.val + 1) (β 0 * evalCast (elemSym m k.val) β' * x ^ (m - k.val))) := by
        have h1 : (x - β 0) * finSum (fun k : Fin (m + 1) =>
              signedTerm k.val (evalCast (elemSym m k.val) β' * x ^ (m - k.val))) =
            x * finSum (fun k : Fin (m + 1) =>
              signedTerm k.val (evalCast (elemSym m k.val) β' * x ^ (m - k.val))) +
            (-(β 0)) * finSum (fun k : Fin (m + 1) =>
              signedTerm k.val (evalCast (elemSym m k.val) β' * x ^ (m - k.val))) := by ring0
        rw [h1, finSum_mul_left x, finSum_mul_left (-(β 0))]
        congr 1
        · apply finSum_congr
          intro k
          have hsub : m + 1 - k.val = (m - k.val) + 1 := by omega0
          rw [hsub, pow_succ]
          unfold signedTerm
          cases Nat.decEq (k.val % 2) 0 with
          | isTrue h0 => rw [ite_eq_left h0, ite_eq_left h0]; ring0
          | isFalse h0 => rw [ite_eq_right h0, ite_eq_right h0]; ring0
        · apply finSum_congr
          intro k
          rw [signedTerm_succ]
          unfold signedTerm
          cases Nat.decEq (k.val % 2) 0 with
          | isTrue h0 => rw [ite_eq_left h0, ite_eq_left h0]; ring0
          | isFalse h0 => rw [ite_eq_right h0, ite_eq_right h0]; ring0
      rw [hdist]
      -- Split first sum at `0` (`k = 0` vs `k = j + 1`) and second sum at `m` (`k = j` vs `k = m`)!
      change (signedTerm 0 (evalCast (elemSym m 0) β' * x ^ (m + 1 - 0)) +
          finSum (fun j : Fin m =>
            signedTerm (j.val + 1) (evalCast (elemSym m (j.val + 1)) β' * x ^ (m + 1 - (j.val + 1))))) +
        finSum (fun k : Fin (m + 1) =>
          signedTerm (k.val + 1) (β 0 * evalCast (elemSym m k.val) β' * x ^ (m - k.val))) = _
      rw [finSum_split_last (fun k : Fin (m + 1) =>
        signedTerm (k.val + 1) (β 0 * evalCast (elemSym m k.val) β' * x ^ (m - k.val)))]
      -- On the RHS, split off `k = 0` and `k = m + 1`!
      conv_rhs =>
        change signedTerm 0 (evalCast (elemSym (m + 1) 0) β * x ^ (m + 1 - 0)) +
          finSum (fun j : Fin (m + 1) =>
            signedTerm (j.val + 1) (evalCast (elemSym (m + 1) (j.val + 1)) β * x ^ (m + 1 - (j.val + 1))))
        rw [finSum_split_last (fun j : Fin (m + 1) =>
          signedTerm (j.val + 1) (evalCast (elemSym (m + 1) (j.val + 1)) β * x ^ (m + 1 - (j.val + 1))))]
      have h0 : evalCast (elemSym m 0) β' = evalCast (elemSym (m + 1) 0) β := by
        rw [evalCast_elemSym_zero, evalCast_elemSym_zero]
      have hmid :
          finSum (fun j : Fin m =>
            signedTerm (j.val + 1) (evalCast (elemSym m (j.val + 1)) β' * x ^ (m + 1 - (j.val + 1)))) +
          finSum (fun j : Fin m =>
            signedTerm (j.val + 1) (β 0 * evalCast (elemSym m j.val) β' * x ^ (m - j.val))) =
          finSum (fun j : Fin m =>
            signedTerm (j.val + 1) (evalCast (elemSym (m + 1) (j.val + 1)) β * x ^ (m + 1 - (j.val + 1)))) := by
        rw [← finSum_add]
        apply finSum_congr
        intro j
        have hrec : evalCast (elemSym (m + 1) (j.val + 1)) β =
            evalCast (elemSym m (j.val + 1)) β' + β 0 * evalCast (elemSym m j.val) β' := by
          change evalCast (Sparse.add (liftTail (elemSym m (j.val + 1)))
              (Sparse.mul (Sparse.atom 0) (liftTail (elemSym m j.val)))) β = _
          rw [evalCast_add, evalCast_liftTail, evalCast_mul, evalCast_atom, evalCast_liftTail]
        have hsub : m + 1 - (j.val + 1) = m - j.val := Nat.succ_sub_succ m j.val
        rw [hrec, hsub]
        unfold signedTerm
        cases Nat.decEq ((j.val + 1) % 2) 0 with
        | isTrue he => rw [ite_eq_left he, ite_eq_left he, ite_eq_left he]; ring0
        | isFalse ho => rw [ite_eq_right ho, ite_eq_right ho, ite_eq_right ho]; ring0
      have hlast :
          signedTerm (m + 1) (β 0 * evalCast (elemSym m m) β' * x ^ (m - m)) =
          signedTerm (m + 1) (evalCast (elemSym (m + 1) (m + 1)) β * x ^ (m + 1 - (m + 1))) := by
        have hrec : evalCast (elemSym (m + 1) (m + 1)) β = β 0 * evalCast (elemSym m m) β' := by
          change evalCast (Sparse.add (liftTail (elemSym m (m + 1)))
              (Sparse.mul (Sparse.atom 0) (liftTail (elemSym m m)))) β = _
          rw [evalCast_add, evalCast_liftTail, elemSym_gt_zero m (m + 1) (Nat.lt_succ_self m),
            evalCast_zero, evalCast_mul, evalCast_atom, evalCast_liftTail]
          ring0
        rw [hrec, Nat.sub_self, Nat.sub_self]
      rw [h0, ← hmid, ← hlast]
      ring0

/-- Helper expressing `eval Q x` as a finite sum over `Fin (m + 1)` when `Q.length ≤ m + 1`. -/
public theorem eval_eq_finSum_desc {K : Type} [CommRing K] (Q : List Int) (m : Nat)
    (hlen : Q.length ≤ m + 1) (x : K) :
    eval Q x = finSum (fun k : Fin (m + 1) => (coeff Q (m - k.val) : K) * x ^ (m - k.val)) := by
  have haux : ∀ (n : Nat) (P : List Int), P.length ≤ n →
      eval P x = finSum (fun j : Fin n => (coeff P j.val : K) * x ^ j.val) := by
    intro n
    induction n with
    | zero =>
        intro P hP
        cases P with
        | nil => rfl
        | cons _ _ => exact False.elim (by change _ + 1 ≤ 0 at hP; omega0)
    | succ n ih =>
        intro P hP
        cases P with
        | nil =>
            have h0 : finSum (fun j : Fin (n + 1) => (coeff [] j.val : K) * x ^ j.val) = 0 := by
              have hzero : ∀ {r : Nat}, finSum (fun _ : Fin r => (0 : K)) = 0 := by
                intro r
                induction r with
                | zero => rfl
                | succ r ihr => change (0 : K) + finSum (fun _ : Fin r => 0) = 0; rw [ihr]; ring0
              rw [finSum_congr (fun j => by change ((0 : Int) : K) * x ^ j.val = 0; rw [IntCast.cast_zero]; ring0)]
              exact hzero
            exact h0.symm
        | cons a rest =>
            change (a : K) + x * eval rest x =
              (a : K) * x ^ 0 + finSum (fun j : Fin n => (coeff rest j.val : K) * x ^ (j.val + 1))
            have hrestLen : rest.length ≤ n := by change rest.length + 1 ≤ n + 1 at hP; omega0
            rw [ih rest hrestLen, finSum_mul_left x, pow_zero]
            have htail : finSum (fun j : Fin n => x * ((coeff rest j.val : K) * x ^ j.val)) =
                finSum (fun j : Fin n => (coeff rest j.val : K) * x ^ (j.val + 1)) := by
              apply finSum_congr
              intro j
              rw [pow_succ]
              ring0
            rw [htail]
            ring0
  have hrev : ∀ {n : Nat} (f : Fin (n + 1) → K),
      finSum f = finSum (fun k : Fin (n + 1) => f ⟨n - k.val, by omega0⟩) := by
    intro n
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
        intro f
        rw [finSum_split_last f, ih (fun j : Fin (n + 1) => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
        change finSum (fun k : Fin (n + 1) => f ⟨n - k.val, by omega0⟩) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
          f ⟨n + 1 - 0, by omega0⟩ +
            finSum (fun k : Fin (n + 1) => f ⟨n + 1 - (k.val + 1), by omega0⟩)
        have htail : finSum (fun k : Fin (n + 1) => f ⟨n - k.val, by omega0⟩) =
            finSum (fun k : Fin (n + 1) => f ⟨n + 1 - (k.val + 1), by omega0⟩) := by
          apply finSum_congr
          intro k
          exact congrArg f (Fin.ext (Nat.succ_sub_succ n k.val).symm)
        have hhead : f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = f ⟨n + 1 - 0, by omega0⟩ :=
          congrArg f (Fin.ext (Nat.sub_zero (n + 1)).symm)
        rw [htail, hhead]
        ring0
  rw [haux (m + 1) Q hlen, hrev (fun j : Fin (m + 1) => (coeff Q j.val : K) * x ^ j.val)]

/-- Exact polynomial factorization from the scaled Vieta relations in any commutative ring `K`. -/
public theorem eval_eq_lead_mul_finProd_of_vieta {K : Type} [CommRing K] (Q : List Int) (m : Nat)
    (hlen : Q.length ≤ m + 1) (β : Fin m → K)
    (hvieta : ∀ k : Fin m, (coeff Q m : K) * evalCast (elemSym m (k.val + 1)) β = (vietaSign Q m k : K))
    (x : K) :
    eval Q x = (coeff Q m : K) * finProd (fun i : Fin m => x - β i) := by
  rw [eval_eq_finSum_desc Q m hlen x, finProd_sub_eq_elemSym β x, finSum_mul_left]
  apply finSum_congr
  intro k
  refine Fin.cases ?_ ?_ k
  · change (coeff Q (m - 0) : K) * x ^ (m - 0) =
      (coeff Q m : K) * signedTerm 0 (evalCast (elemSym m 0) β * x ^ (m - 0))
    rw [Nat.sub_zero]
    have he0 : evalCast (elemSym m 0) β = 1 := evalCast_elemSym_zero β
    unfold signedTerm
    rw [he0, ite_eq_left rfl]
    ring0
  · intro j
    change (coeff Q (m - (j.val + 1)) : K) * x ^ (m - (j.val + 1)) =
      (coeff Q m : K) * signedTerm (j.val + 1) (evalCast (elemSym m (j.val + 1)) β * x ^ (m - (j.val + 1)))
    have hv := hvieta j
    unfold vietaSign at hv
    unfold signedTerm
    cases Nat.decEq ((j.val + 1) % 2) 0 with
    | isTrue he =>
        rw [ite_eq_left he] at hv
        rw [ite_eq_left he]
        calc (coeff Q (m - (j.val + 1)) : K) * x ^ (m - (j.val + 1))
            = ((coeff Q m : K) * evalCast (elemSym m (j.val + 1)) β) * x ^ (m - (j.val + 1)) := by rw [hv]
          _ = (coeff Q m : K) * (evalCast (elemSym m (j.val + 1)) β * x ^ (m - (j.val + 1))) := by ring0
    | isFalse ho =>
        rw [ite_eq_right ho] at hv
        rw [ite_eq_right ho]
        rw [intCast_neg_val] at hv
        have hpos : (coeff Q (m - (j.val + 1)) : K) = -((coeff Q m : K) * evalCast (elemSym m (j.val + 1)) β) := by
          rw [hv]; ring0
        rw [hpos]
        ring0

/-! ## Quantitative continuity of `evalCast` and approximate Vieta in `Canonical` -/

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  Fraction.Cast.Order.natCast_le_direct h

private theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct hn

private theorem normSq_intCast (c : Int) : normSq (c : Canonical) = ((c.natAbs : Nat) : Rational) ^ 2 := by
  cases c with
  | ofNat n =>
      have h : ((Int.ofNat n : Int) : Canonical) = realPoint (n : Rational) := by
        induction n with
        | zero => rfl
        | succ k ih =>
            change ((Int.ofNat k + 1 : Int) : Canonical) = realPoint ((k + 1 : Nat) : Rational)
            rw [IntCast.add, ih]
            apply Basic.Canonical.ext
            · change (k : Rational) + 1 = (k : Rational) + 1; rfl
            · change (0 : Rational) + 0 = 0; decide +kernel
      rw [h, RationalEmbedding.normSq_realPoint]
      rfl
  | negSucc n =>
      have h : ((Int.negSucc n : Int) : Canonical) = realPoint (-((n + 1 : Nat) : Rational)) := by
        rw [IntCast.cast_negSucc]
        have hpos : (((n + 1 : Nat) : Canonical)) = realPoint ((n + 1 : Nat) : Rational) := by
          induction (n + 1) with
          | zero => rfl
          | succ k ih =>
              change ((k : Canonical) + 1) = realPoint ((k + 1 : Nat) : Rational)
              rw [ih]
              apply Basic.Canonical.ext
              · change (k : Rational) + 1 = (k : Rational) + 1; rfl
              · change (0 : Rational) + 0 = 0; decide +kernel
        rw [hpos]
        apply Basic.Canonical.ext
        · rfl
        · change -(0 : Rational) = 0; decide +kernel
      rw [h, RationalEmbedding.normSq_realPoint]
      change (-((n + 1 : Nat) : Rational)) ^ 2 = ((n + 1 : Nat) : Rational) ^ 2
      ring0

private theorem normSq_pow_le {z : Canonical} {R : Rational} (hR : 0 ≤ R) (hz : normSq z ≤ R ^ 2) :
    ∀ n : Nat, normSq (z ^ n) ≤ (R ^ n) ^ 2
  | 0 => by
      rw [pow_zero, pow_zero, Norm.Basic.normSq_one]
      decide +kernel
  | n + 1 => by
      rw [pow_succ, pow_succ, Norm.Basic.normSq_mul]
      have hmul := Arithmetic.mul_le_mul_direct (normSq_pow_le hR hz n) hz
        (Norm.Basic.normSq_nonneg z) (Arithmetic.sq_nonneg_direct (R ^ n))
      have hrhs : (R ^ n) ^ 2 * R ^ 2 = (R ^ n * R) ^ 2 := by
        generalize R ^ n = Rn
        ring0
      rw [hrhs] at hmul
      exact hmul

private theorem rat_le_add_one (x : Rational) : x ≤ x + 1 := by
  have h := Arithmetic.add_le_add_direct (Basic.le_refl x) (by decide +kernel : (0 : Rational) ≤ 1)
  have h0 : x + 0 = x := by ring0
  rw [h0] at h
  exact h

private theorem rat_one_le_add_nonneg {x : Rational} (hx : 0 ≤ x) : (1 : Rational) ≤ x + 1 := by
  have h := Arithmetic.add_le_add_direct hx (Basic.le_refl (1 : Rational))
  have h0 : (0 : Rational) + 1 = 1 := by ring0
  rw [h0] at h
  exact h

private theorem normSq_le_add_one_sq (z : Canonical) : normSq z ≤ (normSq z + 1) ^ 2 := by
  have h1 : normSq z ≤ normSq z + 1 := rat_le_add_one (normSq z)
  have h1le : (1 : Rational) ≤ normSq z + 1 := rat_one_le_add_nonneg (Norm.Basic.normSq_nonneg z)
  have hpos : (0 : Rational) < normSq z + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Norm.Basic.normSq_nonneg z) (by decide +kernel)
  have hsq : normSq z + 1 ≤ (normSq z + 1) ^ 2 := by
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct h1le hpos.le
    calc normSq z + 1 = (normSq z + 1) * 1 := by ring0
      _ ≤ (normSq z + 1) * (normSq z + 1) := h
      _ = (normSq z + 1) ^ 2 := by ring0
  exact h1.trans hsq

private theorem pos_ne_zero {x : Rational} (hx : 0 < x) : x ≠ 0 :=
  fun h => hx.2 (by rw [h])

private theorem min_pos_rat {a b : Rational} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : Rational, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  cases Basic.le_total a b with
  | inl h => exact ⟨a, ha, Basic.le_refl a, h⟩
  | inr h => exact ⟨b, hb, h, Basic.le_refl b⟩

private theorem rat_div_two_mul_sq (δ B : Rational) (hB : B ≠ 0) :
    B ^ 2 * (δ / (2 * B)) ^ 2 = (δ / 2) ^ 2 := by
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.inv_mul_direct]
  have hcancel : B * B⁻¹ = 1 := Fraction.Field.mul_inv_cancel B hB
  calc B ^ 2 * (δ * (2⁻¹ * B⁻¹)) ^ 2
      = (δ * 2⁻¹) ^ 2 * (B * B⁻¹) ^ 2 := by ring0
    _ = (δ * 2⁻¹) ^ 2 * 1 ^ 2 := by rw [hcancel]
    _ = (δ * 2⁻¹) ^ 2 := by ring0

private theorem rat_div_two_mul_sq_left (δ B : Rational) (hB : B ≠ 0) :
    (δ / (2 * B)) ^ 2 * B ^ 2 = (δ / 2) ^ 2 := by
  rw [Fraction.Field.mul_comm]
  exact rat_div_two_mul_sq δ B hB

private theorem exists_pow_close (v : Canonical) (e : Nat) {δ : Rational} (hδ : 0 < δ) :
    ∃ ε : Rational, 0 < ε ∧ ∀ u : Canonical,
      normSq (u - v) ≤ ε ^ 2 → normSq (u ^ e - v ^ e) ≤ δ ^ 2 := by
  induction e generalizing δ with
  | zero =>
      refine ⟨1, by decide +kernel, fun u _ => ?_⟩
      rw [pow_zero, pow_zero]
      have h0 : (1 : Canonical) - 1 = 0 := by ring0
      rw [h0, Norm.Basic.normSq_zero]
      exact Arithmetic.sq_nonneg_direct δ
  | succ e ih =>
      -- `u^(e+1) - v^(e+1) = (u^e - v^e) * u + v^e * (u - v)`
      let Bv : Rational := normSq v + 1
      have hBvPos : 0 < Bv :=
        Arithmetic.add_pos_of_nonneg_of_pos_direct (Norm.Basic.normSq_nonneg v) (by decide +kernel)
      have hvLe : normSq v ≤ Bv ^ 2 := normSq_le_add_one_sq v
      let Bu : Rational := Bv + 1
      have hBuPos : 0 < Bu := Arithmetic.add_pos_of_pos_of_nonneg_direct hBvPos (by decide +kernel)
      let δ1 : Rational := δ / (2 * Bu)
      have hδ1Pos : 0 < δ1 := Field.div_pos_direct hδ (Arithmetic.mul_pos_direct (by decide +kernel) hBuPos)
      obtain ⟨ε1, hε1Pos, hε1⟩ := ih hδ1Pos
      let Bve : Rational := Bv ^ e + 1
      have hBvePos : 0 < Bve :=
        Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.pow_nonneg_direct hBvPos.le e) (by decide +kernel)
      let δ2 : Rational := δ / (2 * Bve)
      have hδ2Pos : 0 < δ2 := Field.div_pos_direct hδ (Arithmetic.mul_pos_direct (by decide +kernel) hBvePos)
      obtain ⟨εa, hεaPos, hεaLeε1, hεaLe1⟩ := min_pos_rat hε1Pos (by decide +kernel : (0 : Rational) < 1)
      obtain ⟨ε, hεPos, hεLeA, hεLeδ2⟩ := min_pos_rat hεaPos hδ2Pos
      refine ⟨ε, hεPos, fun u hu => ?_⟩
      have hu1 : normSq (u - v) ≤ 1 ^ 2 :=
        hu.trans (Arithmetic.pow_le_pow_direct hεPos.le (hεLeA.trans hεaLe1) 2)
      have huε1 : normSq (u - v) ≤ ε1 ^ 2 :=
        hu.trans (Arithmetic.pow_le_pow_direct hεPos.le (hεLeA.trans hεaLeε1) 2)
      have huδ2 : normSq (u - v) ≤ δ2 ^ 2 :=
        hu.trans (Arithmetic.pow_le_pow_direct hεPos.le hεLeδ2 2)
      have huBound : normSq u ≤ Bu ^ 2 := by
        have hsp : u = v + (u - v) := by ring0
        rw [hsp]
        exact normSq_add_le_sq_nonneg hBvPos.le (by decide +kernel) hvLe hu1
      have hveBound : normSq (v ^ e) ≤ Bve ^ 2 :=
        (normSq_pow_le hBvPos.le hvLe e).trans
          (Arithmetic.pow_le_pow_direct (Arithmetic.pow_nonneg_direct hBvPos.le e) (rat_le_add_one (Bv ^ e)) 2)
      have hdiff : u ^ (e + 1) - v ^ (e + 1) = (u ^ e - v ^ e) * u + v ^ e * (u - v) := by
        rw [pow_succ, pow_succ]
        generalize u ^ e = ue
        generalize v ^ e = ve
        ring0
      rw [hdiff]
      have ht1 : normSq ((u ^ e - v ^ e) * u) ≤ (δ / 2) ^ 2 := by
        rw [Norm.Basic.normSq_mul]
        have hmul := Arithmetic.mul_le_mul_direct (hε1 u huε1) huBound
          (Norm.Basic.normSq_nonneg u) (Arithmetic.sq_nonneg_direct δ1)
        rw [rat_div_two_mul_sq_left δ Bu (pos_ne_zero hBuPos)] at hmul
        exact hmul
      have ht2 : normSq (v ^ e * (u - v)) ≤ (δ / 2) ^ 2 := by
        rw [Norm.Basic.normSq_mul]
        have hmul := Arithmetic.mul_le_mul_direct hveBound huδ2
          (Norm.Basic.normSq_nonneg (u - v)) (Arithmetic.sq_nonneg_direct Bve)
        rw [rat_div_two_mul_sq δ Bve (pos_ne_zero hBvePos)] at hmul
        exact hmul
      have hcomb := normSq_add_le_sq_nonneg
        (Field.div_pos_direct hδ (by decide +kernel)).le
        (Field.div_pos_direct hδ (by decide +kernel)).le ht1 ht2
      have hhalf : δ / 2 + δ / 2 = δ := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide +kernel
        calc δ * 2⁻¹ + δ * 2⁻¹ = δ * (2⁻¹ + 2⁻¹) := by ring0
          _ = δ * 1 := by rw [h2]
          _ = δ := by ring0
      rw [hhalf] at hcomb
      exact hcomb

private theorem exists_monomial_eval_close :
    ∀ {m : Nat} (mon : Monomial m) (v : Fin m → Canonical) {δ : Rational}, 0 < δ →
      ∃ ε : Rational, 0 < ε ∧ ∀ u : Fin m → Canonical,
        (∀ i : Fin m, normSq (u i - v i) ≤ ε ^ 2) →
        normSq (mon.eval u - mon.eval v) ≤ δ ^ 2
  | 0, .nil, _, δ, _ => by
      refine ⟨1, by decide +kernel, fun _ _ => ?_⟩
      change normSq ((1 : Canonical) - 1) ≤ δ ^ 2
      have h0 : (1 : Canonical) - 1 = 0 := by ring0
      rw [h0, Norm.Basic.normSq_zero]
      exact Arithmetic.sq_nonneg_direct δ
  | m' + 1, .cons e tail, v, δ, hδ => by
      let vt : Canonical := tail.eval (fun j => v j.succ)
      let Bvt : Rational := normSq vt + 1
      have hBvtPos : 0 < Bvt :=
        Arithmetic.add_pos_of_nonneg_of_pos_direct (Norm.Basic.normSq_nonneg vt) (by decide +kernel)
      have hvtLe : normSq vt ≤ Bvt ^ 2 := normSq_le_add_one_sq vt
      let Bv0e : Rational := normSq (v 0 ^ e) + 1
      have hBv0ePos : 0 < Bv0e :=
        Arithmetic.add_pos_of_nonneg_of_pos_direct (Norm.Basic.normSq_nonneg _) (by decide +kernel)
      have hv0eLe : normSq (v 0 ^ e) ≤ Bv0e ^ 2 := normSq_le_add_one_sq (v 0 ^ e)
      let Bu0e : Rational := Bv0e + 1
      have hBu0ePos : 0 < Bu0e := Arithmetic.add_pos_of_pos_of_nonneg_direct hBv0ePos (by decide +kernel)
      obtain ⟨ε1, hε1Pos, hε1⟩ := exists_pow_close (v 0) e (by decide +kernel : (0 : Rational) < 1)
      let δ1 : Rational := δ / (2 * Bvt)
      have hδ1Pos : 0 < δ1 := Field.div_pos_direct hδ (Arithmetic.mul_pos_direct (by decide +kernel) hBvtPos)
      obtain ⟨ε2, hε2Pos, hε2⟩ := exists_pow_close (v 0) e hδ1Pos
      let δ2 : Rational := δ / (2 * Bu0e)
      have hδ2Pos : 0 < δ2 := Field.div_pos_direct hδ (Arithmetic.mul_pos_direct (by decide +kernel) hBu0ePos)
      obtain ⟨ε3, hε3Pos, hε3⟩ := exists_monomial_eval_close tail (fun j => v j.succ) hδ2Pos
      obtain ⟨ε12, hε12Pos, hε12a, hε12b⟩ := min_pos_rat hε1Pos hε2Pos
      obtain ⟨ε, hεPos, hεa, hεb⟩ := min_pos_rat hε12Pos hε3Pos
      refine ⟨ε, hεPos, fun u hu => ?_⟩
      have hu1 : normSq (u 0 - v 0) ≤ ε1 ^ 2 :=
        (hu 0).trans (Arithmetic.pow_le_pow_direct hεPos.le (hεa.trans hε12a) 2)
      have hu2 : normSq (u 0 - v 0) ≤ ε2 ^ 2 :=
        (hu 0).trans (Arithmetic.pow_le_pow_direct hεPos.le (hεa.trans hε12b) 2)
      have hu3 : ∀ j : Fin m', normSq (u j.succ - v j.succ) ≤ ε3 ^ 2 := fun j =>
        (hu j.succ).trans (Arithmetic.pow_le_pow_direct hεPos.le hεb 2)
      have hu0eBound : normSq (u 0 ^ e) ≤ Bu0e ^ 2 := by
        have hsp : u 0 ^ e = v 0 ^ e + (u 0 ^ e - v 0 ^ e) := by
          generalize u 0 ^ e = a
          generalize v 0 ^ e = b
          ring0
        rw [hsp]
        exact normSq_add_le_sq_nonneg hBv0ePos.le (by decide +kernel) hv0eLe (hε1 (u 0) hu1)
      change normSq (u 0 ^ e * tail.eval (fun j => u j.succ) - v 0 ^ e * vt) ≤ δ ^ 2
      have hsp : u 0 ^ e * tail.eval (fun j => u j.succ) - v 0 ^ e * vt =
          u 0 ^ e * (tail.eval (fun j => u j.succ) - vt) + (u 0 ^ e - v 0 ^ e) * vt := by
        generalize u 0 ^ e = a
        generalize v 0 ^ e = b
        ring0
      rw [hsp]
      have ht1 : normSq (u 0 ^ e * (tail.eval (fun j => u j.succ) - vt)) ≤ (δ / 2) ^ 2 := by
        rw [Norm.Basic.normSq_mul]
        have hmul := Arithmetic.mul_le_mul_direct hu0eBound (hε3 (fun j => u j.succ) hu3)
          (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct Bu0e)
        rw [rat_div_two_mul_sq δ Bu0e (pos_ne_zero hBu0ePos)] at hmul
        exact hmul
      have ht2 : normSq ((u 0 ^ e - v 0 ^ e) * vt) ≤ (δ / 2) ^ 2 := by
        rw [Norm.Basic.normSq_mul]
        have hmul := Arithmetic.mul_le_mul_direct (hε2 (u 0) hu2) hvtLe
          (Norm.Basic.normSq_nonneg vt) (Arithmetic.sq_nonneg_direct δ1)
        rw [rat_div_two_mul_sq_left δ Bvt (pos_ne_zero hBvtPos)] at hmul
        exact hmul
      have hcomb := normSq_add_le_sq_nonneg
        (Field.div_pos_direct hδ (by decide +kernel)).le
        (Field.div_pos_direct hδ (by decide +kernel)).le ht1 ht2
      have hhalf : δ / 2 + δ / 2 = δ := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide +kernel
        calc δ * 2⁻¹ + δ * 2⁻¹ = δ * (2⁻¹ + 2⁻¹) := by ring0
          _ = δ * 1 := by rw [h2]
          _ = δ := by ring0
      rw [hhalf] at hcomb
      exact hcomb

/-- Quantitative continuity of `evalCast` at any point `v : Fin m → Canonical`. -/
public theorem exists_evalCast_close {m : Nat} (p : Sparse Int m) (v : Fin m → Canonical)
    {δ : Rational} (hδ : 0 < δ) :
    ∃ ε : Rational, 0 < ε ∧ ∀ u : Fin m → Canonical,
      (∀ i : Fin m, normSq (u i - v i) ≤ ε ^ 2) →
      normSq (evalCast p u - evalCast p v) ≤ δ ^ 2 := by
  have haux : ∀ (terms : List (Term Int m)) {η : Rational}, 0 < η →
      ∃ ε : Rational, 0 < ε ∧ ∀ u : Fin m → Canonical,
        (∀ i : Fin m, normSq (u i - v i) ≤ ε ^ 2) →
        normSq (termsEvalCast u terms - termsEvalCast v terms) ≤ η ^ 2 := by
    intro terms
    induction terms with
    | nil =>
        intro η _
        refine ⟨1, by decide +kernel, fun _ _ => ?_⟩
        change normSq ((0 : Canonical) - 0) ≤ η ^ 2
        have h0 : (0 : Canonical) - 0 = 0 := by ring0
        rw [h0, Norm.Basic.normSq_zero]
        exact Arithmetic.sq_nonneg_direct η
    | cons t rest ih =>
        intro η hη
        let C : Rational := ((t.coefficient.natAbs + 1 : Nat) : Rational)
        have hCpos : 0 < C := natCast_pos (Nat.zero_lt_succ _)
        let η1 : Rational := η / (2 * C)
        have hη1Pos : 0 < η1 := Field.div_pos_direct hη (Arithmetic.mul_pos_direct (by decide +kernel) hCpos)
        let η2 : Rational := η / 2
        have hη2Pos : 0 < η2 := Field.div_pos_direct hη (by decide +kernel)
        obtain ⟨ε1, hε1Pos, hε1⟩ := exists_monomial_eval_close t.monomial v hη1Pos
        obtain ⟨ε2, hε2Pos, hε2⟩ := ih hη2Pos
        obtain ⟨ε, hεPos, hεa, hεb⟩ := min_pos_rat hε1Pos hε2Pos
        refine ⟨ε, hεPos, fun u hu => ?_⟩
        have hu1 : ∀ i, normSq (u i - v i) ≤ ε1 ^ 2 := fun i =>
          (hu i).trans (Arithmetic.pow_le_pow_direct hεPos.le hεa 2)
        have hu2 : ∀ i, normSq (u i - v i) ≤ ε2 ^ 2 := fun i =>
          (hu i).trans (Arithmetic.pow_le_pow_direct hεPos.le hεb 2)
        change normSq (((t.coefficient : Canonical) * t.monomial.eval u + termsEvalCast u rest) -
            ((t.coefficient : Canonical) * t.monomial.eval v + termsEvalCast v rest)) ≤ η ^ 2
        have hsp : ((t.coefficient : Canonical) * t.monomial.eval u + termsEvalCast u rest) -
              ((t.coefficient : Canonical) * t.monomial.eval v + termsEvalCast v rest) =
            (t.coefficient : Canonical) * (t.monomial.eval u - t.monomial.eval v) +
              (termsEvalCast u rest - termsEvalCast v rest) := by ring0
        rw [hsp]
        have ht1 : normSq ((t.coefficient : Canonical) * (t.monomial.eval u - t.monomial.eval v)) ≤ η2 ^ 2 := by
          rw [Norm.Basic.normSq_mul, normSq_intCast]
          have hcLe : ((t.coefficient.natAbs : Nat) : Rational) ^ 2 ≤ C ^ 2 :=
            Arithmetic.pow_le_pow_direct (natCast_le (Nat.zero_le _)) (natCast_le (Nat.le_succ _)) 2
          have hmul := Arithmetic.mul_le_mul_direct hcLe (hε1 u hu1)
            (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct C)
          have hEq : C ^ 2 * η1 ^ 2 = η2 ^ 2 := by
            dsimp only [η1, η2]
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.inv_mul_direct]
            have hcancel : C * C⁻¹ = 1 := Fraction.Field.mul_inv_cancel C (pos_ne_zero hCpos)
            calc C ^ 2 * (η * (2⁻¹ * C⁻¹)) ^ 2
                = (η * 2⁻¹) ^ 2 * (C * C⁻¹) ^ 2 := by ring0
              _ = (η * 2⁻¹) ^ 2 * 1 ^ 2 := by rw [hcancel]
              _ = (η * 2⁻¹) ^ 2 := by ring0
          rw [hEq] at hmul
          exact hmul
        have hcomb := normSq_add_le_sq_nonneg hη2Pos.le hη2Pos.le ht1 (hε2 u hu2)
        have hhalf : η2 + η2 = η := by
          dsimp only [η2]
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide +kernel
          calc η * 2⁻¹ + η * 2⁻¹ = η * (2⁻¹ + 2⁻¹) := by ring0
            _ = η * 1 := by rw [h2]
            _ = η := by ring0
        rw [hhalf] at hcomb
        exact hcomb
  exact haux p.terms hδ

/-- **Approximate Vieta theorem in `Canonical`:** for any symmetric integer polynomial `S`
of degree `≤ D` and any tolerance `δ > 0`, there exists `ε > 0` such that whenever `β : Fin m → Canonical`
satisfies the scaled Vieta relations for `Q` within `ε`, `(coeff Q m)^D · S(β)` is within `δ` of
the exact integer `vietaSymInt Q m D S`. -/
public theorem exists_approx_vieta_close (Q : List Int) (m D : Nat) (S : Sparse Int m)
    (hsym : IsSymmetric S) (hD : maxTotalDegree S ≤ D) {δ : Rational} (hδ : 0 < δ) :
    ∃ ε : Rational, 0 < ε ∧ ∀ β : Fin m → Canonical,
      (∀ k : Fin m,
        normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) β -
          (vietaSign Q m k : Canonical)) ≤ ε ^ 2) →
      normSq ((coeff Q m : Canonical) ^ D * evalCast S β - (vietaSymInt Q m D S : Canonical)) ≤ δ ^ 2 := by
  let G := symmetricToElem S
  have hGdeg : ∀ t ∈ G.terms, totalDegree t.monomial ≤ D := fun t ht =>
    Nat.le_trans (symmetricToElem_totalDegree_le S hsym t ht) hD
  let scaledPoly : Sparse Int m :=
    Sparse.ofTerms (G.terms.map fun t =>
      ⟨t.monomial, t.coefficient * Int.pow (coeff Q m) (D - totalDegree t.monomial)⟩)
  let target : Fin m → Canonical := fun k => (vietaSign Q m k : Canonical)
  obtain ⟨ε, hεPos, hε⟩ := exists_evalCast_close scaledPoly target hδ
  refine ⟨ε, hεPos, fun β hβ => ?_⟩
  let u : Fin m → Canonical := fun k => (coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) β
  have huEq : evalCast scaledPoly u = (coeff Q m : Canonical) ^ D * evalCast S β := by
    rw [← symmetricToElem_evalCast S hsym β]
    change evalCast (Sparse.ofTerms _) u =
      (coeff Q m : Canonical) ^ D * termsEvalCast (fun k => evalCast (elemSym m (k.val + 1)) β) G.terms
    rw [evalCast_ofTerms, pow_mul_termsEvalCast (coeff Q m : Canonical) D _ G.terms hGdeg]
    have haux : ∀ terms : List (Term Int m),
        termsEvalCast u (terms.map fun t =>
            ⟨t.monomial, t.coefficient * Int.pow (coeff Q m) (D - totalDegree t.monomial)⟩) =
          terms.foldr (fun t acc =>
            (t.coefficient : Canonical) * (coeff Q m : Canonical) ^ (D - totalDegree t.monomial) *
              t.monomial.eval u + acc) 0 := by
      intro terms
      induction terms with
      | nil => rfl
      | cons t rest ih =>
          change ((t.coefficient * Int.pow (coeff Q m) (D - totalDegree t.monomial) : Int) : Canonical) *
              t.monomial.eval u + _ = _
          rw [IntCast.intCast_mul, intCast_pow, ih]
          rfl
    exact haux G.terms
  have hvEq : evalCast scaledPoly target = (vietaSymInt Q m D S : Canonical) := by
    change evalCast (Sparse.ofTerms _) target = (termsVietaInt (coeff Q m) (vietaSign Q m) D G.terms : Canonical)
    rw [evalCast_ofTerms]
    have haux : ∀ terms : List (Term Int m),
        termsEvalCast target (terms.map fun t =>
            ⟨t.monomial, t.coefficient * Int.pow (coeff Q m) (D - totalDegree t.monomial)⟩) =
          (termsVietaInt (coeff Q m) (vietaSign Q m) D terms : Canonical) := by
      intro terms
      induction terms with
      | nil => exact IntCast.cast_zero.symm
      | cons t rest ih =>
          change ((t.coefficient * Int.pow (coeff Q m) (D - totalDegree t.monomial) : Int) : Canonical) *
              t.monomial.eval target + _ =
            ((t.coefficient * Int.pow (coeff Q m) (D - totalDegree t.monomial) *
                t.monomial.eval (vietaSign Q m) +
              termsVietaInt (coeff Q m) (vietaSign Q m) D rest : Int) : Canonical)
          rw [IntCast.add, IntCast.intCast_mul, IntCast.intCast_mul, IntCast.intCast_mul,
            intCast_monomial_eval, ih]
    exact haux G.terms
  rw [← huEq, ← hvEq]
  exact hε u hβ

/-- **Approximate factorization from approximate Vieta:** if `β : Fin m → Canonical` satisfies
scaled Vieta for `Q` within `ε`, then `Q(z)` is close to `(coeff Q m) · ∏ (z - β_i)` uniformly
on the disk `‖z‖ ≤ R`. -/
public theorem exists_eval_close_lead_mul_finProd (Q : List Int) (m : Nat) (hlen : Q.length ≤ m + 1)
    {R : Rational} (hR : 0 ≤ R) {δ : Rational} (hδ : 0 < δ) :
    ∃ ε : Rational, 0 < ε ∧ ∀ β : Fin m → Canonical,
      (∀ k : Fin m,
        normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) β -
          (vietaSign Q m k : Canonical)) ≤ ε ^ 2) →
      ∀ z : Canonical, normSq z ≤ R ^ 2 →
        normSq (eval Q z - (coeff Q m : Canonical) * finProd (fun i : Fin m => z - β i)) ≤ δ ^ 2 := by
  let R1 : Rational := R + 1
  have hR1Pos : 0 < R1 := Arithmetic.add_pos_of_nonneg_of_pos_direct hR (by decide +kernel)
  have h1leR1 : (1 : Rational) ≤ R1 := rat_one_le_add_nonneg hR
  have hRleR1 : R ≤ R1 := rat_le_add_one R
  have hR1pow : ∀ k : Nat, k ≤ m → R ^ k ≤ R1 ^ m := by
    intro k hk
    have h1 : R ^ k ≤ R1 ^ k := Arithmetic.pow_le_pow_direct hR hRleR1 k
    have h2 : ∀ a b : Nat, a ≤ b → R1 ^ a ≤ R1 ^ b := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      rw [hd, pow_add]
      have h1d : (1 : Rational) ≤ R1 ^ d := by
        have h := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) h1leR1 d
        have h1p : ∀ n : Nat, (1 : Rational) ^ n = 1 := by
          intro n; induction n with | zero => rfl | succ n ihn => rw [pow_succ, ihn]; ring0
        rw [h1p d] at h; exact h
      have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct h1d (Arithmetic.pow_nonneg_direct hR1Pos.le a)
      calc R1 ^ a = R1 ^ a * 1 := (mul_one _).symm
        _ ≤ R1 ^ a * R1 ^ d := hmul
    exact h1.trans (h2 k m hk)
  let M : Rational := ((m + 1 : Nat) : Rational) * R1 ^ m
  have hMpos : 0 < M :=
    Arithmetic.mul_pos_direct (natCast_pos (Nat.zero_lt_succ m)) (Arithmetic.pow_pos_direct hR1Pos m)
  let ε : Rational := δ / M
  have hεPos : 0 < ε := Field.div_pos_direct hδ hMpos
  refine ⟨ε, hεPos, fun β hβ z hz => ?_⟩
  rw [eval_eq_finSum_desc Q m hlen z, finProd_sub_eq_elemSym β z, finSum_mul_left]
  have hdiff :
      finSum (fun k : Fin (m + 1) => (coeff Q (m - k.val) : Canonical) * z ^ (m - k.val)) -
        finSum (fun k : Fin (m + 1) =>
          (coeff Q m : Canonical) * signedTerm k.val (evalCast (elemSym m k.val) β * z ^ (m - k.val))) =
      finSum (fun j : Fin m =>
        ((coeff Q (m - (j.val + 1)) : Canonical) -
          (coeff Q m : Canonical) * signedTerm (j.val + 1) (evalCast (elemSym m (j.val + 1)) β)) *
          z ^ (m - (j.val + 1))) := by
    have hsub : ∀ {n : Nat} (f g : Fin n → Canonical),
        finSum f - finSum g = finSum (fun i => f i - g i) := by
      intro n
      induction n with
      | zero => intro _ _; change (0 : Canonical) - 0 = 0; ring0
      | succ n ihn =>
          intro f g
          change (f 0 + finSum (fun j => f j.succ)) - (g 0 + finSum (fun j => g j.succ)) =
            (f 0 - g 0) + finSum (fun j => f j.succ - g j.succ)
          rw [← ihn (fun j => f j.succ) (fun j => g j.succ)]
          ring0
    rw [hsub]
    change ((coeff Q (m - 0) : Canonical) * z ^ (m - 0) -
        (coeff Q m : Canonical) * signedTerm 0 (evalCast (elemSym m 0) β * z ^ (m - 0))) +
      finSum (fun j : Fin m =>
        (coeff Q (m - (j.val + 1)) : Canonical) * z ^ (m - (j.val + 1)) -
        (coeff Q m : Canonical) *
          signedTerm (j.val + 1) (evalCast (elemSym m (j.val + 1)) β * z ^ (m - (j.val + 1)))) = _
    have h0 : (coeff Q (m - 0) : Canonical) * z ^ (m - 0) -
        (coeff Q m : Canonical) * signedTerm 0 (evalCast (elemSym m 0) β * z ^ (m - 0)) = 0 := by
      rw [Nat.sub_zero]
      have he0 : evalCast (elemSym m 0) β = 1 := evalCast_elemSym_zero β
      unfold signedTerm
      rw [he0, ite_eq_left rfl]
      generalize z ^ m = zm
      ring0
    rw [h0, zero_add]
    apply finSum_congr
    intro j
    unfold signedTerm
    generalize z ^ (m - (j.val + 1)) = zk
    cases Nat.decEq ((j.val + 1) % 2) 0 with
    | isTrue he => rw [ite_eq_left he, ite_eq_left he]; ring0
    | isFalse ho => rw [ite_eq_right ho, ite_eq_right ho]; ring0
  rw [hdiff]
  have hterm : ∀ j : Fin m,
      normSq (((coeff Q (m - (j.val + 1)) : Canonical) -
          (coeff Q m : Canonical) * signedTerm (j.val + 1) (evalCast (elemSym m (j.val + 1)) β)) *
          z ^ (m - (j.val + 1))) ≤ (ε * R1 ^ m) ^ 2 := by
    intro j
    rw [Norm.Basic.normSq_mul]
    have hcoeffDiff : normSq ((coeff Q (m - (j.val + 1)) : Canonical) -
        (coeff Q m : Canonical) * signedTerm (j.val + 1) (evalCast (elemSym m (j.val + 1)) β)) ≤ ε ^ 2 := by
      have hv := hβ j
      unfold vietaSign at hv
      unfold signedTerm
      cases Nat.decEq ((j.val + 1) % 2) 0 with
      | isTrue he =>
          rw [ite_eq_left he] at hv
          rw [ite_eq_left he]
          have hneg : (coeff Q (m - (j.val + 1)) : Canonical) -
                (coeff Q m : Canonical) * evalCast (elemSym m (j.val + 1)) β =
              -((coeff Q m : Canonical) * evalCast (elemSym m (j.val + 1)) β -
                (coeff Q (m - (j.val + 1)) : Canonical)) := by ring0
          rw [hneg, Norm.Basic.normSq_neg]
          exact hv
      | isFalse ho =>
          rw [ite_eq_right ho] at hv
          rw [ite_eq_right ho]
          rw [intCast_neg_val] at hv
          have heq : (coeff Q (m - (j.val + 1)) : Canonical) -
                (coeff Q m : Canonical) * -(evalCast (elemSym m (j.val + 1)) β) =
              (coeff Q m : Canonical) * evalCast (elemSym m (j.val + 1)) β -
                -(coeff Q (m - (j.val + 1)) : Canonical) := by ring0
          rw [heq]
          exact hv
    have hzPow : normSq (z ^ (m - (j.val + 1))) ≤ (R1 ^ m) ^ 2 :=
      (normSq_pow_le hR hz (m - (j.val + 1))).trans
        (Arithmetic.pow_le_pow_direct (Arithmetic.pow_nonneg_direct hR _)
          (hR1pow (m - (j.val + 1)) (Nat.sub_le m _)) 2)
    have hmul := Arithmetic.mul_le_mul_direct hcoeffDiff hzPow
      (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct ε)
    have hrhs : ε ^ 2 * (R1 ^ m) ^ 2 = (ε * R1 ^ m) ^ 2 := by
      generalize R1 ^ m = Rm
      ring0
    rw [hrhs] at hmul
    exact hmul
  have hsumBound : ∀ {n : Nat} (f : Fin n → Canonical) {B : Rational}, 0 ≤ B →
      (∀ i, normSq (f i) ≤ B ^ 2) → normSq (finSum f) ≤ ((n : Rational) * B) ^ 2 := by
    intro n
    induction n with
    | zero =>
        intro _ B _ _
        change normSq (0 : Canonical) ≤ ((0 : Rational) * B) ^ 2
        rw [Norm.Basic.normSq_zero]
        have h0 : ((0 : Rational) * B) ^ 2 = 0 := by ring0
        rw [h0]
    | succ n ihn =>
        intro f B hB hf
        change normSq (f 0 + finSum (fun j => f j.succ)) ≤ (((n + 1 : Nat) : Rational) * B) ^ 2
        have hcomb := normSq_add_le_sq_nonneg hB
          (Arithmetic.mul_nonneg_direct (natCast_le (Nat.zero_le n)) hB)
          (hf 0) (ihn (fun j => f j.succ) hB (fun j => hf j.succ))
        have heq : B + (n : Rational) * B = ((n + 1 : Nat) : Rational) * B := by
          rw [Purelib.Algebra.NatCast.add]
          have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
          rw [h1]
          ring0
        rw [heq] at hcomb
        exact hcomb
  have htotal := hsumBound _ (Arithmetic.mul_nonneg_direct hεPos.le (Arithmetic.pow_nonneg_direct hR1Pos.le m)) hterm
  have hle : (m : Rational) * (ε * R1 ^ m) ≤ δ := by
    have hmLe : (m : Rational) ≤ ((m + 1 : Nat) : Rational) := natCast_le (Nat.le_succ m)
    have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct hmLe
      (Arithmetic.mul_nonneg_direct hεPos.le (Arithmetic.pow_nonneg_direct hR1Pos.le m))
    have hEq : ((m + 1 : Nat) : Rational) * (ε * R1 ^ m) = δ := by
      dsimp only [ε, M]
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      have h1 : ((m + 1 : Nat) : Rational) * ((m + 1 : Nat) : Rational)⁻¹ = 1 :=
        Fraction.Field.mul_inv_cancel _ (pos_ne_zero (natCast_pos (Nat.zero_lt_succ m)))
      have h2 : (R1 ^ m) * (R1 ^ m)⁻¹ = 1 :=
        Fraction.Field.mul_inv_cancel _ (pos_ne_zero (Arithmetic.pow_pos_direct hR1Pos m))
      have halg : ∀ (A B : Rational), A * A⁻¹ = 1 → B * B⁻¹ = 1 → A * (δ * (A⁻¹ * B⁻¹) * B) = δ := by
        intro A B hA hB
        calc A * (δ * (A⁻¹ * B⁻¹) * B) = δ * (A * A⁻¹) * (B * B⁻¹) := by ring0
          _ = δ * 1 * 1 := by rw [hA, hB]
          _ = δ := by ring0
      exact halg ((m + 1 : Nat) : Rational) (R1 ^ m) h1 h2
    rw [hEq] at hmul
    exact hmul
  exact htotal.trans (Arithmetic.pow_le_pow_direct
    (Arithmetic.mul_nonneg_direct (natCast_le (Nat.zero_le m))
      (Arithmetic.mul_nonneg_direct hεPos.le (Arithmetic.pow_nonneg_direct hR1Pos.le m))) hle 2)

end Purelib.Polynomial.Symmetric.Vieta
