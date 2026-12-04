module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.Correspondence
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.Factorizer
public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Algebra.Galois.RingDet
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Algebra.Galois.SplittingField
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.GCD
import Purelib.Algebra.Galois.NormalBasis
import Purelib.Algebra.Galois.TragerNorm
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Solvable Galois closures for prime cyclotomic and prime radical extensions

Provides the constructive Galois-closure machinery underlying arithmetic Galois necessity:
1. `squarefreePart`: builds a certified squarefree monic polynomial from any nonzero
   `f ∈ K[X]` using `PolyFactorizer K`, preserving exact roots and divisibility.
2. `galoisRestrictionHom`, `galois_solvable_of_embedding`, and
   `galois_solvable_of_abelian_stabilizer`: restriction of Galois automorphisms to
   intermediate Galois subfields, with normality, surjectivity, and solvability transfer.
3. `galoisCompositum`: compositum of a finite Galois extension `(M, G_M)` with the
   splitting field of any nonzero polynomial `g ∈ K[X]`.
4. `galois_solvable_adjoin_prime_zeta` and `galois_solvable_adjoin_prime_radical`:
   adjoining prime roots of unity and prime-degree radicals preserves solvability of
   the Galois closure while splitting the corresponding binomial `X^p - r`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.List.Map (length_map)
open Purelib.Data.List.OfFn.Basic (ofFn_succ length_ofFn)
open Purelib.Data.Nat.Division (mod_add_div)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative
  (derivative derivative_normalize eval_derivative_mul)
open Purelib.Polynomial.Dense.GCD
  (gcd leftCoefficient rightCoefficient leftFactor rightFactor
   gcd_eval_identity leftFactor_eval_identity rightFactor_eval_identity gcd_isZero_false)
open Purelib.Polynomial.Dense.RootBound.Extensionality (nodup_zeros_length_lt_degreeCount)

/-! ## Private constructive helpers -/

private theorem commRing_mul_pow {R : Type*} [CommRing R] (a b : R) :
    (n : Nat) → (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
      rw [pow_succ, pow_succ, pow_succ, commRing_mul_pow a b n]; ring1

private theorem zero_ne_succ_rc (n : Nat) : (0 : Nat) ≠ n + 1 := fun h => Nat.noConfusion h

private theorem field_inv_mul_cancel_rc {K : Type*} [ExplicitField K] {a : K} (ha : a ≠ 0) :
    a⁻¹ * a = 1 :=
  (mul_comm a⁻¹ a).trans (ExplicitField.mul_inv_cancel a ha)

private theorem field_mul_eq_zero_rc {K : Type*} [ExplicitField K] [DecidableEq K]
    {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  if ha : a = 0 then Or.inl ha
  else Or.inr (by
    calc b = (a⁻¹ * a) * b := by rw [field_inv_mul_cancel_rc ha, one_mul]
      _ = a⁻¹ * (a * b) := by ring1
      _ = a⁻¹ * 0 := by rw [h]
      _ = 0 := mul_zero _)

private theorem decide_eq_true_rc {P : Prop} [Decidable P] (hP : P) : decide P = true := by
  cases h : decide P with
  | true => rfl
  | false => exact False.elim (of_decide_eq_false h hP)

private theorem decide_eq_false_rc {P : Prop} [Decidable P] (hP : ¬ P) : decide P = false := by
  cases h : decide P with
  | false => rfl
  | true => exact False.elim (hP (of_decide_eq_true h))

private theorem poly_isZero_of_eval_eq_rc {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K} (hEv : ∀ x : K, p.eval x = q.eval x) :
    p.isZero = q.isZero := by
  unfold DensePolynomial.isZero
  rw [charZero_normalize_eq_of_eval_eq hK hEv]

private theorem poly_natDegree_of_eval_eq_rc {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K} (hEv : ∀ x : K, p.eval x = q.eval x) :
    p.natDegree = q.natDegree := by
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount
  rw [charZero_normalize_eq_of_eval_eq hK hEv]

private theorem poly_eval_eq_const_of_deg0_rc {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} (hpNz : p.isZero = false) (hpDeg : p.natDegree = 0) :
    p.leadingCoeff ≠ 0 ∧ ∀ x : K, p.eval x = p.leadingCoeff := by
  have hLcNz : p.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hpNz
  have hLen : p.normalize.coeffs.length = 1 := by
    have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hpNz
    unfold DensePolynomial.degreeCount at h1; omega0
  cases hCs : p.normalize.coeffs with
  | nil => rw [hCs] at hLen; exact False.elim (Nat.zero_ne_one hLen)
  | cons a rest =>
      cases rest with
      | cons b rest' => rw [hCs] at hLen; exact False.elim (by cases hLen)
      | nil =>
          have hLcEq : p.leadingCoeff = a := by unfold DensePolynomial.leadingCoeff; rw [hCs]; rfl
          refine ⟨hLcNz, fun x => ?_⟩
          rw [← DensePolynomial.eval_normalize]
          change p.normalize.coeffs.foldl (fun acc c => acc * x + c) 0 = p.leadingCoeff
          rw [hCs, hLcEq]; change 0 * x + a = a; ring1

private theorem poly_const_one_props_rc {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) :
    (DensePolynomial.constant (1 : K)).isZero = false ∧
    (DensePolynomial.constant (1 : K)).natDegree = 0 ∧
    (DensePolynomial.constant (1 : K)).leadingCoeff = 1 := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero_of_charZero hK
  have hNorm : (DensePolynomial.constant (1 : K)).normalize = ⟨[1]⟩ := by
    unfold DensePolynomial.normalize DensePolynomial.constant
    dsimp only
    change (⟨match decide ((1 : K) = 0) with | true => [].dropWhile _ | false => [1]⟩ :
      DensePolynomial K) = ⟨[1]⟩
    rw [decide_eq_false_rc h1]
  exact ⟨by unfold DensePolynomial.isZero; rw [hNorm]; rfl,
    by unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]; rfl,
    by unfold DensePolynomial.leadingCoeff; rw [hNorm]; rfl⟩

private theorem poly_leadingCoeff_normalize {K : Type*} [ExplicitField K] [DecidableEq K]
    (p : DensePolynomial K) : p.normalize.leadingCoeff = p.leadingCoeff := by
  unfold DensePolynomial.leadingCoeff; rw [DensePolynomial.normalize_normalize]

private theorem poly_leadingCoeff_scale_of_ne_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    {c : K} (hc : c ≠ 0) (p : DensePolynomial K) :
    (DensePolynomial.scale c p).leadingCoeff = c * p.leadingCoeff := by
  unfold DensePolynomial.leadingCoeff
  rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hc]
  cases p.normalize.coeffs with
  | nil => exact (mul_zero c).symm
  | cons a _ => rfl

private theorem poly_natDegree_mul_rc {K : Type*} [ExplicitField K] [DecidableEq K]
    {a b : DensePolynomial K} (ha : a.isZero = false) (hb : b.isZero = false) :
    (a * b).natDegree = a.natDegree + b.natDegree :=
  charZero_natDegree_mul ha hb

private theorem evalPolyAlg_eq_evalPolyRing_rc {K : Type*} [ExplicitField K] [DecidableEq K]
    {d : Nat} {A : FinAlgebra K d} (p : DensePolynomial K) (x : AlgElem A) :
    evalPolyAlg p x = evalPolyRing (AlgElem.scalarRingMap A) p x := by
  have hGo : ∀ (cs : List K) (acc : AlgElem A),
      cs.foldl (fun a c => a * x + AlgElem.scalar c) acc =
        (cs.map (AlgElem.scalarRingMap A).toFun).foldl (fun a c => a * x + c) acc := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro acc; rw [List.map_cons]; exact ih (acc * x + AlgElem.scalar c)
  exact hGo p.coeffs 0

private theorem evalPolyAlg_factorListProd {K : Type*} [ExplicitField K] [DecidableEq K]
    {d : Nat} {A : FinAlgebra K d} (fs : List (DensePolynomial K)) (x : AlgElem A) :
    evalPolyAlg (factorListProd fs) x =
      fs.foldr (fun g acc => evalPolyAlg g x * acc) 1 := by
  induction fs with
  | nil =>
      change evalPolyAlg (DensePolynomial.constant (1 : K)) x = 1
      rw [evalPolyAlg_constant, AlgElem.scalar_one]
  | cons g gs ih =>
      change evalPolyAlg (g * factorListProd gs) x = evalPolyAlg g x * gs.foldr _ 1
      rw [evalPolyAlg_mul, ih]

private theorem evalPolyAlg_eq_of_eval_eq {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {d : Nat} {A : FinAlgebra K d}
    {p q : DensePolynomial K} (hEv : ∀ t : K, p.eval t = q.eval t) (x : AlgElem A) :
    evalPolyAlg p x = evalPolyAlg q x := by
  rw [← evalPolyAlg_normalize p, charZero_normalize_eq_of_eval_eq hK hEv, evalPolyAlg_normalize]

private theorem evalPolyAlg_scale_rc {K : Type*} [ExplicitField K] [DecidableEq K]
    {d : Nat} {A : FinAlgebra K d} (c : K) (p : DensePolynomial K) (x : AlgElem A) :
    evalPolyAlg (DensePolynomial.scale c p) x = AlgElem.scalar c * evalPolyAlg p x := by
  rw [evalPolyAlg_scale, AlgElem.scalar_mul_eq_smul]

private theorem ringProdFin_eq_zero_iff_rc {K : Type*} [ExplicitField K] [DecidableEq K]
    (h10 : (1 : K) ≠ 0) :
    {n : Nat} → (f : Fin n → K) → ringProdFin f = 0 → ∃ i : Fin n, f i = 0
  | 0, _, h => False.elim (h10 h)
  | _ + 1, f, h => by
      change f 0 * ringProdFin (fun i => f i.succ) = 0 at h
      cases field_mul_eq_zero_rc h with
      | inl h0 => exact ⟨0, h0⟩
      | inr hRest =>
          obtain ⟨i, hi⟩ := ringProdFin_eq_zero_iff_rc h10 (fun i => f i.succ) hRest
          exact ⟨i.succ, hi⟩

private theorem ringProdFin_zero_of_exists_rc {R : Type*} [CommRing R] :
    {n : Nat} → (f : Fin n → R) → (i : Fin n) → f i = 0 → ringProdFin f = 0
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, f, i, hi => by
      change f 0 * ringProdFin (fun j => f j.succ) = 0
      cases i using Fin.cases with
      | zero => rw [hi, zero_mul]
      | succ j => rw [ringProdFin_zero_of_exists_rc (fun r => f r.succ) j hi, mul_zero]

private theorem ringProdFin_congr_rc {R : Type*} [CommRing R] :
    {n : Nat} → {f g : Fin n → R} → (∀ i, f i = g i) → ringProdFin f = ringProdFin g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f 0 * ringProdFin (fun i => f i.succ) = g 0 * ringProdFin (fun i => g i.succ)
      rw [h 0, ringProdFin_congr_rc (fun i => h i.succ)]

private theorem ringProdFin_const_pow {R : Type*} [CommRing R] (c : R) :
    (n : Nat) → ringProdFin (fun _ : Fin n => c) = c ^ n
  | 0 => (pow_zero c).symm
  | n + 1 => by
      change c * ringProdFin (fun _ : Fin n => c) = c ^ (n + 1)
      rw [ringProdFin_const_pow c n, pow_succ, mul_comm]

/-- Reindexing `ringProdFin` by a bijection on `Fin n` preserves the product. -/
theorem ringProdFin_bijection {R : Type*} [CommRing R] :
    {n : Nat} → (σ : Fin n → Fin n) → (σInv : Fin n → Fin n) →
    (∀ i, σ (σInv i) = i) → (∀ i, σInv (σ i) = i) →
    (f : Fin n → R) → ringProdFin (fun i => f (σ i)) = ringProdFin f
  | 0, _, _, _, _, _ => rfl
  | n + 1, σ, σInv, hRight, hLeft, f => by
      let k0 : Fin (n + 1) := σInv 0
      let restOf (j : Fin n) : Fin (n + 1) :=
        if j.val < k0.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      have hExtract : ∀ (g : Fin (n + 1) → R),
          ringProdFin g = g k0 * ringProdFin (fun j : Fin n => g (restOf j)) := by
        intro g
        have hGen : ∀ (m : Nat) (k : Fin (m + 1)) (h : Fin (m + 1) → R),
            ringProdFin h = h k * ringProdFin (fun j : Fin m =>
              h (if j.val < k.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
                 else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) := by
          intro m
          induction m with
          | zero =>
              intro k h
              have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt))
              rw [hk0]; rfl
          | succ m ihm =>
              intro k h
              cases k using Fin.cases with
              | zero =>
                  change h 0 * ringProdFin (fun j : Fin (m + 1) => h j.succ) =
                    h 0 * ringProdFin (fun j : Fin (m + 1) =>
                      h (if j.val < 0 then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
                         else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
                  apply congrArg (h 0 * ·)
                  apply ringProdFin_congr_rc; intro j
                  rw [ite_eq_right (Nat.not_lt_zero j.val)]; rfl
              | succ k' =>
                  change h 0 * ringProdFin (fun j : Fin (m + 1) => h j.succ) =
                    h k'.succ * (h (if (0 : Nat) < k'.val + 1 then ⟨0, Nat.zero_lt_succ _⟩
                      else ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) *
                      ringProdFin (fun j : Fin m =>
                        h (if j.val + 1 < k'.val + 1 then ⟨j.val + 1, Nat.lt_succ_of_lt j.succ.isLt⟩
                           else ⟨j.val + 2, Nat.succ_lt_succ j.succ.isLt⟩)))
                  rw [ite_eq_left (Nat.zero_lt_succ k'.val)]
                  rw [ihm k' (fun j => h j.succ)]
                  have hTail : ringProdFin (fun j : Fin m =>
                        h (Fin.succ (if j.val < k'.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
                           else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))) =
                      ringProdFin (fun j : Fin m =>
                        h (if j.val + 1 < k'.val + 1 then ⟨j.val + 1, Nat.lt_succ_of_lt j.succ.isLt⟩
                           else ⟨j.val + 2, Nat.succ_lt_succ j.succ.isLt⟩)) := by
                    apply ringProdFin_congr_rc; intro j
                    by_cases hlt : j.val < k'.val
                    · rw [ite_eq_left hlt, ite_eq_left (Nat.succ_lt_succ hlt)]; rfl
                    · rw [ite_eq_right hlt, ite_eq_right (fun hs => hlt (Nat.lt_of_succ_lt_succ hs))]; rfl
                  rw [hTail]; change h 0 * (h k'.succ * _) = h k'.succ * (h 0 * _); ring1
        exact hGen n k0 g
      have hRestNe : ∀ j : Fin n, restOf j ≠ k0 := fun j hEq => by
        dsimp only [restOf] at hEq
        by_cases hlt : j.val < k0.val
        · rw [ite_eq_left hlt] at hEq
          have hv : j.val = k0.val := congrArg Fin.val hEq
          omega0
        · rw [ite_eq_right hlt] at hEq
          have hv : j.val + 1 = k0.val := congrArg Fin.val hEq
          omega0
      have hSigRestPos : ∀ j : Fin n, 0 < (σ (restOf j)).val := fun j => by
        by_cases h0 : (σ (restOf j)).val = 0
        · exfalso
          have hEq : σ (restOf j) = 0 := Fin.ext h0
          have h1 := congrArg σInv hEq
          rw [hLeft] at h1
          exact hRestNe j h1
        · omega0
      let σ' (j : Fin n) : Fin n :=
        ⟨(σ (restOf j)).val - 1, by
          have hp := hSigRestPos j; have hl := (σ (restOf j)).isLt; omega0⟩
      have hInvSuccNe : ∀ i : Fin n, σInv i.succ ≠ k0 := fun i hEq => by
        have h1 := congrArg σ hEq
        rw [hRight, hRight] at h1
        have hv := congrArg Fin.val h1; exact Nat.succ_ne_zero i.val hv
      let σInv' (i : Fin n) : Fin n :=
        let u := σInv i.succ
        if hlt : u.val < k0.val then ⟨u.val, by have hk := k0.isLt; omega0⟩
        else ⟨u.val - 1, by
          have hu := u.isLt; have hne : u.val ≠ k0.val := fun e => hInvSuccNe i (Fin.ext e); omega0⟩
      have hRestInv : ∀ i : Fin n, restOf (σInv' i) = σInv i.succ := fun i => by
        dsimp only [restOf, σInv']
        by_cases hlt : (σInv i.succ).val < k0.val
        · rw [dite_eq_left hlt, ite_eq_left hlt]
        · rw [dite_eq_right hlt]
          have hne : (σInv i.succ).val ≠ k0.val := fun e => hInvSuccNe i (Fin.ext e)
          have hNotLt : ¬ ((σInv i.succ).val - 1 < k0.val) := by omega0
          rw [ite_eq_right hNotLt]; exact Fin.ext (by dsimp only; omega0)
      have hSig'Spec : ∀ j : Fin n, (σ' j).succ = σ (restOf j) := fun j => by
        apply Fin.ext; dsimp only [σ', Fin.succ]; have hp := hSigRestPos j; omega0
      have hRight' : ∀ i : Fin n, σ' (σInv' i) = i := fun i => by
        apply Fin.ext
        have h1 := hSig'Spec (σInv' i)
        rw [hRestInv i, hRight i.succ] at h1
        have hv := congrArg Fin.val h1; dsimp only [Fin.succ] at hv; omega0
      have hLeft' : ∀ j : Fin n, σInv' (σ' j) = j := fun j => by
        have hU : σInv (σ' j).succ = restOf j := by rw [hSig'Spec j, hLeft (restOf j)]
        apply Fin.ext
        dsimp only [σInv']
        by_cases hlt : (σInv (σ' j).succ).val < k0.val
        · rw [dite_eq_left hlt]
          have hVal : (restOf j).val = (σInv (σ' j).succ).val := congrArg Fin.val hU.symm
          dsimp only [restOf] at hVal
          by_cases hj : j.val < k0.val
          · rw [ite_eq_left hj] at hVal; exact hVal.symm
          · rw [ite_eq_right hj] at hVal; dsimp only at hVal ⊢; omega0
        · rw [dite_eq_right hlt]
          have hVal : (restOf j).val = (σInv (σ' j).succ).val := congrArg Fin.val hU.symm
          dsimp only [restOf] at hVal
          by_cases hj : j.val < k0.val
          · rw [ite_eq_left hj] at hVal; dsimp only at hVal ⊢; omega0
          · rw [ite_eq_right hj] at hVal; dsimp only at hVal ⊢; omega0
      rw [hExtract (fun i => f (σ i)), hRight 0]
      change f 0 * ringProdFin (fun j : Fin n => f (σ (restOf j))) =
        f 0 * ringProdFin (fun i : Fin n => f i.succ)
      apply congrArg (f 0 * ·)
      rw [ringProdFin_congr_rc (fun j => congrArg f (hSig'Spec j).symm)]
      exact ringProdFin_bijection σ' σInv' hRight' hLeft' (fun i => f i.succ)

/-- Constructively extract a witness `a : Fin N` satisfying a decidable predicate `P` from `∃ a, P a`. -/
def findFinMatchRC {N : Nat} (P : Fin N → Prop) [DecidablePred P]
    (hEx : ∃ a : Fin N, P a) : { a : Fin N // P a } :=
  let go : (k : Nat) → k ≤ N → (∃ a : Fin N, a.val < k ∧ P a) → { a : Fin N // P a } :=
    Nat.rec (motive := fun k => k ≤ N → (∃ a : Fin N, a.val < k ∧ P a) → { a : Fin N // P a })
      (fun _ h0 => False.elim (Exists.elim h0 fun a ha => Nat.not_lt_zero a.val ha.1))
      (fun k rec hk hK =>
        if hCur : P ⟨k, hk⟩ then ⟨⟨k, hk⟩, hCur⟩
        else
          rec (Nat.le_of_succ_le hk) (Exists.elim hK fun a ha =>
            if hEq : a.val = k then
              have haEq : a = ⟨k, hk⟩ := Fin.ext hEq
              False.elim (hCur (haEq ▸ ha.2))
            else ⟨a, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ha.1) hEq, ha.2⟩))
  go N (Nat.le_refl N) (Exists.elim hEx fun a ha => ⟨a, a.isLt, ha⟩)

private def decideListMem {α : Type*} [DecidableEq α] (x : α) :
    (l : List α) → Decidable (x ∈ l)
  | [] => isFalse fun h => List.not_mem_nil h
  | a :: as =>
      if hxa : x = a then isTrue (hxa ▸ List.mem_cons_self)
      else match decideListMem x as with
        | isTrue h => isTrue (List.mem_cons_of_mem a h)
        | isFalse h => isFalse fun hMem => by
            cases hMem with
            | head => exact hxa rfl
            | tail _ h' => exact h h'

/-- Constructive decidability of `∃ i : Fin n, P i` via `anyFin` (avoids `Nat.decidableExistsFin`). -/
def decideExistsFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ i : Fin n, P i) :=
  match h : anyFin (fun i : Fin n => decide (P i)) with
  | true =>
      isTrue (Exists.elim (anyFin_eq_true.mp h) fun i hi => ⟨i, of_decide_eq_true hi⟩)
  | false =>
      isFalse fun hEx => Exists.elim hEx fun i hi =>
        Bool.noConfusion ((anyFin_eq_false.mp h i).symm.trans (decide_eq_true_rc hi))

private theorem fin_surjective_of_injective {n : Nat} (f : Fin n → Fin n)
    (hInj : ∀ a b : Fin n, f a = f b → a = b) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro y
  cases decideExistsFin (fun x : Fin n => f x = y) with
  | isTrue hHit => exact hHit
  | isFalse hHit =>
    exfalso
    let hasPre (z : Fin n) : Bool := anyFin (fun x : Fin n => decide (f x = z))
    have hHasPreIff : ∀ z : Fin n, hasPre z = true ↔ ∃ x : Fin n, f x = z := fun z =>
      ⟨fun h => Exists.elim (anyFin_eq_true.mp h) fun x hx => ⟨x, of_decide_eq_true hx⟩,
       fun h => Exists.elim h fun x hx => anyFin_eq_true.mpr ⟨x, decide_eq_true_rc hx⟩⟩
    have hCount : countFin hasPre = n := by
      let bwd (z : Fin n) : Fin n :=
        if h : hasPre z = true then
          (findFinMatchRC (fun x : Fin n => f x = z) ((hHasPreIff z).mp h)).val
        else y
      have hBij := countFin_eq_of_bij (p := fun _ : Fin n => true) (q := hasPre)
        f bwd
        (fun x _ => (hHasPreIff (f x)).mpr ⟨x, rfl⟩)
        (fun _ _ => rfl)
        (fun x _ => by
          dsimp only [bwd]
          have hT : hasPre (f x) = true := (hHasPreIff (f x)).mpr ⟨x, rfl⟩
          rw [dite_eq_left hT]
          exact hInj _ _ (findFinMatchRC (fun a : Fin n => f a = f x) ((hHasPreIff (f x)).mp hT)).property)
        (fun z hz => by
          dsimp only [bwd]
          rw [dite_eq_left hz]
          exact (findFinMatchRC (fun a : Fin n => f a = z) ((hHasPreIff z).mp hz)).property)
      rw [← hBij, countFin_true]
    have hNotPre : hasPre y = false := by
      cases h : hasPre y with
      | false => rfl
      | true => exact False.elim (hHit ((hHasPreIff y).mp h))
    have hLt := countFin_lt_of_extra (p := hasPre)
      (q := fun _ : Fin n => true) (fun _ _ => rfl) y hNotPre rfl
    rw [hCount, countFin_true] at hLt
    exact Nat.lt_irrefl n hLt

/-! ## Section 1: Constructive squarefree part and splitting of divisors -/

private theorem poly_bezout_const {K : Type*} [ExplicitField K] [DecidableEq K]
    {a b : DensePolynomial K}
    (haNz : a.isZero = false) (hGcd0 : (gcd a b).natDegree = 0) :
    ∃ (u v : DensePolynomial K),
      ∀ x : K, (u * a + v * b).eval x = 1 := by
  have hgNz : (gcd a b).isZero = false := gcd_isZero_false (Or.inl haNz)
  obtain ⟨hLcNz, hEvConst⟩ := poly_eval_eq_const_of_deg0_rc hgNz hGcd0
  let cInv := (gcd a b).leadingCoeff⁻¹
  refine ⟨DensePolynomial.scale cInv (leftCoefficient a b),
    DensePolynomial.scale cInv (rightCoefficient a b), fun x => ?_⟩
  rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
    DensePolynomial.eval_scale, DensePolynomial.eval_scale]
  have hId := gcd_eval_identity a b x
  rw [hEvConst x] at hId
  calc cInv * (leftCoefficient a b).eval x * a.eval x +
        cInv * (rightCoefficient a b).eval x * b.eval x
      = cInv * ((leftCoefficient a b).eval x * a.eval x +
          (rightCoefficient a b).eval x * b.eval x) := by ring1
    _ = cInv * (gcd a b).leadingCoeff := by rw [← hId]
    _ = 1 := field_inv_mul_cancel_rc hLcNz

private theorem poly_gcd_deg_zero_of_irred_ne {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K}
    (hpNz : p.isZero = false) (hpIrred : PolyIrreducible p)
    (hpMon : p.leadingCoeff = 1)
    (hqNz : q.isZero = false) (hqIrred : PolyIrreducible q)
    (hqMon : q.leadingCoeff = 1)
    (hNe : p.normalize ≠ q.normalize) :
    (gcd p q).natDegree = 0 := by
  let g := gcd p q
  have hgNz : g.isZero = false := gcd_isZero_false (Or.inl hpNz)
  let lp := leftFactor p q
  let lq := rightFactor p q
  have hPFac : ∀ x : K, p.eval x = g.eval x * lp.eval x := fun x =>
    leftFactor_eval_identity p q x
  have hQFac : ∀ x : K, q.eval x = g.eval x * lq.eval x := fun x =>
    rightFactor_eval_identity p q x
  have hLpNz : lp.isZero = false := by
    cases hZ : lp.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 : p.isZero = true := by
          rw [poly_isZero_of_eval_eq_rc hK (q := (0 : DensePolynomial K)) fun x => by
            rw [hPFac x, DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero]; rfl]
          rfl
        rw [hpNz] at h0; exact Bool.noConfusion h0
  have hLqNz : lq.isZero = false := by
    cases hZ : lq.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 : q.isZero = true := by
          rw [poly_isZero_of_eval_eq_rc hK (q := (0 : DensePolynomial K)) fun x => by
            rw [hQFac x, DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero]; rfl]
          rfl
        rw [hqNz] at h0; exact Bool.noConfusion h0
  cases hpIrred g lp hgNz hLpNz hPFac with
  | inl hg0 => exact hg0
  | inr hlp0 =>
      cases hqIrred g lq hgNz hLqNz hQFac with
      | inl hg0 => exact hg0
      | inr hlq0 =>
          exfalso
          obtain ⟨hLpLcNz, hLpEv⟩ := poly_eval_eq_const_of_deg0_rc hLpNz hlp0
          obtain ⟨hLqLcNz, hLqEv⟩ := poly_eval_eq_const_of_deg0_rc hLqNz hlq0
          have hPScale : ∀ x : K, p.eval x = (DensePolynomial.scale lp.leadingCoeff g).eval x := fun x => by
            rw [hPFac x, hLpEv x, DensePolynomial.eval_scale, mul_comm]
          have hQScale : ∀ x : K, q.eval x = (DensePolynomial.scale lq.leadingCoeff g).eval x := fun x => by
            rw [hQFac x, hLqEv x, DensePolynomial.eval_scale, mul_comm]
          have hPNorm := charZero_normalize_eq_of_eval_eq hK hPScale
          have hQNorm := charZero_normalize_eq_of_eval_eq hK hQScale
          have hPLc : p.leadingCoeff = lp.leadingCoeff * g.leadingCoeff := by
            have h1 := congrArg DensePolynomial.leadingCoeff hPNorm
            rw [poly_leadingCoeff_normalize, poly_leadingCoeff_normalize,
              poly_leadingCoeff_scale_of_ne_zero hLpLcNz] at h1
            exact h1
          have hQLc : q.leadingCoeff = lq.leadingCoeff * g.leadingCoeff := by
            have h1 := congrArg DensePolynomial.leadingCoeff hQNorm
            rw [poly_leadingCoeff_normalize, poly_leadingCoeff_normalize,
              poly_leadingCoeff_scale_of_ne_zero hLqLcNz] at h1
            exact h1
          have hgLcNz : g.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgNz
          have hCoeffEq : lp.leadingCoeff = lq.leadingCoeff := by
            have hMulEq : lp.leadingCoeff * g.leadingCoeff = lq.leadingCoeff * g.leadingCoeff := by
              rw [← hPLc, ← hQLc, hpMon, hqMon]
            calc lp.leadingCoeff = (lp.leadingCoeff * g.leadingCoeff) * g.leadingCoeff⁻¹ := by
                  rw [mul_assoc, ExplicitField.mul_inv_cancel _ hgLcNz, mul_one]
              _ = (lq.leadingCoeff * g.leadingCoeff) * g.leadingCoeff⁻¹ := by rw [hMulEq]
              _ = lq.leadingCoeff := by rw [mul_assoc, ExplicitField.mul_inv_cancel _ hgLcNz, mul_one]
          exact hNe (by rw [hPNorm, hQNorm, hCoeffEq])

private theorem poly_gcd_deg_zero_of_bezout {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {a b u v : DensePolynomial K}
    (hBez : ∀ x : K, (u * a + v * b).eval x = 1) :
    (gcd a b).natDegree = 0 := by
  let g := gcd a b
  have hOne : ∀ x : K, (DensePolynomial.constant (1 : K)).eval x =
      (g * (u * leftFactor a b + v * rightFactor a b)).eval x := fun x => by
    rw [DensePolynomial.eval_constant, ← hBez x, DensePolynomial.eval_add, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_add,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    have hL : a.eval x = g.eval x * (leftFactor a b).eval x := leftFactor_eval_identity a b x
    have hR : b.eval x = g.eval x * (rightFactor a b).eval x := rightFactor_eval_identity a b x
    rw [hL, hR]; ring1
  have h1Props := poly_const_one_props_rc hK
  have hProdNz : (g * (u * leftFactor a b + v * rightFactor a b)).isZero = false := by
    rw [← poly_isZero_of_eval_eq_rc hK hOne]; exact h1Props.1
  have hgNz : g.isZero = false := by
    cases hZ : g.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 : (g * (u * leftFactor a b + v * rightFactor a b)).isZero = true := by
          rw [poly_isZero_of_eval_eq_rc hK (q := (0 : DensePolynomial K)) fun x => by
            rw [DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hZ, zero_mul]; rfl]
          rfl
        rw [hProdNz] at h0; exact Bool.noConfusion h0
  have hCofNz : (u * leftFactor a b + v * rightFactor a b).isZero = false := by
    cases hZ : (u * leftFactor a b + v * rightFactor a b).isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 : (g * (u * leftFactor a b + v * rightFactor a b)).isZero = true := by
          rw [poly_isZero_of_eval_eq_rc hK (q := (0 : DensePolynomial K)) fun x => by
            rw [DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero]; rfl]
          rfl
        rw [hProdNz] at h0; exact Bool.noConfusion h0
  have hDeg0 : (g * (u * leftFactor a b + v * rightFactor a b)).natDegree = 0 := by
    rw [← poly_natDegree_of_eval_eq_rc hK hOne]; exact h1Props.2.1
  rw [poly_natDegree_mul_rc hgNz hCofNz] at hDeg0
  change g.natDegree = 0; omega0

private theorem poly_gcd_mul_deg_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p a b : DensePolynomial K}
    (hpNz : p.isZero = false)
    (ha : (gcd p a).natDegree = 0) (hb : (gcd p b).natDegree = 0) :
    (gcd p (a * b)).natDegree = 0 := by
  obtain ⟨u1, v1, h1⟩ := poly_bezout_const hpNz ha
  obtain ⟨u2, v2, h2⟩ := poly_bezout_const hpNz hb
  refine poly_gcd_deg_zero_of_bezout hK (u := u1 * (u2 * p + v2 * b) + v1 * a * u2) (v := v1 * v2) fun x => ?_
  have h1x := h1 x
  have h2x := h2 x
  rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul] at h1x h2x
  rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
    DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
    DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
    DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
  calc (u1.eval x * (u2.eval x * p.eval x + v2.eval x * b.eval x) +
          v1.eval x * a.eval x * u2.eval x) * p.eval x +
        v1.eval x * v2.eval x * (a.eval x * b.eval x)
      = (u1.eval x * p.eval x + v1.eval x * a.eval x) *
          (u2.eval x * p.eval x + v2.eval x * b.eval x) := by ring1
    _ = 1 * 1 := by rw [h1x, h2x]
    _ = 1 := one_mul 1

private theorem poly_squarefree_mul_irred {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p b : DensePolynomial K}
    (hpNz : p.isZero = false) (hpDeg : 1 ≤ p.natDegree) (hpIrred : PolyIrreducible p)
    (hpSq : (gcd p (derivative p)).natDegree = 0)
    (hbNz : b.isZero = false) (hbSq : (gcd b (derivative b)).natDegree = 0)
    (hCop : (gcd p b).natDegree = 0) :
    (gcd (p * b) (derivative (p * b))).natDegree = 0 := by
  let d := gcd (p * b) (derivative (p * b))
  have hPbNz : (p * b).isZero = false := DensePolynomial.isZero_mul_eq_false hpNz hbNz
  have hdNz : d.isZero = false := gcd_isZero_false (Or.inl hPbNz)
  -- First show `gcd p d` has degree 0: otherwise `p | d`, hence `p | p' * b`, contradicting coprimality.
  have hGcdPd : (gcd p d).natDegree = 0 := by
    let g := gcd p d
    have hgNz : g.isZero = false := gcd_isZero_false (Or.inl hpNz)
    let lp := leftFactor p d
    have hPFac : ∀ x : K, p.eval x = g.eval x * lp.eval x := fun x =>
      leftFactor_eval_identity p d x
    have hLpNz : lp.isZero = false := by
      cases hZ : lp.isZero with
      | false => rfl
      | true =>
          exfalso
          have h0 : p.isZero = true := by
            rw [poly_isZero_of_eval_eq_rc hK (q := (0 : DensePolynomial K)) fun x => by
              rw [hPFac x, DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero]; rfl]
            rfl
          rw [hpNz] at h0; exact Bool.noConfusion h0
    cases hpIrred g lp hgNz hLpNz hPFac with
    | inl hg0 => exact hg0
    | inr hlp0 =>
        exfalso
        obtain ⟨hLpLcNz, hLpEv⟩ := poly_eval_eq_const_of_deg0_rc hLpNz hlp0
        -- `p` divides `d`, and `d` divides `derivative (p * b) = p' * b + p * b'`, so `p` divides `p' * b`.
        have hPdvdD : ∀ x : K, d.eval x = p.eval x * (lp.leadingCoeff⁻¹ * (rightFactor p d).eval x) := fun x => by
          have h1 : d.eval x = g.eval x * (rightFactor p d).eval x := rightFactor_eval_identity p d x
          have h2 := hPFac x
          rw [hLpEv x] at h2
          calc d.eval x = g.eval x * (rightFactor p d).eval x := h1
            _ = (g.eval x * lp.leadingCoeff) * (lp.leadingCoeff⁻¹ * (rightFactor p d).eval x) := by
                  rw [mul_assoc, ← mul_assoc lp.leadingCoeff, ExplicitField.mul_inv_cancel _ hLpLcNz, one_mul]
            _ = p.eval x * (lp.leadingCoeff⁻¹ * (rightFactor p d).eval x) := by rw [h2]
        obtain ⟨u, v, hUv⟩ := poly_bezout_const hpNz (poly_gcd_mul_deg_zero hK hpNz hpSq hCop)
        -- Compute `1 = p * (...)`, impossible since `1 ≤ p.natDegree`.
        let qCof : DensePolynomial K :=
          u + v * (DensePolynomial.scale lp.leadingCoeff⁻¹
            (rightFactor (p * b) (derivative (p * b)) * rightFactor p d) - derivative b)
        have hOneP : ∀ x : K, (DensePolynomial.constant (1 : K)).eval x = (p * qCof).eval x := fun x => by
          have hUvX := hUv x
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
            DensePolynomial.eval_mul] at hUvX
          have hDer := eval_derivative_mul p b x
          have hRD := rightFactor_eval_identity (p * b) (derivative (p * b)) x
          have hD := hPdvdD x
          have hPbProd : (derivative p).eval x * b.eval x =
              p.eval x * (lp.leadingCoeff⁻¹ * (rightFactor (p * b) (derivative (p * b))).eval x *
                (rightFactor p d).eval x - (derivative b).eval x) := by
            have h1 : (derivative p).eval x * b.eval x + p.eval x * (derivative b).eval x =
                d.eval x * (rightFactor (p * b) (derivative (p * b))).eval x := by
              rw [← hDer, hRD]
            rw [hD] at h1
            calc (derivative p).eval x * b.eval x
                = ((derivative p).eval x * b.eval x + p.eval x * (derivative b).eval x) -
                    p.eval x * (derivative b).eval x := by ring1
              _ = (p.eval x * (lp.leadingCoeff⁻¹ * (rightFactor p d).eval x)) *
                    (rightFactor (p * b) (derivative (p * b))).eval x -
                    p.eval x * (derivative b).eval x := by rw [h1]
              _ = p.eval x * (lp.leadingCoeff⁻¹ * (rightFactor (p * b) (derivative (p * b))).eval x *
                    (rightFactor p d).eval x - (derivative b).eval x) := by ring1
          rw [DensePolynomial.eval_constant, ← hUvX, hPbProd]
          dsimp only [qCof]
          rw [DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_mul,
            DensePolynomial.eval_sub, DensePolynomial.eval_scale, DensePolynomial.eval_mul]
          ring1
        have h1Props := poly_const_one_props_rc hK
        have hProdNz : (p * qCof).isZero = false := by
          rw [← poly_isZero_of_eval_eq_rc hK hOneP]; exact h1Props.1
        have hCofNz : qCof.isZero = false := by
          cases hZ : qCof.isZero with
          | false => rfl
          | true =>
              exfalso
              have h0 : (p * qCof).isZero = true := by
                rw [poly_isZero_of_eval_eq_rc hK (q := (0 : DensePolynomial K)) fun x => by
                  rw [DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero]; rfl]
                rfl
              rw [hProdNz] at h0; exact Bool.noConfusion h0
        have hDeg0 : (p * qCof).natDegree = 0 := by
          rw [← poly_natDegree_of_eval_eq_rc hK hOneP]; exact h1Props.2.1
        rw [poly_natDegree_mul_rc hpNz hCofNz] at hDeg0
        omega0
  -- Since `gcd p d` has degree 0, Bezout gives `u*p + v*d = 1`, so `d | b` and `d | derivative b`.
  obtain ⟨u, v, hUv⟩ := poly_bezout_const hpNz hGcdPd
  obtain ⟨s, t, hSt⟩ := poly_bezout_const hbNz hbSq
  -- Express `1 = d * (...)` from `s * b + t * b' = 1`!
  let qb : DensePolynomial K := u * leftFactor (p * b) (derivative (p * b)) + v * b
  have hDb : ∀ x : K, b.eval x = d.eval x * qb.eval x := fun x => by
    have hUvX := hUv x
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul] at hUvX
    have hL : p.eval x * b.eval x = d.eval x * (leftFactor (p * b) (derivative (p * b))).eval x := by
      have h0 := leftFactor_eval_identity (p * b) (derivative (p * b)) x
      rw [DensePolynomial.eval_mul] at h0; exact h0
    dsimp only [qb]
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    calc b.eval x = (u.eval x * p.eval x + v.eval x * d.eval x) * b.eval x := by rw [hUvX, one_mul]
      _ = u.eval x * (p.eval x * b.eval x) + v.eval x * d.eval x * b.eval x := by ring1
      _ = u.eval x * (d.eval x * (leftFactor (p * b) (derivative (p * b))).eval x) +
            v.eval x * d.eval x * b.eval x := by rw [hL]
      _ = d.eval x * (u.eval x * (leftFactor (p * b) (derivative (p * b))).eval x +
            v.eval x * b.eval x) := by ring1
  let qb' : DensePolynomial K :=
    u * (rightFactor (p * b) (derivative (p * b)) - derivative p * qb) + v * derivative b
  have hDb' : ∀ x : K, (derivative b).eval x = d.eval x * qb'.eval x := fun x => by
    have hUvX := hUv x
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul] at hUvX
    have hR : (derivative (p * b)).eval x = d.eval x * (rightFactor (p * b) (derivative (p * b))).eval x :=
      rightFactor_eval_identity (p * b) (derivative (p * b)) x
    have hDer := eval_derivative_mul p b x
    dsimp only [qb']
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    have hPb' : p.eval x * (derivative b).eval x =
        d.eval x * ((rightFactor (p * b) (derivative (p * b))).eval x - (derivative p).eval x * qb.eval x) := by
      have h1 : (derivative p).eval x * b.eval x + p.eval x * (derivative b).eval x =
          d.eval x * (rightFactor (p * b) (derivative (p * b))).eval x := by
        rw [← hDer, hR]
      rw [hDb x] at h1
      calc p.eval x * (derivative b).eval x
          = ((derivative p).eval x * (d.eval x * qb.eval x) + p.eval x * (derivative b).eval x) -
              (derivative p).eval x * (d.eval x * qb.eval x) := by ring1
        _ = d.eval x * (rightFactor (p * b) (derivative (p * b))).eval x -
              (derivative p).eval x * (d.eval x * qb.eval x) := by rw [h1]
        _ = d.eval x * ((rightFactor (p * b) (derivative (p * b))).eval x -
              (derivative p).eval x * qb.eval x) := by ring1
    calc (derivative b).eval x
        = (u.eval x * p.eval x + v.eval x * d.eval x) * (derivative b).eval x := by rw [hUvX, one_mul]
      _ = u.eval x * (p.eval x * (derivative b).eval x) + v.eval x * d.eval x * (derivative b).eval x := by ring1
      _ = u.eval x * (d.eval x * ((rightFactor (p * b) (derivative (p * b))).eval x -
            (derivative p).eval x * qb.eval x)) + v.eval x * d.eval x * (derivative b).eval x := by rw [hPb']
      _ = d.eval x * (u.eval x * ((rightFactor (p * b) (derivative (p * b))).eval x -
            (derivative p).eval x * qb.eval x) + v.eval x * (derivative b).eval x) := by ring1
  let qOne : DensePolynomial K := s * qb + t * qb'
  have hOneD : ∀ x : K, (DensePolynomial.constant (1 : K)).eval x = (d * qOne).eval x := fun x => by
    have hStX := hSt x
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul] at hStX
    rw [DensePolynomial.eval_constant, ← hStX, hDb x, hDb' x, DensePolynomial.eval_mul]
    have hQOne : qOne.eval x = s.eval x * qb.eval x + t.eval x * qb'.eval x := by
      dsimp only [qOne]
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    rw [hQOne]; ring1
  have h1Props := poly_const_one_props_rc hK
  have hProdNz : (d * qOne).isZero = false := by
    rw [← poly_isZero_of_eval_eq_rc hK hOneD]; exact h1Props.1
  have hCofNz : qOne.isZero = false := by
    cases hZ : qOne.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 : (d * qOne).isZero = true := by
          rw [poly_isZero_of_eval_eq_rc hK (q := (0 : DensePolynomial K)) fun x => by
            rw [DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero]; rfl]
          rfl
        rw [hProdNz] at h0; exact Bool.noConfusion h0
  have hDeg0 : (d * qOne).natDegree = 0 := by
    rw [← poly_natDegree_of_eval_eq_rc hK hOneD]; exact h1Props.2.1
  rw [poly_natDegree_mul_rc hdNz hCofNz] at hDeg0
  change d.natDegree = 0; omega0

private def dedupMonicPolys {K : Type*} [ExplicitField K] [DecidableEq K] :
    List (DensePolynomial K) → List (DensePolynomial K)
  | [] => []
  | g :: gs =>
      let m := (makeMonic g).normalize
      let rest := dedupMonicPolys gs
      if rest.any (fun q => decide (q.normalize = m)) then rest else m :: rest

private theorem mem_dedupMonicPolys_iff {K : Type*} [ExplicitField K] [DecidableEq K]
    (gs : List (DensePolynomial K)) (p : DensePolynomial K) :
    p ∈ dedupMonicPolys gs ↔ ∃ g ∈ gs, (makeMonic g).normalize = p := by
  induction gs generalizing p with
  | nil =>
      constructor
      · intro h; exact False.elim (List.not_mem_nil h)
      · intro h; exact Exists.elim h fun _ hg => False.elim (List.not_mem_nil hg.1)
  | cons g rest ih =>
      unfold dedupMonicPolys; dsimp only
      cases hAny : (dedupMonicPolys rest).any (fun q => decide (q.normalize = (makeMonic g).normalize)) with
      | true =>
          change p ∈ dedupMonicPolys rest ↔ ∃ x ∈ g :: rest, (makeMonic x).normalize = p
          constructor
          · intro hp
            obtain ⟨x, hxMem, hxEq⟩ := (ih p).mp hp
            exact ⟨x, List.mem_cons_of_mem g hxMem, hxEq⟩
          · intro hEx
            obtain ⟨x, hxMem, hxEq⟩ := hEx
            cases hxMem with
            | head =>
                have hAnyMem : ∀ (l : List (DensePolynomial K)) (f : DensePolynomial K → Bool),
                    l.any f = true → ∃ q ∈ l, f q = true := by
                  intro l f
                  induction l with
                  | nil => intro h; exact Bool.noConfusion h
                  | cons a as iha =>
                      intro h
                      cases hfa : f a with
                      | true => exact ⟨a, List.mem_cons_self, hfa⟩
                      | false =>
                          have hRest : as.any f = true := by
                            change (f a || as.any f) = true at h
                            rw [hfa] at h; exact h
                          obtain ⟨q, hqM, hqF⟩ := iha hRest
                          exact ⟨q, List.mem_cons_of_mem a hqM, hqF⟩
                obtain ⟨q, hqM, hqF⟩ := hAnyMem _ _ hAny
                have hQNorm : q.normalize = q := by
                  obtain ⟨y, _, hyEq⟩ := (ih q).mp hqM
                  rw [← hyEq, DensePolynomial.normalize_normalize]
                have hEqP : q = p := by
                  rw [← hQNorm, of_decide_eq_true hqF, hxEq]
                exact hEqP ▸ hqM
            | tail _ h' => exact (ih p).mpr ⟨x, h', hxEq⟩
      | false =>
          change p ∈ (makeMonic g).normalize :: dedupMonicPolys rest ↔
            ∃ x ∈ g :: rest, (makeMonic x).normalize = p
          constructor
          · intro hp
            cases hp with
            | head => exact ⟨g, List.mem_cons_self, rfl⟩
            | tail _ h' =>
                obtain ⟨x, hxM, hxE⟩ := (ih p).mp h'
                exact ⟨x, List.mem_cons_of_mem g hxM, hxE⟩
          · intro hEx
            obtain ⟨x, hxM, hxE⟩ := hEx
            cases hxM with
            | head => rw [← hxE]; exact List.mem_cons_self
            | tail _ h' => exact List.mem_cons_of_mem _ ((ih p).mpr ⟨x, h', hxE⟩)

private theorem dedupMonicPolys_pairwise_ne {K : Type*} [ExplicitField K] [DecidableEq K] :
    (gs : List (DensePolynomial K)) →
      (dedupMonicPolys gs).Pairwise (fun a b => a.normalize ≠ b.normalize)
  | [] => List.Pairwise.nil
  | g :: rest => by
      unfold dedupMonicPolys; dsimp only
      let m := (makeMonic g).normalize
      cases hAny : (dedupMonicPolys rest).any (fun q => decide (q.normalize = m)) with
      | true => exact dedupMonicPolys_pairwise_ne rest
      | false =>
          apply List.Pairwise.cons
          · intro q hq hEq
            have hNotAny : ∀ (l : List (DensePolynomial K)) (f : DensePolynomial K → Bool),
                l.any f = false → ∀ x ∈ l, f x = false := by
              intro l f
              induction l with
              | nil => intro _ _ hx; exact False.elim (List.not_mem_nil hx)
              | cons a as iha =>
                  intro h x hx
                  change (f a || as.any f) = false at h
                  cases hfa : f a with
                  | true => rw [hfa] at h; exact Bool.noConfusion h
                  | false =>
                      rw [hfa] at h
                      cases hx with
                      | head => exact hfa
                      | tail _ h' => exact iha h x h'
            have hF := hNotAny _ _ hAny q hq
            have hMNorm : m.normalize = m := DensePolynomial.normalize_normalize _
            have hEq' : q.normalize = m := hEq.symm.trans hMNorm
            rw [decide_eq_true_rc hEq'] at hF
            exact Bool.noConfusion hF
          · exact dedupMonicPolys_pairwise_ne rest

set_option genInjectivity false in
/-- Certified squarefree part `poly` of a nonzero polynomial `f ∈ K[X]`, built from `PolyFactorizer K`. -/
structure SquarefreePart {K : Type*} [ExplicitField K] [DecidableEq K]
    (f : DensePolynomial K) where
  /-- The squarefree monic polynomial `poly ∈ K[X]`. -/
  poly : DensePolynomial K
  /-- Nonzeroness of `poly`. -/
  isZero_false : poly.isZero = false
  /-- Monicity of `poly`. -/
  leadingCoeff_one : poly.leadingCoeff = 1
  /-- Squarefreeness certificate `(gcd poly (derivative poly)).natDegree = 0`. -/
  squarefree : (gcd poly (derivative poly)).natDegree = 0
  /-- Exact root-equivalence in any finite `K`-field extension. -/
  eval_zero_iff : ∀ {d : Nat} (E : FinFieldExt K d) (x : AlgElem E.toFinAlgebra),
    evalPolyAlg poly x = 0 ↔ evalPolyAlg f x = 0
  /-- Every irreducible factor of `f` divides `poly` (so `poly` splits every irreducible factor of `f`). -/
  factor_dvd : ∀ {g : DensePolynomial K},
    g.isZero = false → 1 ≤ g.natDegree → PolyIrreducible g →
    (∃ q : DensePolynomial K, ∀ x : K, f.eval x = g.eval x * q.eval x) →
    ∃ r : DensePolynomial K, r.isZero = false ∧ ∀ x : K, poly.eval x = g.eval x * r.eval x

/-- Construct the certified squarefree part of any nonzero polynomial `f ∈ K[X]`. -/
def squarefreePart {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    (f : DensePolynomial K) (hfNz : f.isZero = false) :
    SquarefreePart f :=
  let res := facK.factor f hfNz
  let ds := dedupMonicPolys res.factors
  have hDsProps : ∀ p ∈ ds,
      p.isZero = false ∧ 1 ≤ p.natDegree ∧ PolyIrreducible p ∧ p.leadingCoeff = 1 := by
    intro p hp
    obtain ⟨g, hgMem, hgEq⟩ := (mem_dedupMonicPolys_iff res.factors p).mp hp
    subst hgEq
    have hgNz := res.factors_nonzero g hgMem
    have hgDeg := res.factors_pos_deg g hgMem
    have hgIrr := res.factors_irred g hgMem
    have hMNz : (makeMonic g).isZero = false := makeMonic_isZero_false hgNz
    have hMDeg : (makeMonic g).natDegree = g.natDegree := makeMonic_natDegree hgNz
    have hMMon : (makeMonic g).leadingCoeff = 1 := makeMonic_leadingCoeff hgNz
    have hLcNz : g.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgNz
    have hMIrr : PolyIrreducible (makeMonic g).normalize := by
      intro u v huNz hvNz hEq
      have hScNz : (DensePolynomial.scale g.leadingCoeff u).isZero = false := by
        have hLen : (DensePolynomial.scale g.leadingCoeff u).degreeCount = u.degreeCount := by
          unfold DensePolynomial.degreeCount
          rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hLcNz, length_map]
        cases hZ : (DensePolynomial.scale g.leadingCoeff u).isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ
            have hPos := DensePolynomial.degreeCount_pos_of_isZero_false huNz
            omega0
      cases hgIrr (DensePolynomial.scale g.leadingCoeff u) v hScNz hvNz (fun x => by
        have hEqx := hEq x
        rw [DensePolynomial.eval_normalize, eval_makeMonic] at hEqx
        rw [DensePolynomial.eval_scale, mul_assoc, ← hEqx, ← mul_assoc,
          ExplicitField.mul_inv_cancel _ hLcNz, one_mul]) with
      | inl h1 =>
          left
          have hDegEq : (DensePolynomial.scale g.leadingCoeff u).natDegree = u.natDegree := by
            unfold DensePolynomial.natDegree DensePolynomial.degreeCount
            rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hLcNz, length_map]
          rw [← hDegEq]; exact h1
      | inr h2 => exact Or.inr h2
    refine ⟨?_, ?_, hMIrr, ?_⟩
    · unfold DensePolynomial.isZero; rw [DensePolynomial.normalize_normalize]; exact hMNz
    · rw [DensePolynomial.natDegree_normalize, hMDeg]; exact hgDeg
    · rw [poly_leadingCoeff_normalize]; exact hMMon
  have hProdProps : ∀ (l : List (DensePolynomial K)),
      (∀ p ∈ l, p.isZero = false ∧ 1 ≤ p.natDegree ∧ PolyIrreducible p ∧ p.leadingCoeff = 1) →
      l.Pairwise (fun a b => a.normalize ≠ b.normalize) →
      (factorListProd l).isZero = false ∧
      (factorListProd l).leadingCoeff = 1 ∧
      (gcd (factorListProd l) (derivative (factorListProd l))).natDegree = 0 := by
    intro l
    induction l with
    | nil =>
        intro _ _
        have h1 := poly_const_one_props_rc hK
        refine ⟨h1.1, h1.2.2, ?_⟩
        exact poly_gcd_deg_zero_of_bezout hK
          (u := DensePolynomial.constant 1) (v := (0 : DensePolynomial K)) fun x => by
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
            DensePolynomial.eval_constant, eval_factorListProd_nil, DensePolynomial.eval_zero]
          ring1
    | cons p rest ih =>
        intro hAll hPw
        cases hPw with
        | cons hHead hTail =>
            obtain ⟨hpNz, hpDeg, hpIrr, hpMon⟩ := hAll p List.mem_cons_self
            obtain ⟨hrNz, hrMon, hrSq⟩ := ih (fun q hq => hAll q (List.mem_cons_of_mem p hq)) hTail
            have hpSq : (gcd p (derivative p)).natDegree = 0 := by
              have hInv1 : (1 : K)⁻¹ = 1 := by
                rw [← one_mul (1 : K)⁻¹, ExplicitField.mul_inv_cancel 1 (one_ne_zero_of_charZero hK)]
              have hEqM : ∀ x : K, (makeMonic p).eval x = p.eval x := fun x => by
                rw [eval_makeMonic, hpMon, hInv1, one_mul]
              have hNormM := charZero_normalize_eq_of_eval_eq hK hEqM
              have hDerM : ∀ x : K, (derivative (makeMonic p)).eval x = (derivative p).eval x := fun x => by
                rw [← DensePolynomial.eval_normalize (derivative (makeMonic p)), ← derivative_normalize,
                  hNormM, derivative_normalize, DensePolynomial.eval_normalize]
              have hG := gcd_makeMonic_derivative_deg_zero_of_irred hK hpNz hpDeg hpIrr
              obtain ⟨u, v, hUv⟩ := poly_bezout_const (makeMonic_isZero_false hpNz) hG
              exact poly_gcd_deg_zero_of_bezout hK (u := u) (v := v) fun x => by
                have hx := hUv x
                rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
                  hEqM x, hDerM x] at hx
                rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
                exact hx
            have hCopRest : ∀ (ls : List (DensePolynomial K)),
                (∀ q ∈ ls, q.isZero = false ∧ 1 ≤ q.natDegree ∧ PolyIrreducible q ∧ q.leadingCoeff = 1) →
                (∀ q ∈ ls, p.normalize ≠ q.normalize) →
                (gcd p (factorListProd ls)).natDegree = 0 := by
              intro ls
              induction ls with
              | nil =>
                  intro _ _
                  exact poly_gcd_deg_zero_of_bezout hK (u := (0 : DensePolynomial K))
                    (v := DensePolynomial.constant 1) fun x => by
                      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
                        DensePolynomial.eval_constant, eval_factorListProd_nil, DensePolynomial.eval_zero]
                      ring1
              | cons q qs ihq =>
                  intro hQs hNeQs
                  obtain ⟨hqNz, hqDeg, hqIrr, hqMon⟩ := hQs q List.mem_cons_self
                  have hPq := poly_gcd_deg_zero_of_irred_ne hK hpNz hpIrr hpMon
                    hqNz hqIrr hqMon (hNeQs q List.mem_cons_self)
                  have hPqs := ihq (fun r hr => hQs r (List.mem_cons_of_mem q hr))
                    (fun r hr => hNeQs r (List.mem_cons_of_mem q hr))
                  exact poly_gcd_mul_deg_zero hK hpNz hPq hPqs
            have hCop : (gcd p (factorListProd rest)).natDegree = 0 :=
              hCopRest rest (fun q hq => hAll q (List.mem_cons_of_mem p hq)) hHead
            refine ⟨DensePolynomial.isZero_mul_eq_false hpNz hrNz, ?_, ?_⟩
            · change (p * factorListProd rest).leadingCoeff = 1
              rw [DensePolynomial.leadingCoeff_mul hpNz hrNz, hpMon, hrMon, one_mul]
            · exact poly_squarefree_mul_irred hK hpNz hpDeg hpIrr hpSq hrNz hrSq hCop
  have hRes := hProdProps ds hDsProps (dedupMonicPolys_pairwise_ne res.factors)
  have hFoldrZero : ∀ {d : Nat} (E : FinFieldExt K d) (x : AlgElem E.toFinAlgebra)
      (ls : List (DensePolynomial K)),
      ls.foldr (fun g acc => evalPolyAlg g x * acc) 1 = 0 ↔
        ∃ g ∈ ls, evalPolyAlg g x = 0 := by
    intro d E x ls
    induction ls with
    | nil =>
        constructor
        · intro h; exact False.elim (E.one_ne_zero (congrArg AlgElem.val h))
        · intro h; exact Exists.elim h fun _ hg => False.elim (List.not_mem_nil hg.1)
    | cons a as ih =>
        constructor
        · intro h
          cases field_mul_eq_zero_rc h with
          | inl ha => exact ⟨a, List.mem_cons_self, ha⟩
          | inr has =>
              obtain ⟨g, hgM, hg0⟩ := ih.mp has
              exact ⟨g, List.mem_cons_of_mem a hgM, hg0⟩
        · intro h
          obtain ⟨g, hgM, hg0⟩ := h
          cases hgM with
          | head => change evalPolyAlg a x * _ = 0; rw [hg0, zero_mul]
          | tail _ h' => change evalPolyAlg a x * _ = 0; rw [ih.mpr ⟨g, h', hg0⟩, mul_zero]
  have hEvalMakeMonic : ∀ {d : Nat} (E : FinFieldExt K d) (g : DensePolynomial K)
      (hgNz : g.isZero = false) (x : AlgElem E.toFinAlgebra),
      evalPolyAlg (makeMonic g).normalize x = 0 ↔ evalPolyAlg g x = 0 := by
    intro d E g hgNz x
    have hLcNz : g.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgNz
    have hInvNz : g.leadingCoeff⁻¹ ≠ 0 := fun h0 => one_ne_zero_of_charZero hK (by
      calc (1 : K) = g.leadingCoeff * g.leadingCoeff⁻¹ := (ExplicitField.mul_inv_cancel _ hLcNz).symm
        _ = g.leadingCoeff * 0 := by rw [h0]
        _ = 0 := mul_zero _)
    have hEq : evalPolyAlg (makeMonic g).normalize x =
        AlgElem.scalar g.leadingCoeff⁻¹ * evalPolyAlg g x := by
      rw [evalPolyAlg_normalize, evalPolyAlg_eq_of_eval_eq hK (q := DensePolynomial.scale g.leadingCoeff⁻¹ g)
        (fun t => by rw [eval_makeMonic, DensePolynomial.eval_scale]), evalPolyAlg_scale_rc]
    rw [hEq]
    constructor
    · intro h
      cases field_mul_eq_zero_rc h with
      | inl hs => exact False.elim (hInvNz (E.scalar_injective (by rw [AlgElem.scalar_zero]; exact hs)))
      | inr hx => exact hx
    · intro hx; rw [hx, mul_zero]
  have hEvalZeroIff : ∀ {d : Nat} (E : FinFieldExt K d) (x : AlgElem E.toFinAlgebra),
      evalPolyAlg (factorListProd ds) x = 0 ↔ evalPolyAlg f x = 0 := by
    intro d E x
    have hfEq : evalPolyAlg f x = AlgElem.scalar res.scalar * evalPolyAlg (factorListProd res.factors) x := by
      rw [evalPolyAlg_eq_of_eval_eq hK (q := DensePolynomial.scale res.scalar (factorListProd res.factors))
        (fun t => by rw [res.eval_eq t, DensePolynomial.eval_scale]), evalPolyAlg_scale_rc]
    rw [hfEq, evalPolyAlg_factorListProd, evalPolyAlg_factorListProd]
    constructor
    · intro h
      obtain ⟨p, hpM, hp0⟩ := (hFoldrZero E x ds).mp h
      obtain ⟨g, hgM, hgEq⟩ := (mem_dedupMonicPolys_iff res.factors p).mp hpM
      subst hgEq
      have hg0 := (hEvalMakeMonic E g (res.factors_nonzero g hgM) x).mp hp0
      rw [(hFoldrZero E x res.factors).mpr ⟨g, hgM, hg0⟩, mul_zero]
    · intro h
      cases field_mul_eq_zero_rc h with
      | inl hs => exact False.elim (res.scalar_ne_zero (E.scalar_injective (by rw [AlgElem.scalar_zero]; exact hs)))
      | inr hProd =>
          obtain ⟨g, hgM, hg0⟩ := (hFoldrZero E x res.factors).mp hProd
          exact (hFoldrZero E x ds).mpr
            ⟨(makeMonic g).normalize, (mem_dedupMonicPolys_iff res.factors _).mpr ⟨g, hgM, rfl⟩,
              (hEvalMakeMonic E g (res.factors_nonzero g hgM) x).mpr hg0⟩
  -- Divisibility: any irreducible divisor `g` of `f` has `(makeMonic g).normalize ∈ ds`, hence `g | factorListProd ds`.
  have hFactorDvd : ∀ {g : DensePolynomial K},
      g.isZero = false → 1 ≤ g.natDegree → PolyIrreducible g →
      (∃ q : DensePolynomial K, ∀ x : K, f.eval x = g.eval x * q.eval x) →
      ∃ r : DensePolynomial K, r.isZero = false ∧
        ∀ x : K, (factorListProd ds).eval x = g.eval x * r.eval x := by
    intro g hgNz hgDeg hgIrr hDvd
    let gm := (makeMonic g).normalize
    have hGmNz : gm.isZero = false := by
      unfold DensePolynomial.isZero; rw [DensePolynomial.normalize_normalize]; exact makeMonic_isZero_false hgNz
    have hGmDeg : 1 ≤ gm.natDegree := by
      rw [DensePolynomial.natDegree_normalize, makeMonic_natDegree hgNz]; exact hgDeg
    have hGmMon : gm.leadingCoeff = 1 := by
      rw [poly_leadingCoeff_normalize]; exact makeMonic_leadingCoeff hgNz
    have hGmLcNz : g.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgNz
    have hGmIrr : PolyIrreducible gm := by
      intro u v huNz hvNz hEq
      have hScNz : (DensePolynomial.scale g.leadingCoeff u).isZero = false := by
        have hLen : (DensePolynomial.scale g.leadingCoeff u).degreeCount = u.degreeCount := by
          unfold DensePolynomial.degreeCount
          rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hGmLcNz, length_map]
        cases hZ : (DensePolynomial.scale g.leadingCoeff u).isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ
            have hPos := DensePolynomial.degreeCount_pos_of_isZero_false huNz
            omega0
      cases hgIrr (DensePolynomial.scale g.leadingCoeff u) v hScNz hvNz (fun x => by
        have hEqx := hEq x
        rw [DensePolynomial.eval_normalize, eval_makeMonic] at hEqx
        rw [DensePolynomial.eval_scale, mul_assoc, ← hEqx, ← mul_assoc,
          ExplicitField.mul_inv_cancel _ hGmLcNz, one_mul]) with
      | inl h1 =>
          left
          have hDegEq : (DensePolynomial.scale g.leadingCoeff u).natDegree = u.natDegree := by
            unfold DensePolynomial.natDegree DensePolynomial.degreeCount
            rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hGmLcNz, length_map]
          rw [← hDegEq]; exact h1
      | inr h2 => exact Or.inr h2
    -- Prove `gm ∈ ds`: otherwise `gm` is coprime to every `p ∈ ds`, hence coprime to `factorListProd res.factors`,
    -- hence coprime to `f`, contradicting `g | f`.
    have hGmMem : gm ∈ ds := by
      cases decideListMem gm ds with
      | isTrue hMem => exact hMem
      | isFalse hMem =>
        exfalso
        have hNeAll : ∀ p ∈ res.factors, gm.normalize ≠ (makeMonic p).normalize.normalize := by
          intro p hp hEq
          apply hMem
          have h1 : gm = (makeMonic p).normalize := by
            have hA : gm.normalize = gm := DensePolynomial.normalize_normalize _
            have hB : (makeMonic p).normalize.normalize = (makeMonic p).normalize :=
              DensePolynomial.normalize_normalize _
            rw [← hA, ← hB]; exact hEq
          exact (mem_dedupMonicPolys_iff res.factors gm).mpr ⟨p, hp, h1.symm⟩
        have hCopList : ∀ (ls : List (DensePolynomial K)),
            (∀ p ∈ ls, p.isZero = false ∧ 1 ≤ p.natDegree ∧ PolyIrreducible p) →
            (∀ p ∈ ls, gm.normalize ≠ (makeMonic p).normalize.normalize) →
            (gcd gm (factorListProd ls)).natDegree = 0 := by
          intro ls
          induction ls with
          | nil =>
              intro _ _
              exact poly_gcd_deg_zero_of_bezout hK (u := (0 : DensePolynomial K))
                (v := DensePolynomial.constant 1) fun x => by
                  rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
                    DensePolynomial.eval_constant, eval_factorListProd_nil, DensePolynomial.eval_zero]
                  ring1
          | cons a as iha =>
              intro hAllA hNeA
              obtain ⟨haNz, haDeg, haIrr⟩ := hAllA a List.mem_cons_self
              have haLcNz : a.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero haNz
              have hAmNz : (makeMonic a).normalize.isZero = false := by
                unfold DensePolynomial.isZero
                rw [DensePolynomial.normalize_normalize]; exact makeMonic_isZero_false haNz
              have hAmDeg : 1 ≤ (makeMonic a).normalize.natDegree := by
                rw [DensePolynomial.natDegree_normalize, makeMonic_natDegree haNz]; exact haDeg
              have hAmMon : (makeMonic a).normalize.leadingCoeff = 1 := by
                rw [poly_leadingCoeff_normalize]; exact makeMonic_leadingCoeff haNz
              have hAmIrr : PolyIrreducible (makeMonic a).normalize := by
                intro u v huNz hvNz hEq
                have hScNz : (DensePolynomial.scale a.leadingCoeff u).isZero = false := by
                  have hLen : (DensePolynomial.scale a.leadingCoeff u).degreeCount = u.degreeCount := by
                    unfold DensePolynomial.degreeCount
                    rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero haLcNz, length_map]
                  cases hZ : (DensePolynomial.scale a.leadingCoeff u).isZero with
                  | false => rfl
                  | true =>
                      exfalso
                      have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ
                      have hPos := DensePolynomial.degreeCount_pos_of_isZero_false huNz
                      omega0
                cases haIrr (DensePolynomial.scale a.leadingCoeff u) v hScNz hvNz (fun x => by
                  have hEqx := hEq x
                  rw [DensePolynomial.eval_normalize, eval_makeMonic] at hEqx
                  rw [DensePolynomial.eval_scale, mul_assoc, ← hEqx, ← mul_assoc,
                    ExplicitField.mul_inv_cancel _ haLcNz, one_mul]) with
                | inl h1 =>
                    left
                    have hDegEq : (DensePolynomial.scale a.leadingCoeff u).natDegree = u.natDegree := by
                      unfold DensePolynomial.natDegree DensePolynomial.degreeCount
                      rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero haLcNz, length_map]
                    rw [← hDegEq]; exact h1
                | inr h2 => exact Or.inr h2
              have hCopAm := poly_gcd_deg_zero_of_irred_ne hK hGmNz hGmIrr hGmMon
                hAmNz hAmIrr hAmMon (hNeA a List.mem_cons_self)
              obtain ⟨u1, v1, h1⟩ := poly_bezout_const hGmNz hCopAm
              have hCopA : (gcd gm a).natDegree = 0 :=
                poly_gcd_deg_zero_of_bezout hK (u := u1) (v := DensePolynomial.scale a.leadingCoeff⁻¹ v1) fun x => by
                  have hx := h1 x
                  rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul] at hx
                  have hAmEv : (makeMonic a).normalize.eval x = a.leadingCoeff⁻¹ * a.eval x := by
                    rw [DensePolynomial.eval_normalize, eval_makeMonic]
                  rw [hAmEv] at hx
                  rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
                    DensePolynomial.eval_scale]
                  calc u1.eval x * gm.eval x + a.leadingCoeff⁻¹ * v1.eval x * a.eval x
                      = u1.eval x * gm.eval x + v1.eval x * (a.leadingCoeff⁻¹ * a.eval x) := by ring1
                    _ = 1 := hx
              exact poly_gcd_mul_deg_zero hK hGmNz hCopA
                (iha (fun r hr => hAllA r (List.mem_cons_of_mem a hr))
                  (fun r hr => hNeA r (List.mem_cons_of_mem a hr)))
        have hCopProd := hCopList res.factors
          (fun p hp => ⟨res.factors_nonzero p hp, res.factors_pos_deg p hp, res.factors_irred p hp⟩)
          hNeAll
        obtain ⟨u, v, hUv⟩ := poly_bezout_const hGmNz hCopProd
        obtain ⟨q, hFq⟩ := hDvd
        let cof : DensePolynomial K :=
          u + DensePolynomial.scale (res.scalar⁻¹ * g.leadingCoeff) (v * q)
        have hOneGm : ∀ x : K, (DensePolynomial.constant (1 : K)).eval x = (gm * cof).eval x := fun x => by
          have hx := hUv x
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul] at hx
          have hP : (factorListProd res.factors).eval x =
              res.scalar⁻¹ * g.leadingCoeff * gm.eval x * q.eval x := by
            have h1 := res.eval_eq x
            rw [hFq x] at h1
            have hGmEv : gm.eval x = g.leadingCoeff⁻¹ * g.eval x := by
              rw [DensePolynomial.eval_normalize, eval_makeMonic]
            have hInvG : g.leadingCoeff * g.leadingCoeff⁻¹ = 1 := ExplicitField.mul_inv_cancel _ hGmLcNz
            calc (factorListProd res.factors).eval x
                = res.scalar⁻¹ * (res.scalar * (factorListProd res.factors).eval x) := by
                    rw [← mul_assoc, field_inv_mul_cancel_rc res.scalar_ne_zero, one_mul]
              _ = res.scalar⁻¹ * (g.eval x * q.eval x) := by rw [← h1]
              _ = res.scalar⁻¹ * ((g.leadingCoeff * g.leadingCoeff⁻¹) * g.eval x * q.eval x) := by
                    rw [hInvG, one_mul]
              _ = res.scalar⁻¹ * g.leadingCoeff * (g.leadingCoeff⁻¹ * g.eval x) * q.eval x := by ring1
              _ = res.scalar⁻¹ * g.leadingCoeff * gm.eval x * q.eval x := by rw [← hGmEv]
          rw [DensePolynomial.eval_constant, ← hx, hP]
          dsimp only [cof]
          rw [DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_scale,
            DensePolynomial.eval_mul]
          ring1
        have h1Props := poly_const_one_props_rc hK
        have hProdNz : (gm * cof).isZero = false := by
          rw [← poly_isZero_of_eval_eq_rc hK hOneGm]; exact h1Props.1
        have hCofNz : cof.isZero = false := by
          cases hZ : cof.isZero with
          | false => rfl
          | true =>
              exfalso
              have h0 : (gm * cof).isZero = true := by
                rw [poly_isZero_of_eval_eq_rc hK (q := (0 : DensePolynomial K)) fun x => by
                  rw [DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero]; rfl]
                rfl
              rw [hProdNz] at h0; exact Bool.noConfusion h0
        have hDeg0 : (gm * cof).natDegree = 0 := by
          rw [← poly_natDegree_of_eval_eq_rc hK hOneGm]; exact h1Props.2.1
        rw [poly_natDegree_mul_rc hGmNz hCofNz] at hDeg0
        omega0
    -- Extract `gm` from `factorListProd ds`!
    have hExtract : ∀ (ls : List (DensePolynomial K)), gm ∈ ls →
        (∀ p ∈ ls, p.isZero = false) →
        ∃ r : DensePolynomial K, r.isZero = false ∧
          ∀ x : K, (factorListProd ls).eval x = gm.eval x * r.eval x := by
      intro ls
      induction ls with
      | nil => intro h; exact False.elim (List.not_mem_nil h)
      | cons a as iha =>
          intro hMem hAllNz
          cases hMem with
          | head =>
              have hAsNz : (factorListProd as).isZero = false := by
                have hGo : ∀ l : List (DensePolynomial K), (∀ p ∈ l, p.isZero = false) →
                    (factorListProd l).isZero = false := by
                  intro l
                  induction l with
                  | nil => intro _; exact (poly_const_one_props_rc hK).1
                  | cons u us ihu =>
                      intro hU
                      exact DensePolynomial.isZero_mul_eq_false (hU u List.mem_cons_self)
                        (ihu fun v hv => hU v (List.mem_cons_of_mem u hv))
                exact hGo as fun p hp => hAllNz p (List.mem_cons_of_mem gm hp)
              exact ⟨factorListProd as, hAsNz, fun x => eval_factorListProd_cons gm as x⟩
          | tail _ h' =>
              obtain ⟨r, hrNz, hrEq⟩ := iha h' (fun p hp => hAllNz p (List.mem_cons_of_mem a hp))
              refine ⟨a * r, DensePolynomial.isZero_mul_eq_false (hAllNz a List.mem_cons_self) hrNz, fun x => ?_⟩
              rw [eval_factorListProd_cons, hrEq x, DensePolynomial.eval_mul]; ring1
    obtain ⟨r, hrNz, hrEq⟩ := hExtract ds hGmMem (fun p hp => (hDsProps p hp).1)
    have hInvNz : g.leadingCoeff⁻¹ ≠ 0 := fun h0 => one_ne_zero_of_charZero hK (by
      calc (1 : K) = g.leadingCoeff * g.leadingCoeff⁻¹ := (ExplicitField.mul_inv_cancel _ hGmLcNz).symm
        _ = g.leadingCoeff * 0 := by rw [h0]
        _ = 0 := mul_zero _)
    have hScNz : (DensePolynomial.scale g.leadingCoeff⁻¹ r).isZero = false := by
      have hLen : (DensePolynomial.scale g.leadingCoeff⁻¹ r).degreeCount = r.degreeCount := by
        unfold DensePolynomial.degreeCount
        rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hInvNz, length_map]
      cases hZ : (DensePolynomial.scale g.leadingCoeff⁻¹ r).isZero with
      | false => rfl
      | true =>
          exfalso
          have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ
          have hPos := DensePolynomial.degreeCount_pos_of_isZero_false hrNz
          omega0
    refine ⟨DensePolynomial.scale g.leadingCoeff⁻¹ r, hScNz, fun x => ?_⟩
    rw [hrEq x, DensePolynomial.eval_normalize, eval_makeMonic, DensePolynomial.eval_scale]; ring1
  { poly := factorListProd ds
    isZero_false := hRes.1
    leadingCoeff_one := hRes.2.1
    squarefree := hRes.2.2
    eval_zero_iff := hEvalZeroIff
    factor_dvd := hFactorDvd }

/-- If a polynomial `Q` splits into `Q.natDegree` distinct roots in a field `E` and `Q = m * r`
with `1 ≤ m.natDegree`, then `m` has at least one root among those roots. -/
theorem exists_root_of_dvd_splits {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dE : Nat} (E : FinFieldExt K dE)
    {Q m r : DensePolynomial K}
    (hmNz : m.isZero = false) (hmDeg : 1 ≤ m.natDegree)
    (hrNz : r.isZero = false) (hDvd : ∀ x : K, Q.eval x = m.eval x * r.eval x)
    (roots : Fin Q.natDegree → AlgElem E.toFinAlgebra)
    (hSplits : ∀ x : AlgElem E.toFinAlgebra,
      evalPolyAlg Q x = AlgElem.scalar Q.leadingCoeff * ringProdFin fun i => x - roots i)
    (hNodup : ∀ i j : Fin Q.natDegree, i ≠ j → roots i ≠ roots j) :
    ∃ i : Fin Q.natDegree, evalPolyAlg m (roots i) = 0 := by
  cases decideExistsFin (fun i : Fin Q.natDegree => evalPolyAlg m (roots i) = 0) with
  | isTrue hEx => exact hEx
  | isFalse hEx =>
    exfalso
    have hRZero : ∀ i : Fin Q.natDegree, evalPolyAlg r (roots i) = 0 := fun i => by
      have hQ0 : evalPolyAlg Q (roots i) = 0 := by
        rw [hSplits (roots i), ringProdFin_zero_of_exists_rc (fun j => roots i - roots j) i (sub_self _), mul_zero]
      have hMul : evalPolyAlg m (roots i) * evalPolyAlg r (roots i) = 0 := by
        rw [← evalPolyAlg_mul, ← evalPolyAlg_eq_of_eval_eq hK
          (fun t => (hDvd t).trans (DensePolynomial.eval_mul m r t).symm), hQ0]
      exact (field_mul_eq_zero_rc hMul).resolve_left fun hm0 => hEx ⟨i, hm0⟩
    let rE : DensePolynomial (AlgElem E.toFinAlgebra) := mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) r
    have hRENz : rE.isZero = false := by
      have hEq : rE.isZero = r.isZero := by
        unfold DensePolynomial.isZero DensePolynomial.normalize rE mapDensePoly
        dsimp only
        have hDrop : ∀ cs : List K,
            (cs.map (AlgElem.scalar (A := E.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
              (cs.dropWhile (fun x => decide (x = 0))).map (AlgElem.scalar (A := E.toFinAlgebra)) := by
          intro cs
          induction cs with
          | nil => rfl
          | cons a rest ih =>
              rw [List.map_cons]
              change (match decide (AlgElem.scalar (A := E.toFinAlgebra) a = 0) with
                  | true => (rest.map _).dropWhile _ | false => _ :: rest.map _) =
                (match decide (a = 0) with | true => rest.dropWhile _ | false => a :: rest).map _
              by_cases ha : a = 0
              · subst ha
                rw [decide_eq_true_rc AlgElem.scalar_zero, decide_eq_true_rc (rfl : (0 : K) = 0)]; exact ih
              · have hs : AlgElem.scalar (A := E.toFinAlgebra) a ≠ 0 := fun h0 =>
                  ha (E.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
                rw [decide_eq_false_rc hs, decide_eq_false_rc ha]; rfl
        rw [hDrop]
        cases r.coeffs.dropWhile (fun x => decide (x = 0)) with
        | nil => rfl
        | cons _ _ => rfl
      rw [hEq, hrNz]
    have hREDeg : rE.natDegree = r.natDegree := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize rE mapDensePoly
      dsimp only
      have hDrop : ∀ cs : List K,
          (cs.map (AlgElem.scalar (A := E.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
            (cs.dropWhile (fun x => decide (x = 0))).map (AlgElem.scalar (A := E.toFinAlgebra)) := by
        intro cs
        induction cs with
        | nil => rfl
        | cons a rest ih =>
            rw [List.map_cons]
            change (match decide (AlgElem.scalar (A := E.toFinAlgebra) a = 0) with
                | true => (rest.map _).dropWhile _ | false => _ :: rest.map _) =
              (match decide (a = 0) with | true => rest.dropWhile _ | false => a :: rest).map _
            by_cases ha : a = 0
            · subst ha
              rw [decide_eq_true_rc AlgElem.scalar_zero, decide_eq_true_rc (rfl : (0 : K) = 0)]; exact ih
            · have hs : AlgElem.scalar (A := E.toFinAlgebra) a ≠ 0 := fun h0 =>
                ha (E.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
              rw [decide_eq_false_rc hs, decide_eq_false_rc ha]; rfl
      rw [hDrop, length_map]
    let rsList : List (AlgElem E.toFinAlgebra) := List.ofFn roots
    have hRsNodup : rsList.Nodup := by
      have hGo : ∀ (n : Nat) (f : Fin n → AlgElem E.toFinAlgebra),
          (∀ i j : Fin n, i ≠ j → f i ≠ f j) → (List.ofFn f).Nodup := by
        intro n
        induction n with
        | zero => intro _ _; exact List.Pairwise.nil
        | succ n ihn =>
            intro f hf
            rw [ofFn_succ]
            apply List.Pairwise.cons
            · intro y hy hEq
              have hIn : ∀ (m : Nat) (g : Fin m → AlgElem E.toFinAlgebra) (z : AlgElem E.toFinAlgebra),
                  z ∈ List.ofFn g → ∃ i : Fin m, g i = z := by
                intro m
                induction m with
                | zero => intro _ _ h; exact False.elim (List.not_mem_nil h)
                | succ m ihm =>
                    intro g z h
                    rw [ofFn_succ] at h
                    cases h with
                    | head => exact ⟨0, rfl⟩
                    | tail _ h' =>
                        obtain ⟨j, hj⟩ := ihm (fun i => g i.succ) z h'
                        exact ⟨j.succ, hj⟩
              obtain ⟨j, hj⟩ := hIn n (fun i => f i.succ) y hy
              exact hf 0 j.succ (fun h0 => zero_ne_succ_rc j.val (congrArg Fin.val h0)) (hEq.trans hj.symm)
            · exact ihn (fun i => f i.succ) (fun i j hij => hf i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
      exact hGo Q.natDegree roots hNodup
    have hRsZeros : ∀ z ∈ rsList, rE.eval z = 0 := by
      intro z hz
      have hIn : ∀ (m : Nat) (g : Fin m → AlgElem E.toFinAlgebra),
          z ∈ List.ofFn g → ∃ i : Fin m, g i = z := by
        intro m
        induction m with
        | zero => intro _ h; exact False.elim (List.not_mem_nil h)
        | succ m ihm =>
            intro g h
            rw [ofFn_succ] at h
            cases h with
            | head => exact ⟨0, rfl⟩
            | tail _ h' =>
                obtain ⟨j, hj⟩ := ihm (fun i => g i.succ) h'
                exact ⟨j.succ, hj⟩
      obtain ⟨i, hi⟩ := hIn Q.natDegree roots hz
      rw [← hi]
      have hEv : rE.eval (roots i) = evalPolyAlg r (roots i) := by
        rw [evalPolyAlg_eq_evalPolyRing_rc]; rfl
      rw [hEv, hRZero i]
    have hBound := nodup_zeros_length_lt_degreeCount rE hRENz rsList hRsNodup hRsZeros
    rw [length_ofFn, ← DensePolynomial.natDegree_add_one_eq_degreeCount hRENz, hREDeg] at hBound
    have hDegQ : Q.natDegree = m.natDegree + r.natDegree := by
      rw [poly_natDegree_of_eval_eq_rc hK (q := m * r) fun t => (hDvd t).trans (DensePolynomial.eval_mul m r t).symm,
        poly_natDegree_mul_rc hmNz hrNz]
    omega0

/-! ## Section 2: Galois restriction homomorphism and solvability transfer -/

/-- Any `K`-algebra homomorphism out of a finite field extension `M` into a finite field
extension `L` is automatically injective, hence yields an `AlgEmbedding`. -/
def algEmbeddingOfFieldHom {K : Type*} [ExplicitField K] [DecidableEq K]
    {dM N : Nat} {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (φ : AlgHom M.toFinAlgebra L.toFinAlgebra) :
    AlgEmbedding M.toFinAlgebra L.toFinAlgebra where
  toAlgHom := φ
  injective := fun hEq =>
    RingMap.injective_of_field φ.ringMap
      (fun h1 => L.one_ne_zero (congrArg AlgElem.val h1)) hEq

/-- Constructive restriction homomorphism `Gal(L / K) → Gal(M / K)` induced by an embedding
`emb : M ↪ L` of a finite Galois subfield `(M, G_M)` into `(L, G_L)`. -/
def galoisRestrictionHom {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dM N : Nat}
    {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G_M : AutoGroup M) (hGalM : G_M.IsGalois)
    (G_L : AutoGroup L) (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) :
    { φ : FinGroupHom G_L.toFinGroup G_M.toFinGroup //
      (∀ (σ : Fin G_L.order) (x : AlgElem M.toFinAlgebra),
        (G_L.aut σ).toFun (emb.toFun x) = emb.toFun ((G_M.aut (φ.toFun σ)).toFun x)) ∧
      (∀ σ : Fin G_L.order, φ.toFun σ = G_M.id ↔ (G_L.stabilizer emb).mem σ = true) } :=
  let prim := G_M.primitive_element hK hGalM (AlgEmbedding.id M.toFinAlgebra)
  let m := prim.minPoly
  have hmNz : m.isZero = false := prim.minPoly_ne_zero
  have hmDeg : 1 ≤ m.natDegree := prim.minPoly_deg_pos
  have hmIrr : PolyIrreducible m := prim.minPoly_irred
  let genM : AlgElem M.toFinAlgebra := prim.iso.toHom.toFun (monogenicGen hK m hmNz hmDeg hmIrr)
  have hGenRoot : evalPolyAlg m genM = 0 := by
    dsimp only [genM]
    rw [← evalPolyAlg_hom prim.iso.toHom m, evalPolyAlg_monogenicGen hK m hmNz hmDeg hmIrr,
      prim.iso.toHom.map_zero]
  have hGenExt : ∀ {dA : Nat} {A : FinAlgebra K dA} (ψ1 ψ2 : AlgHom M.toFinAlgebra A),
      ψ1.toFun genM = ψ2.toFun genM → ∀ x : AlgElem M.toFinAlgebra, ψ1.toFun x = ψ2.toFun x := by
    intro dA A ψ1 ψ2 hEq x
    have hAll := monogenicHom_ext hK m hmNz hmDeg hmIrr
      (ψ1.comp prim.iso.toHom) (ψ2.comp prim.iso.toHom) hEq (prim.iso.invHom.toFun x)
    change ψ1.toFun (prim.iso.toHom.toFun (prim.iso.invHom.toFun x)) =
      ψ2.toFun (prim.iso.toHom.toFun (prim.iso.invHom.toFun x)) at hAll
    rwa [prim.iso.right_inv] at hAll
  have hOrbitDistinct : ∀ g1 g2 : Fin G_M.order,
      (G_M.aut g1).toFun genM = (G_M.aut g2).toFun genM → g1 = g2 := fun g1 g2 hEq =>
    G_M.faithful g1 g2 (hGenExt (G_M.aut g1) (G_M.aut g2) hEq)
  have hOrdM : G_M.order = dM := AutoGroup.order_eq_of_isGalois hK G_M hGalM
  -- Every root of `m` in `L` equals `emb ((G_M.aut g) genM)` for some `g`.
  have hRootInOrbit : ∀ z : AlgElem L.toFinAlgebra, evalPolyAlg m z = 0 →
      ∃ g : Fin G_M.order, z = emb.toFun ((G_M.aut g).toFun genM) := fun z hz => by
    cases decideExistsFin (fun g : Fin G_M.order => z = emb.toFun ((G_M.aut g).toFun genM)) with
    | isTrue hHit => exact hHit
    | isFalse hHit =>
      exfalso
      let orbit : Fin G_M.order → AlgElem L.toFinAlgebra := fun g => emb.toFun ((G_M.aut g).toFun genM)
      let zs : List (AlgElem L.toFinAlgebra) := z :: List.ofFn orbit
      have hOrbitInj : ∀ g1 g2 : Fin G_M.order, g1 ≠ g2 → orbit g1 ≠ orbit g2 := fun g1 g2 hne hEq =>
        hne (hOrbitDistinct g1 g2 (emb.injective hEq))
      have hInOfFn : ∀ {n : Nat} (f : Fin n → AlgElem L.toFinAlgebra) (u : AlgElem L.toFinAlgebra),
          u ∈ List.ofFn f → ∃ i : Fin n, f i = u := by
        intro n
        induction n with
        | zero => intro _ _ h; exact False.elim (List.not_mem_nil h)
        | succ n ihn =>
            intro f u h
            rw [ofFn_succ] at h
            cases h with
            | head => exact ⟨0, rfl⟩
            | tail _ h' =>
                obtain ⟨j, hj⟩ := ihn (fun i => f i.succ) u h'
                exact ⟨j.succ, hj⟩
      have hOfFnNodup : ∀ (n : Nat) (f : Fin n → AlgElem L.toFinAlgebra),
          (∀ i j : Fin n, i ≠ j → f i ≠ f j) → (List.ofFn f).Nodup := by
        intro n
        induction n with
        | zero => intro _ _; exact List.Pairwise.nil
        | succ n ihn =>
            intro f hf
            rw [ofFn_succ]
            apply List.Pairwise.cons
            · intro y hy hEq
              obtain ⟨j, hj⟩ := hInOfFn (fun i => f i.succ) y hy
              exact hf 0 j.succ (fun h0 => zero_ne_succ_rc j.val (congrArg Fin.val h0)) (hEq.trans hj.symm)
            · exact ihn (fun i => f i.succ) (fun i j hij => hf i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
      have hZsNodup : zs.Nodup := by
        apply List.Pairwise.cons
        · intro y hy hEq
          obtain ⟨g, hg⟩ := hInOfFn orbit y hy
          exact hHit ⟨g, hEq.trans hg.symm⟩
        · exact hOfFnNodup G_M.order orbit hOrbitInj
      let mL : DensePolynomial (AlgElem L.toFinAlgebra) := mapDensePoly (AlgElem.scalar (A := L.toFinAlgebra)) m
      have hDropL : ∀ cs : List K,
          (cs.map (AlgElem.scalar (A := L.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
            (cs.dropWhile (fun x => decide (x = 0))).map (AlgElem.scalar (A := L.toFinAlgebra)) := by
        intro cs
        induction cs with
        | nil => rfl
        | cons a rest ih =>
            rw [List.map_cons]
            change (match decide (AlgElem.scalar (A := L.toFinAlgebra) a = 0) with
                | true => (rest.map _).dropWhile _ | false => _ :: rest.map _) =
              (match decide (a = 0) with | true => rest.dropWhile _ | false => a :: rest).map _
            by_cases ha : a = 0
            · subst ha
              rw [decide_eq_true_rc AlgElem.scalar_zero, decide_eq_true_rc (rfl : (0 : K) = 0)]; exact ih
            · have hs : AlgElem.scalar (A := L.toFinAlgebra) a ≠ 0 := fun h0 =>
                ha (L.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
              rw [decide_eq_false_rc hs, decide_eq_false_rc ha]; rfl
      have hmLNz : mL.isZero = false := by
        have hEq : mL.isZero = m.isZero := by
          unfold DensePolynomial.isZero DensePolynomial.normalize mL mapDensePoly
          dsimp only; rw [hDropL]
          cases m.coeffs.dropWhile (fun x => decide (x = 0)) with
          | nil => rfl
          | cons _ _ => rfl
        rw [hEq, hmNz]
      have hmLDeg : mL.natDegree = m.natDegree := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize mL mapDensePoly
        dsimp only; rw [hDropL, length_map]
      have hZsZeros : ∀ u ∈ zs, mL.eval u = 0 := by
        intro u hu
        have hEv : mL.eval u = evalPolyAlg m u := by rw [evalPolyAlg_eq_evalPolyRing_rc]; rfl
        rw [hEv]
        dsimp only [zs] at hu
        cases hu with
        | head => exact hz
        | tail _ h' =>
            obtain ⟨g, hg⟩ := hInOfFn orbit u h'
            rw [← hg]
            dsimp only [orbit]
            rw [← evalPolyAlg_hom emb.toAlgHom m, ← evalPolyAlg_hom (G_M.aut g) m,
              hGenRoot, (G_M.aut g).map_zero, emb.toAlgHom.map_zero]
      have hBound := nodup_zeros_length_lt_degreeCount mL hmLNz zs hZsNodup hZsZeros
      change (List.ofFn orbit).length + 1 < mL.degreeCount at hBound
      rw [length_ofFn, ← DensePolynomial.natDegree_add_one_eq_degreeCount hmLNz, hmLDeg,
        prim.minPoly_deg_eq, hOrdM] at hBound
      exact Nat.lt_irrefl (dM + 1) hBound
  have hMatch : ∀ σ : Fin G_L.order,
      ∃ g : Fin G_M.order, (G_L.aut σ).toFun (emb.toFun genM) = emb.toFun ((G_M.aut g).toFun genM) := fun σ =>
    hRootInOrbit ((G_L.aut σ).toFun (emb.toFun genM)) (by
      rw [← evalPolyAlg_hom (G_L.aut σ) m, ← evalPolyAlg_hom emb.toAlgHom m,
        hGenRoot, emb.toAlgHom.map_zero, (G_L.aut σ).map_zero])
  let mapFn (σ : Fin G_L.order) : Fin G_M.order :=
    (findFinMatchRC (fun g : Fin G_M.order =>
      (G_L.aut σ).toFun (emb.toFun genM) = emb.toFun ((G_M.aut g).toFun genM)) (hMatch σ)).val
  have hSpecGen : ∀ σ : Fin G_L.order,
      (G_L.aut σ).toFun (emb.toFun genM) = emb.toFun ((G_M.aut (mapFn σ)).toFun genM) := fun σ =>
    (findFinMatchRC (fun g : Fin G_M.order =>
      (G_L.aut σ).toFun (emb.toFun genM) = emb.toFun ((G_M.aut g).toFun genM)) (hMatch σ)).property
  have hSpec : ∀ (σ : Fin G_L.order) (x : AlgElem M.toFinAlgebra),
      (G_L.aut σ).toFun (emb.toFun x) = emb.toFun ((G_M.aut (mapFn σ)).toFun x) := fun σ =>
    hGenExt ((G_L.aut σ).comp emb.toAlgHom) (emb.toAlgHom.comp (G_M.aut (mapFn σ))) (hSpecGen σ)
  let φ : FinGroupHom G_L.toFinGroup G_M.toFinGroup :=
    { toFun := mapFn
      map_mul := fun a b => hOrbitDistinct _ _ (emb.injective (by
        rw [← hSpec (G_L.mul a b) genM, G_L.aut_mul, hSpec b genM, hSpec a ((G_M.aut (mapFn b)).toFun genM),
          ← G_M.aut_mul])) }
  ⟨φ, hSpec, fun σ => by
    constructor
    · intro hId
      refine (G_L.mem_stabilizer_iff emb σ).mpr fun x => ?_
      rw [hSpec σ x]; change emb.toFun ((G_M.aut (φ.toFun σ)).toFun x) = emb.toFun x
      rw [hId, G_M.aut_id]
    · intro hStab
      apply hOrbitDistinct
      apply emb.injective
      rw [← hSpec σ genM, (G_L.mem_stabilizer_iff emb σ).mp hStab genM, G_M.aut_id]⟩

/-- When `M ↪ L` is a finite Galois subfield `(M, G_M)` inside `(L, G_L)`, the stabilizer
`G_L.stabilizer emb` is normal in `G_L`. -/
theorem stabilizer_normal_of_galois {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dM N : Nat}
    {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G_M : AutoGroup M) (hGalM : G_M.IsGalois)
    (G_L : AutoGroup L) (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) :
    (G_L.stabilizer emb).Normal (Subgroup.top G_L.toFinGroup) := by
  let res := galoisRestrictionHom hK G_M hGalM G_L emb
  refine ⟨fun _ _ => rfl, fun g h _ hh => ?_⟩
  apply (res.property.2 _).mp
  rw [res.val.map_mul, res.val.map_mul, (res.property.2 h).mpr hh, G_M.id_mul,
    res.val.map_inv, G_M.mul_inv]

/-- Injective quotient homomorphism `G_L / Stab(M) ↪ G_M` induced by `galoisRestrictionHom`. -/
def galoisQuotientRestrictionHom {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dM N : Nat}
    {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G_M : AutoGroup M) (hGalM : G_M.IsGalois)
    (G_L : AutoGroup L) (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra)
    (hNorm : (G_L.stabilizer emb).Normal (Subgroup.top G_L.toFinGroup)) :
    { ψ : FinGroupHom ((G_L.stabilizer emb).quotientGroup hNorm) G_M.toFinGroup //
      ∀ a b, ψ.toFun a = ψ.toFun b → a = b } :=
  let H := G_L.stabilizer emb
  let res := galoisRestrictionHom hK G_M hGalM G_L emb
  let φ := res.val
  have hKer : ∀ σ, φ.toFun σ = G_M.id ↔ H.mem σ = true := res.property.2
  have hCanonEq : ∀ g : Fin G_L.order, φ.toFun (H.canonRep g) = φ.toFun g := fun g => by
    have hMem := H.canonRep_mem_coset g
    have hId : φ.toFun (G_L.mul (G_L.inv g) (H.canonRep g)) = G_M.id := (hKer _).mpr hMem
    rw [φ.map_mul, φ.map_inv] at hId
    calc φ.toFun (H.canonRep g)
        = G_M.mul (φ.toFun g) (G_M.mul (G_M.inv (φ.toFun g)) (φ.toFun (H.canonRep g))) := by
            rw [← G_M.mul_assoc, G_M.mul_inv, G_M.id_mul]
      _ = G_M.mul (φ.toFun g) G_M.id := by rw [hId]
      _ = φ.toFun g := G_M.mul_id _
  let ψ : FinGroupHom (H.quotientGroup hNorm) G_M.toFinGroup :=
    { toFun := fun i => φ.toFun (H.cosetRep i)
      map_mul := fun i j => by
        change φ.toFun (H.cosetRep (H.cosetIdx (G_L.mul (H.cosetRep i) (H.cosetRep j)))) =
          G_M.mul (φ.toFun (H.cosetRep i)) (φ.toFun (H.cosetRep j))
        rw [H.cosetRep_cosetIdx, hCanonEq, φ.map_mul] }
  ⟨ψ, fun i j hEq => by
    have hDiffId : φ.toFun (G_L.mul (G_L.inv (H.cosetRep i)) (H.cosetRep j)) = G_M.id := by
      rw [φ.map_mul, φ.map_inv]; change G_M.mul (G_M.inv (ψ.toFun i)) (ψ.toFun j) = G_M.id
      rw [hEq, G_M.inv_mul]
    have hMem : H.mem (G_L.mul (G_L.inv (H.cosetRep i)) (H.cosetRep j)) = true := (hKer _).mp hDiffId
    have hIdxEq : H.cosetIdx (H.cosetRep i) = H.cosetIdx (H.cosetRep j) := (H.cosetIdx_eq_iff _ _).mpr hMem
    have hi := H.cosetIdx_cosetRep i
    have hj := H.cosetIdx_cosetRep j
    rw [hi, hj] at hIdxEq; exact hIdxEq⟩

/-- **Solvability descends to Galois subfields**: if `(L, G_L)` is Galois and embeds into a
solvable Galois extension `(M, G_M)`, then `G_L` is solvable at the same derived depth. -/
theorem galois_solvable_of_embedding {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dL dM : Nat}
    {L : FinFieldExt K dL} {M : FinFieldExt K dM}
    (G_L : AutoGroup L) (hGalL : G_L.IsGalois)
    (G_M : AutoGroup M) (hGalM : G_M.IsGalois)
    (emb : AlgEmbedding L.toFinAlgebra M.toFinAlgebra)
    {s : Nat} (hSolvM : Action.Trivial (derivedAt G_M.regularAction s)) :
    Action.Trivial (derivedAt G_L.regularAction s) := by
  let H := G_M.stabilizer emb
  have hNorm : H.Normal (Subgroup.top G_M.toFinGroup) :=
    stabilizer_normal_of_galois hK G_L hGalL G_M emb
  let qRes := galoisQuotientRestrictionHom hK G_L hGalL G_M emb hNorm
  have hIndexEq : H.index = G_L.order := by
    have hLag := H.index_mul_card
    have hArt := G_M.artin_card_mul_fixedDim hK H
    have hOrdM : G_M.order = dM := AutoGroup.order_eq_of_isGalois hK G_M hGalM
    have hOrdL : G_L.order = dL := AutoGroup.order_eq_of_isGalois hK G_L hGalL
    have hDimL : dL = G_M.fixedDim H := G_M.dim_eq_fixedDim_stabilizer hK hGalM emb
    rw [hOrdM, Nat.mul_comm] at hLag
    have h1 := Nat.eq_of_mul_eq_mul_left H.card_pos (hLag.trans hArt.symm)
    rw [hOrdL, hDimL]; exact h1
  let qOrd := (H.quotientGroup hNorm).order
  have hSurj : ∀ y : Fin G_L.order, ∃ i : Fin qOrd, qRes.val.toFun i = y := by
    let fCast : Fin G_L.order → Fin G_L.order :=
      fun a => qRes.val.toFun ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hIndexEq.symm⟩
    have hfInj : ∀ a b : Fin G_L.order, fCast a = fCast b → a = b := fun a b hEq => by
      have h1 := qRes.property _ _ hEq
      exact Fin.ext (congrArg (Fin.val (n := H.index)) h1)
    intro y
    obtain ⟨a, ha⟩ := fin_surjective_of_injective fCast hfInj y
    exact ⟨⟨a.val, Nat.lt_of_lt_of_eq a.isLt hIndexEq.symm⟩, ha⟩
  have hSolvQ : Action.Trivial (derivedAt (H.quotientGroup hNorm).regularAction s) :=
    FinGroup.solvable_quotient H hNorm hSolvM
  exact FinGroup.solvable_of_surjective_hom qRes.val hSurj hSolvQ

/-- Any abelian `FinGroup` is solvable at derived depth `1`. -/
theorem FinGroup.solvable_of_abelian (G : FinGroup)
    (hAb : ∀ a b : Fin G.order, G.mul a b = G.mul b a) :
    Action.Trivial (derivedAt G.regularAction 1) := by
  apply (FinGroup.derivedAt_trivial_iff_derivedSeries_bot G 1).mpr
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
  have hLe : (Subgroup.derivedSubgroup (Subgroup.top G)).Le (Subgroup.bot G) := by
    apply Subgroup.derivedSubgroup_le_of_commIn
    intro a b _ _
    have hCommId : G.comm a b = G.id := by
      have h1 := G.mul_comm_eq a b
      rw [hAb b a] at h1
      have h2 : G.mul (G.mul a b) G.id = G.mul (G.mul a b) (G.comm a b) :=
        (G.mul_id (G.mul a b)).trans h1
      exact (G.mul_left_cancel h2).symm
    change decide (G.comm a b = G.id) = true
    rw [hCommId]; exact decide_eq_true_rc rfl
  intro g hg
  have hBot := hLe g hg
  exact of_decide_eq_true hBot

/-- **Abelian-stabilizer extension**: if `(M, G_M)` is solvable Galois (depth `s`),
`emb : M ↪ L` into `(L, G_L)`, and `G_L.stabilizer emb` is abelian, then `G_L` is
solvable at depth `s + 1`. -/
theorem galois_solvable_of_abelian_stabilizer {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dM N : Nat}
    {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G_M : AutoGroup M) (hGalM : G_M.IsGalois)
    (G_L : AutoGroup L) (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra)
    {s : Nat} (hSolvM : Action.Trivial (derivedAt G_M.regularAction s))
    (hAbStab : ∀ σ τ : Fin G_L.order,
      (G_L.stabilizer emb).mem σ = true → (G_L.stabilizer emb).mem τ = true →
      G_L.mul σ τ = G_L.mul τ σ) :
    Action.Trivial (derivedAt G_L.regularAction (s + 1)) := by
  let H := G_L.stabilizer emb
  have hNorm : H.Normal (Subgroup.top G_L.toFinGroup) :=
    stabilizer_normal_of_galois hK G_M hGalM G_L emb
  let qRes := galoisQuotientRestrictionHom hK G_M hGalM G_L emb hNorm
  have hSolvQ : Action.Trivial (derivedAt (H.quotientGroup hNorm).regularAction s) :=
    FinGroup.solvable_of_injective_hom qRes.val (fun h => qRes.property _ _ h) hSolvM
  have hSolvH : Action.Trivial (derivedAt H.toFinGroup.regularAction 1) := by
    apply FinGroup.solvable_of_abelian
    intro a b
    apply H.incl_injective
    rw [H.incl_mul, H.incl_mul]
    exact hAbStab (H.incl a) (H.incl b) (H.incl_mem a) (H.incl_mem b)
  exact FinGroup.solvable_of_normal_extension H hNorm hSolvH hSolvQ

/-! ## Section 3: Galois compositum of `(M, G_M)` with a polynomial `g ∈ K[X]` -/

set_option genInjectivity false in
/-- Result of forming the Galois compositum of `(M, G_M)` with the splitting field of `g ∈ K[X]`. -/
structure GaloisCompositumData {K : Type u} [ExplicitField K] [DecidableEq K]
    {dM : Nat} (M : FinFieldExt K dM) (g : DensePolynomial K) where
  /-- The squarefree defining polynomial `Q = squarefreePart (p_M * g)`. -/
  poly : DensePolynomial K
  /-- Nonzeroness of `poly`. -/
  poly_nz : poly.isZero = false
  /-- Squarefreeness of `poly`. -/
  poly_sq : (gcd poly (derivative poly)).natDegree = 0
  /-- Splitting field data for `poly`. -/
  split : SplittingFieldData poly
  /-- Distinctness of `split.roots`. -/
  roots_nodup : ∀ i j : Fin poly.natDegree, i ≠ j → split.roots i ≠ split.roots j
  /-- Embedding of `M` into `split.field`. -/
  emb : AlgEmbedding M.toFinAlgebra split.field.toFinAlgebra
  /-- Every root of `poly` is either fixed by `Stab(emb)` (in `emb(M)`) or a root of `g`. -/
  root_dichotomy : ∀ i : Fin poly.natDegree,
    (∃ x : AlgElem M.toFinAlgebra, split.roots i = emb.toFun x) ∨
    evalPolyAlg g (split.roots i) = 0
  /-- Every irreducible divisor of `g` divides `poly` (hence has a root among `split.roots`). -/
  g_irred_dvd : ∀ {h : DensePolynomial K},
    h.isZero = false → 1 ≤ h.natDegree → PolyIrreducible h →
    (∃ q : DensePolynomial K, ∀ x : K, g.eval x = h.eval x * q.eval x) →
    ∃ r : DensePolynomial K, r.isZero = false ∧ ∀ x : K, poly.eval x = h.eval x * r.eval x

/-- Construct the Galois compositum of a finite Galois extension `(M, G_M)` with the splitting
field of any nonzero polynomial `g ∈ K[X]`. -/
def galoisCompositum {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    {dM : Nat} {M : FinFieldExt K dM} (G_M : AutoGroup M) (hGalM : G_M.IsGalois)
    (g : DensePolynomial K) (hgNz : g.isZero = false) :
    GaloisCompositumData M g :=
  let prim := G_M.primitive_element hK hGalM (AlgEmbedding.id M.toFinAlgebra)
  let m := prim.minPoly
  have hmNz : m.isZero = false := prim.minPoly_ne_zero
  have hmDeg : 1 ≤ m.natDegree := prim.minPoly_deg_pos
  have hmIrr : PolyIrreducible m := prim.minPoly_irred
  have hMgNz : (m * g).isZero = false := DensePolynomial.isZero_mul_eq_false hmNz hgNz
  let sq := squarefreePart hK facK (m * g) hMgNz
  let Q := sq.poly
  have hQNz : Q.isZero = false := sq.isZero_false
  have hQSq : (gcd Q (derivative Q)).natDegree = 0 := sq.squarefree
  let S := splittingFieldOfSquarefree hK facK Q hQNz hQSq
  have hNodup : ∀ i j : Fin Q.natDegree, i ≠ j → S.roots i ≠ S.roots j :=
    roots_nodup_of_squarefree hK hQNz hQSq S.roots S.splits
  -- `m` divides `Q`, so `m` has a root in `S.field`, giving `emb : M ↪ S.field`.
  have hMDvdQ : ∃ r : DensePolynomial K, r.isZero = false ∧ ∀ x : K, Q.eval x = m.eval x * r.eval x :=
    sq.factor_dvd hmNz hmDeg hmIrr ⟨g, fun x => DensePolynomial.eval_mul m g x⟩
  have hExRootM : ∃ i : Fin Q.natDegree, evalPolyAlg m (S.roots i) = 0 :=
    Exists.elim hMDvdQ fun r hr =>
      exists_root_of_dvd_splits hK S.field hmNz hmDeg hr.1 hr.2 S.roots S.splits hNodup
  let iM := findFinMatchRC (fun i : Fin Q.natDegree => evalPolyAlg m (S.roots i) = 0) hExRootM
  let α : AlgElem S.field.toFinAlgebra := S.roots iM.val
  have hAlphaRoot : evalPolyAlg m α = 0 := iM.property
  let homM : AlgHom M.toFinAlgebra S.field.toFinAlgebra :=
    (monogenicHom hK m hmNz hmDeg hmIrr α hAlphaRoot).comp prim.iso.invHom
  let embM : AlgEmbedding M.toFinAlgebra S.field.toFinAlgebra := algEmbeddingOfFieldHom homM
  -- Any root of `m` in `S.field` lies in `embM(M)` (since `G_M` has `dM = deg m` distinct images of `genM`).
  let genM : AlgElem M.toFinAlgebra := prim.iso.toHom.toFun (monogenicGen hK m hmNz hmDeg hmIrr)
  have hGenRoot : evalPolyAlg m genM = 0 := by
    dsimp only [genM]
    rw [← evalPolyAlg_hom prim.iso.toHom m, evalPolyAlg_monogenicGen hK m hmNz hmDeg hmIrr,
      prim.iso.toHom.map_zero]
  have hGenExt : ∀ {dA : Nat} {A : FinAlgebra K dA} (ψ1 ψ2 : AlgHom M.toFinAlgebra A),
      ψ1.toFun genM = ψ2.toFun genM → ∀ x : AlgElem M.toFinAlgebra, ψ1.toFun x = ψ2.toFun x := by
    intro dA A ψ1 ψ2 hEq x
    have hAll := monogenicHom_ext hK m hmNz hmDeg hmIrr
      (ψ1.comp prim.iso.toHom) (ψ2.comp prim.iso.toHom) hEq (prim.iso.invHom.toFun x)
    change ψ1.toFun (prim.iso.toHom.toFun (prim.iso.invHom.toFun x)) =
      ψ2.toFun (prim.iso.toHom.toFun (prim.iso.invHom.toFun x)) at hAll
    rwa [prim.iso.right_inv] at hAll
  have hOrbitDistinct : ∀ g1 g2 : Fin G_M.order,
      (G_M.aut g1).toFun genM = (G_M.aut g2).toFun genM → g1 = g2 := fun g1 g2 hEq =>
    G_M.faithful g1 g2 (hGenExt (G_M.aut g1) (G_M.aut g2) hEq)
  have hOrdM : G_M.order = dM := AutoGroup.order_eq_of_isGalois hK G_M hGalM
  have hRootMInEmb : ∀ z : AlgElem S.field.toFinAlgebra, evalPolyAlg m z = 0 →
      ∃ x : AlgElem M.toFinAlgebra, z = embM.toFun x := fun z hz => by
    cases decideExistsFin (fun h : Fin G_M.order => z = embM.toFun ((G_M.aut h).toFun genM)) with
    | isTrue hHit => obtain ⟨h, hh⟩ := hHit; exact ⟨(G_M.aut h).toFun genM, hh⟩
    | isFalse hHit =>
      exfalso
      let orbit : Fin G_M.order → AlgElem S.field.toFinAlgebra := fun h => embM.toFun ((G_M.aut h).toFun genM)
      let zs : List (AlgElem S.field.toFinAlgebra) := z :: List.ofFn orbit
      have hOrbitInj : ∀ g1 g2 : Fin G_M.order, g1 ≠ g2 → orbit g1 ≠ orbit g2 := fun g1 g2 hne hEq =>
        hne (hOrbitDistinct g1 g2 (embM.injective hEq))
      have hInOfFn : ∀ {n : Nat} (f : Fin n → AlgElem S.field.toFinAlgebra) (u : AlgElem S.field.toFinAlgebra),
          u ∈ List.ofFn f → ∃ i : Fin n, f i = u := by
        intro n
        induction n with
        | zero => intro _ _ h; exact False.elim (List.not_mem_nil h)
        | succ n ihn =>
            intro f u h
            rw [ofFn_succ] at h
            cases h with
            | head => exact ⟨0, rfl⟩
            | tail _ h' =>
                obtain ⟨j, hj⟩ := ihn (fun i => f i.succ) u h'
                exact ⟨j.succ, hj⟩
      have hOfFnNodup : ∀ (n : Nat) (f : Fin n → AlgElem S.field.toFinAlgebra),
          (∀ i j : Fin n, i ≠ j → f i ≠ f j) → (List.ofFn f).Nodup := by
        intro n
        induction n with
        | zero => intro _ _; exact List.Pairwise.nil
        | succ n ihn =>
            intro f hf
            rw [ofFn_succ]
            apply List.Pairwise.cons
            · intro y hy hEq
              obtain ⟨j, hj⟩ := hInOfFn (fun i => f i.succ) y hy
              exact hf 0 j.succ (fun h0 => zero_ne_succ_rc j.val (congrArg Fin.val h0)) (hEq.trans hj.symm)
            · exact ihn (fun i => f i.succ) (fun i j hij => hf i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
      have hZsNodup : zs.Nodup := by
        apply List.Pairwise.cons
        · intro y hy hEq
          obtain ⟨h, hh⟩ := hInOfFn orbit y hy
          exact hHit ⟨h, hEq.trans hh.symm⟩
        · exact hOfFnNodup G_M.order orbit hOrbitInj
      let mS : DensePolynomial (AlgElem S.field.toFinAlgebra) :=
        mapDensePoly (AlgElem.scalar (A := S.field.toFinAlgebra)) m
      have hDropS : ∀ cs : List K,
          (cs.map (AlgElem.scalar (A := S.field.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
            (cs.dropWhile (fun x => decide (x = 0))).map (AlgElem.scalar (A := S.field.toFinAlgebra)) := by
        intro cs
        induction cs with
        | nil => rfl
        | cons a rest ih =>
            rw [List.map_cons]
            change (match decide (AlgElem.scalar (A := S.field.toFinAlgebra) a = 0) with
                | true => (rest.map _).dropWhile _ | false => _ :: rest.map _) =
              (match decide (a = 0) with | true => rest.dropWhile _ | false => a :: rest).map _
            by_cases ha : a = 0
            · subst ha
              rw [decide_eq_true_rc AlgElem.scalar_zero, decide_eq_true_rc (rfl : (0 : K) = 0)]; exact ih
            · have hs : AlgElem.scalar (A := S.field.toFinAlgebra) a ≠ 0 := fun h0 =>
                ha (S.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
              rw [decide_eq_false_rc hs, decide_eq_false_rc ha]; rfl
      have hmSNz : mS.isZero = false := by
        have hEq : mS.isZero = m.isZero := by
          unfold DensePolynomial.isZero DensePolynomial.normalize mS mapDensePoly
          dsimp only; rw [hDropS]
          cases m.coeffs.dropWhile (fun x => decide (x = 0)) with
          | nil => rfl
          | cons _ _ => rfl
        rw [hEq, hmNz]
      have hmSDeg : mS.natDegree = m.natDegree := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize mS mapDensePoly
        dsimp only; rw [hDropS, length_map]
      have hZsZeros : ∀ u ∈ zs, mS.eval u = 0 := by
        intro u hu
        have hEv : mS.eval u = evalPolyAlg m u := by rw [evalPolyAlg_eq_evalPolyRing_rc]; rfl
        rw [hEv]
        dsimp only [zs] at hu
        cases hu with
        | head => exact hz
        | tail _ h' =>
            obtain ⟨h, hh⟩ := hInOfFn orbit u h'
            rw [← hh]
            dsimp only [orbit]
            rw [← evalPolyAlg_hom embM.toAlgHom m, ← evalPolyAlg_hom (G_M.aut h) m,
              hGenRoot, (G_M.aut h).map_zero, embM.toAlgHom.map_zero]
      have hBound := nodup_zeros_length_lt_degreeCount mS hmSNz zs hZsNodup hZsZeros
      change (List.ofFn orbit).length + 1 < mS.degreeCount at hBound
      rw [length_ofFn, ← DensePolynomial.natDegree_add_one_eq_degreeCount hmSNz, hmSDeg,
        prim.minPoly_deg_eq, hOrdM] at hBound
      exact Nat.lt_irrefl (dM + 1) hBound
  { poly := Q
    poly_nz := hQNz
    poly_sq := hQSq
    split := S
    roots_nodup := hNodup
    emb := embM
    root_dichotomy := fun i => by
      have hQ0 : evalPolyAlg Q (S.roots i) = 0 := by
        rw [S.splits (S.roots i), ringProdFin_zero_of_exists_rc (fun j => S.roots i - S.roots j) i (sub_self _),
          mul_zero]
      have hMg0 : evalPolyAlg (m * g) (S.roots i) = 0 := (sq.eval_zero_iff S.field (S.roots i)).mp hQ0
      rw [evalPolyAlg_mul] at hMg0
      cases field_mul_eq_zero_rc hMg0 with
      | inl hm0 => exact Or.inl (hRootMInEmb (S.roots i) hm0)
      | inr hg0 => exact Or.inr hg0
    g_irred_dvd := fun hhNz hhDeg hhIrr hhDvd =>
      sq.factor_dvd hhNz hhDeg hhIrr (Exists.elim hhDvd fun q hq =>
        ⟨m * q, fun x => by
          rw [DensePolynomial.eval_mul, hq x, DensePolynomial.eval_mul]; ring1⟩) }

/-! ## Section 4: Adjoining prime roots of unity preserves solvability -/

/-- Explicit monic binomial `X^n - c` in `DensePolynomial R` (for `1 ≤ n`). -/
@[expose] def monicBinomial {R : Type*} [CommRing R] (n : Nat) (c : R) : DensePolynomial R :=
  ⟨(1 : R) :: (List.replicate (n - 1) (0 : R) ++ [-c])⟩

/-- Pointwise evaluation of `monicBinomial n c` is `x^n - c` for `1 ≤ n`. -/
theorem eval_monicBinomial {R : Type*} [CommRing R] {n : Nat} (hn : 1 ≤ n) (c x : R) :
    (monicBinomial n c).eval x = x ^ n - c := by
  have hRep : ∀ (k : Nat) (acc : R),
      (List.replicate k (0 : R) ++ [-c]).foldl (fun a b => a * x + b) acc =
        acc * x ^ (k + 1) - c := by
    intro k
    induction k with
    | zero =>
        intro acc; change acc * x + (-c) = acc * x ^ 1 - c; ring1
    | succ k ih =>
        intro acc
        change (List.replicate k (0 : R) ++ [-c]).foldl (fun a b => a * x + b) (acc * x + 0) = _
        rw [ih (acc * x + 0), pow_succ]; ring1
  change (List.replicate (n - 1) (0 : R) ++ [-c]).foldl (fun a b => a * x + b) (0 * x + 1) = x ^ n - c
  rw [hRep (n - 1) (0 * x + 1)]
  have hSub : n - 1 + 1 = n := by omega0
  rw [hSub]; ring1

/-- Algebra evaluation of `monicBinomial n c` over `K` is `x^n - scalar c` for `1 ≤ n`. -/
theorem evalPolyAlg_monicBinomial {K : Type*} [ExplicitField K] [DecidableEq K]
    {d : Nat} {A : FinAlgebra K d} {n : Nat} (hn : 1 ≤ n) (c : K) (x : AlgElem A) :
    evalPolyAlg (monicBinomial n c) x = x ^ n - AlgElem.scalar c := by
  have hRep : ∀ (k : Nat) (acc : AlgElem A),
      (List.replicate k (0 : K) ++ [-c]).foldl (fun a b => a * x + AlgElem.scalar b) acc =
        acc * x ^ (k + 1) - AlgElem.scalar c := by
    intro k
    induction k with
    | zero =>
        intro acc
        change acc * x + AlgElem.scalar (-c) = acc * x ^ 1 - AlgElem.scalar c
        rw [AlgElem.scalar_neg]; ring1
    | succ k ih =>
        intro acc
        change (List.replicate k (0 : K) ++ [-c]).foldl (fun a b => a * x + AlgElem.scalar b)
          (acc * x + AlgElem.scalar 0) = _
        rw [ih, AlgElem.scalar_zero, pow_succ]; ring1
  change (List.replicate (n - 1) (0 : K) ++ [-c]).foldl (fun a b => a * x + AlgElem.scalar b)
    (0 * x + AlgElem.scalar 1) = x ^ n - AlgElem.scalar c
  rw [hRep (n - 1) (0 * x + AlgElem.scalar 1), AlgElem.scalar_one]
  have hSub : n - 1 + 1 = n := by omega0
  rw [hSub]; ring1

/-- `monicBinomial n c` is nonzero, monic, and of degree `n` for `1 ≤ n` over a `CharZeroField K`. -/
theorem monicBinomial_props {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {n : Nat} (hn : 1 ≤ n) (c : K) :
    (monicBinomial n c).isZero = false ∧
    (monicBinomial n c).natDegree = n ∧
    (monicBinomial n c).leadingCoeff = 1 := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero_of_charZero hK
  have hNorm : (monicBinomial n c).normalize = monicBinomial n c := by
    unfold DensePolynomial.normalize monicBinomial
    dsimp only
    change (⟨match decide ((1 : K) = 0) with
        | true => (List.replicate (n - 1) (0 : K) ++ [-c]).dropWhile _
        | false => (1 : K) :: (List.replicate (n - 1) (0 : K) ++ [-c])⟩ : DensePolynomial K) = _
    rw [decide_eq_false_rc h1]
  have hLen : (List.replicate (n - 1) (0 : K) ++ [-c]).length = n := by
    rw [List.length_append, List.length_replicate]; change (n - 1) + 1 = n; omega0
  refine ⟨?_, ?_, ?_⟩
  · unfold DensePolynomial.isZero; rw [hNorm]; rfl
  · unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]
    change ((1 : K) :: (List.replicate (n - 1) (0 : K) ++ [-c])).length - 1 = n
    rw [List.length_cons, hLen]; omega0
  · unfold DensePolynomial.leadingCoeff; rw [hNorm]; rfl

/-- Any root `ζ ≠ 1` of `X^p - 1` (`p` prime) generates all `p` roots `{1, ζ, ..., ζ^{p-1}}` of `X^p - 1`. -/
theorem prime_root_of_unity_generates {K : Type*} [ExplicitField K] [DecidableEq K]
    {dE : Nat} (E : FinFieldExt K dE)
    {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (ζ : AlgElem E.toFinAlgebra) (hZetaPow : ζ ^ p = 1) (hZetaNe : ζ ≠ 1) :
    (∀ a b : Fin p, ζ ^ a.val = ζ ^ b.val → a = b) ∧
    (∀ ω : AlgElem E.toFinAlgebra, ω ^ p = 1 → ∃ k : Fin p, ω = ζ ^ k.val) := by
  have hp2 : 2 ≤ p := Purelib.NumberTheory.Prime.two_le hp
  -- First show `ζ^d = 1` with `0 < d < p` is impossible (Euclidean descent).
  have hNoSmallOrder : ∀ d : Nat, 0 < d → d < p → ζ ^ d ≠ 1 := by
    intro d
    refine Nat.strongRec (motive := fun d => 0 < d → d < p → ζ ^ d ≠ 1) ?_ d
    intro d ih hdPos hdLt hZd
    by_cases hd1 : d = 1
    · rw [hd1, pow_one] at hZd; exact hZetaNe hZd
    · have hd2 : 2 ≤ d := by omega0
      let r := p % d
      have hrLt : r < d := Nat.mod_lt p hdPos
      have hrPos : 0 < r := by
        by_cases hr0 : r = 0
        · exfalso
          have hDiv : d ∣ p := ⟨p / d, by
            have hM := mod_add_div p d
            rw [show p % d = 0 from hr0, Nat.zero_add] at hM; exact hM.symm⟩
          have hOr := Purelib.NumberTheory.Prime.eq_one_or_self_of_dvd hp d hDiv
          cases hOr with
          | inl h1 => omega0
          | inr h2 => omega0
        · omega0
      have hZr : ζ ^ r = 1 := by
        have hM := mod_add_div p d
        have h1 : ζ ^ r * (ζ ^ d) ^ (p / d) = ζ ^ p := by
          rw [← pow_mul, ← pow_add, hM]
        rw [hZd, one_pow, mul_one, hZetaPow] at h1
        exact h1
      exact ih r hrLt hrPos (Nat.lt_trans hrLt hdLt) hZr
  have hPowInj : ∀ a b : Fin p, ζ ^ a.val = ζ ^ b.val → a = b := fun a b hEq => by
    by_cases hLt : a.val < b.val
    · exfalso
      have hDiff : ζ ^ (b.val - a.val) = 1 := by
        have hpNe0 : p ≠ 0 := by omega0
        have hZPowNz : ζ ^ a.val ≠ 0 := fun h0 => by
          have h10 : (1 : AlgElem E.toFinAlgebra) = 0 := by
            calc (1 : AlgElem E.toFinAlgebra) = (ζ ^ p) ^ a.val := by rw [hZetaPow, one_pow]
              _ = ζ ^ (p * a.val) := (pow_mul ζ p a.val).symm
              _ = ζ ^ (a.val * p) := by rw [Nat.mul_comm]
              _ = (ζ ^ a.val) ^ p := pow_mul ζ a.val p
              _ = (0 : AlgElem E.toFinAlgebra) ^ p := by rw [h0]
              _ = 0 := zero_pow hpNe0
          exact E.one_ne_zero (congrArg AlgElem.val h10)
        have hAdd : a.val + (b.val - a.val) = b.val := by omega0
        have hMul : ζ ^ a.val * ζ ^ (b.val - a.val) = ζ ^ a.val * 1 := by
          rw [← pow_add, hAdd, hEq, mul_one]
        calc ζ ^ (b.val - a.val) = (ζ ^ a.val)⁻¹ * (ζ ^ a.val * ζ ^ (b.val - a.val)) := by
              rw [← mul_assoc, field_inv_mul_cancel_rc hZPowNz, one_mul]
          _ = (ζ ^ a.val)⁻¹ * (ζ ^ a.val * 1) := by rw [hMul]
          _ = 1 := by rw [← mul_assoc, field_inv_mul_cancel_rc hZPowNz, one_mul]
      exact hNoSmallOrder (b.val - a.val) (by omega0) (by omega0) hDiff
    · by_cases hGt : b.val < a.val
      · exfalso
        have hDiff : ζ ^ (a.val - b.val) = 1 := by
          have hpNe0 : p ≠ 0 := by omega0
          have hZPowNz : ζ ^ b.val ≠ 0 := fun h0 => by
            have h10 : (1 : AlgElem E.toFinAlgebra) = 0 := by
              calc (1 : AlgElem E.toFinAlgebra) = (ζ ^ p) ^ b.val := by rw [hZetaPow, one_pow]
                _ = ζ ^ (p * b.val) := (pow_mul ζ p b.val).symm
                _ = ζ ^ (b.val * p) := by rw [Nat.mul_comm]
                _ = (ζ ^ b.val) ^ p := pow_mul ζ b.val p
                _ = (0 : AlgElem E.toFinAlgebra) ^ p := by rw [h0]
                _ = 0 := zero_pow hpNe0
            exact E.one_ne_zero (congrArg AlgElem.val h10)
          have hAdd : b.val + (a.val - b.val) = a.val := by omega0
          have hMul : ζ ^ b.val * ζ ^ (a.val - b.val) = ζ ^ b.val * 1 := by
            rw [← pow_add, hAdd, ← hEq, mul_one]
          calc ζ ^ (a.val - b.val) = (ζ ^ b.val)⁻¹ * (ζ ^ b.val * ζ ^ (a.val - b.val)) := by
                rw [← mul_assoc, field_inv_mul_cancel_rc hZPowNz, one_mul]
            _ = (ζ ^ b.val)⁻¹ * (ζ ^ b.val * 1) := by rw [hMul]
            _ = 1 := by rw [← mul_assoc, field_inv_mul_cancel_rc hZPowNz, one_mul]
        exact hNoSmallOrder (a.val - b.val) (by omega0) (by omega0) hDiff
      · exact Fin.ext (by omega0)
  refine ⟨hPowInj, fun ω hOm => ?_⟩
  cases decideExistsFin (fun k : Fin p => ω = ζ ^ k.val) with
  | isTrue hHit => exact hHit
  | isFalse hHit =>
    exfalso
    let pows : Fin p → AlgElem E.toFinAlgebra := fun k => ζ ^ k.val
    let zs : List (AlgElem E.toFinAlgebra) := ω :: List.ofFn pows
    have hInOfFn : ∀ {n : Nat} (f : Fin n → AlgElem E.toFinAlgebra) (u : AlgElem E.toFinAlgebra),
        u ∈ List.ofFn f → ∃ i : Fin n, f i = u := by
      intro n
      induction n with
      | zero => intro _ _ h; exact False.elim (List.not_mem_nil h)
      | succ n ihn =>
          intro f u h
          rw [ofFn_succ] at h
          cases h with
          | head => exact ⟨0, rfl⟩
          | tail _ h' =>
              obtain ⟨j, hj⟩ := ihn (fun i => f i.succ) u h'
              exact ⟨j.succ, hj⟩
    have hOfFnNodup : ∀ (n : Nat) (f : Fin n → AlgElem E.toFinAlgebra),
        (∀ i j : Fin n, i ≠ j → f i ≠ f j) → (List.ofFn f).Nodup := by
      intro n
      induction n with
      | zero => intro _ _; exact List.Pairwise.nil
      | succ n ihn =>
          intro f hf
          rw [ofFn_succ]
          apply List.Pairwise.cons
          · intro y hy hEq
            obtain ⟨j, hj⟩ := hInOfFn (fun i => f i.succ) y hy
            exact hf 0 j.succ (fun h0 => zero_ne_succ_rc j.val (congrArg Fin.val h0)) (hEq.trans hj.symm)
          · exact ihn (fun i => f i.succ) (fun i j hij => hf i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
    have hZsNodup : zs.Nodup := by
      apply List.Pairwise.cons
      · intro y hy hEq
        obtain ⟨k, hk⟩ := hInOfFn pows y hy
        exact hHit ⟨k, hEq.trans hk.symm⟩
      · exact hOfFnNodup p pows (fun a b hab hEq => hab (hPowInj a b hEq))
    let binE : DensePolynomial (AlgElem E.toFinAlgebra) := monicBinomial p (1 : AlgElem E.toFinAlgebra)
    have h1Nz : (1 : AlgElem E.toFinAlgebra) ≠ 0 := fun h0 => E.one_ne_zero (congrArg AlgElem.val h0)
    have hBinNorm : binE.normalize = binE := by
      unfold DensePolynomial.normalize binE monicBinomial
      dsimp only
      change (⟨match decide ((1 : AlgElem E.toFinAlgebra) = 0) with
          | true => _ | false => _⟩ : DensePolynomial (AlgElem E.toFinAlgebra)) = _
      rw [decide_eq_false_rc h1Nz]
    have hBinNz : binE.isZero = false := by unfold DensePolynomial.isZero; rw [hBinNorm]; rfl
    have hBinDeg : binE.natDegree = p := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hBinNorm]
      change ((1 : AlgElem E.toFinAlgebra) :: (List.replicate (p - 1) 0 ++ [-1])).length - 1 = p
      rw [List.length_cons, List.length_append, List.length_replicate]; change ((p - 1) + 1) + 1 - 1 = p; omega0
    have hZsZeros : ∀ u ∈ zs, binE.eval u = 0 := by
      intro u hu
      rw [eval_monicBinomial (by omega0 : 1 ≤ p)]
      dsimp only [zs] at hu
      cases hu with
      | head => rw [hOm, sub_self]
      | tail _ h' =>
          obtain ⟨k, hk⟩ := hInOfFn pows u h'
          rw [← hk]; dsimp only [pows]
          rw [← pow_mul, Nat.mul_comm k.val p, pow_mul, hZetaPow, one_pow, sub_self]
    have hBound := nodup_zeros_length_lt_degreeCount binE hBinNz zs hZsNodup hZsZeros
    change (List.ofFn pows).length + 1 < binE.degreeCount at hBound
    rw [length_ofFn, ← DensePolynomial.natDegree_add_one_eq_degreeCount hBinNz, hBinDeg] at hBound
    exact Nat.lt_irrefl (p + 1) hBound

set_option genInjectivity false in
/-- Result of adjoining a primitive `p`-th root of unity to a solvable Galois extension `M`. -/
structure PrimeZetaClosure {K : Type u} [ExplicitField K] [DecidableEq K]
    {dM : Nat} (M : FinFieldExt K dM) (s p : Nat) where
  /-- Degree of the enlarged Galois extension. -/
  dim : Nat
  /-- The enlarged finite field extension. -/
  field : FinFieldExt K dim
  /-- Galois automorphism group of `field`. -/
  autGroup : AutoGroup field
  /-- Galois certificate. -/
  isGalois : autGroup.IsGalois
  /-- Solvability certificate at depth `s + 1`. -/
  solvable : Action.Trivial (derivedAt autGroup.regularAction (s + 1))
  /-- Embedding of `M` into `field`. -/
  emb : AlgEmbedding M.toFinAlgebra field.toFinAlgebra
  /-- Primitive `p`-th root of unity `ζ ∈ field`. -/
  zeta : AlgElem field.toFinAlgebra
  /-- `ζ^p = 1`. -/
  zeta_pow : zeta ^ p = 1
  /-- `ζ ≠ 1`. -/
  zeta_ne_one : zeta ≠ 1
  /-- Every `p`-th root of unity in `field` is a power of `ζ`. -/
  zeta_generates : ∀ ω : AlgElem field.toFinAlgebra, ω ^ p = 1 → ∃ k : Fin p, ω = zeta ^ k.val

/-- **Prime cyclotomic solvable closure**: given a solvable Galois extension `(M, G_M)` (depth `s`)
and a prime `p`, builds a solvable Galois extension `(M_1, G_1)` (depth `s + 1`), an embedding
`M ↪ M_1`, and a primitive `p`-th root of unity `ζ ∈ M_1` generating all roots of `X^p - 1`. -/
def galois_solvable_adjoin_prime_zeta {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    {dM : Nat} {M : FinFieldExt K dM} (G_M : AutoGroup M) (hGalM : G_M.IsGalois)
    {s : Nat} (hSolvM : Action.Trivial (derivedAt G_M.regularAction s))
    {p : Nat} (hp : Purelib.NumberTheory.Prime p) :
    PrimeZetaClosure M s p :=
  have hp2 : 2 ≤ p := Purelib.NumberTheory.Prime.two_le hp
  have hp1 : 1 ≤ p := by omega0
  -- Factor `X^p - 1 = (X - 1) * Φ_p(X)`, where `Φ_p` has degree `p - 1 ≥ 1`.
  let bin : DensePolynomial K := monicBinomial p (1 : K)
  have hBinProps := monicBinomial_props hK hp1 (1 : K)
  let phiP : DensePolynomial K := ⟨List.replicate p (1 : K)⟩
  have hPhiProps : phiP.isZero = false ∧ phiP.natDegree = p - 1 := by
    have h1 : (1 : K) ≠ 0 := one_ne_zero_of_charZero hK
    have hNorm : phiP.normalize = phiP := by
      unfold DensePolynomial.normalize phiP
      dsimp only
      have hCons : List.replicate p (1 : K) = (1 : K) :: List.replicate (p - 1) (1 : K) := by
        cases p with
        | zero => omega0
        | succ k => rfl
      rw [hCons]
      change (⟨match decide ((1 : K) = 0) with | true => _ | false => _⟩ : DensePolynomial K) = _
      rw [decide_eq_false_rc h1]
    refine ⟨?_, ?_⟩
    · unfold DensePolynomial.isZero; rw [hNorm]
      cases p with | zero => omega0 | succ _ => rfl
    · unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]
      change (List.replicate p (1 : K)).length - 1 = p - 1
      rw [List.length_replicate]
  have hBinEq : ∀ x : K, bin.eval x = (monicBinomial 1 (1 : K)).eval x * phiP.eval x := fun x => by
    rw [eval_monicBinomial hp1, eval_monicBinomial (Nat.le_refl 1), pow_one]
    have hGeom : ∀ (k : Nat) (acc : K),
        (x - 1) * (List.replicate k (1 : K)).foldl (fun a c => a * x + c) acc =
          (x - 1) * acc * x ^ k + x ^ k - 1 := by
      intro k
      induction k with
      | zero =>
          intro acc; rw [List.replicate_zero]
          change (x - 1) * acc = (x - 1) * acc * x ^ 0 + x ^ 0 - 1; rw [pow_zero]; ring1
      | succ k ih =>
          intro acc
          change (x - 1) * (List.replicate k (1 : K)).foldl (fun a c => a * x + c) (acc * x + 1) = _
          rw [ih (acc * x + 1), pow_succ]; ring1
    have h0 := hGeom p 0
    change (x - 1) * phiP.eval x = _ at h0
    rw [h0]; ring1
  -- Take an irreducible factor `mPhi` of `phiP` (exists since `phiP.natDegree = p - 1 ≥ 1`).
  have hPhiDeg : 1 ≤ phiP.natDegree := by rw [hPhiProps.2]; omega0
  let facPhi := facK.firstIrredFactor phiP hPhiProps.1 hPhiDeg
  let mPhi := facPhi.val
  have hmPhiProps := facPhi.property
  -- Build compositum of `M` with `bin = X^p - 1`!
  let comp := galoisCompositum hK facK G_M hGalM bin hBinProps.1
  let S := comp.split
  have hMPhiDvdBin : ∃ q : DensePolynomial K, ∀ x : K, bin.eval x = mPhi.eval x * q.eval x :=
    Exists.elim hmPhiProps.2.2.2 fun q hq =>
      ⟨monicBinomial 1 (1 : K) * q, fun x => by
        rw [hBinEq x, hq.2 x, DensePolynomial.eval_mul]; ring1⟩
  have hMPhiDvdQ : ∃ r : DensePolynomial K, r.isZero = false ∧
      ∀ x : K, comp.poly.eval x = mPhi.eval x * r.eval x :=
    comp.g_irred_dvd hmPhiProps.1 hmPhiProps.2.1 hmPhiProps.2.2.1 hMPhiDvdBin
  have hExZetaIdx : ∃ i : Fin comp.poly.natDegree, evalPolyAlg mPhi (S.roots i) = 0 :=
    Exists.elim hMPhiDvdQ fun r hr =>
      exists_root_of_dvd_splits hK S.field hmPhiProps.1 hmPhiProps.2.1 hr.1 hr.2
        S.roots S.splits comp.roots_nodup
  let iZ := findFinMatchRC (fun i : Fin comp.poly.natDegree => evalPolyAlg mPhi (S.roots i) = 0) hExZetaIdx
  let ζ : AlgElem S.field.toFinAlgebra := S.roots iZ.val
  have hZetaMPhi : evalPolyAlg mPhi ζ = 0 := iZ.property
  have hZetaPhi : evalPolyAlg phiP ζ = 0 :=
    Exists.elim hmPhiProps.2.2.2 fun q hq => by
      rw [evalPolyAlg_eq_of_eval_eq hK (q := mPhi * q)
        (fun t => (hq.2 t).trans (DensePolynomial.eval_mul mPhi q t).symm),
        evalPolyAlg_mul, hZetaMPhi, zero_mul]
  have hZetaPow : ζ ^ p = 1 := by
    have hBin0 : evalPolyAlg bin ζ = 0 := by
      rw [evalPolyAlg_eq_of_eval_eq hK (q := monicBinomial 1 (1 : K) * phiP)
        (fun t => (hBinEq t).trans (DensePolynomial.eval_mul _ _ t).symm),
        evalPolyAlg_mul, hZetaPhi, mul_zero]
    rw [evalPolyAlg_monicBinomial hp1, AlgElem.scalar_one] at hBin0
    calc ζ ^ p = (ζ ^ p - 1) + 1 := by ring1
      _ = 0 + 1 := by rw [hBin0]
      _ = 1 := zero_add 1
  have hZetaNe : ζ ≠ 1 := fun h1 => by
    rw [h1] at hZetaPhi
    have hEvalOne : evalPolyAlg phiP (1 : AlgElem S.field.toFinAlgebra) = AlgElem.scalar (p : K) := by
      have hGo : ∀ (k : Nat) (acc : K),
          (List.replicate k (1 : K)).foldl (fun a c => a * (1 : AlgElem S.field.toFinAlgebra) + AlgElem.scalar c)
            (AlgElem.scalar acc) = AlgElem.scalar (acc + (k : K)) := by
        intro k
        induction k with
        | zero =>
            intro acc; rw [List.replicate_zero]
            change AlgElem.scalar acc = AlgElem.scalar (acc + (0 : Nat))
            rw [Nat.cast_zero, add_zero]
        | succ k ih =>
            intro acc
            change (List.replicate k (1 : K)).foldl _ (AlgElem.scalar acc * 1 + AlgElem.scalar 1) = _
            rw [mul_one, ← AlgElem.scalar_add, ih (acc + 1)]
            congr 1
            rw [Nat.cast_succ]
            ring1
      have h0 := hGo p 0
      rw [AlgElem.scalar_zero, zero_add] at h0
      exact h0
    rw [hEvalOne] at hZetaPhi
    exact hK p (by omega0) (S.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact hZetaPhi))
  have hZetaGen := prime_root_of_unity_generates S.field hp ζ hZetaPow hZetaNe
  -- Show `Stab(comp.emb)` is abelian: every `σ, τ ∈ Stab(comp.emb)` commutes on all `S.roots i`!
  have hAbStab : ∀ σ τ : Fin S.autGroup.order,
      (S.autGroup.stabilizer comp.emb).mem σ = true →
      (S.autGroup.stabilizer comp.emb).mem τ = true →
      S.autGroup.mul σ τ = S.autGroup.mul τ σ := fun σ τ hσ hτ => by
    apply S.autGroup.faithful
    apply S.gen_unique S.field
    intro i
    rw [S.autGroup.aut_mul, S.autGroup.aut_mul]
    cases comp.root_dichotomy i with
    | inl hInM =>
        obtain ⟨x, hx⟩ := hInM
        rw [hx]
        have hσx := (S.autGroup.mem_stabilizer_iff comp.emb σ).mp hσ x
        have hτx := (S.autGroup.mem_stabilizer_iff comp.emb τ).mp hτ x
        rw [hτx, hσx, hτx]
    | inr hRootBin =>
        have hRiPow : (S.roots i) ^ p = 1 := by
          rw [evalPolyAlg_monicBinomial hp1, AlgElem.scalar_one] at hRootBin
          calc (S.roots i) ^ p = ((S.roots i) ^ p - 1) + 1 := by ring1
            _ = 0 + 1 := by rw [hRootBin]
            _ = 1 := zero_add 1
        obtain ⟨k, hk⟩ := hZetaGen.2 (S.roots i) hRiPow
        have hσZetaPow : ((S.autGroup.aut σ).toFun ζ) ^ p = 1 := by
          rw [← (S.autGroup.aut σ).map_pow, hZetaPow, (S.autGroup.aut σ).map_one]
        have hτZetaPow : ((S.autGroup.aut τ).toFun ζ) ^ p = 1 := by
          rw [← (S.autGroup.aut τ).map_pow, hZetaPow, (S.autGroup.aut τ).map_one]
        obtain ⟨a, ha⟩ := hZetaGen.2 ((S.autGroup.aut σ).toFun ζ) hσZetaPow
        obtain ⟨b, hb⟩ := hZetaGen.2 ((S.autGroup.aut τ).toFun ζ) hτZetaPow
        rw [hk, (S.autGroup.aut τ).map_pow, (S.autGroup.aut σ).map_pow,
          (S.autGroup.aut σ).map_pow, (S.autGroup.aut τ).map_pow,
          ha, hb, (S.autGroup.aut σ).map_pow, (S.autGroup.aut τ).map_pow, ha, hb,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm a.val b.val]
  have hSolv1 : Action.Trivial (derivedAt S.autGroup.regularAction (s + 1)) :=
    galois_solvable_of_abelian_stabilizer hK G_M hGalM S.autGroup comp.emb hSolvM hAbStab
  { dim := S.dim
    field := S.field
    autGroup := S.autGroup
    isGalois := S.isGalois
    solvable := hSolv1
    emb := comp.emb
    zeta := ζ
    zeta_pow := hZetaPow
    zeta_ne_one := hZetaNe
    zeta_generates := hZetaGen.2 }

/-! ## Section 5: Adjoining a prime-degree radical preserves solvability -/

/-- Computably extract the underlying `K`-scalar from an element of `E : FinFieldExt K d`
that is guaranteed to be a scalar multiple of `1`. -/
private def extractScalar {K : Type*} [ExplicitField K] [DecidableEq K]
    {d : Nat} (E : FinFieldExt K d) :
    { extract : AlgElem E.toFinAlgebra → K //
      ∀ (x : AlgElem E.toFinAlgebra) (c : K), x = AlgElem.scalar c → extract x = c } :=
  have hExCoord : ∃ j : Fin d, E.one j ≠ 0 := by
    cases decideExistsFin (fun j : Fin d => E.one j ≠ 0) with
    | isTrue h => exact h
    | isFalse h =>
      exfalso
      apply E.one_ne_zero
      apply Purelib.Data.Vector.Basic.vector_ext
      intro j
      by_cases hj : E.one j = 0
      · rw [vecZero_apply]; exact hj
      · exact False.elim (h ⟨j, hj⟩)
  let j0 := findFinMatchRC (fun j : Fin d => E.one j ≠ 0) hExCoord
  ⟨fun x => x.val j0.val * (E.one j0.val)⁻¹, fun x c hc => by
    subst hc
    change (vecSmul c E.one j0.val) * (E.one j0.val)⁻¹ = c
    rw [vecSmul_apply, mul_assoc, ExplicitField.mul_inv_cancel _ j0.property, mul_one]⟩

/-- Product of a finite `Fin n`-indexed family of dense polynomials. -/
@[expose] def polyProdFin {K : Type*} [ExplicitField K] [DecidableEq K] :
    {n : Nat} → (Fin n → DensePolynomial K) → DensePolynomial K
  | 0, _ => DensePolynomial.constant 1
  | _ + 1, fs => fs 0 * polyProdFin (fun i => fs i.succ)

/-- Pointwise evaluation of `polyProdFin` is the `ringProdFin` of evaluations. -/
theorem eval_polyProdFin {K : Type*} [ExplicitField K] [DecidableEq K] :
    {n : Nat} → (fs : Fin n → DensePolynomial K) → (x : K) →
    (polyProdFin fs).eval x = ringProdFin (fun i => (fs i).eval x)
  | 0, _, x => DensePolynomial.eval_constant 1 x
  | _ + 1, fs, x => by
      change (fs 0 * polyProdFin (fun i => fs i.succ)).eval x =
        (fs 0).eval x * ringProdFin (fun i => (fs i.succ).eval x)
      rw [DensePolynomial.eval_mul, eval_polyProdFin (fun i => fs i.succ) x]

/-- Product of nonzero polynomials is nonzero over a `CharZeroField`. -/
theorem polyProdFin_isZero_false {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) :
    {n : Nat} → (fs : Fin n → DensePolynomial K) →
    (∀ i, (fs i).isZero = false) → (polyProdFin fs).isZero = false
  | 0, _, _ => (poly_const_one_props_rc hK).1
  | _ + 1, fs, hAll =>
      DensePolynomial.isZero_mul_eq_false (hAll 0)
        (polyProdFin_isZero_false hK (fun i => fs i.succ) (fun i => hAll i.succ))

/-- If a polynomial `P ∈ E[X]` splits as a product of linear factors `c * ∏ (X - β_i)` and
`R | P` with `1 ≤ R.natDegree`, then `R` vanishes at some `β_i` (Bezout obstruction). -/
private theorem exists_root_of_dvd_linear_prod {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {R P Q : DensePolynomial K}
    (hRNz : R.isZero = false) (hRDeg : 1 ≤ R.natDegree)
    (hDvd : ∀ x : K, P.eval x = R.eval x * Q.eval x)
    {c : K} (hcNz : c ≠ 0) {n : Nat} (β : Fin n → K)
    (hSplit : ∀ x : K, P.eval x = c * ringProdFin fun i => x - β i) :
    ∃ i : Fin n, R.eval (β i) = 0 := by
  cases decideExistsFin (fun i : Fin n => R.eval (β i) = 0) with
  | isTrue hEx => exact hEx
  | isFalse hEx =>
    exfalso
    have hBezEach : ∀ i : Fin n, ∃ u v : DensePolynomial K,
        ∀ x : K, (u * R + v * monicBinomial 1 (β i)).eval x = 1 := fun i => by
      have hNe : R.eval (β i) ≠ 0 := fun h0 => hEx ⟨i, h0⟩
      -- By Euclidean division `R(X) = q(X) * (X - β_i) + R(β_i)`:
      let lin : DensePolynomial K := monicBinomial 1 (β i)
      have hLinProps := monicBinomial_props hK (Nat.le_refl 1) (β i)
      let dm := DensePolynomial.divMod R lin
      have hRemDeg : dm.remainder.degreeCount < 2 := by
        have hLt := DensePolynomial.divMod_remainder_degreeCount_lt R lin hLinProps.1
        have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hLinProps.1
        have hDeg1 : lin.natDegree = 1 := hLinProps.2.1
        change (R.divMod lin).remainder.degreeCount < 2
        have hLinDC : lin.degreeCount = 2 := by
          change (monicBinomial 1 (β i)).natDegree + 1 = (monicBinomial 1 (β i)).degreeCount at hDC
          change (monicBinomial 1 (β i)).natDegree = 1 at hDeg1
          change (monicBinomial 1 (β i)).degreeCount = 2; omega0
        omega0
      have hRemConst : ∀ x : K, dm.remainder.eval x = R.eval (β i) := by
        have hAtBeta : dm.remainder.eval (β i) = R.eval (β i) := by
          have hEq := DensePolynomial.divMod_eval_equation R lin (β i)
          rw [eval_monicBinomial (Nat.le_refl 1), pow_one, sub_self, zero_mul, add_zero] at hEq
          exact hEq
        cases hZ : dm.remainder.isZero with
        | true =>
            exfalso
            have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ (β i)
            rw [hAtBeta] at h0; exact hNe h0
        | false =>
            have hDeg0 : dm.remainder.natDegree = 0 := by
              have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hZ
              omega0
            obtain ⟨_, hEv⟩ := poly_eval_eq_const_of_deg0_rc hZ hDeg0
            intro x
            rw [hEv x, ← hEv (β i), hAtBeta]
      let invR := (R.eval (β i))⁻¹
      refine ⟨DensePolynomial.constant invR, DensePolynomial.scale (-invR) dm.quotient, fun x => ?_⟩
      have hEq := DensePolynomial.divMod_eval_equation R lin x
      rw [hRemConst x] at hEq
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
        DensePolynomial.eval_constant, DensePolynomial.eval_scale]
      calc invR * R.eval x + (-invR) * dm.quotient.eval x * lin.eval x
          = invR * (R.eval x - lin.eval x * dm.quotient.eval x) := by ring1
        _ = invR * R.eval (β i) := by rw [← hEq]; ring1
        _ = 1 := field_inv_mul_cancel_rc hNe
    have hBezProd : ∀ (m : Nat) (bs : Fin m → K),
        (∀ i : Fin m, ∃ u v : DensePolynomial K,
          ∀ x : K, (u * R + v * monicBinomial 1 (bs i)).eval x = 1) →
        ∃ u v : DensePolynomial K,
          ∀ x : K, u.eval x * R.eval x + v.eval x * ringProdFin (fun i => x - bs i) = 1 := by
      intro m
      induction m with
      | zero =>
          intro _ _
          exact ⟨(0 : DensePolynomial K), DensePolynomial.constant 1, fun x => by
            rw [DensePolynomial.eval_constant]; change (0 : K) * R.eval x + 1 * 1 = 1; ring1⟩
      | succ m ihm =>
          intro bs hAll
          obtain ⟨u0, v0, h0⟩ := hAll 0
          obtain ⟨u1, v1, h1⟩ := ihm (fun i => bs i.succ) (fun i => hAll i.succ)
          refine ⟨u0 + v0 * monicBinomial 1 (bs 0) * u1, v0 * v1, fun x => ?_⟩
          have h0x := h0 x
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
            eval_monicBinomial (Nat.le_refl 1), pow_one] at h0x
          have h1x := h1 x
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
            DensePolynomial.eval_mul, eval_monicBinomial (Nat.le_refl 1), pow_one]
          change (u0.eval x + v0.eval x * (x - bs 0) * u1.eval x) * R.eval x +
            v0.eval x * v1.eval x * ((x - bs 0) * ringProdFin (fun i => x - bs i.succ)) = 1
          calc (u0.eval x + v0.eval x * (x - bs 0) * u1.eval x) * R.eval x +
                v0.eval x * v1.eval x * ((x - bs 0) * ringProdFin (fun i => x - bs i.succ))
              = u0.eval x * R.eval x +
                  v0.eval x * (x - bs 0) * (u1.eval x * R.eval x +
                    v1.eval x * ringProdFin (fun i => x - bs i.succ)) := by ring1
            _ = u0.eval x * R.eval x + v0.eval x * (x - bs 0) * 1 := by rw [h1x]
            _ = 1 := by rw [mul_one]; exact h0x
    obtain ⟨u, v, hUv⟩ := hBezProd n β hBezEach
    let cof : DensePolynomial K := u + DensePolynomial.scale c⁻¹ (v * Q)
    have hOneR : ∀ x : K, (DensePolynomial.constant (1 : K)).eval x = (R * cof).eval x := fun x => by
      have hP := hSplit x
      rw [hDvd x] at hP
      have hProd : ringProdFin (fun i => x - β i) = c⁻¹ * (R.eval x * Q.eval x) := by
        calc ringProdFin (fun i => x - β i)
            = c⁻¹ * (c * ringProdFin (fun i => x - β i)) := by
                rw [← mul_assoc, field_inv_mul_cancel_rc hcNz, one_mul]
          _ = c⁻¹ * (R.eval x * Q.eval x) := by rw [← hP]
      rw [DensePolynomial.eval_constant, ← hUv x, hProd]
      dsimp only [cof]
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_scale,
        DensePolynomial.eval_mul]
      ring1
    have h1Props := poly_const_one_props_rc hK
    have hProdNz : (R * cof).isZero = false := by
      rw [← poly_isZero_of_eval_eq_rc hK hOneR]; exact h1Props.1
    have hCofNz : cof.isZero = false := by
      cases hZ : cof.isZero with
      | false => rfl
      | true =>
          exfalso
          have h0 : (R * cof).isZero = true := by
            rw [poly_isZero_of_eval_eq_rc hK (q := (0 : DensePolynomial K)) fun x => by
              rw [DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero]; rfl]
            rfl
          rw [hProdNz] at h0; exact Bool.noConfusion h0
    have hDeg0 : (R * cof).natDegree = 0 := by
      rw [← poly_natDegree_of_eval_eq_rc hK hOneR]; exact h1Props.2.1
    rw [poly_natDegree_mul_rc hRNz hCofNz] at hDeg0
    omega0

/-- If `Q` splits into `deg Q` distinct roots in `E`, and `m` divides `Q`, then `m` splits into
`deg m` linear factors in `E` (in fact all roots of `m` are among those of `Q`). -/
private theorem poly_splits_of_dvd_splits {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dE : Nat} (E : FinFieldExt K dE)
    {Q m r : DensePolynomial K}
    (hmNz : m.isZero = false) (hrNz : r.isZero = false)
    (hDvd : ∀ x : K, Q.eval x = m.eval x * r.eval x)
    (roots : Fin Q.natDegree → AlgElem E.toFinAlgebra)
    (hSplits : ∀ x : AlgElem E.toFinAlgebra,
      evalPolyAlg Q x = AlgElem.scalar Q.leadingCoeff * ringProdFin fun i => x - roots i)
    (hNodup : ∀ i j : Fin Q.natDegree, i ≠ j → roots i ≠ roots j) :
    ∃ (mRoots : Fin m.natDegree → AlgElem E.toFinAlgebra),
      ∀ x : AlgElem E.toFinAlgebra,
        evalPolyAlg m x = AlgElem.scalar m.leadingCoeff * ringProdFin fun i => x - mRoots i := by
  let isMRoot (i : Fin Q.natDegree) : Bool := decide (evalPolyAlg m (roots i) = 0)
  let isRRoot (i : Fin Q.natDegree) : Bool := decide (evalPolyAlg r (roots i) = 0)
  let cM := countFin isMRoot
  let cR := countFin isRRoot
  -- Helper: count of zeros of a polynomial `p` among `roots` is `≤ p.natDegree`.
  have hCountLe : ∀ (p : DensePolynomial K), p.isZero = false →
      countFin (fun i : Fin Q.natDegree => decide (evalPolyAlg p (roots i) = 0)) ≤ p.natDegree := by
    intro p hpNz
    let pr (i : Fin Q.natDegree) : Bool := decide (evalPolyAlg p (roots i) = 0)
    let pRoots : Fin (countFin pr) → AlgElem E.toFinAlgebra := fun k => roots (enumFiltered pr k)
    let ls := List.ofFn pRoots
    have hInOfFn : ∀ {n : Nat} (f : Fin n → AlgElem E.toFinAlgebra) (u : AlgElem E.toFinAlgebra),
        u ∈ List.ofFn f → ∃ i : Fin n, f i = u := by
      intro n
      induction n with
      | zero => intro _ _ h; exact False.elim (List.not_mem_nil h)
      | succ n ihn =>
          intro f u h
          rw [ofFn_succ] at h
          cases h with
          | head => exact ⟨0, rfl⟩
          | tail _ h' =>
              obtain ⟨j, hj⟩ := ihn (fun i => f i.succ) u h'
              exact ⟨j.succ, hj⟩
    have hOfFnNodup : ∀ (n : Nat) (f : Fin n → AlgElem E.toFinAlgebra),
        (∀ i j : Fin n, i ≠ j → f i ≠ f j) → (List.ofFn f).Nodup := by
      intro n
      induction n with
      | zero => intro _ _; exact List.Pairwise.nil
      | succ n ihn =>
          intro f hf
          rw [ofFn_succ]
          apply List.Pairwise.cons
          · intro y hy hEq
            obtain ⟨j, hj⟩ := hInOfFn (fun i => f i.succ) y hy
            exact hf 0 j.succ (fun h0 => zero_ne_succ_rc j.val (congrArg Fin.val h0)) (hEq.trans hj.symm)
          · exact ihn (fun i => f i.succ) (fun i j hij => hf i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
    have hLsNodup : ls.Nodup := hOfFnNodup _ pRoots fun a b hab hEq =>
      hab (enumFiltered_injective pr (by
        by_cases hE : enumFiltered pr a = enumFiltered pr b
        · exact hE
        · exact False.elim (hNodup _ _ hE hEq)))
    let pE : DensePolynomial (AlgElem E.toFinAlgebra) := mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) p
    have hDropE : ∀ cs : List K,
        (cs.map (AlgElem.scalar (A := E.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
          (cs.dropWhile (fun x => decide (x = 0))).map (AlgElem.scalar (A := E.toFinAlgebra)) := by
      intro cs
      induction cs with
      | nil => rfl
      | cons a rest ih =>
          rw [List.map_cons]
          change (match decide (AlgElem.scalar (A := E.toFinAlgebra) a = 0) with
              | true => (rest.map _).dropWhile _ | false => _ :: rest.map _) =
            (match decide (a = 0) with | true => rest.dropWhile _ | false => a :: rest).map _
          by_cases ha : a = 0
          · subst ha
            rw [decide_eq_true_rc AlgElem.scalar_zero, decide_eq_true_rc (rfl : (0 : K) = 0)]; exact ih
          · have hs : AlgElem.scalar (A := E.toFinAlgebra) a ≠ 0 := fun h0 =>
              ha (E.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
            rw [decide_eq_false_rc hs, decide_eq_false_rc ha]; rfl
    have hpENz : pE.isZero = false := by
      have hEq : pE.isZero = p.isZero := by
        unfold DensePolynomial.isZero DensePolynomial.normalize pE mapDensePoly
        dsimp only; rw [hDropE]
        cases p.coeffs.dropWhile (fun x => decide (x = 0)) with | nil => rfl | cons _ _ => rfl
      rw [hEq, hpNz]
    have hpEDeg : pE.natDegree = p.natDegree := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize pE mapDensePoly
      dsimp only; rw [hDropE, length_map]
    have hLsZeros : ∀ u ∈ ls, pE.eval u = 0 := by
      intro u hu
      obtain ⟨k, hk⟩ := hInOfFn pRoots u hu
      rw [← hk]
      have hEv : pE.eval (pRoots k) = evalPolyAlg p (pRoots k) := by rw [evalPolyAlg_eq_evalPolyRing_rc]; rfl
      rw [hEv]
      exact of_decide_eq_true (enumFiltered_mem pr k)
    have hB := nodup_zeros_length_lt_degreeCount pE hpENz ls hLsNodup hLsZeros
    rw [length_ofFn, ← DensePolynomial.natDegree_add_one_eq_degreeCount hpENz, hpEDeg] at hB
    change countFin pr ≤ p.natDegree; omega0
  have hCmLe : cM ≤ m.natDegree := hCountLe m hmNz
  have hCrLe : cR ≤ r.natDegree := hCountLe r hrNz
  -- Every `i : Fin Q.natDegree` satisfies `isMRoot i = true ∨ isRRoot i = true`, so `Q.natDegree ≤ cM + cR`.
  have hSumGe : Q.natDegree ≤ cM + cR := by
    have hGen : ∀ (n : Nat) (p q : Fin n → Bool),
        (∀ i, p i = true ∨ q i = true) → n ≤ countFin p + countFin q := by
      intro n
      induction n with
      | zero => intro _ _ _; exact Nat.zero_le _
      | succ n ihn =>
          intro p q hOr
          have hStep := ihn (fun i => p i.succ) (fun i => q i.succ) (fun i => hOr i.succ)
          change n + 1 ≤ (boolToNat (p 0) + countFin (fun i => p i.succ)) +
            (boolToNat (q 0) + countFin (fun i => q i.succ))
          cases hOr 0 with
          | inl hp0 => rw [hp0]; change n + 1 ≤ (1 + _) + _; omega0
          | inr hq0 => rw [hq0]; change n + 1 ≤ _ + (1 + _); omega0
    exact hGen Q.natDegree isMRoot isRRoot fun i => by
      have hQ0 : evalPolyAlg Q (roots i) = 0 := by
        rw [hSplits (roots i), ringProdFin_zero_of_exists_rc (fun j => roots i - roots j) i (sub_self _), mul_zero]
      have hMul : evalPolyAlg m (roots i) * evalPolyAlg r (roots i) = 0 := by
        rw [← evalPolyAlg_mul, ← evalPolyAlg_eq_of_eval_eq hK
          (fun t => (hDvd t).trans (DensePolynomial.eval_mul m r t).symm), hQ0]
      cases field_mul_eq_zero_rc hMul with
      | inl hm0 => exact Or.inl (decide_eq_true_rc hm0)
      | inr hr0 => exact Or.inr (decide_eq_true_rc hr0)
  have hDegQ : Q.natDegree = m.natDegree + r.natDegree := by
    rw [poly_natDegree_of_eval_eq_rc hK (q := m * r) fun t => (hDvd t).trans (DensePolynomial.eval_mul m r t).symm,
      poly_natDegree_mul_rc hmNz hrNz]
  have hCmEq : cM = m.natDegree := by omega0
  let mRoots : Fin m.natDegree → AlgElem E.toFinAlgebra :=
    fun k => roots (enumFiltered isMRoot ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hCmEq.symm⟩)
  refine ⟨mRoots, fun x => ?_⟩
  -- Both sides have degree `m.natDegree`, same leading coeff, and `m.natDegree` common distinct roots,
  -- so their difference has degree `< m.natDegree` yet `m.natDegree` distinct roots, hence is zero.
  let mE : DensePolynomial (AlgElem E.toFinAlgebra) := mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) m
  let rhsP : DensePolynomial (AlgElem E.toFinAlgebra) :=
    DensePolynomial.scale (AlgElem.scalar m.leadingCoeff)
      (polyProdFin fun k : Fin m.natDegree => monicBinomial 1 (mRoots k))
  have hEvRhs : ∀ y : AlgElem E.toFinAlgebra,
      rhsP.eval y = AlgElem.scalar m.leadingCoeff * ringProdFin fun k => y - mRoots k := fun y => by
    dsimp only [rhsP]
    rw [DensePolynomial.eval_scale, eval_polyProdFin]
    apply congrArg (AlgElem.scalar m.leadingCoeff * ·)
    apply ringProdFin_congr_rc; intro k
    rw [eval_monicBinomial (Nat.le_refl 1), pow_one]
  have hEvLhs : ∀ y : AlgElem E.toFinAlgebra, mE.eval y = evalPolyAlg m y := fun y => by
    rw [evalPolyAlg_eq_evalPolyRing_rc]; rfl
  rw [← hEvLhs x, ← hEvRhs x]
  -- Prove `mE.eval y = rhsP.eval y` for all `y` by showing `(mE - rhsP).isZero = true`!
  have hDiffZero : (mE - rhsP).isZero = true := by
    by_cases hZ : (mE - rhsP).isZero = true
    · exact hZ
    · exfalso
      have hNz : (mE - rhsP).isZero = false := by
        cases h : (mE - rhsP).isZero with | false => rfl | true => exact False.elim (hZ h)
      -- Leading terms of `mE` and `rhsP` both have degree `m.natDegree` and leading coeff `scalar m.leadingCoeff`,
      -- so `(mE - rhsP).natDegree < m.natDegree` — wait: compute `mE.normalize` and `rhsP.normalize` leading coeffs!
      have hDropE : ∀ cs : List K,
          (cs.map (AlgElem.scalar (A := E.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
            (cs.dropWhile (fun x => decide (x = 0))).map (AlgElem.scalar (A := E.toFinAlgebra)) := by
        intro cs
        induction cs with
        | nil => rfl
        | cons a rest ih =>
            rw [List.map_cons]
            change (match decide (AlgElem.scalar (A := E.toFinAlgebra) a = 0) with
                | true => (rest.map _).dropWhile _ | false => _ :: rest.map _) =
              (match decide (a = 0) with | true => rest.dropWhile _ | false => a :: rest).map _
            by_cases ha : a = 0
            · subst ha
              rw [decide_eq_true_rc AlgElem.scalar_zero, decide_eq_true_rc (rfl : (0 : K) = 0)]; exact ih
            · have hs : AlgElem.scalar (A := E.toFinAlgebra) a ≠ 0 := fun h0 =>
                ha (E.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
              rw [decide_eq_false_rc hs, decide_eq_false_rc ha]; rfl
      have hMEDeg : mE.natDegree = m.natDegree := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize mE mapDensePoly
        dsimp only; rw [hDropE, length_map]
      have hMENz : mE.isZero = false := by
        have hEq : mE.isZero = m.isZero := by
          unfold DensePolynomial.isZero DensePolynomial.normalize mE mapDensePoly
          dsimp only; rw [hDropE]
          cases m.coeffs.dropWhile (fun x => decide (x = 0)) with | nil => rfl | cons _ _ => rfl
        rw [hEq, hmNz]
      have hMELc : mE.leadingCoeff = AlgElem.scalar m.leadingCoeff := by
        unfold DensePolynomial.leadingCoeff DensePolynomial.normalize mE mapDensePoly
        dsimp only; rw [hDropE]
        cases m.coeffs.dropWhile (fun x => decide (x = 0)) with
        | nil => exact AlgElem.scalar_zero.symm
        | cons a _ => rfl
      have hEChar : CharZeroField (AlgElem E.toFinAlgebra) := charZero_finFieldExt hK E
      have hProdP : ∀ (n : Nat) (bs : Fin n → AlgElem E.toFinAlgebra),
          (polyProdFin fun k : Fin n => monicBinomial 1 (bs k)).isZero = false ∧
          (polyProdFin fun k : Fin n => monicBinomial 1 (bs k)).natDegree = n ∧
          (polyProdFin fun k : Fin n => monicBinomial 1 (bs k)).leadingCoeff = 1 := by
        intro n
        induction n with
        | zero => intro _; exact poly_const_one_props_rc hEChar
        | succ n ihn =>
            intro bs
            have h0 := monicBinomial_props hEChar (Nat.le_refl 1) (bs 0)
            have h1 := ihn (fun k => bs k.succ)
            refine ⟨DensePolynomial.isZero_mul_eq_false h0.1 h1.1, ?_, ?_⟩
            · change (monicBinomial 1 (bs 0) * _).natDegree = n + 1
              rw [poly_natDegree_mul_rc h0.1 h1.1, h0.2.1, h1.2.1]; omega0
            · change (monicBinomial 1 (bs 0) * _).leadingCoeff = 1
              rw [DensePolynomial.leadingCoeff_mul h0.1 h1.1, h0.2.2, h1.2.2, one_mul]
      have hPP := hProdP m.natDegree mRoots
      have hLcNz : AlgElem.scalar (A := E.toFinAlgebra) m.leadingCoeff ≠ 0 := fun h0 =>
        DensePolynomial.leadingCoeff_ne_zero hmNz (E.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
      have hRhsDeg : rhsP.natDegree = m.natDegree := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount rhsP
        rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hLcNz, length_map]
        exact hPP.2.1
      have hRhsNz : rhsP.isZero = false := by
        have hLen : rhsP.degreeCount =
            (polyProdFin fun k : Fin m.natDegree => monicBinomial 1 (mRoots k)).degreeCount := by
          unfold DensePolynomial.degreeCount rhsP
          rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hLcNz, length_map]
        cases hZ2 : rhsP.isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ2
            have hPos := DensePolynomial.degreeCount_pos_of_isZero_false hPP.1
            omega0
      have hRhsLc : rhsP.leadingCoeff = AlgElem.scalar m.leadingCoeff := by
        dsimp only [rhsP]
        rw [poly_leadingCoeff_scale_of_ne_zero hLcNz, hPP.2.2, mul_one]
      -- Since `mE.degreeCount = rhsP.degreeCount = m.natDegree + 1` and `mE.leadingCoeff = rhsP.leadingCoeff`,
      -- `(mE - rhsP).degreeCount ≤ m.natDegree`!
      have hDiffDeg : (mE - rhsP).degreeCount ≤ m.natDegree := by
        have hEqDC : mE.normalize.coeffs.length = rhsP.normalize.coeffs.length := by
          have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hMENz
          have h2 := DensePolynomial.natDegree_add_one_eq_degreeCount hRhsNz
          unfold DensePolynomial.degreeCount at h1 h2; omega0
        have hLenM : mE.normalize.coeffs.length = m.natDegree + 1 := by
          have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hMENz
          unfold DensePolynomial.degreeCount at h1; omega0
        -- Compare `(mE.normalize - rhsP.normalize)` directly: their head elements are equal so cancel!
        have hSubNorm : (mE - rhsP).normalize = (mE.normalize - rhsP.normalize).normalize :=
          charZero_normalize_eq_of_eval_eq hEChar fun y => by
            rw [DensePolynomial.eval_sub, DensePolynomial.eval_sub,
              DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
        unfold DensePolynomial.degreeCount; rw [hSubNorm]
        cases hMCs : mE.normalize.coeffs with
        | nil => rw [hMCs] at hLenM; exact False.elim (zero_ne_succ_rc _ hLenM)
        | cons am rm =>
            cases hRCs : rhsP.normalize.coeffs with
            | nil => rw [hRCs] at hEqDC; rw [hMCs] at hEqDC; exact False.elim (Nat.succ_ne_zero _ hEqDC)
            | cons ar rr =>
                have hLenRm : rm.length = rr.length := by
                  rw [hMCs, hRCs, List.length_cons, List.length_cons] at hEqDC; omega0
                have hHeadEq : am = ar := by
                  have h1 : mE.leadingCoeff = am := by unfold DensePolynomial.leadingCoeff; rw [hMCs]; rfl
                  have h2 : rhsP.leadingCoeff = ar := by unfold DensePolynomial.leadingCoeff; rw [hRCs]; rfl
                  rw [← h1, ← h2, hMELc, hRhsLc]
                have hZipLen : (List.zipWith (· - ·) rm rr).length ≤ m.natDegree := by
                  have h1 : rm.length = m.natDegree := by rw [hMCs, List.length_cons] at hLenM; omega0
                  have hZL : ∀ (l1 l2 : List (AlgElem E.toFinAlgebra)),
                      (List.zipWith (· - ·) l1 l2).length ≤ l1.length := by
                    intro l1
                    induction l1 with
                    | nil => intro _; exact Nat.zero_le _
                    | cons x xs ihx =>
                        intro l2
                        cases l2 with
                        | nil => exact Nat.zero_le _
                        | cons y ys =>
                            change (List.zipWith (· - ·) xs ys).length + 1 ≤ xs.length + 1
                            exact Nat.succ_le_succ (ihx ys)
                  rw [← h1]; exact hZL rm rr
                have hSubEval : ∀ y : AlgElem E.toFinAlgebra,
                    (mE.normalize - rhsP.normalize).eval y =
                      (⟨List.zipWith (· - ·) rm rr⟩ : DensePolynomial _).eval y := by
                  intro y
                  rw [DensePolynomial.eval_sub]
                  have hFoldSub : ∀ (l1 l2 : List (AlgElem E.toFinAlgebra)), l1.length = l2.length →
                      ∀ a1 a2 : AlgElem E.toFinAlgebra,
                        l1.foldl (fun acc c => acc * y + c) a1 - l2.foldl (fun acc c => acc * y + c) a2 =
                          (List.zipWith (· - ·) l1 l2).foldl (fun acc c => acc * y + c) (a1 - a2) := by
                    intro l1
                    induction l1 with
                    | nil =>
                        intro l2 hL a1 a2
                        cases l2 with | nil => rfl | cons _ _ => exact False.elim (zero_ne_succ_rc _ hL)
                    | cons x xs ihx =>
                        intro l2 hL a1 a2
                        cases l2 with
                        | nil => exact False.elim (Nat.succ_ne_zero _ hL)
                        | cons z zs =>
                            have hTailL : xs.length = zs.length := by
                              rw [List.length_cons, List.length_cons] at hL; omega0
                            change xs.foldl _ (a1 * y + x) - zs.foldl _ (a2 * y + z) =
                              (List.zipWith (· - ·) xs zs).foldl _ ((a1 - a2) * y + (x - z))
                            rw [ihx zs hTailL (a1 * y + x) (a2 * y + z)]
                            congr 1; ring1
                  change mE.normalize.coeffs.foldl (fun acc c => acc * y + c) 0 -
                    rhsP.normalize.coeffs.foldl (fun acc c => acc * y + c) 0 = _
                  rw [hMCs, hRCs]
                  change rm.foldl _ (0 * y + am) - rr.foldl _ (0 * y + ar) = _
                  rw [hFoldSub rm rr hLenRm (0 * y + am) (0 * y + ar), hHeadEq]
                  have hZ0 : (0 * y + ar) - (0 * y + ar) = 0 := by ring1
                  rw [hZ0]; rfl
                rw [charZero_normalize_eq_of_eval_eq hEChar hSubEval]
                exact Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length _) hZipLen
      -- Yet `(mE - rhsP)` vanishes at all `m.natDegree` distinct `mRoots`!
      let ls := List.ofFn mRoots
      have hInOfFn : ∀ {n : Nat} (f : Fin n → AlgElem E.toFinAlgebra) (u : AlgElem E.toFinAlgebra),
          u ∈ List.ofFn f → ∃ i : Fin n, f i = u := by
        intro n
        induction n with
        | zero => intro _ _ h; exact False.elim (List.not_mem_nil h)
        | succ n ihn =>
            intro f u h
            rw [ofFn_succ] at h
            cases h with
            | head => exact ⟨0, rfl⟩
            | tail _ h' =>
                obtain ⟨j, hj⟩ := ihn (fun i => f i.succ) u h'
                exact ⟨j.succ, hj⟩
      have hOfFnNodup : ∀ (n : Nat) (f : Fin n → AlgElem E.toFinAlgebra),
          (∀ i j : Fin n, i ≠ j → f i ≠ f j) → (List.ofFn f).Nodup := by
        intro n
        induction n with
        | zero => intro _ _; exact List.Pairwise.nil
        | succ n ihn =>
            intro f hf
            rw [ofFn_succ]
            apply List.Pairwise.cons
            · intro y hy hEq
              obtain ⟨j, hj⟩ := hInOfFn (fun i => f i.succ) y hy
              exact hf 0 j.succ (fun h0 => zero_ne_succ_rc j.val (congrArg Fin.val h0)) (hEq.trans hj.symm)
            · exact ihn (fun i => f i.succ) (fun i j hij => hf i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
      have hLsNodup : ls.Nodup := hOfFnNodup m.natDegree mRoots fun a b hab hEq => by
        have h1 : enumFiltered isMRoot ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hCmEq.symm⟩ =
            enumFiltered isMRoot ⟨b.val, Nat.lt_of_lt_of_eq b.isLt hCmEq.symm⟩ := by
          by_cases hE : enumFiltered isMRoot ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hCmEq.symm⟩ =
              enumFiltered isMRoot ⟨b.val, Nat.lt_of_lt_of_eq b.isLt hCmEq.symm⟩
          · exact hE
          · exact False.elim (hNodup _ _ hE hEq)
        have h2 := enumFiltered_injective isMRoot h1
        exact hab (Fin.ext (congrArg (Fin.val (n := cM)) h2))
      have hLsZeros : ∀ u ∈ ls, (mE - rhsP).eval u = 0 := by
        intro u hu
        obtain ⟨k, hk⟩ := hInOfFn mRoots u hu
        rw [← hk, DensePolynomial.eval_sub, hEvLhs, hEvRhs]
        have hM0 : evalPolyAlg m (mRoots k) = 0 :=
          of_decide_eq_true (enumFiltered_mem isMRoot ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hCmEq.symm⟩)
        have hR0 : ringProdFin (fun j : Fin m.natDegree => mRoots k - mRoots j) = 0 :=
          ringProdFin_zero_of_exists_rc (fun j => mRoots k - mRoots j) k (sub_self _)
        rw [hM0, hR0, mul_zero, sub_self]
      have hBound := nodup_zeros_length_lt_degreeCount (mE - rhsP) hNz ls hLsNodup hLsZeros
      rw [length_ofFn] at hBound
      omega0
  have hSub0 := DensePolynomial.eval_eq_zero_of_isZero hDiffZero x
  rw [DensePolynomial.eval_sub] at hSub0
  calc mE.eval x = (mE.eval x - rhsP.eval x) + rhsP.eval x := by ring1
    _ = 0 + rhsP.eval x := by rw [hSub0]
    _ = rhsP.eval x := zero_add _

private theorem list_map_inj_dropWhile {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (f : F1 → F2) (hf0 : f 0 = 0) (hfInj : ∀ a : F1, f a = 0 → a = 0) :
    (cs : List F1) →
      (cs.map f).dropWhile (fun x => decide (x = 0)) =
        (cs.dropWhile (fun x => decide (x = 0))).map f
  | [] => rfl
  | a :: rest => by
      rw [List.map_cons]
      change (match decide (f a = 0) with
          | true => (rest.map f).dropWhile _ | false => f a :: rest.map f) =
        (match decide (a = 0) with | true => rest.dropWhile _ | false => a :: rest).map f
      by_cases ha : a = 0
      · subst ha
        rw [decide_eq_true_rc hf0, decide_eq_true_rc (rfl : (0 : F1) = 0)]
        exact list_map_inj_dropWhile f hf0 hfInj rest
      · have hfa : f a ≠ 0 := fun h0 => ha (hfInj a h0)
        rw [decide_eq_false_rc hfa, decide_eq_false_rc ha]; rfl

/-- Descend a `G1`-invariant nonzero polynomial `P ∈ M1[X]` down to `P_K ∈ K[X]` via `G1.IsGalois`. -/
def descendInvariantPoly {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {d1 : Nat} {M1 : FinFieldExt K d1}
    (G1 : AutoGroup M1) (hGal1 : G1.IsGalois)
    (P : DensePolynomial (AlgElem M1.toFinAlgebra)) (hPNz : P.isZero = false)
    (hInv : ∀ (h : Fin G1.order) (x : AlgElem M1.toFinAlgebra),
      (mapDensePoly (G1.aut h).toFun P).eval x = P.eval x) :
    { PK : DensePolynomial K //
      PK.isZero = false ∧
      ∀ x : AlgElem M1.toFinAlgebra, evalPolyAlg PK x = P.eval x } :=
  let ext := extractScalar M1
  let PN := P.normalize
  let PK : DensePolynomial K := ⟨PN.coeffs.map ext.val⟩
  have hM1Char : CharZeroField (AlgElem M1.toFinAlgebra) := charZero_finFieldExt hK M1
  have hCoeffInv : ∀ (h : Fin G1.order) (c : AlgElem M1.toFinAlgebra), c ∈ PN.coeffs →
      (G1.aut h).toFun c = c := by
    intro h
    have hNormEq : (mapDensePoly (G1.aut h).toFun P).normalize = PN :=
      charZero_normalize_eq_of_eval_eq hM1Char (hInv h)
    have hMapNorm : (mapDensePoly (G1.aut h).toFun P).normalize = mapDensePoly (G1.aut h).toFun PN := by
      unfold DensePolynomial.normalize mapDensePoly PN
      dsimp only
      have hInjH : ∀ a : AlgElem M1.toFinAlgebra, (G1.aut h).toFun a = 0 → a = 0 := fun a ha =>
        RingMap.injective_of_field (G1.aut h).ringMap
          (fun h1 => M1.one_ne_zero (congrArg AlgElem.val h1))
          (ha.trans (G1.aut h).map_zero.symm)
      rw [list_map_inj_dropWhile (G1.aut h).toFun (G1.aut h).map_zero hInjH P.coeffs]
      rfl
    have hListEq : PN.coeffs.map (G1.aut h).toFun = PN.coeffs := by
      have h1 := congrArg DensePolynomial.coeffs (hMapNorm.symm.trans hNormEq)
      exact h1
    have hGo : ∀ (l : List (AlgElem M1.toFinAlgebra)),
        l.map (G1.aut h).toFun = l → ∀ c ∈ l, (G1.aut h).toFun c = c := by
      intro l
      induction l with
      | nil => intro _ _ hc; exact False.elim (List.not_mem_nil hc)
      | cons a as iha =>
          intro hEq c hc
          rw [List.map_cons] at hEq
          have hHead : (G1.aut h).toFun a = a := List.cons.inj hEq |>.1
          have hTail : as.map (G1.aut h).toFun = as := List.cons.inj hEq |>.2
          cases hc with
          | head => exact hHead
          | tail _ h' => exact iha hTail c h'
    exact hGo PN.coeffs hListEq
  have hMapBack : PN.coeffs.map (fun c => AlgElem.scalar (A := M1.toFinAlgebra) (ext.val c)) = PN.coeffs := by
    have hGo : ∀ l : List (AlgElem M1.toFinAlgebra),
        (∀ c ∈ l, ∀ h : Fin G1.order, (G1.aut h).toFun c = c) →
        l.map (fun c => AlgElem.scalar (A := M1.toFinAlgebra) (ext.val c)) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a as iha =>
          intro hAll
          rw [List.map_cons]
          have hHead : AlgElem.scalar (A := M1.toFinAlgebra) (ext.val a) = a :=
            Exists.elim (hGal1 a (hAll a List.mem_cons_self)) fun k hk => by
              rw [ext.property a k hk, ← hk]
          rw [hHead, iha (fun c hc => hAll c (List.mem_cons_of_mem a hc))]
    exact hGo PN.coeffs (fun c hc h => hCoeffInv h c hc)
  have hEvalEq : ∀ x : AlgElem M1.toFinAlgebra, evalPolyAlg PK x = P.eval x := fun x => by
    have hFold : ∀ (l : List (AlgElem M1.toFinAlgebra)) (acc : AlgElem M1.toFinAlgebra),
        (l.map ext.val).foldl (fun a c => a * x + AlgElem.scalar c) acc =
          (l.map (fun c => AlgElem.scalar (A := M1.toFinAlgebra) (ext.val c))).foldl
            (fun a c => a * x + c) acc := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a as iha => intro acc; rw [List.map_cons, List.map_cons]; exact iha _
    rw [← DensePolynomial.eval_normalize P x]
    change (PN.coeffs.map ext.val).foldl (fun a c => a * x + AlgElem.scalar c) 0 = PN.coeffs.foldl _ 0
    rw [hFold PN.coeffs 0, hMapBack]
  have hPKNz : PK.isZero = false := by
    cases hZ : PK.isZero with
    | false => rfl
    | true =>
        exfalso
        have hPZero : ∀ x : AlgElem M1.toFinAlgebra, P.eval x = 0 := fun x => by
          rw [← hEvalEq x, ← evalPolyAlg_normalize PK x]
          have hNorm0 : PK.normalize = ⟨[]⟩ := by
            unfold DensePolynomial.isZero at hZ
            cases hC : PK.normalize.coeffs with
            | nil => cases hP : PK.normalize with | mk cs => rw [hP] at hC; exact congrArg DensePolynomial.mk hC
            | cons _ _ => rw [hC] at hZ; exact Bool.noConfusion hZ
          rw [hNorm0]; rfl
        have hZ1 := charZero_isZero_of_eval_zero hM1Char hPZero
        rw [hZ1] at hPNz; exact Bool.noConfusion hPNz
  ⟨PK, hPKNz, hEvalEq⟩

private theorem ringProdFin_cast {R : Type*} [CommRing R] {m n : Nat} (h : m = n)
    (f : Fin m → R) (g : Fin n → R) (hEq : ∀ i : Fin m, f i = g ⟨i.val, Nat.lt_of_lt_of_eq i.isLt h⟩) :
    ringProdFin f = ringProdFin g := by
  subst h
  exact ringProdFin_congr_rc hEq

/-- Combine two linear-factor splittings into a splitting of their product. -/
private theorem splits_prod_combine {R : Type*} [CommRing R]
    {n1 n2 : Nat} (r1 : Fin n1 → R) (r2 : Fin n2 → R) :
    ∃ r : Fin (n1 + n2) → R,
      ∀ x : R, ringProdFin (fun i => x - r1 i) * ringProdFin (fun j => x - r2 j) =
        ringProdFin fun k => x - r k := by
  let r : Fin (n1 + n2) → R := fun k =>
    if h : k.val < n1 then r1 ⟨k.val, h⟩
    else r2 ⟨k.val - n1, by have hk := k.isLt; omega0⟩
  refine ⟨r, fun x => ?_⟩
  have hGo : ∀ (a : Nat) (f1 : Fin a → R),
      ringProdFin (fun i => x - f1 i) * ringProdFin (fun j => x - r2 j) =
        ringProdFin fun k : Fin (a + n2) =>
          x - (if h : k.val < a then f1 ⟨k.val, h⟩
               else r2 ⟨k.val - a, by have hk := k.isLt; omega0⟩) := by
    intro a
    induction a with
    | zero =>
        intro f1
        change 1 * ringProdFin (fun j => x - r2 j) = ringProdFin _
        rw [one_mul]
        exact ringProdFin_cast (Nat.zero_add n2).symm _ _ fun j => by
          rw [dite_eq_right (Nat.not_lt_zero j.val)]
          have hEq : (⟨j.val - 0, by have hj := j.isLt; omega0⟩ : Fin n2) = j := Fin.ext (Nat.sub_zero j.val)
          rw [hEq]
    | succ a iha =>
        intro f1
        have hSucc : (a + n2) + 1 = a + 1 + n2 := by omega0
        change (x - f1 0) * ringProdFin (fun i => x - f1 i.succ) * ringProdFin (fun j => x - r2 j) = _
        rw [mul_assoc, iha (fun i => f1 i.succ)]
        have hLhs : (x - f1 0) * ringProdFin (fun k : Fin (a + n2) =>
              x - (if h : k.val < a then f1 (Fin.succ ⟨k.val, h⟩)
                   else r2 ⟨k.val - a, by have hk := k.isLt; omega0⟩)) =
            ringProdFin (fun k : Fin ((a + n2) + 1) =>
              x - (if h : k.val < a + 1 then f1 ⟨k.val, h⟩
                   else r2 ⟨k.val - (a + 1), by have hk := k.isLt; omega0⟩)) := by
          change (x - f1 0) * _ = (x - (if h : (0 : Nat) < a + 1 then f1 ⟨0, h⟩ else _)) * _
          rw [dite_eq_left (Nat.zero_lt_succ a)]
          apply congrArg ((x - f1 0) * ·)
          apply ringProdFin_congr_rc; intro k
          dsimp only [Fin.succ]
          by_cases hk : k.val < a
          · rw [dite_eq_left hk, dite_eq_left (Nat.succ_lt_succ hk)]
          · rw [dite_eq_right hk, dite_eq_right (fun hs => hk (Nat.lt_of_succ_lt_succ hs))]
            have hIdx : (⟨k.val + 1 - (a + 1), by have hkl := k.isLt; omega0⟩ : Fin n2) =
                ⟨k.val - a, by have hkl := k.isLt; omega0⟩ := Fin.ext (by dsimp only; omega0)
            rw [hIdx]
        rw [hLhs]
        exact ringProdFin_cast hSucc _ _ fun k => rfl
  exact hGo n1 r1

set_option genInjectivity false in
/-- Result of adjoining a prime-degree `p`-th root of `r ∈ M1` to a solvable Galois extension `M1`. -/
structure PrimeRadicalClosure {K : Type u} [ExplicitField K] [DecidableEq K]
    {d1 : Nat} (M1 : FinFieldExt K d1) (s p : Nat) (r : AlgElem M1.toFinAlgebra) where
  /-- Degree of the enlarged Galois extension. -/
  dim : Nat
  /-- The enlarged finite field extension. -/
  field : FinFieldExt K dim
  /-- Galois automorphism group of `field`. -/
  autGroup : AutoGroup field
  /-- Galois certificate. -/
  isGalois : autGroup.IsGalois
  /-- Solvability certificate at depth `s + 1`. -/
  solvable : Action.Trivial (derivedAt autGroup.regularAction (s + 1))
  /-- Embedding of `M1` into `field`. -/
  emb : AlgEmbedding M1.toFinAlgebra field.toFinAlgebra
  /-- Element `β ∈ field` satisfying `β^p = emb(r)`. -/
  root : AlgElem field.toFinAlgebra
  /-- Defining radical equation `root^p = emb(r)`. -/
  root_pow : root ^ p = emb.toFun r

/-- **Prime radical solvable closure**: given a solvable Galois extension `(M1, G1)` (depth `s`)
containing a primitive `p`-th root of unity `ζ` (`p` prime) and a nonzero element `r ∈ M1`,
builds a solvable Galois extension `(M2, G2)` (depth `s + 1`), an embedding `emb : M1 ↪ M2`,
and an element `β ∈ M2` with `β^p = emb(r)`. -/
def galois_solvable_adjoin_prime_radical {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    {d1 : Nat} {M1 : FinFieldExt K d1} (G1 : AutoGroup M1) (hGal1 : G1.IsGalois)
    {s : Nat} (hSolv1 : Action.Trivial (derivedAt G1.regularAction s))
    {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (ζ : AlgElem M1.toFinAlgebra) (hZetaPow : ζ ^ p = 1) (hZetaNe : ζ ≠ 1)
    (r : AlgElem M1.toFinAlgebra) (hrNz : r ≠ 0) :
    PrimeRadicalClosure M1 s p r :=
  have hp2 : 2 ≤ p := Purelib.NumberTheory.Prime.two_le hp
  have hp1 : 1 ≤ p := by omega0
  have hM1Char : CharZeroField (AlgElem M1.toFinAlgebra) := charZero_finFieldExt hK M1
  -- Orbit polynomial `P_rad(X) = ∏_{g : Fin G1.order} (X^p - (G1.aut g) r)` in `M1[X]`.
  let orbitBins : Fin G1.order → DensePolynomial (AlgElem M1.toFinAlgebra) :=
    fun g => monicBinomial p ((G1.aut g).toFun r)
  let PRad : DensePolynomial (AlgElem M1.toFinAlgebra) := polyProdFin orbitBins
  have hPRadNz : PRad.isZero = false :=
    polyProdFin_isZero_false hM1Char orbitBins fun g => (monicBinomial_props hM1Char hp1 _).1
  have hPRadInv : ∀ (h : Fin G1.order) (x : AlgElem M1.toFinAlgebra),
      (mapDensePoly (G1.aut h).toFun PRad).eval x = PRad.eval x := fun h x => by
    -- Express `evalPolyRing (G1.aut h).ringMap PRad x = ∏_g (x^p - (G1.aut (h * g)) r)`.
    have hMapBin : ∀ (c : AlgElem M1.toFinAlgebra),
        (mapDensePoly (G1.aut h).toFun (monicBinomial p c)).eval x = x ^ p - (G1.aut h).toFun c := fun c => by
      have hEv : (mapDensePoly (G1.aut h).toFun (monicBinomial p c)).eval x =
          evalPolyRing (G1.aut h).ringMap (monicBinomial p c) x := rfl
      rw [hEv]
      have hRep : ∀ (k : Nat) (acc : AlgElem M1.toFinAlgebra),
          ((List.replicate k (0 : AlgElem M1.toFinAlgebra) ++ [-c]).map (G1.aut h).toFun).foldl
            (fun a b => a * x + b) acc = acc * x ^ (k + 1) - (G1.aut h).toFun c := by
        intro k
        induction k with
        | zero =>
            intro acc
            change acc * x + (G1.aut h).toFun (-c) = acc * x ^ 1 - (G1.aut h).toFun c
            rw [(G1.aut h).map_neg]; ring1
        | succ k ih =>
            intro acc
            change ((List.replicate k (0 : AlgElem M1.toFinAlgebra) ++ [-c]).map (G1.aut h).toFun).foldl
              (fun a b => a * x + b) (acc * x + (G1.aut h).toFun 0) = _
            rw [ih, (G1.aut h).map_zero, pow_succ]; ring1
      change ((List.replicate (p - 1) (0 : AlgElem M1.toFinAlgebra) ++ [-c]).map (G1.aut h).toFun).foldl
        (fun a b => a * x + b) (0 * x + (G1.aut h).toFun 1) = x ^ p - (G1.aut h).toFun c
      rw [hRep (p - 1), (G1.aut h).map_one]
      have hSub : p - 1 + 1 = p := by omega0
      rw [hSub]; ring1
    have hMapProd : ∀ (n : Nat) (fs : Fin n → DensePolynomial (AlgElem M1.toFinAlgebra)),
        (mapDensePoly (G1.aut h).toFun (polyProdFin fs)).eval x =
          ringProdFin fun i => (mapDensePoly (G1.aut h).toFun (fs i)).eval x := by
      intro n
      induction n with
      | zero =>
          intro _
          change (0 : AlgElem M1.toFinAlgebra) * x + (G1.aut h).toFun 1 = 1
          rw [(G1.aut h).map_one]; ring1
      | succ n ihn =>
          intro fs
          have hMul : (mapDensePoly (G1.aut h).toFun (fs 0 * polyProdFin (fun i => fs i.succ))).eval x =
              (mapDensePoly (G1.aut h).toFun (fs 0)).eval x *
                (mapDensePoly (G1.aut h).toFun (polyProdFin (fun i => fs i.succ))).eval x := by
            exact evalPolyRing_mul hM1Char (G1.aut h).ringMap (fs 0) (polyProdFin (fun i => fs i.succ)) x
          change (mapDensePoly (G1.aut h).toFun (fs 0 * polyProdFin (fun i => fs i.succ))).eval x =
            (mapDensePoly (G1.aut h).toFun (fs 0)).eval x *
              ringProdFin fun i => (mapDensePoly (G1.aut h).toFun (fs i.succ)).eval x
          rw [hMul, ihn (fun i => fs i.succ)]
    rw [hMapProd G1.order orbitBins, eval_polyProdFin]
    have hEach : ∀ g : Fin G1.order,
        (mapDensePoly (G1.aut h).toFun (orbitBins g)).eval x =
          (orbitBins (G1.mul h g)).eval x := fun g => by
      dsimp only [orbitBins]
      rw [hMapBin, eval_monicBinomial hp1, ← G1.aut_mul]
    rw [ringProdFin_congr_rc hEach]
    exact ringProdFin_bijection (fun g => G1.mul h g) (fun g => G1.mul (G1.inv h) g)
      (fun g => by rw [← G1.mul_assoc, G1.mul_inv, G1.id_mul])
      (fun g => by rw [← G1.mul_assoc, G1.inv_mul, G1.id_mul])
      (fun g => (orbitBins g).eval x)
  let desc := descendInvariantPoly hK G1 hGal1 PRad hPRadNz hPRadInv
  let PK : DensePolynomial K := desc.val
  have hPKNz : PK.isZero = false := desc.property.1
  have hPKEvalM1 : ∀ x : AlgElem M1.toFinAlgebra, evalPolyAlg PK x = PRad.eval x := desc.property.2
  -- Form compositum of `(M1, G1)` with `PK`!
  let comp := galoisCompositum hK facK G1 hGal1 PK hPKNz
  let S := comp.split
  have hSChar : CharZeroField (AlgElem S.field.toFinAlgebra) := charZero_finFieldExt hK S.field
  -- Map `PK` into `S.field[X]`: `evalPolyAlg PK x = ∏_g (x^p - comp.emb ((G1.aut g) r))` for all `x ∈ S.field`!
  have hPKEvalS : ∀ x : AlgElem S.field.toFinAlgebra,
      evalPolyAlg PK x = ringProdFin fun g : Fin G1.order => x ^ p - comp.emb.toFun ((G1.aut g).toFun r) := by
    let pKInM1 : DensePolynomial (AlgElem M1.toFinAlgebra) :=
      mapDensePoly (AlgElem.scalar (A := M1.toFinAlgebra)) PK
    have hEqM1 : ∀ t : AlgElem M1.toFinAlgebra, pKInM1.eval t = PRad.eval t := fun t => by
      have h1 : pKInM1.eval t = evalPolyAlg PK t := by rw [evalPolyAlg_eq_evalPolyRing_rc]; rfl
      rw [h1, hPKEvalM1 t]
    have hNormEq : pKInM1.normalize = PRad.normalize := charZero_normalize_eq_of_eval_eq hM1Char hEqM1
    intro x
    -- Apply `evalPolyRing comp.emb.toAlgHom.ringMap` to both sides of `hNormEq`!
    have hLhs : evalPolyRing comp.emb.toAlgHom.ringMap pKInM1 x = evalPolyAlg PK x := by
      rw [evalPolyAlg_eq_evalPolyRing_rc]
      have hGo : ∀ (cs : List K) (acc : AlgElem S.field.toFinAlgebra),
          ((cs.map (AlgElem.scalar (A := M1.toFinAlgebra))).map comp.emb.toFun).foldl
            (fun a c => a * x + c) acc =
            (cs.map (AlgElem.scalar (A := S.field.toFinAlgebra))).foldl (fun a c => a * x + c) acc := by
        intro cs
        induction cs with
        | nil => intro _; rfl
        | cons a as iha =>
            intro acc
            rw [List.map_cons, List.map_cons, List.map_cons]
            have hSc : comp.emb.toFun (AlgElem.scalar a) = AlgElem.scalar a := comp.emb.toAlgHom.map_scalar a
            change _ = (as.map (AlgElem.scalar (A := S.field.toFinAlgebra))).foldl _ (acc * x + AlgElem.scalar a)
            rw [← hSc]; exact iha _
      exact hGo PK.coeffs 0
    have hRhs : evalPolyRing comp.emb.toAlgHom.ringMap PRad x =
        ringProdFin fun g : Fin G1.order => x ^ p - comp.emb.toFun ((G1.aut g).toFun r) := by
      have hMapBin : ∀ (c : AlgElem M1.toFinAlgebra),
          evalPolyRing comp.emb.toAlgHom.ringMap (monicBinomial p c) x = x ^ p - comp.emb.toFun c := fun c => by
        have hRep : ∀ (k : Nat) (acc : AlgElem S.field.toFinAlgebra),
            ((List.replicate k (0 : AlgElem M1.toFinAlgebra) ++ [-c]).map comp.emb.toFun).foldl
              (fun a b => a * x + b) acc = acc * x ^ (k + 1) - comp.emb.toFun c := by
          intro k
          induction k with
          | zero =>
              intro acc
              change acc * x + comp.emb.toFun (-c) = acc * x ^ 1 - comp.emb.toFun c
              rw [comp.emb.toAlgHom.map_neg]; ring1
          | succ k ih =>
              intro acc
              change ((List.replicate k (0 : AlgElem M1.toFinAlgebra) ++ [-c]).map comp.emb.toFun).foldl
                (fun a b => a * x + b) (acc * x + comp.emb.toFun 0) = _
              rw [ih, comp.emb.toAlgHom.map_zero, pow_succ]; ring1
        change ((List.replicate (p - 1) (0 : AlgElem M1.toFinAlgebra) ++ [-c]).map comp.emb.toFun).foldl
          (fun a b => a * x + b) (0 * x + comp.emb.toFun 1) = x ^ p - comp.emb.toFun c
        rw [hRep (p - 1), comp.emb.toAlgHom.map_one]
        have hSub : p - 1 + 1 = p := by omega0
        rw [hSub]; ring1
      have hMapProd : ∀ (n : Nat) (fs : Fin n → DensePolynomial (AlgElem M1.toFinAlgebra)),
          evalPolyRing comp.emb.toAlgHom.ringMap (polyProdFin fs) x =
            ringProdFin fun i => evalPolyRing comp.emb.toAlgHom.ringMap (fs i) x := by
        intro n
        induction n with
        | zero =>
            intro _
            change (0 : AlgElem S.field.toFinAlgebra) * x + comp.emb.toFun 1 = 1
            rw [comp.emb.toAlgHom.map_one]; ring1
        | succ n ihn =>
            intro fs
            change evalPolyRing comp.emb.toAlgHom.ringMap (fs 0 * polyProdFin (fun i => fs i.succ)) x =
              evalPolyRing comp.emb.toAlgHom.ringMap (fs 0) x *
                ringProdFin fun i => evalPolyRing comp.emb.toAlgHom.ringMap (fs i.succ) x
            rw [evalPolyRing_mul hM1Char, ihn (fun i => fs i.succ)]
      rw [hMapProd G1.order orbitBins]
      apply ringProdFin_congr_rc; intro g; exact hMapBin _
    have hNormEval : ∀ q : DensePolynomial (AlgElem M1.toFinAlgebra),
        evalPolyRing comp.emb.toAlgHom.ringMap q.normalize x = evalPolyRing comp.emb.toAlgHom.ringMap q x := by
      intro q
      have hDrop : ∀ cs : List (AlgElem M1.toFinAlgebra),
          ((cs.dropWhile (fun y => decide (y = 0))).map comp.emb.toFun).foldl (fun a c => a * x + c) 0 =
            (cs.map comp.emb.toFun).foldl (fun a c => a * x + c) 0 := by
        intro cs
        induction cs with
        | nil => rfl
        | cons a as iha =>
            change ((match decide (a = 0) with
              | true => as.dropWhile _ | false => a :: as).map comp.emb.toFun).foldl _ 0 =
              (as.map comp.emb.toFun).foldl _ (0 * x + comp.emb.toFun a)
            by_cases ha : a = 0
            · subst ha
              rw [decide_eq_true_rc (rfl : (0 : AlgElem M1.toFinAlgebra) = 0), comp.emb.toAlgHom.map_zero]
              have h0 : (0 : AlgElem S.field.toFinAlgebra) * x + 0 = 0 := by ring1
              rw [h0]; exact iha
            · rw [decide_eq_false_rc ha, List.map_cons]; rfl
      exact hDrop q.coeffs
    rw [← hLhs, ← hNormEval pKInM1, hNormEq, hNormEval PRad, hRhs]
  -- Step A: Show `Stab(comp.emb)` is abelian!
  let ζS : AlgElem S.field.toFinAlgebra := comp.emb.toFun ζ
  have hZetaSPow : ζS ^ p = 1 := by
    dsimp only [ζS]; rw [← comp.emb.toAlgHom.map_pow, hZetaPow, comp.emb.toAlgHom.map_one]
  have hZetaSNe : ζS ≠ 1 := fun h1 => hZetaNe (comp.emb.injective (h1.trans comp.emb.toAlgHom.map_one.symm))
  have hZetaSGen := prime_root_of_unity_generates S.field hp ζS hZetaSPow hZetaSNe
  have hAbStab : ∀ σ τ : Fin S.autGroup.order,
      (S.autGroup.stabilizer comp.emb).mem σ = true →
      (S.autGroup.stabilizer comp.emb).mem τ = true →
      S.autGroup.mul σ τ = S.autGroup.mul τ σ := fun σ τ hσ hτ => by
    apply S.autGroup.faithful
    apply S.gen_unique S.field
    intro i
    rw [S.autGroup.aut_mul, S.autGroup.aut_mul]
    cases comp.root_dichotomy i with
    | inl hInM =>
        obtain ⟨x, hx⟩ := hInM
        rw [hx]
        have hσx := (S.autGroup.mem_stabilizer_iff comp.emb σ).mp hσ x
        have hτx := (S.autGroup.mem_stabilizer_iff comp.emb τ).mp hτ x
        rw [hτx, hσx, hτx]
    | inr hRootPK =>
        rw [hPKEvalS (S.roots i)] at hRootPK
        obtain ⟨g, hg0⟩ := ringProdFin_eq_zero_iff_rc (one_ne_zero_of_charZero hSChar) _ hRootPK
        let c : AlgElem M1.toFinAlgebra := (G1.aut g).toFun r
        have hRiPow : (S.roots i) ^ p = comp.emb.toFun c := by
          calc (S.roots i) ^ p = ((S.roots i) ^ p - comp.emb.toFun c) + comp.emb.toFun c := by ring1
            _ = 0 + comp.emb.toFun c := by rw [hg0]
            _ = comp.emb.toFun c := zero_add _
        have hCNz : comp.emb.toFun c ≠ 0 := fun h0 => by
          have hc0 : c = 0 := comp.emb.injective (h0.trans comp.emb.toAlgHom.map_zero.symm)
          exact hrNz (RingMap.injective_of_field (G1.aut g).ringMap
            (fun h1 => M1.one_ne_zero (congrArg AlgElem.val h1))
            (hc0.trans (G1.aut g).map_zero.symm))
        have hRiNz : S.roots i ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by omega0 : p ≠ 0)] at hRiPow
          exact hCNz hRiPow.symm
        have hScale : ∀ μ : Fin S.autGroup.order,
            (S.autGroup.stabilizer comp.emb).mem μ = true →
            ∃ k : Fin p, (S.autGroup.aut μ).toFun (S.roots i) = ζS ^ k.val * S.roots i := fun μ hμ => by
          let ω := (S.autGroup.aut μ).toFun (S.roots i) * (S.roots i)⁻¹
          have hOmPow : ω ^ p = 1 := by
            dsimp only [ω]
            rw [commRing_mul_pow, ← (S.autGroup.aut μ).map_pow, hRiPow,
              (S.autGroup.mem_stabilizer_iff comp.emb μ).mp hμ c]
            have hInvPow : ((S.roots i)⁻¹) ^ p = (comp.emb.toFun c)⁻¹ := by
              have hMul : comp.emb.toFun c * ((S.roots i)⁻¹) ^ p = 1 := by
                rw [← hRiPow, ← commRing_mul_pow, ExplicitField.mul_inv_cancel _ hRiNz, one_pow]
              calc ((S.roots i)⁻¹) ^ p = (comp.emb.toFun c)⁻¹ * (comp.emb.toFun c * ((S.roots i)⁻¹) ^ p) := by
                    rw [← mul_assoc, field_inv_mul_cancel_rc hCNz, one_mul]
                _ = (comp.emb.toFun c)⁻¹ * 1 := by rw [hMul]
                _ = (comp.emb.toFun c)⁻¹ := mul_one _
            rw [hInvPow, ExplicitField.mul_inv_cancel _ hCNz]
          obtain ⟨k, hk⟩ := hZetaSGen.2 ω hOmPow
          refine ⟨k, ?_⟩
          calc (S.autGroup.aut μ).toFun (S.roots i)
              = ((S.autGroup.aut μ).toFun (S.roots i) * (S.roots i)⁻¹) * S.roots i := by
                  rw [mul_assoc, field_inv_mul_cancel_rc hRiNz, mul_one]
            _ = ζS ^ k.val * S.roots i := by rw [← hk]
        obtain ⟨a, ha⟩ := hScale σ hσ
        obtain ⟨b, hb⟩ := hScale τ hτ
        have hσZ : (S.autGroup.aut σ).toFun ζS = ζS := (S.autGroup.mem_stabilizer_iff comp.emb σ).mp hσ ζ
        have hτZ : (S.autGroup.aut τ).toFun ζS = ζS := (S.autGroup.mem_stabilizer_iff comp.emb τ).mp hτ ζ
        rw [hb, (S.autGroup.aut σ).map_mul, (S.autGroup.aut σ).map_pow, hσZ, ha,
          (S.autGroup.aut τ).map_mul, (S.autGroup.aut τ).map_pow, hτZ, hb]
        ring1
  have hSolv2 : Action.Trivial (derivedAt S.autGroup.regularAction (s + 1)) :=
    galois_solvable_of_abelian_stabilizer hK G1 hGal1 S.autGroup comp.emb hSolv1 hAbStab
  -- Step B: `PK` splits into linear factors in `S.field`, so its factor `X^p - comp.emb r` has a root `β ∈ S.field`!
  have hPKSplits : ∃ (c : AlgElem S.field.toFinAlgebra) (n : Nat) (bs : Fin n → AlgElem S.field.toFinAlgebra),
      c ≠ 0 ∧ ∀ x : AlgElem S.field.toFinAlgebra,
        evalPolyAlg PK x = c * ringProdFin fun i => x - bs i := by
    let facPK := facK.factor PK hPKNz
    have hFactorListSplits : ∀ (ls : List (DensePolynomial K)),
        (∀ m ∈ ls, m.isZero = false ∧ 1 ≤ m.natDegree ∧ PolyIrreducible m ∧
          ∃ q : DensePolynomial K, ∀ x : K, PK.eval x = m.eval x * q.eval x) →
        ∃ (c : AlgElem S.field.toFinAlgebra) (n : Nat) (bs : Fin n → AlgElem S.field.toFinAlgebra),
          c ≠ 0 ∧ ∀ x : AlgElem S.field.toFinAlgebra,
            evalPolyAlg (factorListProd ls) x = c * ringProdFin fun i => x - bs i := by
      intro ls
      induction ls with
      | nil =>
          intro _
          refine ⟨1, 0, Fin.elim0, one_ne_zero_of_charZero hSChar, fun x => ?_⟩
          change evalPolyAlg (DensePolynomial.constant (1 : K)) x = 1 * 1
          rw [evalPolyAlg_constant, AlgElem.scalar_one, mul_one]
      | cons m ms ihm =>
          intro hAll
          obtain ⟨hmNz, hmDeg, hmIrr, hmDvd⟩ := hAll m List.mem_cons_self
          obtain ⟨rm, hrmNz, hrmEq⟩ := comp.g_irred_dvd hmNz hmDeg hmIrr hmDvd
          obtain ⟨mRoots, hmSplit⟩ := poly_splits_of_dvd_splits hK S.field hmNz hrmNz hrmEq
            S.roots S.splits comp.roots_nodup
          obtain ⟨c2, n2, r2, hc2Nz, hr2Split⟩ := ihm (fun q hq => hAll q (List.mem_cons_of_mem m hq))
          obtain ⟨rComb, hrComb⟩ := splits_prod_combine mRoots r2
          have hmLcNz : AlgElem.scalar (A := S.field.toFinAlgebra) m.leadingCoeff ≠ 0 := fun h0 =>
            DensePolynomial.leadingCoeff_ne_zero hmNz (S.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
          have hProdCNz : AlgElem.scalar (A := S.field.toFinAlgebra) m.leadingCoeff * c2 ≠ 0 := fun h0 =>
            (field_mul_eq_zero_rc h0).elim hmLcNz hc2Nz
          refine ⟨AlgElem.scalar m.leadingCoeff * c2, m.natDegree + n2, rComb, hProdCNz, fun x => ?_⟩
          change evalPolyAlg (m * factorListProd ms) x = _
          rw [evalPolyAlg_mul, hmSplit x, hr2Split x, ← hrComb x]
          ring1
    have hDvdEach : ∀ (ls : List (DensePolynomial K)),
        (∀ m ∈ ls, ∃ q : DensePolynomial K, ∀ x : K, (factorListProd ls).eval x = m.eval x * q.eval x) := by
      intro ls
      induction ls with
      | nil => intro _ h; exact False.elim (List.not_mem_nil h)
      | cons a as iha =>
          intro m hm
          cases hm with
          | head => exact ⟨factorListProd as, fun x => eval_factorListProd_cons a as x⟩
          | tail _ h' =>
              obtain ⟨q, hq⟩ := iha m h'
              exact ⟨a * q, fun x => by rw [eval_factorListProd_cons, hq x, DensePolynomial.eval_mul]; ring1⟩
    obtain ⟨c0, n0, bs0, hc0Nz, hbs0⟩ := hFactorListSplits facPK.factors fun m hm =>
      ⟨facPK.factors_nonzero m hm, facPK.factors_pos_deg m hm, facPK.factors_irred m hm,
        Exists.elim (hDvdEach facPK.factors m hm) fun q hq =>
          ⟨DensePolynomial.scale facPK.scalar q, fun x => by
            rw [facPK.eval_eq x, hq x, DensePolynomial.eval_scale]; ring1⟩⟩
    have hScNz : AlgElem.scalar (A := S.field.toFinAlgebra) facPK.scalar ≠ 0 := fun h0 =>
      facPK.scalar_ne_zero (S.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
    refine ⟨AlgElem.scalar facPK.scalar * c0, n0, bs0,
      fun h0 => (field_mul_eq_zero_rc h0).elim hScNz hc0Nz, fun x => ?_⟩
    rw [evalPolyAlg_eq_of_eval_eq hK (q := DensePolynomial.scale facPK.scalar (factorListProd facPK.factors))
      (fun t => by rw [facPK.eval_eq t, DensePolynomial.eval_scale]),
      evalPolyAlg_scale_rc, hbs0 x, mul_assoc]
  -- Extract a root `β ∈ S.field` of `X^p - comp.emb r` using `exists_root_of_dvd_linear_prod`!
  have hExBeta : ∃ i : Fin comp.poly.natDegree, (S.roots i) ^ p = comp.emb.toFun r := by
    -- Actually, we can extract directly from `hPKSplits`: `∃ β, β^p = comp.emb r`!
    -- Wait: to stay constructive in `Type`, we want a computable `β : AlgElem S.field.toFinAlgebra`!
    -- Every root `β` of `X^p - comp.emb r` is a root of `PK`, hence a root of `comp.poly` (by `S.splits`),
    -- hence EQUALS `S.roots i` for some `i : Fin comp.poly.natDegree`!!
    obtain ⟨c, n, bs, hcNz, hSplit⟩ := hPKSplits
    let PKS : DensePolynomial (AlgElem S.field.toFinAlgebra) :=
      mapDensePoly (AlgElem.scalar (A := S.field.toFinAlgebra)) PK
    let RBin : DensePolynomial (AlgElem S.field.toFinAlgebra) := monicBinomial p (comp.emb.toFun r)
    let QRest : DensePolynomial (AlgElem S.field.toFinAlgebra) :=
      polyProdFin fun g : Fin G1.order =>
        if g = G1.id then DensePolynomial.constant 1
        else monicBinomial p (comp.emb.toFun ((G1.aut g).toFun r))
    have hRBinProps := monicBinomial_props hSChar hp1 (comp.emb.toFun r)
    have hDvdS : ∀ x : AlgElem S.field.toFinAlgebra, PKS.eval x = RBin.eval x * QRest.eval x := fun x => by
      have hEvL : PKS.eval x = evalPolyAlg PK x := by rw [evalPolyAlg_eq_evalPolyRing_rc]; rfl
      rw [hEvL, hPKEvalS x, eval_monicBinomial hp1, eval_polyProdFin]
      -- Pull `g = G1.id` out of `ringProdFin`!
      have hExtractId : ∀ (m : Nat) (k : Fin m) (f : Fin m → AlgElem S.field.toFinAlgebra),
          ringProdFin f = f k * ringProdFin (fun j : Fin m => if j = k then 1 else f j) := by
        intro m
        induction m with
        | zero => intro k; exact Fin.elim0 k
        | succ m ihm =>
            intro k f
            cases k using Fin.cases with
            | zero =>
                change f 0 * ringProdFin (fun j => f j.succ) =
                  f 0 * ((if (0 : Fin (m + 1)) = 0 then 1 else f 0) *
                    ringProdFin (fun j : Fin m => if j.succ = 0 then 1 else f j.succ))
                rw [ite_eq_left rfl, one_mul]
                apply congrArg (f 0 * ·)
                apply ringProdFin_congr_rc; intro j
                rw [ite_eq_right (fun h => Nat.succ_ne_zero j.val (congrArg Fin.val h))]
            | succ k' =>
                change f 0 * ringProdFin (fun j => f j.succ) =
                  f k'.succ * ((if (0 : Fin (m + 1)) = k'.succ then 1 else f 0) *
                    ringProdFin (fun j : Fin m => if j.succ = k'.succ then 1 else f j.succ))
                rw [ite_eq_right (fun h => zero_ne_succ_rc k'.val (congrArg Fin.val h))]
                rw [ihm k' (fun j => f j.succ)]
                have hTail : ringProdFin (fun j : Fin m => if j = k' then 1 else f j.succ) =
                    ringProdFin (fun j : Fin m => if j.succ = k'.succ then 1 else f j.succ) := by
                  apply ringProdFin_congr_rc; intro j
                  by_cases hj : j = k'
                  · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
                  · rw [ite_eq_right hj, ite_eq_right (fun h => hj (Fin.succ_inj.mp h))]
                rw [hTail]; ring1
      rw [hExtractId G1.order G1.id (fun g => x ^ p - comp.emb.toFun ((G1.aut g).toFun r)), G1.aut_id]
      apply congrArg ((x ^ p - comp.emb.toFun r) * ·)
      apply ringProdFin_congr_rc; intro g
      by_cases hg : g = G1.id
      · rw [ite_eq_left hg, ite_eq_left hg, DensePolynomial.eval_constant]
      · rw [ite_eq_right hg, ite_eq_right hg, eval_monicBinomial hp1]
    have hSplitS : ∀ x : AlgElem S.field.toFinAlgebra,
        PKS.eval x = c * ringProdFin fun i => x - bs i := fun x => by
      have hEvL : PKS.eval x = evalPolyAlg PK x := by rw [evalPolyAlg_eq_evalPolyRing_rc]; rfl
      rw [hEvL, hSplit x]
    obtain ⟨j, hj⟩ := exists_root_of_dvd_linear_prod hSChar hRBinProps.1 (by rw [hRBinProps.2.1]; omega0)
      hDvdS hcNz bs hSplitS
    let β := bs j
    have hBetaPow : β ^ p = comp.emb.toFun r := by
      rw [eval_monicBinomial hp1] at hj
      calc β ^ p = (β ^ p - comp.emb.toFun r) + comp.emb.toFun r := by ring1
        _ = 0 + comp.emb.toFun r := by rw [hj]
        _ = comp.emb.toFun r := zero_add _
    -- Since `evalPolyAlg PK β = 0`, `comp.poly` also vanishes at `β`, so `β = S.roots i` for some `i`!
    have hPKBeta : evalPolyAlg PK β = 0 := by
      rw [hPKEvalS β]
      apply ringProdFin_zero_of_exists_rc _ G1.id
      rw [G1.aut_id, hBetaPow, sub_self]
    -- Wait: `comp.poly = squarefreePart (m * PK)`, so `evalPolyAlg comp.poly β = 0`!
    -- Even better: directly show `evalPolyAlg comp.poly β = 0` via `comp.g_irred_dvd` or `S.splits`!
    -- Actually `PK` has an irreducible factor `hIrr` vanishing at `β`, and `hIrr | comp.poly`, so `comp.poly(β) = 0`!
    have hCompBeta : evalPolyAlg comp.poly β = 0 := by
      let facPK := facK.factor PK hPKNz
      have hProd0 : (facPK.factors.foldr (fun g acc => evalPolyAlg g β * acc) 1) = 0 := by
        have hEq := evalPolyAlg_eq_of_eval_eq hK (A := S.field.toFinAlgebra)
          (q := DensePolynomial.scale facPK.scalar (factorListProd facPK.factors))
          (fun t => by rw [facPK.eval_eq t, DensePolynomial.eval_scale]) β
        rw [hPKBeta, evalPolyAlg_scale_rc, evalPolyAlg_factorListProd] at hEq
        have hScNz : AlgElem.scalar (A := S.field.toFinAlgebra) facPK.scalar ≠ 0 := fun h0 =>
          facPK.scalar_ne_zero (S.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
        exact (field_mul_eq_zero_rc hEq.symm).resolve_left hScNz
      have hFindF : ∀ ls : List (DensePolynomial K),
          ls.foldr (fun g acc => evalPolyAlg g β * acc) 1 = 0 → ∃ g ∈ ls, evalPolyAlg g β = 0 := by
        intro ls
        induction ls with
        | nil => intro h; exact False.elim (S.field.one_ne_zero (congrArg AlgElem.val h))
        | cons a as iha =>
            intro h
            cases field_mul_eq_zero_rc h with
            | inl ha => exact ⟨a, List.mem_cons_self, ha⟩
            | inr has =>
                obtain ⟨g, hgM, hg0⟩ := iha has
                exact ⟨g, List.mem_cons_of_mem a hgM, hg0⟩
      obtain ⟨g, hgM, hg0⟩ := hFindF facPK.factors hProd0
      have hDvdEach : ∀ (ls : List (DensePolynomial K)), g ∈ ls →
          ∃ q : DensePolynomial K, ∀ x : K, (factorListProd ls).eval x = g.eval x * q.eval x := by
        intro ls
        induction ls with
        | nil => intro h; exact False.elim (List.not_mem_nil h)
        | cons a as iha =>
            intro h
            cases h with
            | head => exact ⟨factorListProd as, fun x => eval_factorListProd_cons g as x⟩
            | tail _ h' =>
                obtain ⟨q, hq⟩ := iha h'
                exact ⟨a * q, fun x => by rw [eval_factorListProd_cons, hq x, DensePolynomial.eval_mul]; ring1⟩
      obtain ⟨q, hq⟩ := hDvdEach facPK.factors hgM
      obtain ⟨rQ, _, hrQ⟩ := comp.g_irred_dvd (facPK.factors_nonzero g hgM) (facPK.factors_pos_deg g hgM)
        (facPK.factors_irred g hgM)
        ⟨DensePolynomial.scale facPK.scalar q, fun x => by
          rw [facPK.eval_eq x, hq x, DensePolynomial.eval_scale]; ring1⟩
      rw [evalPolyAlg_eq_of_eval_eq hK (q := g * rQ)
        (fun t => (hrQ t).trans (DensePolynomial.eval_mul g rQ t).symm),
        evalPolyAlg_mul, hg0, zero_mul]
    rw [S.splits β] at hCompBeta
    have hLcNz : AlgElem.scalar (A := S.field.toFinAlgebra) comp.poly.leadingCoeff ≠ 0 := fun h0 =>
      DensePolynomial.leadingCoeff_ne_zero comp.poly_nz
        (S.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact h0))
    have hP0 := (field_mul_eq_zero_rc hCompBeta).resolve_left hLcNz
    obtain ⟨i, hi0⟩ := ringProdFin_eq_zero_iff_rc (one_ne_zero_of_charZero hSChar) _ hP0
    have hEqI : β = S.roots i := by
      calc β = (β - S.roots i) + S.roots i := by ring1
        _ = 0 + S.roots i := by rw [hi0]
        _ = S.roots i := zero_add _
    exact ⟨i, hEqI ▸ hBetaPow⟩
  let iBeta := findFinMatchRC (fun i : Fin comp.poly.natDegree => (S.roots i) ^ p = comp.emb.toFun r) hExBeta
  { dim := S.dim
    field := S.field
    autGroup := S.autGroup
    isGalois := S.isGalois
    solvable := hSolv2
    emb := comp.emb
    root := S.roots iBeta.val
    root_pow := iBeta.property }

end Purelib.Algebra.Galois

