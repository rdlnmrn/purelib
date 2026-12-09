module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.Factorizer
public import Purelib.Algebra.Galois.FactorizerLift
public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Algebra.Galois.RingDet
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.GCD
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Galois.NormalBasis
import Purelib.Algebra.Galois.TragerNorm
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive splitting fields and Galois automorphism groups

Builds explicit finite splitting fields `L : FinFieldExt K dim` and Galois
automorphism groups `G : AutoGroup L` for polynomials over any characteristic-zero
explicit field `K` equipped with a `PolyFactorizer K`:

1. `autoGroupOfCompleteHoms`: turns any complete, pairwise-distinct family of `N`
   `K`-algebra endomorphisms of `L : FinFieldExt K N` into a Galois `AutoGroup L`.
2. `SplittingFieldData`: packages the splitting field `field`, roots `roots`,
   complete factorization identity `splits`, lifted factorizer `fac`, uniqueness of
   homomorphisms from root images (`gen_unique`), Galois `AutoGroup` (`autGroup`),
   and (for squarefree polynomials) the faithful permutation representation
   `rootPerm : Fin autGroup.order → Permutation f.natDegree`.
3. `splittingFieldOfSquarefree` and `splittingField`: executable splitting-field
   constructions for squarefree and arbitrary positive-degree polynomials.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Data.Fin.Bijection.Basic (Permutation)
open Purelib.Data.List.Map (length_map)
open Purelib.Data.List.OfFn.Basic (ofFn_succ length_ofFn)
open Purelib.Data.Nat.Division (div_lt_of_lt_mul div_eq_of_lt mul_add_div mod_add_div)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative
  (derivative derivative_normalize eval_derivative_mul)
open Purelib.Polynomial.Dense.GCD (gcd leftCoefficient rightCoefficient gcd_eval_identity gcd_isZero_false)
open Purelib.Polynomial.Dense.RootBound.Extensionality (nodup_zeros_length_lt_degreeCount)

/-! ## Private constructive helpers -/

private theorem field_inv_mul_cancel_sf {K : Type*} [ExplicitField K] {a : K} (ha : a ≠ 0) :
    a⁻¹ * a = 1 :=
  (mul_comm a⁻¹ a).trans (ExplicitField.mul_inv_cancel a ha)

private theorem field_mul_eq_zero_sf {K : Type*} [ExplicitField K] [DecidableEq K]
    {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  if ha : a = 0 then Or.inl ha
  else Or.inr (by
    calc b = (a⁻¹ * a) * b := by rw [field_inv_mul_cancel_sf ha, one_mul]
      _ = a⁻¹ * (a * b) := by ring1
      _ = a⁻¹ * 0 := by rw [h]
      _ = 0 := mul_zero _)

private theorem decide_eq_true_sf {P : Prop} [Decidable P] (hP : P) : decide P = true := by
  cases h : decide P with
  | true => rfl
  | false => exact False.elim (of_decide_eq_false h hP)

private theorem decide_eq_false_sf {P : Prop} [Decidable P] (hP : ¬ P) : decide P = false := by
  cases h : decide P with
  | false => rfl
  | true => exact False.elim (hP (of_decide_eq_true h))

private theorem dropWhile_map_zero_sf {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (f : F1 → F2) (hf0 : f 0 = 0) (hfInj : ∀ a : F1, f a = 0 → a = 0) :
    (cs : List F1) →
      (cs.map f).dropWhile (fun x => decide (x = 0)) =
        (cs.dropWhile (fun x => decide (x = 0))).map f
  | [] => rfl
  | a :: rest => by
      rw [List.map_cons]
      change (match decide (f a = 0) with
          | true => (rest.map f).dropWhile (fun x => decide (x = 0))
          | false => f a :: rest.map f) =
        (match decide (a = 0) with
          | true => rest.dropWhile (fun x => decide (x = 0))
          | false => a :: rest).map f
      by_cases ha : a = 0
      · subst ha
        rw [decide_eq_true_sf hf0, decide_eq_true_sf (rfl : (0 : F1) = 0)]
        exact dropWhile_map_zero_sf f hf0 hfInj rest
      · have hfa : f a ≠ 0 := fun h0 => ha (hfInj a h0)
        rw [decide_eq_false_sf hfa, decide_eq_false_sf ha]; rfl

private theorem mapDensePoly_isZero_of_inj {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (f : F1 → F2) (hf0 : f 0 = 0) (hfInj : ∀ a : F1, f a = 0 → a = 0)
    (p : DensePolynomial F1) :
    (mapDensePoly f p).isZero = p.isZero := by
  unfold DensePolynomial.isZero DensePolynomial.normalize mapDensePoly
  dsimp only; rw [dropWhile_map_zero_sf f hf0 hfInj p.coeffs]
  cases p.coeffs.dropWhile (fun x => decide (x = 0)) with
  | nil => rfl
  | cons _ _ => rfl

private theorem mapDensePoly_natDegree_of_inj {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (f : F1 → F2) (hf0 : f 0 = 0) (hfInj : ∀ a : F1, f a = 0 → a = 0)
    (p : DensePolynomial F1) :
    (mapDensePoly f p).natDegree = p.natDegree := by
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize mapDensePoly
  dsimp only; rw [dropWhile_map_zero_sf f hf0 hfInj p.coeffs, length_map]

private theorem mapDensePoly_leadingCoeff_of_inj {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (f : F1 → F2) (hf0 : f 0 = 0) (hfInj : ∀ a : F1, f a = 0 → a = 0)
    (p : DensePolynomial F1) :
    (mapDensePoly f p).leadingCoeff = f p.leadingCoeff := by
  unfold DensePolynomial.leadingCoeff DensePolynomial.normalize mapDensePoly
  dsimp only; rw [dropWhile_map_zero_sf f hf0 hfInj p.coeffs]
  cases p.coeffs.dropWhile (fun x => decide (x = 0)) with
  | nil => exact hf0.symm
  | cons a _ => rfl

private theorem ringProdFin_eq_zero_iff {K : Type*} [ExplicitField K] [DecidableEq K]
    (h10 : (1 : K) ≠ 0) :
    {n : Nat} → (f : Fin n → K) → ringProdFin f = 0 → ∃ i : Fin n, f i = 0
  | 0, _, h => False.elim (h10 h)
  | _ + 1, f, h => by
      change f 0 * ringProdFin (fun i => f i.succ) = 0 at h
      cases field_mul_eq_zero_sf h with
      | inl h0 => exact ⟨0, h0⟩
      | inr hRest =>
          obtain ⟨i, hi⟩ := ringProdFin_eq_zero_iff h10 (fun i => f i.succ) hRest
          exact ⟨i.succ, hi⟩

private theorem ringProdFin_zero_of_exists {R : Type*} [CommRing R] :
    {n : Nat} → (f : Fin n → R) → (i : Fin n) → f i = 0 → ringProdFin f = 0
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, f, i, hi => by
      change f 0 * ringProdFin (fun j => f j.succ) = 0
      cases i using Fin.cases with
      | zero => rw [hi, zero_mul]
      | succ j => rw [ringProdFin_zero_of_exists (fun r => f r.succ) j hi, mul_zero]

private theorem ringProdFin_splitLast {R : Type*} [CommRing R] :
    {n : Nat} → (f : Fin (n + 1) → R) →
      ringProdFin f = ringProdFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
        f ⟨n, Nat.le_refl (n + 1)⟩
  | 0, f => by change f 0 * 1 = 1 * f 0; ring1
  | n + 1, f => by
      change f 0 * ringProdFin (fun i : Fin (n + 1) => f i.succ) =
        (f 0 * ringProdFin (fun i : Fin n => f i.succ.castSucc)) * f ⟨n + 1, Nat.le_refl (n + 2)⟩
      rw [ringProdFin_splitLast (fun i : Fin (n + 1) => f i.succ), mul_assoc]; rfl

private theorem evalPolyAlg_eq_evalPolyRing {K : Type*} [ExplicitField K] [DecidableEq K]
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

private theorem poly_eval_eq_const_of_deg0 {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} (hpNz : p.isZero = false) (hpDeg : p.natDegree = 0) :
    p.leadingCoeff ≠ 0 ∧ ∀ x : K, p.eval x = p.leadingCoeff := by
  have hLc := DensePolynomial.leadingCoeff_ne_zero hpNz
  have hCnt : p.degreeCount = 1 := by
    have h := DensePolynomial.natDegree_add_one_eq_degreeCount hpNz; omega0
  have hLen : p.normalize.coeffs.length = 1 := hCnt
  refine ⟨hLc, fun x => ?_⟩
  rw [← DensePolynomial.eval_normalize]
  cases hN : p.normalize.coeffs with
  | nil => rw [hN] at hLen; exact Nat.noConfusion hLen
  | cons a rest =>
      cases rest with
      | nil =>
          have hLcEq : p.leadingCoeff = a := by unfold DensePolynomial.leadingCoeff; rw [hN]; rfl
          rw [hLcEq]
          have hNormEq : p.normalize = ⟨[a]⟩ := by
            cases hP : p.normalize with
            | mk cs => rw [hP] at hN; change cs = [a] at hN; rw [hN]
          rw [hNormEq]; change (0 * x + a) = a; ring1
      | cons _ _ => rw [hN] at hLen; exact Nat.noConfusion (Nat.succ.inj hLen)

private theorem poly_natDegree_of_eval_eq_sf {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K} (hEv : ∀ x : K, p.eval x = q.eval x) :
    p.natDegree = q.natDegree := by
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount
  rw [charZero_normalize_eq_of_eval_eq hK hEv]

private theorem poly_isZero_of_eval_eq_sf {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K} (hEv : ∀ x : K, p.eval x = q.eval x) :
    p.isZero = q.isZero := by
  unfold DensePolynomial.isZero
  rw [charZero_normalize_eq_of_eval_eq hK hEv]

private theorem poly_leadingCoeff_of_eval_eq_sf {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K} (hEv : ∀ x : K, p.eval x = q.eval x) :
    p.leadingCoeff = q.leadingCoeff := by
  unfold DensePolynomial.leadingCoeff
  rw [charZero_normalize_eq_of_eval_eq hK hEv]

private theorem list_filter_mem_iff {α : Type*} (p : α → Bool) :
    (l : List α) → (x : α) → (x ∈ l.filter p ↔ x ∈ l ∧ p x = true)
  | [], _ => ⟨fun h => False.elim (List.not_mem_nil h), fun h => False.elim (List.not_mem_nil h.1)⟩
  | a :: rest, x => by
      unfold List.filter
      cases hpa : p a with
      | true =>
          dsimp only
          constructor
          · intro hx
            cases hx with
            | head => exact ⟨List.mem_cons_self, hpa⟩
            | tail _ hr =>
                have ⟨h1, h2⟩ := (list_filter_mem_iff p rest x).mp hr
                exact ⟨List.mem_cons_of_mem a h1, h2⟩
          · intro ⟨hx, hpx⟩
            cases hx with
            | head => exact List.mem_cons_self
            | tail _ hr => exact List.mem_cons_of_mem a ((list_filter_mem_iff p rest x).mpr ⟨hr, hpx⟩)
      | false =>
          dsimp only
          constructor
          · intro hx
            have ⟨h1, h2⟩ := (list_filter_mem_iff p rest x).mp hx
            exact ⟨List.mem_cons_of_mem a h1, h2⟩
          · intro ⟨hx, hpx⟩
            cases hx with
            | head => rw [hpa] at hpx; exact Bool.noConfusion hpx
            | tail _ hr => exact (list_filter_mem_iff p rest x).mpr ⟨hr, hpx⟩

private theorem list_filter_nodup {α : Type*} (p : α → Bool) :
    (l : List α) → l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hN => by
      cases hN with
      | cons hHead hTail =>
          unfold List.filter
          cases p a with
          | true =>
              dsimp only
              exact List.Pairwise.cons (fun y hy => hHead y ((list_filter_mem_iff p rest y).mp hy).1)
                (list_filter_nodup p rest hTail)
          | false =>
              dsimp only; exact list_filter_nodup p rest hTail

private theorem list_map_nodup_of_inj {α β : Type*} {f : α → β}
    (hf : ∀ x y, f x = f y → x = y) :
    (l : List α) → l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hN => by
      cases hN with
      | cons hHead hTail =>
          rw [List.map_cons]
          refine List.Pairwise.cons (fun y hy hEq => ?_) (list_map_nodup_of_inj hf rest hTail)
          have hEx : ∀ (r : List α), y ∈ r.map f → ∃ z, z ∈ r ∧ f z = y := by
            intro r
            induction r with
            | nil => intro h; exact False.elim (List.not_mem_nil h)
            | cons b bs ih =>
                intro h; rw [List.map_cons] at h
                cases h with
                | head => exact ⟨b, List.mem_cons_self, rfl⟩
                | tail _ h' => obtain ⟨z, hz1, hz2⟩ := ih h'; exact ⟨z, List.mem_cons_of_mem b hz1, hz2⟩
          obtain ⟨z, hzMem, hzEq⟩ := hEx rest hy
          exact hHead z hzMem (hf a z (hEq.trans hzEq.symm))

private def skipProdPoly {K : Type*} [ExplicitField K] [DecidableEq K] :
    (m : Nat) → (Fin m → K) → (Nat → Bool) → DensePolynomial K
  | 0, _, _ => DensePolynomial.constant 1
  | m + 1, rs, skip =>
      let tail := skipProdPoly m (fun u => rs u.succ) (fun t => skip (t + 1))
      if skip 0 then tail else (⟨[1, -rs 0]⟩ : DensePolynomial K) * tail

private theorem eval_skipProdPoly {K : Type*} [ExplicitField K] [DecidableEq K] :
    (m : Nat) → (rs : Fin m → K) → (skip : Nat → Bool) → (x : K) →
      (skipProdPoly m rs skip).eval x =
        ringProdFin fun u : Fin m => if skip u.val then 1 else x - rs u
  | 0, _, _, x => DensePolynomial.eval_constant 1 x
  | m + 1, rs, skip, x => by
      unfold skipProdPoly
      change DensePolynomial.eval (if skip 0 then _ else _) x = (if skip 0 then 1 else x - rs 0) * _
      cases h0 : skip 0 with
      | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
          exact eval_skipProdPoly m (fun u => rs u.succ) (fun t => skip (t + 1)) x
      | false =>
          rw [ite_eq_right (fun h : false = true => Bool.noConfusion h),
            ite_eq_right (fun h : false = true => Bool.noConfusion h), DensePolynomial.eval_mul]
          rw [eval_skipProdPoly m (fun u => rs u.succ) (fun t => skip (t + 1)) x]
          congr 1; change (0 * x + 1) * x + (-rs 0) = x - rs 0; ring1

private def linearProdPoly {K : Type*} [ExplicitField K] [DecidableEq K] :
    (m : Nat) → (Fin m → K) → DensePolynomial K
  | 0, _ => DensePolynomial.constant 1
  | m + 1, rs => (⟨[1, -rs 0]⟩ : DensePolynomial K) * linearProdPoly m (fun u => rs u.succ)

private theorem eval_linearProdPoly {K : Type*} [ExplicitField K] [DecidableEq K] :
    (m : Nat) → (rs : Fin m → K) → (x : K) →
      (linearProdPoly m rs).eval x = ringProdFin fun i : Fin m => x - rs i
  | 0, _, x => DensePolynomial.eval_constant 1 x
  | m + 1, rs, x => by
      unfold linearProdPoly
      change ((⟨[1, -rs 0]⟩ : DensePolynomial K) * _).eval x = (x - rs 0) * _
      rw [DensePolynomial.eval_mul, eval_linearProdPoly m (fun u => rs u.succ) x]
      congr 1; change (0 * x + 1) * x + (-rs 0) = x - rs 0; ring1

private theorem evalPolyRing_linearProdPoly {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) :
    (m : Nat) → (rs : Fin m → K) → (x : W) →
      evalPolyRing φ (linearProdPoly m rs) x = ringProdFin fun i : Fin m => x - φ.toFun (rs i)
  | 0, _, x => by unfold linearProdPoly; rw [evalPolyRing_constant, φ.map_one]; rfl
  | m + 1, rs, x => by
      unfold linearProdPoly
      change evalPolyRing φ ((⟨[1, -rs 0]⟩ : DensePolynomial K) * _) x = (x - φ.toFun (rs 0)) * _
      rw [evalPolyRing_mul hK, evalPolyRing_linearProdPoly hK φ m (fun u => rs u.succ) x]
      congr 1
      change (([1, -rs 0] : List K).map φ.toFun).foldl (fun a c => a * x + c) 0 = _
      rw [List.map_cons, List.map_cons, List.map_nil, φ.map_one, φ.map_neg]
      change (0 * x + 1) * x + (-φ.toFun (rs 0)) = x - φ.toFun (rs 0); ring1

private theorem list_ofFn_comp_sf {α β : Type*} (f : α → β) :
    (m : Nat) → (g : Fin m → α) → List.ofFn (fun i => f (g i)) = (List.ofFn g).map f
  | 0, _ => rfl
  | m + 1, g => by rw [ofFn_succ, ofFn_succ, List.map_cons, list_ofFn_comp_sf f m (fun i => g i.succ)]

private theorem list_ofFn_fin_nodup : (n : Nat) → (List.ofFn (fun i : Fin n => i)).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
      rw [ofFn_succ, list_ofFn_comp_sf Fin.succ n (fun i : Fin n => i)]
      refine List.Pairwise.cons (fun y hy hEq => ?_)
        (list_map_nodup_of_inj (fun a b h => Fin.succ_inj.mp h) _ (list_ofFn_fin_nodup n))
      have hEx : ∀ (l : List (Fin n)), y ∈ l.map Fin.succ → ∃ j : Fin n, j.succ = y := by
        intro l
        induction l with
        | nil => intro h; exact False.elim (List.not_mem_nil h)
        | cons a rest ih =>
            intro h; rw [List.map_cons] at h
            cases h with
            | head => exact ⟨a, rfl⟩
            | tail _ h' => exact ih h'
      obtain ⟨j, hj⟩ := hEx _ hy
      rw [← hEq] at hj; exact Nat.succ_ne_zero j.val (congrArg Fin.val hj)

private theorem mem_list_ofFn_fin : {n : Nat} → (i : Fin n) → i ∈ List.ofFn (fun j : Fin n => j)
  | 0, i => Fin.elim0 i
  | n + 1, i => by
      rw [ofFn_succ]
      cases i using Fin.cases with
      | zero => exact List.mem_cons_self
      | succ j =>
          have hMap : ∀ (f : Fin n → Fin (n + 1)) (l : List (Fin n)) (x : Fin n), x ∈ l → f x ∈ l.map f := by
            intro f l x hx
            induction l with
            | nil => exact False.elim (List.not_mem_nil hx)
            | cons a rest ih =>
                rw [List.map_cons]
                cases hx with
                | head => exact List.mem_cons_self
                | tail _ h' => exact List.mem_cons_of_mem (f a) (ih h')
          rw [list_ofFn_comp_sf Fin.succ n (fun r : Fin n => r)]
          exact List.mem_cons_of_mem (0 : Fin (n + 1))
            (hMap Fin.succ (List.ofFn fun r : Fin n => r) j (mem_list_ofFn_fin j))

private theorem list_filter_three_cover {α : Type*} (p1 p2 p3 : α → Bool) :
    (l : List α) → (∀ x ∈ l, p1 x = true ∨ p2 x = true ∨ p3 x = true) →
      l.length ≤ (l.filter p1).length + (l.filter p2).length + (l.filter p3).length
  | [], _ => Nat.le_refl 0
  | a :: rest, hCov => by
      have hRec := list_filter_three_cover p1 p2 p3 rest (fun x hx => hCov x (List.mem_cons_of_mem a hx))
      have hA := hCov a List.mem_cons_self
      unfold List.filter
      cases h1 : p1 a <;> cases h2 : p2 a <;> cases h3 : p3 a <;> dsimp only [List.length]
      · exfalso
        cases hA with
        | inl h => rw [h1] at h; exact Bool.noConfusion h
        | inr h =>
            cases h with
            | inl h => rw [h2] at h; exact Bool.noConfusion h
            | inr h => rw [h3] at h; exact Bool.noConfusion h
      · omega0
      · omega0
      · omega0
      · omega0
      · omega0
      · omega0
      · omega0

private theorem nodup_length_le_of_subset {α : Type*} [DecidableEq α] :
    (l1 l2 : List α) → l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, l2, hN, hSub => by
      cases hN with
      | cons hHead hTail =>
          -- Erase one occurrence of `a` from `l2`
          let rec eraseOne : (l : List α) → a ∈ l →
              { l' : List α // l'.length + 1 = l.length ∧ ∀ x ∈ l, x ≠ a → x ∈ l' }
            | [], h => False.elim (List.not_mem_nil h)
            | b :: bs, h =>
                if hba : b = a then
                  ⟨bs, rfl, fun x hx hxa => by
                    cases hx with
                    | head => exact False.elim (hxa hba)
                    | tail _ h' => exact h'⟩
                else
                  have hInBs : a ∈ bs := by
                    cases h with
                    | head => exact False.elim (hba rfl)
                    | tail _ h' => exact h'
                  let r := eraseOne bs hInBs
                  ⟨b :: r.val, by change (r.val.length + 1) + 1 = bs.length + 1; rw [r.property.1],
                    fun x hx hxa => by
                      cases hx with
                      | head => exact List.mem_cons_self
                      | tail _ h' => exact List.mem_cons_of_mem b (r.property.2 x h' hxa)⟩
          let er := eraseOne l2 (hSub a List.mem_cons_self)
          have hRestSub : ∀ x ∈ rest, x ∈ er.val := fun x hx =>
            er.property.2 x (hSub x (List.mem_cons_of_mem a hx)) (fun hEq => hHead x hx hEq.symm)
          have hRec := nodup_length_le_of_subset rest er.val hTail hRestSub
          have hLen := er.property.1
          change rest.length + 1 ≤ l2.length; omega0

private theorem list_get_nodup_inj {α : Type*} :
    (l : List α) → l.Nodup → ∀ (i j : Fin l.length), l.get i = l.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | a :: rest, hN, i, j, hEq => by
      cases hN with
      | cons hHead hTail =>
          cases i using Fin.cases with
          | zero =>
              cases j using Fin.cases with
              | zero => rfl
              | succ j' =>
                  exfalso
                  have hMem : rest.get j' ∈ rest := List.get_mem rest j'
                  exact hHead (rest.get j') hMem hEq
          | succ i' =>
              cases j using Fin.cases with
              | zero =>
                  exfalso
                  have hMem : rest.get i' ∈ rest := List.get_mem rest i'
                  exact hHead (rest.get i') hMem hEq.symm
              | succ j' =>
                  exact congrArg Fin.succ (list_get_nodup_inj rest hTail i' j' hEq)

private theorem exists_get_of_mem {α : Type*} {x : α} :
    (l : List α) → x ∈ l → ∃ i : Fin l.length, l.get i = x
  | [], h => False.elim (List.not_mem_nil h)
  | a :: rest, h => by
      cases h with
      | head => exact ⟨0, rfl⟩
      | tail _ h' =>
          obtain ⟨i, hi⟩ := exists_get_of_mem rest h'
          exact ⟨i.succ, hi⟩

/-! ## Section 1: Constructing a Galois `AutoGroup` from a complete list of `AlgHom`s -/

private def decideHomEq {K : Type*} [ExplicitField K] [DecidableEq K]
    {N : Nat} {L : FinFieldExt K N} (ψ1 ψ2 : AlgHom L.toFinAlgebra L.toFinAlgebra) :
    Decidable (∀ x : AlgElem L.toFinAlgebra, ψ1.toFun x = ψ2.toFun x) :=
  let check : (k : Nat) → k ≤ N →
      PSum (∀ i : Fin N, i.val < k → ψ1.toFun (AlgElem.basisVec i) = ψ2.toFun (AlgElem.basisVec i))
           (∃ i : Fin N, ψ1.toFun (AlgElem.basisVec i) ≠ ψ2.toFun (AlgElem.basisVec i)) :=
    Nat.rec (motive := fun k => k ≤ N →
        PSum (∀ i : Fin N, i.val < k → ψ1.toFun (AlgElem.basisVec i) = ψ2.toFun (AlgElem.basisVec i))
             (∃ i : Fin N, ψ1.toFun (AlgElem.basisVec i) ≠ ψ2.toFun (AlgElem.basisVec i)))
      (fun _ => PSum.inl fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      (fun k rec hk =>
        if hK : ψ1.toFun (AlgElem.basisVec ⟨k, hk⟩) = ψ2.toFun (AlgElem.basisVec ⟨k, hk⟩) then
          match rec (Nat.le_of_succ_le hk) with
          | PSum.inl hPrev =>
              PSum.inl fun i hi =>
                if hlt : i.val < k then hPrev i hlt
                else
                  have hiEq : i = ⟨k, hk⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi)
                    (Nat.le_of_not_lt hlt))
                  hiEq ▸ hK
          | PSum.inr hNe => PSum.inr hNe
        else PSum.inr ⟨⟨k, hk⟩, hK⟩)
  match check N (Nat.le_refl N) with
  | PSum.inl hBasis =>
      isTrue fun x => by
        have hHomSum : ∀ (ψ : AlgHom L.toFinAlgebra L.toFinAlgebra) {m : Nat} (f : Fin m → AlgElem L.toFinAlgebra),
            ψ.toFun (sumFin f) = sumFin fun i => ψ.toFun (f i) := by
          intro ψ m
          induction m with
          | zero => intro _; exact ψ.map_zero
          | succ m ihm => intro f; rw [sumFin_succ, sumFin_succ, ψ.map_add, ihm]
        rw [AlgElem.eq_sumFin_basisVec x, hHomSum ψ1, hHomSum ψ2]
        apply sumFin_congr; intro i; rw [ψ1.map_smul, ψ2.map_smul, hBasis i i.isLt]
  | PSum.inr hNe =>
      isFalse fun hAll => Exists.elim hNe fun i hi => hi (hAll (AlgElem.basisVec i))

private def findFinMatch {N : Nat} (P : Fin N → Prop) [DecidablePred P]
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

/-- Construct a Galois `AutoGroup L` of order `N` from any complete, pairwise-distinct family
of `N` `K`-algebra endomorphisms `homs : Fin N → AlgHom L L`. -/
def autoGroupOfCompleteHoms {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {N : Nat} (hN : 0 < N) (L : FinFieldExt K N)
    (homs : Fin N → AlgHom L.toFinAlgebra L.toFinAlgebra)
    (hDistinct : ∀ a b : Fin N, (∀ x, (homs a).toFun x = (homs b).toFun x) → a = b)
    (hComplete : ∀ ψ : AlgHom L.toFinAlgebra L.toFinAlgebra, ∃ a : Fin N, ∀ x, (homs a).toFun x = ψ.toFun x) :
    { G : AutoGroup L // G.order = N ∧ G.IsGalois } :=
  letI : ∀ ψ : AlgHom L.toFinAlgebra L.toFinAlgebra,
      DecidablePred (fun a : Fin N => ∀ x, (homs a).toFun x = ψ.toFun x) :=
    fun ψ a => decideHomEq (homs a) ψ
  let idRes := findFinMatch (fun a : Fin N => ∀ x, (homs a).toFun x = (AlgHom.id L.toFinAlgebra).toFun x)
    (hComplete (AlgHom.id L.toFinAlgebra))
  let idIdx : Fin N := idRes.val
  let mulIdx (a b : Fin N) : Fin N :=
    (findFinMatch (fun c : Fin N => ∀ x, (homs c).toFun x = ((homs a).comp (homs b)).toFun x)
      (hComplete ((homs a).comp (homs b)))).val
  have hIdSpec : ∀ x, (homs idIdx).toFun x = x := idRes.property
  have hMulSpec : ∀ a b x, (homs (mulIdx a b)).toFun x = (homs a).toFun ((homs b).toFun x) :=
    fun a b => (findFinMatch (fun c : Fin N => ∀ x, (homs c).toFun x = ((homs a).comp (homs b)).toFun x)
      (hComplete ((homs a).comp (homs b)))).property
  have hAssoc : ∀ a b c : Fin N, mulIdx (mulIdx a b) c = mulIdx a (mulIdx b c) := fun a b c =>
    hDistinct _ _ fun x => by rw [hMulSpec, hMulSpec, hMulSpec, hMulSpec]
  have hIdMul : ∀ a : Fin N, mulIdx idIdx a = a := fun a =>
    hDistinct _ _ fun x => by rw [hMulSpec, hIdSpec]
  have hMulId : ∀ a : Fin N, mulIdx a idIdx = a := fun a =>
    hDistinct _ _ fun x => by rw [hMulSpec, hIdSpec]
  have hLeftCancel : ∀ a b1 b2 : Fin N, mulIdx a b1 = mulIdx a b2 → b1 = b2 := fun a b1 b2 hEq =>
    hDistinct b1 b2 fun x => by
      have hA := congrArg (fun idx => (homs idx).toFun x) hEq
      rw [hMulSpec, hMulSpec] at hA
      exact RingMap.injective_of_field (homs a).ringMap
        (fun h1 => L.one_ne_zero (congrArg AlgElem.val h1)) hA
  let iterMul (a : Fin N) : Nat → Fin N :=
    Nat.rec idIdx (fun _ acc => mulIdx a acc)
  have hIterAdd : ∀ (a : Fin N) (m n : Nat), iterMul a (m + n) = mulIdx (iterMul a m) (iterMul a n) := by
    intro a m n
    induction m with
    | zero => rw [Nat.zero_add]; exact (hIdMul (iterMul a n)).symm
    | succ m ihm =>
        have hS : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
        rw [hS]; change mulIdx a (iterMul a (m + n)) = mulIdx (mulIdx a (iterMul a m)) (iterMul a n)
        rw [ihm, hAssoc]
  have hIterCancel : ∀ (a : Fin N) (i d : Nat), iterMul a (i + d) = iterMul a i → iterMul a d = idIdx := by
    intro a i d hEq
    induction i with
    | zero => rw [Nat.zero_add] at hEq; exact hEq
    | succ i ihi =>
        have hS : (i + 1) + d = (i + d) + 1 := Nat.succ_add i d
        rw [hS] at hEq
        exact ihi (hLeftCancel a _ _ hEq)
  have hExistsOrder : ∀ a : Fin N, ∃ k : Nat, k < N ∧ iterMul a (k + 1) = idIdx := fun a => by
    -- The `N + 1` elements `iterMul a 0, ..., iterMul a N` in `Fin N` cannot be pairwise distinct
    let vals : List (Fin N) := List.ofFn fun i : Fin (N + 1) => iterMul a i.val
    have hNotNodup : ¬ vals.Nodup := fun hNd => by
      have hSub : ∀ x ∈ vals, x ∈ List.ofFn (fun i : Fin N => i) := fun x _ => mem_list_ofFn_fin x
      have hLe := nodup_length_le_of_subset vals (List.ofFn (fun i : Fin N => i)) hNd hSub
      rw [length_ofFn, length_ofFn] at hLe; exact Nat.not_succ_le_self N hLe
    -- Extract `i < j ≤ N` with `iterMul a i = iterMul a j` constructively
    have hDup : ∀ (m : Nat) (f : Fin m → Fin N), ¬ (List.ofFn f).Nodup →
        ∃ i j : Fin m, i.val < j.val ∧ f i = f j := by
      intro m
      induction m with
      | zero => intro f h; exact False.elim (h List.nodup_nil)
      | succ m ihm =>
          intro f hNot
          let checkHead : (t : Nat) → t ≤ m →
              PSum { j : Fin m // f 0 = f j.succ } (∀ j : Fin m, j.val < t → f 0 ≠ f j.succ) :=
            Nat.rec (motive := fun t => t ≤ m →
                PSum { j : Fin m // f 0 = f j.succ } (∀ j : Fin m, j.val < t → f 0 ≠ f j.succ))
              (fun _ => PSum.inr fun _ hj => False.elim (Nat.not_lt_zero _ hj))
              (fun t rec ht =>
                if hEq : f 0 = f ⟨t + 1, Nat.succ_lt_succ ht⟩ then PSum.inl ⟨⟨t, ht⟩, hEq⟩
                else match rec (Nat.le_of_succ_le ht) with
                  | PSum.inl res => PSum.inl res
                  | PSum.inr hPrev =>
                      PSum.inr fun j hj =>
                        if hlt : j.val < t then hPrev j hlt
                        else
                          have hjEq : j = ⟨t, ht⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hj)
                            (Nat.le_of_not_lt hlt))
                          hjEq ▸ hEq)
          match checkHead m (Nat.le_refl m) with
          | PSum.inl ⟨j, hjEq⟩ => exact ⟨0, j.succ, Nat.zero_lt_succ j.val, hjEq⟩
          | PSum.inr hNoHead =>
              have hTailNot : ¬ (List.ofFn (fun j : Fin m => f j.succ)).Nodup := fun hNd => by
                apply hNot; rw [ofFn_succ]
                refine List.Pairwise.cons (fun y hy => ?_) hNd
                have hEx : ∀ {r : Nat} (g : Fin r → Fin N), y ∈ List.ofFn g → ∃ j : Fin r, g j = y := by
                  intro r
                  induction r with
                  | zero => intro _ h; exact False.elim (List.not_mem_nil h)
                  | succ r ihr =>
                      intro g h; rw [ofFn_succ] at h
                      cases h with
                      | head => exact ⟨0, rfl⟩
                      | tail _ h' => obtain ⟨j, hj⟩ := ihr (fun u => g u.succ) h'; exact ⟨j.succ, hj⟩
                obtain ⟨j, rfl⟩ := hEx (fun u : Fin m => f u.succ) hy
                exact hNoHead j j.isLt
              obtain ⟨i, j, hlt, hEq⟩ := ihm (fun u => f u.succ) hTailNot
              exact ⟨i.succ, j.succ, Nat.succ_lt_succ hlt, hEq⟩
    obtain ⟨i, j, hlt, hEq⟩ := hDup (N + 1) (fun r : Fin (N + 1) => iterMul a r.val) hNotNodup
    let d := j.val - i.val
    have hdPos : 1 ≤ d := Nat.sub_pos_of_lt hlt
    have hdLe : d ≤ N := Nat.le_trans (Nat.sub_le j.val i.val) (Nat.le_of_lt_succ j.isLt)
    have hSum : i.val + d = j.val := Nat.add_sub_of_le (Nat.le_of_lt hlt)
    have hIdD : iterMul a d = idIdx := hIterCancel a i.val d (by rw [hSum]; exact hEq.symm)
    refine ⟨d - 1, by omega0, ?_⟩
    rw [Nat.sub_add_cancel hdPos]; exact hIdD
  let invIdx (a : Fin N) : Fin N :=
    let kRes := findFinMatch (fun k : Fin N => iterMul a (k.val + 1) = idIdx)
      (Exists.elim (hExistsOrder a) fun k hk => ⟨⟨k, hk.1⟩, hk.2⟩)
    iterMul a kRes.val.val
  have hMulInv : ∀ a : Fin N, mulIdx a (invIdx a) = idIdx := fun a =>
    (findFinMatch (fun k : Fin N => iterMul a (k.val + 1) = idIdx)
      (Exists.elim (hExistsOrder a) fun k hk => ⟨⟨k, hk.1⟩, hk.2⟩)).property
  have hInvMul : ∀ a : Fin N, mulIdx (invIdx a) a = idIdx := fun a => by
    let kRes := findFinMatch (fun k : Fin N => iterMul a (k.val + 1) = idIdx)
      (Exists.elim (hExistsOrder a) fun k hk => ⟨⟨k, hk.1⟩, hk.2⟩)
    have h1 : iterMul a (kRes.val.val + 1) = idIdx := kRes.property
    have hComm : mulIdx (iterMul a kRes.val.val) a = mulIdx a (iterMul a kRes.val.val) := by
      have hA1 : iterMul a 1 = a := hMulId a
      calc mulIdx (iterMul a kRes.val.val) a
          = mulIdx (iterMul a kRes.val.val) (iterMul a 1) := by rw [hA1]
        _ = iterMul a (kRes.val.val + 1) := (hIterAdd a kRes.val.val 1).symm
        _ = iterMul a (1 + kRes.val.val) := by rw [Nat.add_comm]
        _ = mulIdx (iterMul a 1) (iterMul a kRes.val.val) := hIterAdd a 1 kRes.val.val
        _ = mulIdx a (iterMul a kRes.val.val) := by rw [hA1]
    exact hComm.trans h1
  let G : AutoGroup L :=
    { order := N
      order_pos := hN
      id := idIdx
      mul := mulIdx
      inv := invIdx
      mul_assoc := hAssoc
      id_mul := hIdMul
      mul_id := hMulId
      mul_inv := hMulInv
      inv_mul := hInvMul
      aut := homs
      laws :=
        { aut_id := hIdSpec
          aut_mul := hMulSpec
          faithful := hDistinct } }
  ⟨G, rfl, AutoGroup.isGalois_of_order_eq hK G rfl⟩

/-! ## Section 2: Splitting field tower construction (`SplitStep` and `splittingFieldOfSquarefree`) -/

set_option genInjectivity false in
/-- Degree, cofactor, factorization and homomorphism-uniqueness laws for an intermediate splitting step. -/
private structure SplitStepLaws {K : Type u} [ExplicitField K] [DecidableEq K]
    (f : DensePolynomial K) (k : Nat) (dim : Nat) (field : FinFieldExt K dim)
    (roots : Fin k → AlgElem field.toFinAlgebra)
    (cofactor : DensePolynomial (AlgElem field.toFinAlgebra)) : Prop where
  /-- Positivity `1 ≤ dim`. -/
  dim_pos : 1 ≤ dim
  /-- The remaining cofactor is nonzero. -/
  cofactor_nz : cofactor.isZero = false
  /-- The remaining cofactor has degree `f.natDegree - k`. -/
  cofactor_deg : cofactor.natDegree = f.natDegree - k
  /-- The remaining cofactor is monic. -/
  cofactor_monic : cofactor.leadingCoeff = 1
  /-- Exact partial splitting identity. -/
  factor_eq : ∀ x : AlgElem field.toFinAlgebra,
    evalPolyAlg f x = AlgElem.scalar f.leadingCoeff *
      (ringProdFin fun i : Fin k => x - roots i) * cofactor.eval x
  /-- Uniqueness of `K`-algebra homomorphisms determined by their values on `roots`. -/
  gen_unique : ∀ {dA : Nat} (A : FinFieldExt K dA)
    (ψ1 ψ2 : AlgHom field.toFinAlgebra A.toFinAlgebra),
    (∀ i : Fin k, ψ1.toFun (roots i) = ψ2.toFun (roots i)) →
    ∀ x : AlgElem field.toFinAlgebra, ψ1.toFun x = ψ2.toFun x

set_option genInjectivity false in
/-- Nominal intermediate stage after splitting off `k` roots of a squarefree polynomial `f ∈ K[X]`. -/
private structure SplitStep {K : Type u} [ExplicitField K] [DecidableEq K]
    (f : DensePolynomial K) (k : Nat) where
  /-- Extension degree over `K`. -/
  dim : Nat
  /-- Intermediate finite field extension. -/
  field : FinFieldExt K dim
  /-- Polynomial factorizer over the intermediate field. -/
  fac : PolyFactorizer (AlgElem field.toFinAlgebra)
  /-- The `k` roots already split off. -/
  roots : Fin k → AlgElem field.toFinAlgebra
  /-- Remaining monic cofactor polynomial. -/
  cofactor : DensePolynomial (AlgElem field.toFinAlgebra)
  /-- Complete enumeration of `K`-algebra homomorphisms into any splitting target. -/
  allHoms : ∀ {dA : Nat} (A : FinFieldExt K dA)
    (tRoots : Fin f.natDegree → AlgElem A.toFinAlgebra),
    (∀ x : AlgElem A.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar f.leadingCoeff * ringProdFin fun i => x - tRoots i) →
    (∀ i j : Fin f.natDegree, i ≠ j → tRoots i ≠ tRoots j) →
    { hs : Fin dim → AlgHom field.toFinAlgebra A.toFinAlgebra //
        (∀ a b : Fin dim, (∀ x, (hs a).toFun x = (hs b).toFun x) → a = b) ∧
        (∀ ψ : AlgHom field.toFinAlgebra A.toFinAlgebra, ∃ a : Fin dim, ∀ x, (hs a).toFun x = ψ.toFun x) }
  /-- Degree, cofactor, factorization and homomorphism-uniqueness laws. -/
  laws : SplitStepLaws f k dim field roots cofactor

namespace SplitStep

/-- Positivity `1 ≤ dim`. -/
private theorem dim_pos {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} {k : Nat} (st : SplitStep f k) :
    1 ≤ st.dim :=
  st.laws.dim_pos

/-- The remaining cofactor is nonzero. -/
private theorem cofactor_nz {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} {k : Nat} (st : SplitStep f k) :
    st.cofactor.isZero = false :=
  st.laws.cofactor_nz

/-- The remaining cofactor has degree `f.natDegree - k`. -/
private theorem cofactor_deg {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} {k : Nat} (st : SplitStep f k) :
    st.cofactor.natDegree = f.natDegree - k :=
  st.laws.cofactor_deg

/-- The remaining cofactor is monic. -/
private theorem cofactor_monic {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} {k : Nat} (st : SplitStep f k) :
    st.cofactor.leadingCoeff = 1 :=
  st.laws.cofactor_monic

/-- Exact partial splitting identity. -/
private theorem factor_eq {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} {k : Nat} (st : SplitStep f k) :
    ∀ x : AlgElem st.field.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar f.leadingCoeff *
        (ringProdFin fun i : Fin k => x - st.roots i) * st.cofactor.eval x :=
  st.laws.factor_eq

/-- Uniqueness of `K`-algebra homomorphisms determined by their values on `roots`. -/
private theorem gen_unique {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} {k : Nat} (st : SplitStep f k) :
    ∀ {dA : Nat} (A : FinFieldExt K dA)
      (ψ1 ψ2 : AlgHom st.field.toFinAlgebra A.toFinAlgebra),
      (∀ i : Fin k, ψ1.toFun (st.roots i) = ψ2.toFun (st.roots i)) →
      ∀ x : AlgElem st.field.toFinAlgebra, ψ1.toFun x = ψ2.toFun x :=
  st.laws.gen_unique

end SplitStep

set_option genInjectivity false in
/-- Packaged splitting field and Galois group for a polynomial `f ∈ K[X]`. -/
structure SplittingFieldData {K : Type u} [ExplicitField K] [DecidableEq K]
    (f : DensePolynomial K) where
  /-- Degree `[L : K]` of the splitting field. -/
  dim : Nat
  /-- Positivity `1 ≤ dim`. -/
  dim_pos : 1 ≤ dim
  /-- Explicit splitting field `L : FinFieldExt K dim`. -/
  field : FinFieldExt K dim
  /-- Complete polynomial factorizer lifted to `L`. -/
  fac : PolyFactorizer (AlgElem field.toFinAlgebra)
  /-- The `f.natDegree` roots of `f` in `L`. -/
  roots : Fin f.natDegree → AlgElem field.toFinAlgebra
  /-- Complete splitting identity `f(x) = lc(f) · ∏ (x - roots i)` in `L`. -/
  splits : ∀ x : AlgElem field.toFinAlgebra,
    evalPolyAlg f x = AlgElem.scalar f.leadingCoeff * ringProdFin fun i => x - roots i
  /-- Uniqueness of `K`-algebra homomorphisms determined by their values on `roots`. -/
  gen_unique : ∀ {dA : Nat} (A : FinFieldExt K dA)
    (ψ1 ψ2 : AlgHom field.toFinAlgebra A.toFinAlgebra),
    (∀ i : Fin f.natDegree, ψ1.toFun (roots i) = ψ2.toFun (roots i)) →
    ∀ x : AlgElem field.toFinAlgebra, ψ1.toFun x = ψ2.toFun x
  /-- Galois automorphism group `Gal(L / K)`. -/
  autGroup : AutoGroup field
  /-- `autGroup` has order equal to `dim`. -/
  order_eq : autGroup.order = dim
  /-- `L / K` is Galois under `autGroup`. -/
  isGalois : autGroup.IsGalois

/-- For any squarefree polynomial `f`, roots of `f` in a splitting field are pairwise distinct. -/
theorem roots_nodup_of_squarefree {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {f : DensePolynomial K}
    (hfNz : f.isZero = false) (hfSq : (gcd f (derivative f)).natDegree = 0)
    {dL : Nat} {L : FinFieldExt K dL} (roots : Fin f.natDegree → AlgElem L.toFinAlgebra)
    (hSplits : ∀ x : AlgElem L.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar f.leadingCoeff * ringProdFin fun i => x - roots i) :
    ∀ i j : Fin f.natDegree, i ≠ j → roots i ≠ roots j := by
  intro i j hij hEq
  let hL := charZero_finFieldExt hK L
  let r := roots i
  let fL := mapDensePoly (AlgElem.scalar (A := L.toFinAlgebra)) f
  -- Write `fL(X) = (X - r)^2 * h(X)` in `L[X]`
  let restProd : DensePolynomial (AlgElem L.toFinAlgebra) :=
    skipProdPoly f.natDegree roots (fun t => decide (t = i.val) || decide (t = j.val))
  have hEvalLin : ∀ (a x : AlgElem L.toFinAlgebra),
      (⟨[1, -a]⟩ : DensePolynomial (AlgElem L.toFinAlgebra)).eval x = x - a := fun a x => by
    change (0 * x + 1) * x + (-a) = x - a; ring1
  have hProdSplit : ∀ (x : AlgElem L.toFinAlgebra),
      ringProdFin (fun u : Fin f.natDegree => x - roots u) =
        (x - r) * (x - r) * restProd.eval x := fun x => by
    dsimp only [restProd]; rw [eval_skipProdPoly]
    have hExtract : ∀ {t : Nat} (g : Fin t → AlgElem L.toFinAlgebra) (idx : Fin t),
        ringProdFin g = g idx * ringProdFin (fun u : Fin t => if u = idx then 1 else g u) := by
      intro t
      induction t with
      | zero => intro _ idx; exact Fin.elim0 idx
      | succ t iht =>
          intro g idx
          cases idx using Fin.cases with
          | zero =>
              change g 0 * ringProdFin (fun u => g u.succ) =
                g 0 * ((if (0 : Fin (t + 1)) = 0 then 1 else g 0) *
                  ringProdFin (fun u : Fin t => if u.succ = 0 then 1 else g u.succ))
              rw [ite_eq_left rfl, one_mul]
              apply congrArg (g 0 * ·)
              apply ringProdFin_congr; intro u
              exact (ite_eq_right (fun h => Nat.succ_ne_zero u.val (congrArg Fin.val h))).symm
          | succ idx' =>
              change g 0 * ringProdFin (fun u => g u.succ) =
                g idx'.succ * ((if (0 : Fin (t + 1)) = idx'.succ then 1 else g 0) *
                  ringProdFin (fun u : Fin t => if u.succ = idx'.succ then 1 else g u.succ))
              rw [ite_eq_right (fun h => Nat.succ_ne_zero idx'.val (congrArg Fin.val h.symm))]
              rw [iht (fun u => g u.succ) idx']
              have hCon : ringProdFin (fun u : Fin t => if u = idx' then 1 else g u.succ) =
                  ringProdFin (fun u : Fin t => if u.succ = idx'.succ then 1 else g u.succ) := by
                apply ringProdFin_congr; intro u
                by_cases hu : u = idx'
                · subst hu; rw [ite_eq_left rfl, ite_eq_left rfl]
                · rw [ite_eq_right hu, ite_eq_right (fun h => hu (Fin.succ_inj.mp h))]
              rw [hCon]; ring1
    rw [hExtract (fun u => x - roots u) i, hExtract (fun u => if u = i then 1 else x - roots u) j]
    rw [ite_eq_right hij.symm, ← hEq]
    have hCon2 : ringProdFin (fun u : Fin f.natDegree =>
          if u = j then 1 else if u = i then 1 else x - roots u) =
        ringProdFin (fun u : Fin f.natDegree =>
          if (decide (u.val = i.val) || decide (u.val = j.val)) = true then 1 else x - roots u) := by
      apply ringProdFin_congr; intro u
      by_cases huj : u = j
      · subst huj
        rw [ite_eq_left rfl, decide_eq_true_sf (rfl : u.val = u.val), Bool.or_true, ite_eq_left rfl]
      · rw [ite_eq_right huj]
        by_cases hui : u = i
        · subst hui
          rw [ite_eq_left rfl, decide_eq_true_sf (rfl : u.val = u.val), Bool.true_or, ite_eq_left rfl]
        · rw [ite_eq_right hui,
            decide_eq_false_sf (fun h => hui (Fin.ext h)),
            decide_eq_false_sf (fun h => huj (Fin.ext h)), Bool.false_or]
          rw [ite_eq_right (fun h : false = true => Bool.noConfusion h)]
    rw [hCon2]; ring1
  have hFL_eq : ∀ x : AlgElem L.toFinAlgebra,
      fL.eval x = ((⟨[1, -r]⟩ : DensePolynomial (AlgElem L.toFinAlgebra)) *
        ((⟨[1, -r]⟩ : DensePolynomial (AlgElem L.toFinAlgebra)) *
          DensePolynomial.scale (AlgElem.scalar f.leadingCoeff) restProd)).eval x := fun x => by
    have hMapEv : fL.eval x = evalPolyAlg f x := by
      rw [evalPolyAlg_eq_evalPolyRing, ← evalPolyRing_id fL x]
      change evalPolyRing (RingMap.id _) (mapDensePoly (AlgElem.scalarRingMap L.toFinAlgebra).toFun f) x = _
      rw [evalPolyRing_mapDensePoly]; rfl
    rw [hMapEv, hSplits x, hProdSplit x, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_scale, hEvalLin]; ring1
  have hDerivF_r : (derivative fL).eval r = 0 := by
    have hNorm := charZero_normalize_eq_of_eval_eq hL hFL_eq
    have hD : (derivative fL).eval r =
        (derivative ((⟨[1, -r]⟩ : DensePolynomial (AlgElem L.toFinAlgebra)) *
          ((⟨[1, -r]⟩ : DensePolynomial (AlgElem L.toFinAlgebra)) *
            DensePolynomial.scale (AlgElem.scalar f.leadingCoeff) restProd))).eval r := by
      rw [← DensePolynomial.eval_normalize (derivative fL), ← derivative_normalize,
        hNorm, derivative_normalize, DensePolynomial.eval_normalize]
    rw [hD, eval_derivative_mul, eval_derivative_mul, DensePolynomial.eval_mul, hEvalLin, sub_self]; ring1
  -- Also `(derivative fL).eval r = evalPolyAlg (derivative f) r`
  have hDerivMap : evalPolyAlg (derivative f) r = (derivative fL).eval r := by
    have hMapEv : ∀ p : DensePolynomial K, (mapDensePoly (AlgElem.scalar (A := L.toFinAlgebra)) p).eval r =
        evalPolyAlg p r := fun p => by
      rw [evalPolyAlg_eq_evalPolyRing, ← evalPolyRing_id _ r]
      change evalPolyRing (RingMap.id _) (mapDensePoly (AlgElem.scalarRingMap L.toFinAlgebra).toFun p) r = _
      rw [evalPolyRing_mapDensePoly]; rfl
    have hState : ∀ (cs : List K) (a1 a2 : DensePolynomial K)
        (b1 b2 : DensePolynomial (AlgElem L.toFinAlgebra)),
        evalPolyAlg a1 r = b1.eval r → evalPolyAlg a2 r = b2.eval r →
        evalPolyAlg (cs.foldl Purelib.Polynomial.Dense.Derivative.derivativeStep (a1, a2)).1 r =
          ((cs.map (AlgElem.scalar (A := L.toFinAlgebra))).foldl
            Purelib.Polynomial.Dense.Derivative.derivativeStep (b1, b2)).1.eval r ∧
        evalPolyAlg (cs.foldl Purelib.Polynomial.Dense.Derivative.derivativeStep (a1, a2)).2 r =
          ((cs.map (AlgElem.scalar (A := L.toFinAlgebra))).foldl
            Purelib.Polynomial.Dense.Derivative.derivativeStep (b1, b2)).2.eval r := by
      intro cs
      induction cs with
      | nil => intro _ _ _ _ h1 h2; exact ⟨h1, h2⟩
      | cons c rest ih =>
          intro a1 a2 b1 b2 h1 h2
          rw [List.map_cons]
          apply ih
          · change evalPolyAlg (DensePolynomial.shift 1 a1 + DensePolynomial.constant c) r =
              (DensePolynomial.shift 1 b1 + DensePolynomial.constant (AlgElem.scalar c)).eval r
            rw [evalPolyAlg_add, evalPolyAlg_shift, evalPolyAlg_constant,
              DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant, h1]
          · change evalPolyAlg (DensePolynomial.shift 1 a2 + a1) r =
              (DensePolynomial.shift 1 b2 + b1).eval r
            rw [evalPolyAlg_add, evalPolyAlg_shift,
              DensePolynomial.eval_add, DensePolynomial.eval_shift, h1, h2]
    exact (hState f.coeffs 0 0 0 0 (by rw [evalPolyAlg_zero, DensePolynomial.eval_zero])
      (by rw [evalPolyAlg_zero, DensePolynomial.eval_zero])).2
  have hFr : evalPolyAlg f r = 0 := by
    rw [hSplits r, ringProdFin_zero_of_exists (fun u => r - roots u) i (sub_self r), mul_zero]
  have hDF_r : evalPolyAlg (derivative f) r = 0 := hDerivMap.trans hDerivF_r
  let gD := gcd f (derivative f)
  have hGDNz : gD.isZero = false := gcd_isZero_false (Or.inl hfNz)
  have ⟨hLcGD, hGDEv⟩ := poly_eval_eq_const_of_deg0 hGDNz hfSq
  have hBezEv : ∀ t : K, (leftCoefficient f (derivative f) * f +
      rightCoefficient f (derivative f) * derivative f).eval t =
      (DensePolynomial.constant gD.leadingCoeff).eval t := fun t => by
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_constant, ← gcd_eval_identity f (derivative f) t, hGDEv t]
  have hBezAlg : evalPolyAlg (leftCoefficient f (derivative f) * f +
      rightCoefficient f (derivative f) * derivative f) r = AlgElem.scalar gD.leadingCoeff := by
    have hNorm := charZero_normalize_eq_of_eval_eq hK hBezEv
    rw [← evalPolyAlg_normalize, hNorm, evalPolyAlg_normalize, evalPolyAlg_constant]
  rw [evalPolyAlg_add, evalPolyAlg_mul, evalPolyAlg_mul, hFr, hDF_r, mul_zero, mul_zero, add_zero] at hBezAlg
  exact hLcGD (L.scalar_injective (by rw [AlgElem.scalar_zero]; exact hBezAlg.symm))

/-- Base step (`k = 0`) of the splitting-field tower construction. -/
private def splitStepBase {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    (f : DensePolynomial K) (hfNz : f.isZero = false) :
    SplitStep f 0 :=
  let mX : DensePolynomial K := ⟨[1, 0]⟩
  have h1Nz : (1 : K) ≠ 0 := one_ne_zero_of_charZero hK
  have hMXNorm : mX.normalize = mX := by
    unfold DensePolynomial.normalize mX
    dsimp only
    change (⟨match decide ((1 : K) = 0) with | true => [0].dropWhile _ | false => [1, 0]⟩ : DensePolynomial K) =
      ⟨[1, 0]⟩
    rw [decide_eq_false_sf h1Nz]
  have hMXNz : mX.isZero = false := by unfold DensePolynomial.isZero; rw [hMXNorm]; rfl
  have hMXDegEq : mX.natDegree = 1 := by
    unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hMXNorm]; rfl
  have hMXDeg : 1 ≤ mX.natDegree := by omega0
  have hMXIrred : PolyIrreducible mX := fun u v huNz hvNz hUV => by
    have hEq := poly_natDegree_of_eval_eq_sf hK fun x => (hUV x).trans (DensePolynomial.eval_mul u v x).symm
    rw [charZero_natDegree_mul huNz hvNz, hMXDegEq] at hEq
    by_cases hu0 : u.natDegree = 0
    · exact Or.inl hu0
    · exact Or.inr (by omega0)
  let F0 := monogenicFieldExt hK mX hMXNz hMXDeg hMXIrred
  let idx0 : Fin mX.natDegree := ⟨0, hMXDeg⟩
  have hScalarF0 : ∀ (x : AlgElem F0.toFinAlgebra), AlgElem.scalar (x.val idx0) = x := fun x => by
    apply AlgElem.ext; intro i
    have hi0 : i = idx0 := Fin.ext (by omega0)
    subst hi0
    change (vecSmul (x.val idx0) F0.one) idx0 = x.val idx0
    rw [vecSmul_apply, monogenicFieldExt_one, unitVec_apply, ite_eq_left rfl, mul_one]
  have hValScalarF0 : ∀ c : K, (AlgElem.scalar (A := F0.toFinAlgebra) c).val idx0 = c := fun c => by
    change (vecSmul c F0.one) idx0 = c
    rw [vecSmul_apply, monogenicFieldExt_one, unitVec_apply, ite_eq_left rfl, mul_one]
  let scMap0 : RingMap K (AlgElem F0.toFinAlgebra) := AlgElem.scalarRingMap F0.toFinAlgebra
  let valMap0 : RingMap (AlgElem F0.toFinAlgebra) K :=
    { toFun := fun x => x.val idx0
      map_zero := by rw [AlgElem.zero_val, vecZero_apply]
      map_one := by change F0.one idx0 = 1; rw [monogenicFieldExt_one, unitVec_apply, ite_eq_left rfl]
      map_add := fun a b => by rw [AlgElem.add_val, vecAdd_apply]
      map_neg := fun a => by rw [AlgElem.neg_val, vecNeg_apply]
      map_mul := fun a b => by
        calc (a * b).val idx0
            = (AlgElem.scalar (a.val idx0) * AlgElem.scalar (b.val idx0)).val idx0 := by
                rw [hScalarF0 a, hScalarF0 b]
          _ = (AlgElem.scalar (A := F0.toFinAlgebra) (a.val idx0 * b.val idx0)).val idx0 := by
                rw [AlgElem.scalar_mul]
          _ = a.val idx0 * b.val idx0 := hValScalarF0 _ }
  let fac0 : PolyFactorizer (AlgElem F0.toFinAlgebra) :=
    facK.liftFieldIso scMap0 valMap0 hValScalarF0 hScalarF0
  have hfLcNz : f.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hfNz
  have hSc0Inj : ∀ c : K, AlgElem.scalar (A := F0.toFinAlgebra) c = 0 → c = 0 := fun c hc =>
    F0.scalar_injective (by rw [AlgElem.scalar_zero]; exact hc)
  { dim := mX.natDegree
    field := F0
    fac := fac0
    roots := fun i => Fin.elim0 i
    cofactor := mapDensePoly (AlgElem.scalar (A := F0.toFinAlgebra)) (makeMonic f)
    allHoms := fun A _ _ _ =>
      let homA : AlgHom F0.toFinAlgebra A.toFinAlgebra :=
        { toFun := fun x => AlgElem.scalar (valMap0.toFun x)
          map_one := by rw [valMap0.map_one, AlgElem.scalar_one]
          map_add := fun a b => by rw [valMap0.map_add, AlgElem.scalar_add]
          map_mul := fun a b => by rw [valMap0.map_mul, AlgElem.scalar_mul]
          map_smul := fun c a => by
            have hS : valMap0.toFun (AlgElem.smul c a) = c * valMap0.toFun a := by
              change (AlgElem.smul c a).val idx0 = c * a.val idx0; rw [AlgElem.smul_val, vecSmul_apply]
            rw [hS, AlgElem.scalar_mul, AlgElem.scalar_mul_eq_smul] }
      ⟨fun _ => homA,
        fun a b _ => Fin.ext (by omega0),
        fun ψ => ⟨idx0, fun x => by
          dsimp only [homA]; change AlgElem.scalar (x.val idx0) = ψ.toFun x
          conv_rhs => rw [← hScalarF0 x, ψ.map_scalar]⟩⟩
    laws :=
      { dim_pos := hMXDeg
        cofactor_nz := by
          rw [mapDensePoly_isZero_of_inj _ AlgElem.scalar_zero hSc0Inj]; exact makeMonic_isZero_false hfNz
        cofactor_deg := by
          rw [mapDensePoly_natDegree_of_inj _ AlgElem.scalar_zero hSc0Inj, makeMonic_natDegree hfNz, Nat.sub_zero]
        cofactor_monic := by
          rw [mapDensePoly_leadingCoeff_of_inj _ AlgElem.scalar_zero hSc0Inj, makeMonic_leadingCoeff hfNz,
            AlgElem.scalar_one]
        factor_eq := fun x => by
          change evalPolyAlg f x = AlgElem.scalar f.leadingCoeff * 1 * _
          rw [mul_one, evalPolyAlg_eq_evalPolyRing]
          have hEvMM : (mapDensePoly (AlgElem.scalar (A := F0.toFinAlgebra)) (makeMonic f)).eval x =
              evalPolyRing (AlgElem.scalarRingMap F0.toFinAlgebra) (makeMonic f) x := by
            rw [← evalPolyRing_id _ x]
            change evalPolyRing (RingMap.id _)
              (mapDensePoly (AlgElem.scalarRingMap F0.toFinAlgebra).toFun (makeMonic f)) x = _
            rw [evalPolyRing_mapDensePoly]; rfl
          rw [hEvMM]
          have hScEq : ∀ t : K, f.eval t = (DensePolynomial.scale f.leadingCoeff (makeMonic f)).eval t := fun t => by
            rw [DensePolynomial.eval_scale, eval_makeMonic, ← mul_assoc,
              ExplicitField.mul_inv_cancel f.leadingCoeff hfLcNz, one_mul]
          rw [evalPolyRing_eval_congr hK (AlgElem.scalarRingMap F0.toFinAlgebra) x hScEq,
            evalPolyRing_scale hK]; rfl
        gen_unique := fun _ ψ1 ψ2 _ x => by
          rw [← hScalarF0 x, ψ1.map_scalar, ψ2.map_scalar] } }

/-- Inductive step (`k → k + 1`) of the splitting-field tower construction. -/
private def splitStepSucc {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (f : DensePolynomial K) (hfNz : f.isZero = false)
    (k : Nat) (hk : k + 1 ≤ f.natDegree) (st : SplitStep f k) :
    SplitStep f (k + 1) :=
  have hfLcNz : f.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hfNz
  let hF := charZero_finFieldExt hK st.field
        have hCofDegPos : 1 ≤ st.cofactor.natDegree := by rw [st.cofactor_deg]; omega0
        let firstF := st.fac.firstIrredFactor st.cofactor st.cofactor_nz hCofDegPos
        let mF := firstF.val
        have hmFNz : mF.isZero = false := firstF.property.1
        have hmFDeg : 1 ≤ mF.natDegree := firstF.property.2.1
        have hmFIrred : PolyIrreducible mF := firstF.property.2.2.1
        have hmFDvd : ∃ q : DensePolynomial (AlgElem st.field.toFinAlgebra),
            q.isZero = false ∧ ∀ x, st.cofactor.eval x = mF.eval x * q.eval x :=
          firstF.property.2.2.2
        let M := monogenicFieldExt hF mF hmFNz hmFDeg hmFIrred
        let F' := towerFieldExt st.field M
        let hF' := charZero_finFieldExt hK F'
        let incl := towerIncl st.field M
        let α : AlgElem F'.toFinAlgebra := toTowerElem (monogenicGen hF mF hmFNz hmFDeg hmFIrred)
        let facM := st.fac.liftMonogenic hF mF hmFNz hmFDeg hmFIrred
        let toT : RingMap (AlgElem M.toFinAlgebra) (AlgElem F'.toFinAlgebra) :=
          { toFun := toTowerElem
            map_zero := toTowerElem_zero
            map_one := toTowerElem_one
            map_add := toTowerElem_add
            map_neg := fun a => by
              have h := toTowerElem_add a (-a)
              rw [add_neg_cancel, toTowerElem_zero] at h
              calc toTowerElem (-a) = toTowerElem a + toTowerElem (-a) - toTowerElem a := by ring1
                _ = 0 - toTowerElem a := by rw [← h]
                _ = -toTowerElem a := by ring1
            map_mul := toTowerElem_mul }
        let fromT : RingMap (AlgElem F'.toFinAlgebra) (AlgElem M.toFinAlgebra) :=
          { toFun := fromTowerElem
            map_zero := by rw [← toTowerElem_zero, fromTowerElem_toTowerElem]
            map_one := by rw [← toTowerElem_one, fromTowerElem_toTowerElem]
            map_add := fun a b => by
              rw [← toTowerElem_fromTowerElem a, ← toTowerElem_fromTowerElem b, ← toTowerElem_add,
                fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]
            map_neg := fun a => by
              let b := -a
              have hAdd : fromTowerElem (a + b) = fromTowerElem a + fromTowerElem b := by
                rw [← toTowerElem_fromTowerElem a, ← toTowerElem_fromTowerElem b, ← toTowerElem_add,
                  fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]
              have hZero : a + b = 0 := add_neg_cancel a
              rw [hZero, ← toTowerElem_zero, fromTowerElem_toTowerElem] at hAdd
              calc fromTowerElem (-a) = fromTowerElem a + fromTowerElem b - fromTowerElem a := by ring1
                _ = 0 - fromTowerElem a := by rw [← hAdd]
                _ = -fromTowerElem a := by ring1
            map_mul := fun a b => by
              rw [← toTowerElem_fromTowerElem a, ← toTowerElem_fromTowerElem b, ← toTowerElem_mul,
                fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem] }
        let fac' := facM.liftFieldIso toT fromT fromTowerElem_toTowerElem toTowerElem_fromTowerElem
        have hInclInj : ∀ a : AlgElem st.field.toFinAlgebra, incl.toFun a = 0 → a = 0 := fun a ha =>
          RingMap.injective_of_field incl.ringMap
            (fun h1 => F'.one_ne_zero (congrArg AlgElem.val h1)) (ha.trans incl.map_zero.symm)
        let cofMap : DensePolynomial (AlgElem F'.toFinAlgebra) := mapDensePoly incl.toFun st.cofactor
        let lin : DensePolynomial (AlgElem F'.toFinAlgebra) := ⟨[1, -α]⟩
        have hLinNorm : lin.normalize = lin := by
          have h1F' : (1 : AlgElem F'.toFinAlgebra) ≠ 0 := one_ne_zero_of_charZero hF'
          unfold DensePolynomial.normalize lin; dsimp only
          change (⟨match decide ((1 : AlgElem F'.toFinAlgebra) = 0) with
              | true => [-α].dropWhile _ | false => [1, -α]⟩ : DensePolynomial (AlgElem F'.toFinAlgebra)) = ⟨[1, -α]⟩
          rw [decide_eq_false_sf h1F']
        have hLinNz : lin.isZero = false := by unfold DensePolynomial.isZero; rw [hLinNorm]; rfl
        have hLinDeg : lin.natDegree = 1 := by
          change lin.normalize.coeffs.length - 1 = 1; rw [hLinNorm]; rfl
        have hLinLc : lin.leadingCoeff = 1 := by unfold DensePolynomial.leadingCoeff; rw [hLinNorm]; rfl
        have hLinEval : ∀ x : AlgElem F'.toFinAlgebra, lin.eval x = x - α := fun x => by
          dsimp only [lin]; change (0 * x + 1) * x + (-α) = x - α; ring1
        have hMapEval : ∀ (p : DensePolynomial (AlgElem st.field.toFinAlgebra)) (x : AlgElem F'.toFinAlgebra),
            (mapDensePoly incl.toFun p).eval x = evalPolyRing incl.ringMap p x := fun p x => by
          rw [← evalPolyRing_id _ x]
          change evalPolyRing (RingMap.id _) (mapDensePoly incl.ringMap.toFun p) x = _
          rw [evalPolyRing_mapDensePoly]; rfl
        have hAlphaRootM : evalPolyRing incl.ringMap mF α = 0 := by
          have hGo : ∀ (cs : List (AlgElem st.field.toFinAlgebra)) (acc : AlgElem M.toFinAlgebra),
              (cs.map incl.ringMap.toFun).foldl (fun a c => a * α + c) (toTowerElem acc) =
                toTowerElem (cs.foldl (fun a c => a * monogenicGen hF mF hmFNz hmFDeg hmFIrred +
                  AlgElem.scalar c) acc) := by
            intro cs
            induction cs with
            | nil => intro _; rfl
            | cons c rest ih =>
                intro acc
                rw [List.map_cons]
                change (rest.map incl.ringMap.toFun).foldl (fun a b => a * α + b)
                  (toTowerElem acc * α + incl.toFun c) = _
                rw [towerIncl_apply]
                change (rest.map incl.ringMap.toFun).foldl (fun a b => a * α + b)
                  (toTowerElem acc * toTowerElem (monogenicGen hF mF hmFNz hmFDeg hmFIrred) +
                    toTowerElem (AlgElem.scalar c)) = _
                rw [← toTowerElem_mul, ← toTowerElem_add, ih]
                rfl
          change (mF.coeffs.map incl.ringMap.toFun).foldl (fun a c => a * α + c) 0 = 0
          rw [← toTowerElem_zero, hGo mF.coeffs 0]
          exact congrArg toTowerElem (evalPolyAlg_monogenicGen hF mF hmFNz hmFDeg hmFIrred)
        have hCofAlpha : cofMap.eval α = 0 := by
          rw [hMapEval]
          exact Exists.elim hmFDvd fun q hq => by
            rw [evalPolyRing_eval_congr hF incl.ringMap α
                (fun t => (hq.2 t).trans (DensePolynomial.eval_mul mF q t).symm),
              evalPolyRing_mul hF, hAlphaRootM, zero_mul]
        let cofactor' := (DensePolynomial.divMod cofMap lin).quotient
        have hRem0 : ∀ x : AlgElem F'.toFinAlgebra, (DensePolynomial.divMod cofMap lin).remainder.eval x = 0 := by
          let rem := (DensePolynomial.divMod cofMap lin).remainder
          have hRemCnt : rem.degreeCount < lin.degreeCount :=
            DensePolynomial.divMod_remainder_degreeCount_lt cofMap lin hLinNz
          have hLinCnt : lin.degreeCount = 2 := by
            have h := DensePolynomial.natDegree_add_one_eq_degreeCount hLinNz; rw [hLinDeg] at h; exact h.symm
          rw [hLinCnt] at hRemCnt
          cases hRZ : rem.isZero with
          | true => exact DensePolynomial.eval_eq_zero_of_isZero hRZ
          | false =>
              exfalso
              have hRDeg : rem.natDegree = 0 := by
                have h := DensePolynomial.natDegree_add_one_eq_degreeCount hRZ; omega0
              have ⟨hLcR, hREv⟩ := poly_eval_eq_const_of_deg0 hRZ hRDeg
              have hEqA := DensePolynomial.divMod_eval_equation cofMap lin α
              rw [hLinEval α, sub_self, zero_mul, add_zero, hCofAlpha, hREv α] at hEqA
              exact hLcR hEqA
        have hCofSplit : ∀ x : AlgElem F'.toFinAlgebra, cofMap.eval x = (x - α) * cofactor'.eval x := fun x => by
          have hDiv := DensePolynomial.divMod_eval_equation cofMap lin x
          rw [hRem0 x, zero_add, hLinEval x] at hDiv; exact hDiv.symm
        have hCofMapNz : cofMap.isZero = false := by
          rw [mapDensePoly_isZero_of_inj _ incl.map_zero hInclInj]; exact st.cofactor_nz
        have hCofMapDeg : cofMap.natDegree = st.cofactor.natDegree :=
          mapDensePoly_natDegree_of_inj _ incl.map_zero hInclInj st.cofactor
        have hCofMapMon : cofMap.leadingCoeff = 1 := by
          rw [mapDensePoly_leadingCoeff_of_inj _ incl.map_zero hInclInj, st.cofactor_monic, incl.map_one]
        have hCof'Nz : cofactor'.isZero = false := by
          cases hZ : cofactor'.isZero with
          | false => rfl
          | true =>
              exfalso
              have h0 : ∀ x, cofMap.eval x = (0 : DensePolynomial (AlgElem F'.toFinAlgebra)).eval x := fun x => by
                rw [hCofSplit x, DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero, DensePolynomial.eval_zero]
              have hCZ := poly_isZero_of_eval_eq_sf hF' h0
              rw [hCofMapNz] at hCZ; exact Bool.noConfusion hCZ
        have hCof'Deg : cofactor'.natDegree = f.natDegree - (k + 1) := by
          have hEq := poly_natDegree_of_eval_eq_sf hF' fun x =>
            (hCofSplit x).trans (by rw [← hLinEval x, ← DensePolynomial.eval_mul])
          rw [hCofMapDeg, st.cofactor_deg, charZero_natDegree_mul hLinNz hCof'Nz, hLinDeg] at hEq
          omega0
        have hCof'Mon : cofactor'.leadingCoeff = 1 := by
          have hEq := poly_leadingCoeff_of_eval_eq_sf hF' fun x =>
            (hCofSplit x).trans (by rw [← hLinEval x, ← DensePolynomial.eval_mul])
          rw [hCofMapMon, DensePolynomial.leadingCoeff_mul hLinNz hCof'Nz, hLinLc, one_mul] at hEq
          exact hEq.symm
        let roots' : Fin (k + 1) → AlgElem F'.toFinAlgebra := fun i =>
          if hlt : i.val < k then incl.toFun (st.roots ⟨i.val, hlt⟩) else α
        have hFactor' : ∀ x : AlgElem F'.toFinAlgebra,
            evalPolyAlg f x = AlgElem.scalar f.leadingCoeff *
              (ringProdFin fun i : Fin (k + 1) => x - roots' i) * cofactor'.eval x := fun x => by
          have hProdSplit' : ringProdFin (fun i : Fin (k + 1) => x - roots' i) =
              (ringProdFin fun i : Fin k => x - incl.toFun (st.roots i)) * (x - α) := by
            rw [ringProdFin_splitLast]
            congr 1
            · apply ringProdFin_congr; intro i
              dsimp only [roots']; rw [dite_eq_left i.isLt]
            · dsimp only [roots']; rw [dite_eq_right (Nat.lt_irrefl k)]
          rw [hProdSplit']
          -- Evaluate `st.factor_eq` pushed forward via `incl` into `F'[X]`!
          have hPush : evalPolyAlg f x = AlgElem.scalar f.leadingCoeff *
              (ringProdFin fun i : Fin k => x - incl.toFun (st.roots i)) * cofMap.eval x := by
            let prodPoly := linearProdPoly k st.roots
            have hEqSt : ∀ t : AlgElem st.field.toFinAlgebra,
                (mapDensePoly (AlgElem.scalar (A := st.field.toFinAlgebra)) f).eval t =
                  (DensePolynomial.scale (AlgElem.scalar f.leadingCoeff) (prodPoly * st.cofactor)).eval t := fun t => by
              have hFSt : (mapDensePoly (AlgElem.scalar (A := st.field.toFinAlgebra)) f).eval t = evalPolyAlg f t := by
                rw [evalPolyAlg_eq_evalPolyRing, ← evalPolyRing_id _ t]
                change evalPolyRing (RingMap.id _)
                  (mapDensePoly (AlgElem.scalarRingMap st.field.toFinAlgebra).toFun f) t = _
                rw [evalPolyRing_mapDensePoly]; rfl
              rw [hFSt, st.factor_eq t, DensePolynomial.eval_scale, DensePolynomial.eval_mul,
                eval_linearProdPoly k st.roots t]; ring1
            have hRing := evalPolyRing_eval_congr hF incl.ringMap x hEqSt
            rw [evalPolyRing_scale hF, evalPolyRing_mul hF,
              evalPolyRing_linearProdPoly hF incl.ringMap k st.roots x, ← hMapEval st.cofactor x] at hRing
            have hLHS : evalPolyRing incl.ringMap (mapDensePoly (AlgElem.scalar (A := st.field.toFinAlgebra)) f) x =
                evalPolyAlg f x := by
              change evalPolyRing incl.ringMap
                (mapDensePoly (AlgElem.scalarRingMap st.field.toFinAlgebra).toFun f) x = _
              rw [evalPolyRing_mapDensePoly, evalPolyAlg_eq_evalPolyRing]
              have hGo : ∀ (cs : List K) (acc : AlgElem F'.toFinAlgebra),
                  (cs.map (fun c => incl.toFun (AlgElem.scalar c))).foldl (fun a c => a * x + c) acc =
                    (cs.map (AlgElem.scalar (A := F'.toFinAlgebra))).foldl (fun a c => a * x + c) acc := by
                intro cs
                induction cs with
                | nil => intro _; rfl
                | cons c rest ih =>
                    intro acc; rw [List.map_cons, List.map_cons]
                    change (rest.map _).foldl _ (acc * x + incl.toFun (AlgElem.scalar c)) = _
                    rw [incl.map_scalar, ih]; rfl
              exact hGo f.coeffs 0
            rw [hLHS] at hRing
            dsimp only [AlgHom.ringMap] at hRing
            rw [incl.map_scalar] at hRing; rw [hRing]; ring1
          rw [hPush, hCofSplit x]; ring1
        { dim := mF.natDegree * st.dim
          field := F'
          fac := fac'
          roots := roots'
          cofactor := cofactor'
          laws :=
            { dim_pos := Nat.mul_le_mul hmFDeg st.dim_pos
              cofactor_nz := hCof'Nz
              cofactor_deg := hCof'Deg
              cofactor_monic := hCof'Mon
              factor_eq := hFactor'
              gen_unique := fun A ψ1 ψ2 hRootsEq =>
                have hBase : ∀ c : AlgElem st.field.toFinAlgebra,
                    ψ1.toFun (incl.toFun c) = ψ2.toFun (incl.toFun c) :=
                  st.gen_unique A (ψ1.comp incl) (ψ2.comp incl) fun i => by
                    have hR := hRootsEq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                    dsimp only [roots'] at hR
                    rw [dite_eq_left i.isLt] at hR; exact hR
                have hGen : ψ1.toFun α = ψ2.toFun α := by
                  have hR := hRootsEq ⟨k, Nat.le_refl (k + 1)⟩
                  dsimp only [roots'] at hR
                  rw [dite_eq_right (Nat.lt_irrefl k)] at hR; exact hR
                towerMonogenicHom_ext hK st.field mF hmFNz hmFDeg hmFIrred ψ1 ψ2 hBase hGen }
          allHoms := fun A tRoots hTSplit hTDist =>
            let prevRes := st.allHoms A tRoots hTSplit hTDist
            let prevHoms := prevRes.val
            have hPrevDist := prevRes.property.1
            have hPrevComp := prevRes.property.2
            let n := f.natDegree
            let allIdx : List (Fin n) := List.ofFn fun i : Fin n => i
            let goodIdx (a : Fin st.dim) : List (Fin n) :=
              allIdx.filter fun i => decide (evalPolyRing (prevHoms a).ringMap mF (tRoots i) = 0)
            have hGoodLen : ∀ a : Fin st.dim, (goodIdx a).length = mF.natDegree := fun a => by
              let φ := prevHoms a
              let hA := charZero_finFieldExt hK A
              have hPhiInj : ∀ u : AlgElem st.field.toFinAlgebra, φ.toFun u = 0 → u = 0 := fun u hu =>
                RingMap.injective_of_field φ.ringMap
                  (fun h1 => A.one_ne_zero (congrArg AlgElem.val h1)) (hu.trans φ.map_zero.symm)
              obtain ⟨q, hqNz, hqEq⟩ := hmFDvd
              let p1 : Fin n → Bool := fun i =>
                decide (ringProdFin (fun j : Fin k => tRoots i - φ.toFun (st.roots j)) = 0)
              let p2 : Fin n → Bool := fun i => decide (evalPolyRing φ.ringMap mF (tRoots i) = 0)
              let p3 : Fin n → Bool := fun i => decide (evalPolyRing φ.ringMap q (tRoots i) = 0)
              -- Push `st.factor_eq` forward along `φ` into `A`
              have hPushA : ∀ x : AlgElem A.toFinAlgebra,
                  evalPolyAlg f x = AlgElem.scalar f.leadingCoeff *
                    (ringProdFin fun j : Fin k => x - φ.toFun (st.roots j)) *
                    (evalPolyRing φ.ringMap mF x * evalPolyRing φ.ringMap q x) := fun x => by
                let prodPoly := linearProdPoly k st.roots
                have hEqSt : ∀ t : AlgElem st.field.toFinAlgebra,
                    (mapDensePoly (AlgElem.scalar (A := st.field.toFinAlgebra)) f).eval t =
                      (DensePolynomial.scale (AlgElem.scalar f.leadingCoeff) (prodPoly * (mF * q))).eval t := by
                  intro t
                  have hFSt : (mapDensePoly (AlgElem.scalar (A := st.field.toFinAlgebra)) f).eval t =
                      evalPolyAlg f t := by
                    rw [evalPolyAlg_eq_evalPolyRing, ← evalPolyRing_id _ t]
                    change evalPolyRing (RingMap.id _)
                      (mapDensePoly (AlgElem.scalarRingMap st.field.toFinAlgebra).toFun f) t = _
                    rw [evalPolyRing_mapDensePoly]; rfl
                  rw [hFSt, st.factor_eq t, hqEq t, DensePolynomial.eval_scale, DensePolynomial.eval_mul,
                    DensePolynomial.eval_mul, eval_linearProdPoly k st.roots t]; ring1
                have hRing := evalPolyRing_eval_congr hF φ.ringMap x hEqSt
                rw [evalPolyRing_scale hF, evalPolyRing_mul hF, evalPolyRing_mul hF,
                  evalPolyRing_linearProdPoly hF φ.ringMap k st.roots x] at hRing
                have hLHS : evalPolyRing φ.ringMap (mapDensePoly (AlgElem.scalar (A := st.field.toFinAlgebra)) f) x =
                    evalPolyAlg f x := by
                  change evalPolyRing φ.ringMap
                    (mapDensePoly (AlgElem.scalarRingMap st.field.toFinAlgebra).toFun f) x = _
                  rw [evalPolyRing_mapDensePoly, evalPolyAlg_eq_evalPolyRing]
                  have hGo : ∀ (cs : List K) (acc : AlgElem A.toFinAlgebra),
                      (cs.map (fun c => φ.toFun (AlgElem.scalar c))).foldl (fun acc' c => acc' * x + c) acc =
                        (cs.map (AlgElem.scalar (A := A.toFinAlgebra))).foldl (fun acc' c => acc' * x + c) acc := by
                    intro cs
                    induction cs with
                    | nil => intro _; rfl
                    | cons c rest ih =>
                        intro acc; rw [List.map_cons, List.map_cons]
                        change (rest.map _).foldl _ (acc * x + φ.toFun (AlgElem.scalar c)) = _
                        rw [φ.map_scalar, ih]; rfl
                  exact hGo f.coeffs 0
                rw [hLHS] at hRing
                have hRF : (ringProdFin fun i : Fin k => x - φ.ringMap.toFun (st.roots i)) =
                    ringProdFin fun j : Fin k => x - φ.toFun (st.roots j) := rfl
                rw [hRF] at hRing
                change evalPolyAlg f x = φ.toFun (AlgElem.scalar f.leadingCoeff) * _ at hRing
                rw [φ.map_scalar] at hRing; rw [hRing]; ring1
              have hCov : ∀ i ∈ allIdx, p1 i = true ∨ p2 i = true ∨ p3 i = true := fun i _ => by
                have h0 : evalPolyAlg f (tRoots i) = 0 := by
                  rw [hTSplit (tRoots i), ringProdFin_zero_of_exists (fun u => tRoots i - tRoots u) i (sub_self _),
                    mul_zero]
                rw [hPushA (tRoots i)] at h0
                have hLcA : AlgElem.scalar (A := A.toFinAlgebra) f.leadingCoeff ≠ 0 := fun hZ =>
                  hfLcNz (A.scalar_injective (by rw [AlgElem.scalar_zero]; exact hZ))
                cases field_mul_eq_zero_sf h0 with
                | inl hLP =>
                    cases field_mul_eq_zero_sf hLP with
                    | inl hL0 => exact False.elim (hLcA hL0)
                    | inr hP0 => exact Or.inl (decide_eq_true_sf hP0)
                | inr hMQ =>
                    cases field_mul_eq_zero_sf hMQ with
                    | inl hM0 => exact Or.inr (Or.inl (decide_eq_true_sf hM0))
                    | inr hQ0 => exact Or.inr (Or.inr (decide_eq_true_sf hQ0))
              have hSumGe : n ≤ (allIdx.filter p1).length + (allIdx.filter p2).length + (allIdx.filter p3).length := by
                have h := list_filter_three_cover p1 p2 p3 allIdx hCov
                rw [length_ofFn] at h; exact h
              have hTRInj : ∀ i j : Fin n, tRoots i = tRoots j → i = j := fun i j hEq =>
                if hij : i = j then hij else False.elim (hTDist i j hij hEq)
              have hAllNd : allIdx.Nodup := list_ofFn_fin_nodup n
              -- Upper bound 1: `(allIdx.filter p1).length ≤ k`
              have hB1 : (allIdx.filter p1).length ≤ k := by
                let l1Img : List (AlgElem A.toFinAlgebra) := (allIdx.filter p1).map tRoots
                let kImgs : List (AlgElem A.toFinAlgebra) := List.ofFn fun j : Fin k => φ.toFun (st.roots j)
                have hNd1 : l1Img.Nodup :=
                  list_map_nodup_of_inj hTRInj _ (list_filter_nodup p1 allIdx hAllNd)
                have hSub1 : ∀ x ∈ l1Img, x ∈ kImgs := fun x hx => by
                  have hEx : ∀ (l : List (Fin n)), x ∈ l.map tRoots → ∃ i ∈ l, tRoots i = x := by
                    intro l
                    induction l with
                    | nil => intro h; exact False.elim (List.not_mem_nil h)
                    | cons b bs ih =>
                        intro h; rw [List.map_cons] at h
                        cases h with
                        | head => exact ⟨b, List.mem_cons_self, rfl⟩
                        | tail _ h' => obtain ⟨i, hi1, hi2⟩ := ih h'; exact ⟨i, List.mem_cons_of_mem b hi1, hi2⟩
                  obtain ⟨i, hiMem, rfl⟩ := hEx (allIdx.filter p1) hx
                  have hp1T : p1 i = true := ((list_filter_mem_iff p1 allIdx i).mp hiMem).2
                  have hProd0 : ringProdFin (fun j : Fin k => tRoots i - φ.toFun (st.roots j)) = 0 :=
                    of_decide_eq_true hp1T
                  obtain ⟨j, hj0⟩ := ringProdFin_eq_zero_iff (one_ne_zero_of_charZero hA) _ hProd0
                  have hEqJ : tRoots i = φ.toFun (st.roots j) := by
                    calc tRoots i = (tRoots i - φ.toFun (st.roots j)) + φ.toFun (st.roots j) := by ring1
                      _ = 0 + φ.toFun (st.roots j) := by rw [hj0]
                      _ = φ.toFun (st.roots j) := zero_add _
                  rw [hEqJ]
                  have hInOfFn : ∀ {m : Nat} (g : Fin m → AlgElem A.toFinAlgebra) (u : Fin m), g u ∈ List.ofFn g := by
                    intro m
                    induction m with
                    | zero => intro _ u; exact Fin.elim0 u
                    | succ m ihm =>
                        intro g u; rw [ofFn_succ]
                        cases u using Fin.cases with
                        | zero => exact List.mem_cons_self
                        | succ u' => exact List.mem_cons_of_mem (g 0) (ihm (fun r => g r.succ) u')
                  exact hInOfFn (fun j : Fin k => φ.toFun (st.roots j)) j
                have hLe := nodup_length_le_of_subset l1Img kImgs hNd1 hSub1
                rw [length_map, length_ofFn] at hLe; exact hLe
              -- Helper for upper bounds 2 & 3
              have hPolyBound : ∀ (g : DensePolynomial (AlgElem st.field.toFinAlgebra)), g.isZero = false →
                  (allIdx.filter fun i => decide (evalPolyRing φ.ringMap g (tRoots i) = 0)).length ≤ g.natDegree := by
                intro g hgNz
                let gA := mapDensePoly φ.toFun g
                have hgANz : gA.isZero = false := by
                  rw [mapDensePoly_isZero_of_inj _ φ.map_zero hPhiInj]; exact hgNz
                have hgADeg : gA.natDegree = g.natDegree :=
                  mapDensePoly_natDegree_of_inj _ φ.map_zero hPhiInj g
                let pts : List (AlgElem A.toFinAlgebra) :=
                  (allIdx.filter fun i => decide (evalPolyRing φ.ringMap g (tRoots i) = 0)).map tRoots
                have hPtsNd : pts.Nodup :=
                  list_map_nodup_of_inj hTRInj _ (list_filter_nodup _ allIdx hAllNd)
                have hPtsZero : ∀ x ∈ pts, gA.eval x = 0 := fun x hx => by
                  have hEx : ∀ (l : List (Fin n)), x ∈ l.map tRoots → ∃ i ∈ l, tRoots i = x := by
                    intro l
                    induction l with
                    | nil => intro h; exact False.elim (List.not_mem_nil h)
                    | cons b bs ih =>
                        intro h; rw [List.map_cons] at h
                        cases h with
                        | head => exact ⟨b, List.mem_cons_self, rfl⟩
                        | tail _ h' => obtain ⟨i, hi1, hi2⟩ := ih h'; exact ⟨i, List.mem_cons_of_mem b hi1, hi2⟩
                  obtain ⟨i, hiMem, rfl⟩ := hEx _ hx
                  have hZeroR : evalPolyRing φ.ringMap g (tRoots i) = 0 :=
                    of_decide_eq_true ((list_filter_mem_iff _ allIdx i).mp hiMem).2
                  rw [← evalPolyRing_id gA (tRoots i)]
                  change evalPolyRing (RingMap.id _) (mapDensePoly φ.ringMap.toFun g) (tRoots i) = 0
                  rw [evalPolyRing_mapDensePoly]; exact hZeroR
                have hLt := nodup_zeros_length_lt_degreeCount gA hgANz pts hPtsNd hPtsZero
                have hCnt : gA.degreeCount = gA.natDegree + 1 :=
                  (DensePolynomial.natDegree_add_one_eq_degreeCount hgANz).symm
                rw [length_map] at hLt; rw [hCnt, hgADeg] at hLt; exact Nat.le_of_lt_succ hLt
              have hB2 : (allIdx.filter p2).length ≤ mF.natDegree := hPolyBound mF hmFNz
              have hB3 : (allIdx.filter p3).length ≤ q.natDegree := hPolyBound q hqNz
              have hDegMQ : mF.natDegree + q.natDegree = n - k := by
                have hEq := poly_natDegree_of_eval_eq_sf hF fun t =>
                  (hqEq t).trans (DensePolynomial.eval_mul mF q t).symm
                rw [st.cofactor_deg, charZero_natDegree_mul hmFNz hqNz] at hEq; exact hEq.symm
              change (allIdx.filter p2).length = mF.natDegree
              omega0
            let hs' : Fin (mF.natDegree * st.dim) → AlgHom F'.toFinAlgebra A.toFinAlgebra := fun idx =>
              let a : Fin st.dim := ⟨idx.val % st.dim, Nat.mod_lt idx.val st.dim_pos⟩
              let r : Fin mF.natDegree :=
                ⟨idx.val / st.dim, div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm mF.natDegree st.dim))⟩
              let i : Fin n := (goodIdx a).get ⟨r.val, (hGoodLen a).symm ▸ r.isLt⟩
              have hiMem : i ∈ goodIdx a := List.get_mem (goodIdx a) ⟨r.val, (hGoodLen a).symm ▸ r.isLt⟩
              have hiRoot : evalPolyRing (prevHoms a).ringMap mF (tRoots i) = 0 :=
                of_decide_eq_true ((list_filter_mem_iff _ allIdx i).mp hiMem).2
              towerMonogenicHom hK st.field mF hmFNz hmFDeg hmFIrred (prevHoms a) (tRoots i) hiRoot
            ⟨hs',
              fun idx1 idx2 hEq => by
                let a1 : Fin st.dim := ⟨idx1.val % st.dim, Nat.mod_lt idx1.val st.dim_pos⟩
                let a2 : Fin st.dim := ⟨idx2.val % st.dim, Nat.mod_lt idx2.val st.dim_pos⟩
                let r1 : Fin mF.natDegree :=
                  ⟨idx1.val / st.dim,
                    div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx1.isLt (Nat.mul_comm mF.natDegree st.dim))⟩
                let r2 : Fin mF.natDegree :=
                  ⟨idx2.val / st.dim,
                    div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx2.isLt (Nat.mul_comm mF.natDegree st.dim))⟩
                have haEq : a1 = a2 := hPrevDist a1 a2 fun c => by
                  have hC := hEq (incl.toFun c)
                  dsimp only [hs'] at hC
                  rw [towerMonogenicHom_incl, towerMonogenicHom_incl] at hC; exact hC
                have hAlphaEq : tRoots ((goodIdx a1).get ⟨r1.val, (hGoodLen a1).symm ▸ r1.isLt⟩) =
                    tRoots ((goodIdx a2).get ⟨r2.val, (hGoodLen a2).symm ▸ r2.isLt⟩) := by
                  have hA := hEq α
                  dsimp only [hs'] at hA
                  rw [towerMonogenicHom_gen, towerMonogenicHom_gen] at hA; exact hA
                have hIEq : (goodIdx a1).get ⟨r1.val, (hGoodLen a1).symm ▸ r1.isLt⟩ =
                    (goodIdx a2).get ⟨r2.val, (hGoodLen a2).symm ▸ r2.isLt⟩ :=
                  if h : _ = _ then h else False.elim (hTDist _ _ h hAlphaEq)
                have hrEq : r1.val = r2.val := by
                  have hSub : ∀ (u v : Fin st.dim) (huv : u = v)
                      (p1 : Fin (goodIdx u).length) (p2 : Fin (goodIdx v).length),
                      (goodIdx u).get p1 = (goodIdx v).get p2 → p1.val = p2.val := by
                    intro u v huv; subst huv; intro p1 p2 hG
                    have hNd : (goodIdx u).Nodup := list_filter_nodup _ allIdx (list_ofFn_fin_nodup n)
                    exact congrArg Fin.val (list_get_nodup_inj (goodIdx u) hNd p1 p2 hG)
                  exact hSub a1 a2 haEq _ _ hIEq
                apply Fin.ext
                have hM1 := mod_add_div idx1.val st.dim
                have hM2 := mod_add_div idx2.val st.dim
                have hMod : idx1.val % st.dim = idx2.val % st.dim := congrArg Fin.val haEq
                have hDiv : idx1.val / st.dim = idx2.val / st.dim := hrEq
                rw [hMod, hDiv] at hM1; omega0,
              fun ψ => by
                obtain ⟨a, haEq⟩ := hPrevComp (ψ.comp incl)
                have hPsiRootM : evalPolyRing (prevHoms a).ringMap mF (ψ.toFun α) = 0 := by
                  have hMapComp : evalPolyRing (prevHoms a).ringMap mF (ψ.toFun α) =
                      evalPolyRing (ψ.comp incl).ringMap mF (ψ.toFun α) := by
                    have hGo : ∀ (cs : List (AlgElem st.field.toFinAlgebra)) (acc : AlgElem A.toFinAlgebra),
                        (cs.map (prevHoms a).ringMap.toFun).foldl (fun acc' c => acc' * ψ.toFun α + c) acc =
                          (cs.map (ψ.comp incl).ringMap.toFun).foldl (fun acc' c => acc' * ψ.toFun α + c) acc := by
                      intro cs
                      induction cs with
                      | nil => intro _; rfl
                      | cons c rest ih =>
                          intro acc; rw [List.map_cons, List.map_cons]
                          change (rest.map _).foldl _ (acc * ψ.toFun α + (prevHoms a).toFun c) = _
                          rw [haEq c, ih]; rfl
                    exact hGo mF.coeffs 0
                  rw [hMapComp]
                  have hVia := evalPolyRing_comp ψ.ringMap incl.ringMap mF α
                  rw [hAlphaRootM, ψ.ringMap.map_zero] at hVia
                  exact hVia.symm
                -- Show `ψ α` is a root of `f`, hence equals `tRoots i` for some `i : Fin n`
                have hPsiRootF : evalPolyAlg f (ψ.toFun α) = 0 := by
                  have hFAlpha : evalPolyAlg f α = 0 := by
                    rw [hFactor' α]
                    have hP0 : ringProdFin (fun i : Fin (k + 1) => α - roots' i) = 0 := by
                      apply ringProdFin_zero_of_exists _ ⟨k, Nat.le_refl (k + 1)⟩
                      dsimp only [roots']; rw [dite_eq_right (Nat.lt_irrefl k), sub_self]
                    rw [hP0, mul_zero, zero_mul]
                  rw [← evalPolyAlg_hom ψ f α, hFAlpha, ψ.map_zero]
                rw [hTSplit (ψ.toFun α)] at hPsiRootF
                have hLcA : AlgElem.scalar (A := A.toFinAlgebra) f.leadingCoeff ≠ 0 := fun hZ =>
                  hfLcNz (A.scalar_injective (by rw [AlgElem.scalar_zero]; exact hZ))
                have hProd0 : ringProdFin (fun i : Fin n => ψ.toFun α - tRoots i) = 0 :=
                  (field_mul_eq_zero_sf hPsiRootF).resolve_left hLcA
                obtain ⟨i, hi0⟩ :=
                  ringProdFin_eq_zero_iff (one_ne_zero_of_charZero (charZero_finFieldExt hK A)) _ hProd0
                have hAlphaIs : ψ.toFun α = tRoots i := by
                  calc ψ.toFun α = (ψ.toFun α - tRoots i) + tRoots i := by ring1
                    _ = 0 + tRoots i := by rw [hi0]
                    _ = tRoots i := zero_add _
                have hiInGood : i ∈ goodIdx a :=
                  (list_filter_mem_iff _ allIdx i).mpr ⟨mem_list_ofFn_fin i,
                    decide_eq_true_sf (by rw [← hAlphaIs]; exact hPsiRootM)⟩
                obtain ⟨rIdx, hrGet⟩ := exists_get_of_mem (goodIdx a) hiInGood
                let rVal := rIdx.val
                have hrLt : rVal < mF.natDegree := by rw [← hGoodLen a]; exact rIdx.isLt
                have hIdxLt : rVal * st.dim + a.val < mF.natDegree * st.dim := by
                  have h1 : (rVal + 1) * st.dim ≤ mF.natDegree * st.dim := Nat.mul_le_mul_right st.dim hrLt
                  have h2 : rVal * st.dim + st.dim = (rVal + 1) * st.dim := by
                    rw [Nat.mul_comm (rVal + 1), Nat.mul_succ, Nat.mul_comm]
                  have haLt : a.val < st.dim := a.isLt
                  omega0
                let idx : Fin (mF.natDegree * st.dim) := ⟨rVal * st.dim + a.val, hIdxLt⟩
                refine ⟨idx, towerMonogenicHom_ext hK st.field mF hmFNz hmFDeg hmFIrred (hs' idx) ψ ?_ ?_⟩
                · intro c
                  dsimp only [hs']
                  rw [towerMonogenicHom_incl]
                  have hModA : (rVal * st.dim + a.val) % st.dim = a.val := by
                    have hD : (rVal * st.dim + a.val) / st.dim = rVal := by
                      have h1 := mul_add_div st.dim_pos rVal a.val
                      rw [Nat.mul_comm st.dim rVal, div_eq_of_lt a.isLt, Nat.add_zero] at h1; exact h1
                    have hM := mod_add_div (rVal * st.dim + a.val) st.dim
                    rw [hD, Nat.mul_comm st.dim rVal] at hM; omega0
                  have hFinA : (⟨idx.val % st.dim, Nat.mod_lt idx.val st.dim_pos⟩ : Fin st.dim) = a :=
                    Fin.ext hModA
                  rw [hFinA]; exact haEq c
                · dsimp only [hs']
                  rw [towerMonogenicHom_gen]
                  have hDivR : (rVal * st.dim + a.val) / st.dim = rVal := by
                    have h1 := mul_add_div st.dim_pos rVal a.val
                    rw [Nat.mul_comm st.dim rVal, div_eq_of_lt a.isLt, Nat.add_zero] at h1; exact h1
                  have hModA : (rVal * st.dim + a.val) % st.dim = a.val := by
                    have hM := mod_add_div (rVal * st.dim + a.val) st.dim
                    rw [hDivR, Nat.mul_comm st.dim rVal] at hM; omega0
                  have hFinA : (⟨idx.val % st.dim, Nat.mod_lt idx.val st.dim_pos⟩ : Fin st.dim) = a :=
                    Fin.ext hModA
                  have hGetEq : ∀ (u v : Fin st.dim) (huv : u = v)
                      (p1 : Fin (goodIdx u).length) (p2 : Fin (goodIdx v).length),
                      p1.val = p2.val → (goodIdx u).get p1 = (goodIdx v).get p2 := by
                    intro u v huv; subst huv; intro p1 p2 hp; rw [Fin.ext hp]
                  have hEqI := hGetEq ⟨idx.val % st.dim, Nat.mod_lt idx.val st.dim_pos⟩ a hFinA
                    ⟨idx.val / st.dim, (hGoodLen _).symm ▸
                      div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm mF.natDegree st.dim))⟩
                    rIdx hDivR
                  rw [hEqI, hrGet, hAlphaIs]⟩ }

private def splittingFieldStep {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    (f : DensePolynomial K) (hfNz : f.isZero = false) :
    SplitStep f f.natDegree :=
  let buildStep : (k : Nat) → k ≤ f.natDegree → SplitStep f k :=
    Nat.rec (motive := fun k => k ≤ f.natDegree → SplitStep f k)
      (fun _ => splitStepBase hK facK f hfNz)
      (fun k rec hk => splitStepSucc hK f hfNz k hk (rec (Nat.le_of_succ_le hk)))
  buildStep f.natDegree (Nat.le_refl f.natDegree)

/-- Construct the explicit splitting field and Galois `AutoGroup` for any squarefree
nonzero polynomial `f ∈ K[X]` over `CharZeroField K` with `PolyFactorizer K`. -/
def splittingFieldOfSquarefree {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    (f : DensePolynomial K) (hfNz : f.isZero = false)
    (hfSq : (gcd f (derivative f)).natDegree = 0) :
    SplittingFieldData f :=
  let finalSt := splittingFieldStep hK facK f hfNz
  have hCofConst : ∀ x : AlgElem finalSt.field.toFinAlgebra, finalSt.cofactor.eval x = 1 := fun x => by
    have hDeg0 : finalSt.cofactor.natDegree = 0 := by rw [finalSt.cofactor_deg, Nat.sub_self]
    have ⟨_, hEv⟩ := poly_eval_eq_const_of_deg0 finalSt.cofactor_nz hDeg0
    rw [hEv x, finalSt.cofactor_monic]
  have hSplits : ∀ x : AlgElem finalSt.field.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar f.leadingCoeff * ringProdFin fun i => x - finalSt.roots i := fun x => by
    rw [finalSt.factor_eq x, hCofConst x, mul_one]
  have hNodup : ∀ i j : Fin f.natDegree, i ≠ j → finalSt.roots i ≠ finalSt.roots j :=
    roots_nodup_of_squarefree hK hfNz hfSq finalSt.roots hSplits
  let homRes := finalSt.allHoms finalSt.field finalSt.roots hSplits hNodup
  let grpRes := autoGroupOfCompleteHoms hK finalSt.dim_pos finalSt.field homRes.val homRes.property.1 homRes.property.2
  { dim := finalSt.dim
    dim_pos := finalSt.dim_pos
    field := finalSt.field
    fac := finalSt.fac
    roots := finalSt.roots
    splits := hSplits
    gen_unique := finalSt.gen_unique
    autGroup := grpRes.val
    order_eq := grpRes.property.1
    isGalois := grpRes.property.2 }

/-- Complete enumeration of all `K`-algebra homomorphisms from `splittingFieldOfSquarefree`
into any finite extension `A` in which `f` splits into pairwise distinct roots. -/
def splittingFieldOfSquarefree_allHoms {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    (f : DensePolynomial K) (hfNz : f.isZero = false)
    (hfSq : (gcd f (derivative f)).natDegree = 0)
    {dA : Nat} (A : FinFieldExt K dA)
    (tRoots : Fin f.natDegree → AlgElem A.toFinAlgebra)
    (hTSplit : ∀ x : AlgElem A.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar f.leadingCoeff * ringProdFin fun i => x - tRoots i)
    (hTDist : ∀ i j : Fin f.natDegree, i ≠ j → tRoots i ≠ tRoots j) :
    { hs : Fin (splittingFieldOfSquarefree hK facK f hfNz hfSq).dim →
        AlgHom (splittingFieldOfSquarefree hK facK f hfNz hfSq).field.toFinAlgebra A.toFinAlgebra //
      (∀ a b, (∀ x, (hs a).toFun x = (hs b).toFun x) → a = b) ∧
      (∀ ψ : AlgHom (splittingFieldOfSquarefree hK facK f hfNz hfSq).field.toFinAlgebra A.toFinAlgebra,
        ∃ a, ∀ x, (hs a).toFun x = ψ.toFun x) } :=
  (splittingFieldStep hK facK f hfNz).allHoms A tRoots hTSplit hTDist

/-- Construct the explicit splitting field and Galois `AutoGroup` for any irreducible
positive-degree polynomial `f ∈ K[X]` over `CharZeroField K` with `PolyFactorizer K`. -/
def splittingFieldOfIrred {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    (f : DensePolynomial K) (hfNz : f.isZero = false)
    (hfDeg : 1 ≤ f.natDegree) (hfIrred : PolyIrreducible f) :
    SplittingFieldData f :=
  let fM := makeMonic f
  have hfMNz : fM.isZero = false := makeMonic_isZero_false hfNz
  have hfMDeg : fM.natDegree = f.natDegree := makeMonic_natDegree hfNz
  have hfMMon : fM.leadingCoeff = 1 := makeMonic_leadingCoeff hfNz
  have hfLcNz : f.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hfNz
  have hfMSq : (gcd fM (derivative fM)).natDegree = 0 :=
    gcd_makeMonic_derivative_deg_zero_of_irred hK hfNz hfDeg hfIrred
  let S := splittingFieldOfSquarefree hK facK fM hfMNz hfMSq
  let rootsF : Fin f.natDegree → AlgElem S.field.toFinAlgebra :=
    fun i => S.roots ⟨i.val, hfMDeg.symm ▸ i.isLt⟩
  { dim := S.dim
    dim_pos := S.dim_pos
    field := S.field
    fac := S.fac
    roots := rootsF
    splits := fun x => by
      have hSc : ∀ t : K, f.eval t = (DensePolynomial.scale f.leadingCoeff fM).eval t := fun t => by
        rw [DensePolynomial.eval_scale, eval_makeMonic, ← mul_assoc,
          ExplicitField.mul_inv_cancel f.leadingCoeff hfLcNz, one_mul]
      have hNorm := charZero_normalize_eq_of_eval_eq hK hSc
      have hEvalEq : evalPolyAlg f x = AlgElem.scalar f.leadingCoeff * evalPolyAlg fM x := by
        rw [← evalPolyAlg_normalize, hNorm, evalPolyAlg_normalize, evalPolyAlg_scale, AlgElem.scalar_mul_eq_smul]
      rw [hEvalEq, S.splits x, hfMMon, AlgElem.scalar_one, one_mul]
      congr 1
      have hCast : ∀ (a b : Nat) (hab : a = b) (rs : Fin a → AlgElem S.field.toFinAlgebra),
          ringProdFin (fun i : Fin a => x - rs i) =
            ringProdFin (fun i : Fin b => x - rs ⟨i.val, hab.symm ▸ i.isLt⟩) := by
        intro a b hab; subst hab; intro _; rfl
      exact hCast fM.natDegree f.natDegree hfMDeg S.roots
    gen_unique := fun A ψ1 ψ2 hEq =>
      S.gen_unique A ψ1 ψ2 fun i => hEq ⟨i.val, hfMDeg ▸ i.isLt⟩
    autGroup := S.autGroup
    order_eq := S.order_eq
    isGalois := S.isGalois }

/-! ## Section 3: Faithful root-permutation representation `Gal(f) ↪ S_n` -/

/-- For a splitting field of a polynomial `f` with pairwise-distinct roots, each Galois
automorphism `g ∈ Gal(L / K)` induces an explicit permutation `rootPerm g : Permutation f.natDegree`. -/
def SplittingFieldData.rootPerm {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} (hfNz : f.isZero = false) (S : SplittingFieldData f)
    (hNodup : ∀ i j : Fin f.natDegree, i ≠ j → S.roots i ≠ S.roots j)
    (g : Fin S.autGroup.order) : Permutation f.natDegree :=
  have hfLcNz : f.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hfNz
  have hLcS : AlgElem.scalar (A := S.field.toFinAlgebra) f.leadingCoeff ≠ 0 := fun hZ =>
    hfLcNz (S.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact hZ))
  have hExists : ∀ (h : Fin S.autGroup.order) (i : Fin f.natDegree),
      ∃ j : Fin f.natDegree, (S.autGroup.aut h).toFun (S.roots i) = S.roots j := fun h i => by
    have hR0 : evalPolyAlg f (S.roots i) = 0 := by
      rw [S.splits (S.roots i), ringProdFin_zero_of_exists (fun u => S.roots i - S.roots u) i (sub_self _), mul_zero]
    have hImg0 : evalPolyAlg f ((S.autGroup.aut h).toFun (S.roots i)) = 0 := by
      rw [← evalPolyAlg_hom (S.autGroup.aut h) f (S.roots i), hR0, (S.autGroup.aut h).map_zero]
    rw [S.splits] at hImg0
    have hProd0 : ringProdFin (fun j : Fin f.natDegree => (S.autGroup.aut h).toFun (S.roots i) - S.roots j) = 0 :=
      (field_mul_eq_zero_sf hImg0).resolve_left hLcS
    obtain ⟨j, hj0⟩ := ringProdFin_eq_zero_iff
      (fun h1 => S.field.one_ne_zero (congrArg AlgElem.val h1)) _ hProd0
    refine ⟨j, ?_⟩
    calc (S.autGroup.aut h).toFun (S.roots i)
        = ((S.autGroup.aut h).toFun (S.roots i) - S.roots j) + S.roots j := by ring1
      _ = 0 + S.roots j := by rw [hj0]
      _ = S.roots j := zero_add _
  let fwd (i : Fin f.natDegree) : Fin f.natDegree :=
    (findFinMatch (fun j : Fin f.natDegree => (S.autGroup.aut g).toFun (S.roots i) = S.roots j) (hExists g i)).val
  let bwd (i : Fin f.natDegree) : Fin f.natDegree :=
    (findFinMatch (fun j : Fin f.natDegree => (S.autGroup.aut (S.autGroup.inv g)).toFun (S.roots i) = S.roots j)
      (hExists (S.autGroup.inv g) i)).val
  have hFwdSpec : ∀ i, (S.autGroup.aut g).toFun (S.roots i) = S.roots (fwd i) := fun i =>
    (findFinMatch (fun j : Fin f.natDegree => (S.autGroup.aut g).toFun (S.roots i) = S.roots j) (hExists g i)).property
  have hBwdSpec : ∀ i, (S.autGroup.aut (S.autGroup.inv g)).toFun (S.roots i) = S.roots (bwd i) := fun i =>
    (findFinMatch (fun j : Fin f.natDegree => (S.autGroup.aut (S.autGroup.inv g)).toFun (S.roots i) = S.roots j)
      (hExists (S.autGroup.inv g) i)).property
  have hInj : ∀ i j : Fin f.natDegree, S.roots i = S.roots j → i = j := fun i j hEq =>
    if hij : i = j then hij else False.elim (hNodup i j hij hEq)
  { forward := fwd
    backward := bwd
    leftInverse := fun i => hInj _ _ (by
      rw [← hBwdSpec (fwd i), ← hFwdSpec i, ← S.autGroup.aut_mul, S.autGroup.inv_mul, S.autGroup.aut_id])
    rightInverse := fun i => hInj _ _ (by
      rw [← hFwdSpec (bwd i), ← hBwdSpec i, ← S.autGroup.aut_mul, S.autGroup.mul_inv, S.autGroup.aut_id]) }

/-- Defining equation of `rootPerm`: `g(roots i) = roots ((rootPerm g).forward i)`. -/
theorem SplittingFieldData.rootPerm_spec {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} (hfNz : f.isZero = false) (S : SplittingFieldData f)
    (hNodup : ∀ i j : Fin f.natDegree, i ≠ j → S.roots i ≠ S.roots j)
    (g : Fin S.autGroup.order) (i : Fin f.natDegree) :
    (S.autGroup.aut g).toFun (S.roots i) = S.roots ((S.rootPerm hfNz hNodup g).forward i) := by
  unfold SplittingFieldData.rootPerm
  dsimp only
  exact (findFinMatch (fun j : Fin f.natDegree => (S.autGroup.aut g).toFun (S.roots i) = S.roots j) _).property

/-- `rootPerm` is a group homomorphism:
`(rootPerm (g1 * g2)).forward i = (rootPerm g1).forward ((rootPerm g2).forward i)`. -/
theorem SplittingFieldData.rootPerm_mul {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} (hfNz : f.isZero = false) (S : SplittingFieldData f)
    (hNodup : ∀ i j : Fin f.natDegree, i ≠ j → S.roots i ≠ S.roots j)
    (g1 g2 : Fin S.autGroup.order) (i : Fin f.natDegree) :
    (S.rootPerm hfNz hNodup (S.autGroup.mul g1 g2)).forward i =
      (S.rootPerm hfNz hNodup g1).forward ((S.rootPerm hfNz hNodup g2).forward i) := by
  have hInj : ∀ a b : Fin f.natDegree, S.roots a = S.roots b → a = b := fun a b hEq =>
    if hab : a = b then hab else False.elim (hNodup a b hab hEq)
  apply hInj
  rw [← S.rootPerm_spec hfNz hNodup (S.autGroup.mul g1 g2) i, S.autGroup.aut_mul,
    S.rootPerm_spec hfNz hNodup g2 i, S.rootPerm_spec hfNz hNodup g1]

/-- Faithfulness of `rootPerm`: two automorphisms inducing the same permutation on the roots are equal. -/
theorem SplittingFieldData.rootPerm_injective {K : Type u} [ExplicitField K] [DecidableEq K]
    {f : DensePolynomial K} (hfNz : f.isZero = false) (S : SplittingFieldData f)
    (hNodup : ∀ i j : Fin f.natDegree, i ≠ j → S.roots i ≠ S.roots j)
    {g1 g2 : Fin S.autGroup.order}
    (hEq : ∀ i : Fin f.natDegree,
      (S.rootPerm hfNz hNodup g1).forward i = (S.rootPerm hfNz hNodup g2).forward i) :
    g1 = g2 := by
  apply S.autGroup.faithful
  exact S.gen_unique S.field (S.autGroup.aut g1) (S.autGroup.aut g2) fun i => by
    rw [S.rootPerm_spec hfNz hNodup g1 i, S.rootPerm_spec hfNz hNodup g2 i, hEq i]

end Purelib.Algebra.Galois

