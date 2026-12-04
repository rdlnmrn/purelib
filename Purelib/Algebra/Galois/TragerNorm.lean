module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Algebra.Galois.RingDet
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Algebra.Galois.UniversalSplit
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.GCD
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Galois.KummerDescent
import Purelib.Algebra.Galois.RealRadical
import Purelib.Algebra.NatCast
import Purelib.Data.Fin
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Trager's constructive squarefree norm-shift theorem

Constructs:
1. Polynomial substitution/shift (`substPoly`, `shiftPoly`), formal derivative splitting
   and coprimality certificates, and simultaneous universal splitting rings (`buildIteratedSplit`).
2. Trager's constructive squarefree norm-shift existence theorem (`exists_squarefree_norm_shift`).
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_succ sumFin_congr sumFin_add sumFin_mul_left sumFin_mul_right sumFin_ite_eq)
open Purelib.Data.Fin (skipIndex)
open Purelib.Data.List.Map (length_map)
open Purelib.Data.List.OfFn.Basic (ofFn_succ length_ofFn mem_ofFn)
open Purelib.Data.Nat.Division (div_lt_of_lt_mul div_eq_of_lt mul_add_div mod_add_div)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative
  (derivative derivative_zero derivative_constant derivative_normalize eval_derivative_add
   eval_derivative_shift_one derivative_natDegree_lt)
open Purelib.Polynomial.Dense.GCD (gcd leftCoefficient rightCoefficient gcd_eval_identity
  leftFactor rightFactor leftFactor_eval_identity rightFactor_eval_identity gcd_isZero_false)
open Purelib.Polynomial.Dense.RootBound.Extensionality (nodup_zeros_length_lt_degreeCount)

/-! ## Private algebraic and list helpers -/

private theorem sumFin_zero_lift {R : Type*} [CommRing R] :
    {m : Nat} → (f : Fin m → R) → (∀ i, f i = 0) → sumFin f = 0
  | 0, _, _ => rfl
  | _ + 1, f, h => by rw [sumFin_succ, h 0, sumFin_zero_lift (fun i => f i.succ) (fun i => h i.succ), add_zero]

private theorem sumFin_splitLast {R : Type*} [CommRing R] :
    {s : Nat} → (f : Fin (s + 1) → R) →
      sumFin f = sumFin (fun i : Fin s => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨s, Nat.lt_succ_self s⟩
  | 0, f => by rw [sumFin_succ]; change f 0 + 0 = 0 + f 0; ring1
  | s + 1, f => by
      rw [sumFin_succ, sumFin_splitLast (fun i => f i.succ),
        sumFin_succ (fun i : Fin (s + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      change f 0 + (sumFin (fun i : Fin s => f ⟨i.val + 1, _⟩) + f ⟨s + 1, _⟩) =
        (f 0 + sumFin (fun i : Fin s => f ⟨i.val + 1, _⟩)) + f ⟨s + 1, _⟩
      ring1

private theorem list_len_append_lift {α : Type*} : (a b : List α) → (a ++ b).length = a.length + b.length
  | [], b => by change b.length = 0 + b.length; rw [Nat.zero_add]
  | _ :: as, b => by
      change (as ++ b).length + 1 = (as.length + 1) + b.length
      rw [list_len_append_lift as b]; omega0

private theorem list_len_replicate_lift {α : Type*} (x : α) : (n : Nat) → (List.replicate n x).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (list_len_replicate_lift x n)

private theorem list_append_assoc_lift {α : Type*} : (a b c : List α) → (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: xs, b, c => congrArg (x :: ·) (list_append_assoc_lift xs b c)

private theorem list_reverseAux_eq_lift {α : Type*} : (l acc : List α) → l.reverseAux acc = l.reverse ++ acc
  | [], _ => rfl
  | a :: as, acc => by
      change as.reverseAux (a :: acc) = as.reverseAux [a] ++ acc
      rw [list_reverseAux_eq_lift as (a :: acc), list_reverseAux_eq_lift as [a], list_append_assoc_lift]; rfl

private theorem list_reverse_cons_lift {α : Type*} (a : α) (as : List α) : (a :: as).reverse = as.reverse ++ [a] :=
  list_reverseAux_eq_lift as [a]

private theorem list_map_append_lift {α β : Type*} (f : α → β) :
    (a b : List α) → (a ++ b).map f = a.map f ++ b.map f
  | [], _ => rfl
  | x :: xs, b => congrArg (f x :: ·) (list_map_append_lift f xs b)

private theorem list_map_ofFn_lift {α β : Type*} (g : α → β) :
    {m : Nat} → (f : Fin m → α) → (List.ofFn f).map g = List.ofFn fun i => g (f i)
  | 0, _ => rfl
  | _ + 1, f => by rw [ofFn_succ, List.map_cons, ofFn_succ, list_map_ofFn_lift g (fun i => f i.succ)]

private theorem list_ofFn_congr_lift {α : Type*} :
    {m : Nat} → (f1 f2 : Fin m → α) → (∀ i, f1 i = f2 i) → List.ofFn f1 = List.ofFn f2
  | 0, _, _, _ => rfl
  | _ + 1, f1, f2, h => by rw [ofFn_succ, ofFn_succ, h 0, list_ofFn_congr_lift _ _ fun i => h i.succ]

private theorem charZero_nat_inj_lift {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {a b : Nat} (h : (a : K) = (b : K)) : a = b := by
  by_cases hLt : a < b
  · exfalso
    have hSum : a + (b - a) = b := by omega0
    have hCast : (a : K) + ((b - a : Nat) : K) = (b : K) := by rw [← Purelib.Algebra.NatCast.add, hSum]
    have h0 : ((b - a : Nat) : K) = 0 := by
      calc ((b - a : Nat) : K) = ((a : K) + ((b - a : Nat) : K)) - (a : K) := by ring1
        _ = (b : K) - (a : K) := by rw [hCast]
        _ = 0 := by rw [h]; ring1
    exact hK (b - a) (by omega0) h0
  · by_cases hGt : b < a
    · exfalso
      have hSum : b + (a - b) = a := by omega0
      have hCast : (b : K) + ((a - b : Nat) : K) = (a : K) := by rw [← Purelib.Algebra.NatCast.add, hSum]
      have h0 : ((a - b : Nat) : K) = 0 := by
        calc ((a - b : Nat) : K) = ((b : K) + ((a - b : Nat) : K)) - (b : K) := by ring1
          _ = (a : K) - (b : K) := by rw [hCast]
          _ = 0 := by rw [h]; ring1
      exact hK (a - b) (by omega0) h0
    · omega0

private theorem truncPoly_varPow {R : Type*} [CommRing R] {D : Nat} :
    (t : Nat) → (ht : t ≤ D) →
      (TruncPoly.varY (D := D) : TruncPoly R D) ^ t =
        TruncPoly.ofFn fun i : Fin (D + 1) => if i.val = t then (1 : R) else 0
  | 0, _ => by
      rw [pow_zero]; apply TruncPoly.ext; intro i; rw [TruncPoly.coeff_one, TruncPoly.coeff_ofFn]
  | t + 1, ht => by
      rw [pow_succ, truncPoly_varPow t (Nat.le_of_succ_le ht)]
      apply TruncPoly.ext; intro i; rw [TruncPoly.coeff_mul, TruncPoly.coeff_ofFn]
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          rw [ite_eq_right (fun h : 0 = t + 1 => Nat.noConfusion h), sumFin_succ, TruncPoly.coeff_varY]
          have h0Ne : (⟨0 - (0 : Fin 1).val, by omega0⟩ : Fin (D + 1)).val ≠ 1 := by change 0 - 0 ≠ 1; omega0
          rw [ite_eq_right h0Ne, mul_zero]; change (0 : R) + 0 = 0; ring1
      | succ iv' =>
          calc sumFin (fun r : Fin (iv' + 2) =>
                (TruncPoly.ofFn fun u : Fin (D + 1) => if u.val = t then (1 : R) else 0).coeff
                  ⟨r.val, Nat.lt_of_lt_of_le r.isLt hiv⟩ *
                (TruncPoly.varY (D := D) : TruncPoly R D).coeff ⟨iv' + 1 - r.val, by omega0⟩)
              = sumFin (fun r : Fin (iv' + 2) =>
                  if r = ⟨iv', by omega0⟩ then (if iv' = t then (1 : R) else 0) else 0) := by
                apply sumFin_congr; intro r; rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_varY]
                by_cases hr : r = ⟨iv', by omega0⟩
                · subst hr
                  have h1 : (⟨iv' + 1 - (⟨iv', by omega0⟩ : Fin (iv' + 2)).val, by omega0⟩ :
                      Fin (D + 1)).val = 1 := by change iv' + 1 - iv' = 1; omega0
                  rw [ite_eq_left h1, ite_eq_left rfl, mul_one]
                · have hNe : (⟨iv' + 1 - r.val, by omega0⟩ : Fin (D + 1)).val ≠ 1 := fun h => by
                    change iv' + 1 - r.val = 1 at h; exact hr (Fin.ext (by change r.val = iv'; omega0))
                  rw [ite_eq_right hr, ite_eq_right hNe, mul_zero]
            _ = if iv' = t then (1 : R) else 0 := sumFin_ite_eq ⟨iv', by omega0⟩ _
            _ = if iv' + 1 = t + 1 then (1 : R) else 0 := by
                by_cases hE : iv' = t
                · subst hE; rw [ite_eq_left rfl, ite_eq_left rfl]
                · rw [ite_eq_right hE, ite_eq_right (fun h => hE (Nat.succ.inj h))]

private theorem truncPoly_sumFin_hasDegLe {R : Type*} [CommRing R] {D b : Nat} :
    {m : Nat} → (f : Fin m → TruncPoly R D) → (∀ r, (f r).HasDegLe b) → (sumFin f).HasDegLe b
  | 0, _, _, u, _ => TruncPoly.coeff_zero u
  | _ + 1, f, hf, u, hu => by
      rw [sumFin_succ, TruncPoly.coeff_add, hf 0 u hu,
        truncPoly_sumFin_hasDegLe (fun r => f r.succ) (fun r => hf r.succ) u hu, add_zero]

private theorem truncPoly_eval_sumFin {R : Type*} [CommRing R] {D : Nat} (x : R) :
    {m : Nat} → (f : Fin m → TruncPoly R D) → (sumFin f).eval x = sumFin fun r => (f r).eval x
  | 0, _ => by
      unfold TruncPoly.eval
      exact sumFin_zero_lift _ fun i => by
        change (0 : TruncPoly R D).coeff i * _ = 0; rw [TruncPoly.coeff_zero, zero_mul]
  | _ + 1, f => by rw [sumFin_succ, sumFin_succ, TruncPoly.eval_add, truncPoly_eval_sumFin x (fun r => f r.succ)]

private theorem truncPoly_coeff_sumFin {R : Type*} [CommRing R] {D : Nat} (idx : Fin (D + 1)) :
    {m : Nat} → (f : Fin m → TruncPoly R D) → (sumFin f).coeff idx = sumFin fun r => (f r).coeff idx
  | 0, _ => TruncPoly.coeff_zero idx
  | _ + 1, f => by rw [sumFin_succ, sumFin_succ, TruncPoly.coeff_add, truncPoly_coeff_sumFin idx (fun r => f r.succ)]

private theorem sumFin_algElem_val_lift {K : Type*} [CommRing K] {d : Nat} {A : FinAlgebra K d} :
    {m : Nat} → (f : Fin m → AlgElem A) → (i : Fin d) → (sumFin f).val i = sumFin fun r => (f r).val i
  | 0, _, i => by change (0 : AlgElem A).val i = 0; rw [AlgElem.zero_val, vecZero_apply]
  | _ + 1, f, i => by
      rw [sumFin_succ, sumFin_succ, AlgElem.add_val, vecAdd_apply, sumFin_algElem_val_lift (fun r => f r.succ) i]

private theorem truncPoly_mapRingMap_coeff {R S : Type*} [CommRing R] [CommRing S]
    (D : Nat) (φ : RingMap R S) (p : TruncPoly R D) (i : Fin (D + 1)) :
    ((TruncPoly.mapRingMap D φ).toFun p).coeff i = φ.toFun (p.coeff i) := by
  unfold TruncPoly.mapRingMap TruncPoly.map TruncPoly.ofFn TruncPoly.coeff; dsimp only
  exact vectorOfFn_apply _ i

private theorem map_newtonCoeff {R S : Type*} [CommRing R] [CommRing S] (ψ : RingMap R S)
    {n : Nat} (r : Fin n → R) :
    (s : Nat) → (hs : s ≤ n) → (idx : Nat) →
      ψ.toFun (newtonCoeff r s hs idx) = newtonCoeff (fun i => ψ.toFun (r i)) s hs idx
  | 0, _, 0 => ψ.map_one
  | 0, _, _ + 1 => ψ.map_zero
  | s + 1, hs, 0 => by unfold newtonCoeff; rw [ψ.map_mul, ψ.map_neg, map_newtonCoeff ψ r s (Nat.le_of_succ_le hs) 0]
  | s + 1, hs, idx + 1 => by
      unfold newtonCoeff
      rw [ψ.map_sub, ψ.map_mul, map_newtonCoeff ψ r s (Nat.le_of_succ_le hs) idx,
        map_newtonCoeff ψ r s (Nat.le_of_succ_le hs) (idx + 1)]

private theorem evalAscMatrix_congr {R : Type*} [CommRing R] {n : Nat}
    (ls : List R) (B1 B2 : Fin n → Fin n → R) (hB : ∀ r u, B1 r u = B2 r u) :
    ∀ r u : Fin n, evalAscMatrix ls B1 r u = evalAscMatrix ls B2 r u := by
  induction ls with
  | nil => intro _ _; rfl
  | cons a as ih =>
      intro r u; unfold evalAscMatrix ringMatAdd ringMatSmul ringMatMul
      congr 1; apply sumFin_congr; intro v; rw [hB r v, ih v u]

private theorem evalAscMatrix_map {R S : Type*} [CommRing R] [CommRing S] (ψ : RingMap R S)
    {n : Nat} (ls : List R) (M : Fin n → Fin n → R) :
    ∀ i j : Fin n, ψ.toFun (evalAscMatrix ls M i j) =
      evalAscMatrix (ls.map ψ.toFun) (fun r s => ψ.toFun (M r s)) i j := by
  have hMapSum : ∀ {m : Nat} (f : Fin m → R), ψ.toFun (sumFin f) = sumFin fun r => ψ.toFun (f r) := by
    intro m
    induction m with
    | zero => intro _; exact ψ.map_zero
    | succ m ihm => intro f; rw [sumFin_succ, sumFin_succ, ψ.map_add, ihm]
  induction ls with
  | nil => intro _ _; exact ψ.map_zero
  | cons a as ih =>
      intro i j; rw [List.map_cons]
      unfold evalAscMatrix ringMatAdd ringMatSmul ringMatId ringMatMul
      rw [ψ.map_add, ψ.map_mul, hMapSum]
      congr 1
      · by_cases hij : i = j
        · rw [ite_eq_left hij, ite_eq_left hij, ψ.map_one]
        · rw [ite_eq_right hij, ite_eq_right hij, ψ.map_zero]
      · apply sumFin_congr; intro t; rw [ψ.map_mul, ih t j]

private theorem evalAscRing_eq_sumFin {R : Type*} [CommRing R] :
    (m : Nat) → (w : Fin m → R) → (x : R) →
      evalAscRing (List.ofFn w) x = sumFin fun i : Fin m => w i * x ^ i.val
  | 0, _, _ => rfl
  | m + 1, w, x => by
      rw [ofFn_succ, sumFin_succ]
      change w 0 + x * evalAscRing (List.ofFn fun i : Fin m => w i.succ) x =
        w 0 * x ^ 0 + sumFin fun i : Fin m => w i.succ * x ^ (i.val + 1)
      rw [evalAscRing_eq_sumFin m (fun i => w i.succ) x, pow_zero, mul_one, ← sumFin_mul_left]
      congr 1; apply sumFin_congr; intro i; rw [pow_succ]; ring1

private theorem ringProdFin_zero_of_entry {R : Type*} [CommRing R] :
    {s : Nat} → (f : Fin s → R) → (idx : Fin s) → f idx = 0 → ringProdFin f = 0
  | 0, _, idx, _ => Fin.elim0 idx
  | _ + 1, f, ⟨0, _⟩, h0 => by change f 0 * ringProdFin (fun u => f u.succ) = 0; rw [show f 0 = 0 from h0, zero_mul]
  | _ + 1, f, ⟨iv + 1, hiv⟩, h0 => by
      change f 0 * ringProdFin (fun u => f u.succ) = 0
      rw [ringProdFin_zero_of_entry (fun u => f u.succ) ⟨iv, Nat.lt_of_succ_lt_succ hiv⟩ h0, mul_zero]

private theorem ringProdFin_reindex_mul {R : Type*} [CommRing R] :
    (d k : Nat) → (f : Fin d → Fin k → R) →
      ringProdFin (fun j : Fin d => ringProdFin fun i : Fin k => f j i) =
        ringProdFin (fun a : Fin (d * k) =>
          f ⟨a.val / k, by
              cases k with
              | zero => rw [Nat.mul_zero] at a; exact False.elim (Nat.not_lt_zero _ a.isLt)
              | succ k' =>
                  exact div_lt_of_lt_mul
                    (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm d (k' + 1)))⟩
            ⟨a.val % k, by
              cases k with
              | zero => rw [Nat.mul_zero] at a; exact False.elim (Nat.not_lt_zero _ a.isLt)
              | succ k' => exact Nat.mod_lt _ (Nat.zero_lt_succ k')⟩)
  | 0, k, _ => by
      have hGen : ∀ (a : Nat) (ha : a = 0) (g : Fin a → R), (1 : R) = ringProdFin g := by
        intro a ha; subst ha; intro _; rfl
      exact hGen (0 * k) (Nat.zero_mul k) _
  | d + 1, k, f => by
      have hSplit : ∀ (a b : Nat) (g : Fin (a + b) → R),
          ringProdFin g =
            ringProdFin (fun i : Fin a => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) *
            ringProdFin (fun j : Fin b => g ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
        intro a
        induction a with
        | zero =>
            intro b g; change ringProdFin g = 1 * ringProdFin (fun j : Fin b => g ⟨0 + j.val, _⟩)
            rw [one_mul]
            have hCast0 : ∀ (m : Nat) (hm : m = b) (h : Fin m → R),
                ringProdFin h = ringProdFin (fun j : Fin b => h ⟨j.val, hm.symm ▸ j.isLt⟩) := by
              intro m hm; subst hm; intro _; rfl
            rw [hCast0 (0 + b) (Nat.zero_add b) g]
            apply ringProdFin_congr; intro j; congr 1; exact Fin.ext (Nat.zero_add j.val).symm
        | succ a iha =>
            intro b g
            have hAdd : a + 1 + b = (a + b) + 1 := by omega0
            have hStep : ∀ (m : Nat) (hm : m = (a + b) + 1) (h : Fin m → R),
                ringProdFin h = h ⟨0, by omega0⟩ * ringProdFin (fun t : Fin (a + b) => h ⟨t.val + 1, by omega0⟩) := by
              intro m hm; subst hm; intro _; rfl
            rw [hStep (a + 1 + b) hAdd g, iha b (fun t => g ⟨t.val + 1, by omega0⟩), ← mul_assoc]
            change g ⟨0, _⟩ * ringProdFin (fun i : Fin a => g ⟨i.val + 1, _⟩) *
                ringProdFin (fun j : Fin b => g ⟨a + j.val + 1, _⟩) =
              g ⟨0, _⟩ * ringProdFin (fun i : Fin a => g ⟨i.val + 1, _⟩) *
                ringProdFin (fun j : Fin b => g ⟨a + 1 + j.val, _⟩)
            congr 1; apply ringProdFin_congr; intro j
            congr 1; exact Fin.ext (by change a + j.val + 1 = a + 1 + j.val; omega0)
      have hMulEq : (d + 1) * k = k + d * k := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm, Nat.add_comm]
      have hCast : ∀ (m : Nat) (hm : m = k + d * k) (g : Fin m → R),
          ringProdFin g = ringProdFin (fun t : Fin (k + d * k) => g ⟨t.val, by omega0⟩) := by
        intro m hm; subst hm; intro _; rfl
      rw [hCast ((d + 1) * k) hMulEq, hSplit k (d * k)]
      change ringProdFin (fun i : Fin k => f 0 i) *
          ringProdFin (fun j : Fin d => ringProdFin fun i : Fin k => f j.succ i) = _
      rw [ringProdFin_reindex_mul d k (fun j i => f j.succ i)]
      congr 1
      · apply ringProdFin_congr; intro i
        have hDiv0 : i.val / k = 0 := div_eq_of_lt i.isLt
        have hMod0 : i.val % k = i.val := by
          have h := mod_add_div i.val k
          rw [hDiv0, Nat.mul_zero, Nat.add_zero] at h; exact h
        exact congrArg₂ f (Fin.ext hDiv0.symm) (Fin.ext hMod0.symm)
      · apply ringProdFin_congr; intro a
        by_cases hk0 : k = 0
        · subst hk0; rw [Nat.mul_zero] at a; exact False.elim (Nat.not_lt_zero _ a.isLt)
        · have hkPos : 0 < k := by omega0
          have hDiv : (k + a.val) / k = a.val / k + 1 := by
            have h := mul_add_div hkPos 1 a.val
            rw [Nat.mul_one, Nat.add_comm 1] at h; exact h
          have hMod : (k + a.val) % k = a.val % k := by
            have h1 := mod_add_div (k + a.val) k
            have h2 := mod_add_div a.val k
            rw [hDiv, Nat.mul_add, Nat.mul_one] at h1; omega0
          exact congrArg₂ f (Fin.ext hDiv.symm) (Fin.ext hMod.symm)

/-! ## Section 1: Polynomial shift, derivatives, coprimality, and iterated universal split -/

/-- Substitute polynomial `h` into polynomial `g` (`g(h(X))`) via Horner fold. -/
@[expose] def substPoly {K : Type*} [ExplicitField K] [DecidableEq K]
    (g h : DensePolynomial K) : DensePolynomial K :=
  g.coeffs.foldl (fun acc c => acc * h + DensePolynomial.constant c) 0

/-- Linear shift `g(X - a)` of a dense polynomial `g` by `a`. -/
@[expose] def shiftPoly {K : Type*} [ExplicitField K] [DecidableEq K]
    (a : K) (g : DensePolynomial K) : DensePolynomial K :=
  substPoly g ⟨[1, -a]⟩

/-- Evaluation identity `(substPoly g h).eval x = g.eval (h.eval x)`. -/
theorem eval_substPoly {K : Type*} [ExplicitField K] [DecidableEq K]
    (g h : DensePolynomial K) (x : K) :
    (substPoly g h).eval x = g.eval (h.eval x) := by
  have hGo : ∀ (cs : List K) (acc : DensePolynomial K),
      (cs.foldl (fun a c => a * h + DensePolynomial.constant c) acc).eval x =
        cs.foldl (fun a c => a * h.eval x + c) (acc.eval x) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro acc
        change (rest.foldl (fun a b => a * h + DensePolynomial.constant b)
            (acc * h + DensePolynomial.constant c)).eval x = _
        rw [ih, DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_constant]; rfl
  unfold substPoly
  rw [hGo g.coeffs 0, DensePolynomial.eval_zero]; rfl

/-- Evaluation identity `(shiftPoly a g).eval x = g.eval (x - a)`. -/
theorem eval_shiftPoly {K : Type*} [ExplicitField K] [DecidableEq K]
    (a : K) (g : DensePolynomial K) (x : K) :
    (shiftPoly a g).eval x = g.eval (x - a) := by
  unfold shiftPoly; rw [eval_substPoly]; congr 1
  change (0 * x + 1) * x + -a = x - a; ring1

/-- Ring-homomorphic evaluation identity for `shiftPoly a g`. -/
theorem evalPolyRing_shiftPoly {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) (a : K) (g : DensePolynomial K) (x : W) :
    evalPolyRing φ (shiftPoly a g) x = evalPolyRing φ g (x - φ.toFun a) := by
  have hGo : ∀ (cs : List K) (acc : DensePolynomial K),
      evalPolyRing φ (cs.foldl (fun u c => u * ⟨[1, -a]⟩ + DensePolynomial.constant c) acc) x =
        cs.foldl (fun u c => u * (x - φ.toFun a) + φ.toFun c) (evalPolyRing φ acc x) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro acc
        change evalPolyRing φ
            (rest.foldl (fun u b => u * ⟨[1, -a]⟩ + DensePolynomial.constant b)
              (acc * ⟨[1, -a]⟩ + DensePolynomial.constant c)) x = _
        rw [ih, evalPolyRing_add hK, evalPolyRing_mul hK, evalPolyRing_constant]
        have hLin : evalPolyRing φ (⟨[1, -a]⟩ : DensePolynomial K) x = x - φ.toFun a := by
          unfold evalPolyRing
          rw [List.map_cons, List.map_cons, List.map_nil, evalRingCoeffs_cons, evalRingCoeffs_cons,
            φ.map_one, φ.map_neg]
          change 1 * x ^ 1 + (-φ.toFun a * x ^ 0 + 0) = x - φ.toFun a
          rw [pow_one, pow_zero]; ring1
        rw [hLin]; rfl
  unfold shiftPoly substPoly
  rw [hGo g.coeffs 0, evalPolyRing_zero]
  unfold evalPolyRing evalRingCoeffs
  have hMapFold : ∀ (cs : List K) (acc : W),
      cs.foldl (fun u c => u * (x - φ.toFun a) + φ.toFun c) acc =
        (cs.map φ.toFun).foldl (fun u c => u * (x - φ.toFun a) + c) acc := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih => intro acc; rw [List.map_cons]; exact ih _
  exact hMapFold g.coeffs 0

/-- `shiftPoly a g` preserves nonzeroness, degree, and monicity. -/
theorem shiftPoly_monic_degree {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (a : K) (g : DensePolynomial K)
    (hgNz : g.isZero = false) (hgMon : g.leadingCoeff = 1) :
    (shiftPoly a g).isZero = false ∧
    (shiftPoly a g).natDegree = g.natDegree ∧
    (shiftPoly a g).leadingCoeff = 1 := by
  let k := g.natDegree
  let D := k + 1
  let ψ := TruncPoly.constMap K D
  have hEv : evalPolyRing ψ (shiftPoly a g) TruncPoly.varY =
      evalPolyRing ψ g (TruncPoly.varY - TruncPoly.const a) :=
    evalPolyRing_shiftPoly hK ψ a g TruncPoly.varY
  have hLinPow : ∀ (t : Nat) (ht : t ≤ D),
      (((TruncPoly.varY (D := D) : TruncPoly K D) - TruncPoly.const a) ^ t).HasDegLe t ∧
      (((TruncPoly.varY (D := D) : TruncPoly K D) - TruncPoly.const a) ^ t).coeff
        ⟨t, Nat.lt_succ_of_le ht⟩ = 1 := by
    intro t
    induction t with
    | zero =>
        intro _; rw [pow_zero]
        exact ⟨fun i hi => by
            change (1 : TruncPoly K D).coeff i = 0
            rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
          by
            change (1 : TruncPoly K D).coeff ⟨0, _⟩ = 1
            rw [TruncPoly.coeff_one, ite_eq_left rfl]⟩
    | succ t iht =>
        intro ht
        have hRec := iht (Nat.le_of_succ_le ht)
        have h1Lt : 1 < D + 1 := by change 1 < k + 1 + 1; omega0
        have hBaseDeg : ((TruncPoly.varY (D := D) : TruncPoly K D) - TruncPoly.const a).HasDegLe 1 := by
          intro i hi
          change (TruncPoly.varY + -TruncPoly.const a).coeff i = 0
          rw [TruncPoly.coeff_add, TruncPoly.coeff_neg, TruncPoly.coeff_varY, TruncPoly.coeff_const,
            ite_eq_right (by omega0), ite_eq_right (by omega0)]; ring1
        have hBaseTop : ((TruncPoly.varY (D := D) : TruncPoly K D) - TruncPoly.const a).coeff ⟨1, h1Lt⟩ = 1 := by
          change (TruncPoly.varY + -TruncPoly.const a).coeff ⟨1, h1Lt⟩ = 1
          rw [TruncPoly.coeff_add, TruncPoly.coeff_neg, TruncPoly.coeff_varY, TruncPoly.coeff_const,
            ite_eq_left rfl, ite_eq_right (fun h : (1 : Nat) = 0 => Nat.noConfusion h)]; ring1
        rw [pow_succ]
        refine ⟨TruncPoly.hasDegLe_mul hRec.1 hBaseDeg, ?_⟩
        rw [TruncPoly.coeff_mul_top hRec.1 hBaseDeg ht, hRec.2, hBaseTop, one_mul]
  have hShiftTop : (evalPolyRing ψ (shiftPoly a g) TruncPoly.varY).HasDegLe k ∧
      (evalPolyRing ψ (shiftPoly a g) TruncPoly.varY).coeff ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩ = 1 := by
    rw [hEv, evalPolyRing_of_monicLowerCoeffs hK ψ hgNz hgMon]
    have hLead := hLinPow k (Nat.le_succ k)
    have hTail : (sumFin fun i : Fin k => ψ.toFun (monicLowerCoeffs g k i) *
        (TruncPoly.varY - TruncPoly.const a) ^ i.val).HasDegLe (k - 1) := by
      apply truncPoly_sumFin_hasDegLe; intro i u hu
      have hC : (ψ.toFun (monicLowerCoeffs g k i)).HasDegLe 0 := fun r hr => by
        change (TruncPoly.const (monicLowerCoeffs g k i)).coeff r = 0
        rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
      have hM := TruncPoly.hasDegLe_mul hC (hLinPow i.val (by omega0)).1
      rw [Nat.zero_add] at hM; exact hM u (by omega0)
    constructor
    · intro u hu; rw [TruncPoly.coeff_add, hLead.1 u hu, hTail u (by omega0), add_zero]
    · rw [TruncPoly.coeff_add, hLead.2]
      by_cases hk0 : k = 0
      · have hZ : (sumFin fun i : Fin k => ψ.toFun (monicLowerCoeffs g k i) *
            (TruncPoly.varY - TruncPoly.const a) ^ i.val) = 0 := by
          have hGen : ∀ (m : Nat) (hm : m = 0) (f : Fin m → TruncPoly K D), sumFin f = 0 := by
            intro m hm; subst hm; intro _; rfl
          exact hGen k hk0 _
        rw [hZ, TruncPoly.coeff_zero, add_zero]
      · rw [hTail ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩ (by change k - 1 < k; omega0), add_zero]
  have hDegLe : (shiftPoly a g).degreeCount ≤ k + 1 := by
    have hEqN : (shiftPoly a g).normalize = (shiftPoly a g.normalize).normalize :=
      charZero_normalize_eq_of_eval_eq hK fun t => by
        rw [eval_shiftPoly, eval_shiftPoly, DensePolynomial.eval_normalize]
    have hFoldLe : ∀ (cs : List K) (acc : DensePolynomial K) (b : Nat),
        acc.degreeCount ≤ b →
        (cs.foldl (fun u c => u * ⟨[1, -a]⟩ + DensePolynomial.constant c) acc).degreeCount ≤
          b + cs.length := by
      intro cs
      induction cs with
      | nil => intro _ _ h; exact h
      | cons c rest ih =>
          intro acc b hAcc
          change (rest.foldl (fun u x => u * ⟨[1, -a]⟩ + DensePolynomial.constant x)
              (acc * ⟨[1, -a]⟩ + DensePolynomial.constant c)).degreeCount ≤ b + (rest.length + 1)
          have hStep : (acc * ⟨[1, -a]⟩ + DensePolynomial.constant c).degreeCount ≤ b + 1 := by
            have hLin : (⟨[1, -a]⟩ : DensePolynomial K).degreeCount ≤ 2 :=
              DensePolynomial.degreeCount_le_coeffs_length _
            have hMul := DensePolynomial.degreeCount_mul_le acc ⟨[1, -a]⟩
            have hAdd := DensePolynomial.degreeCount_add_le_of_normalized
              (DensePolynomial.normalize_normalize (acc * ⟨[1, -a]⟩))
              (DensePolynomial.normalize_normalize (DensePolynomial.constant c))
            have hNormAdd : ((acc * ⟨[1, -a]⟩).normalize + (DensePolynomial.constant c).normalize).normalize =
                (acc * ⟨[1, -a]⟩ + DensePolynomial.constant c).normalize :=
              charZero_normalize_eq_of_eval_eq hK fun t => by
                rw [DensePolynomial.eval_add, DensePolynomial.eval_add,
                  DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
            change (acc * ⟨[1, -a]⟩ + DensePolynomial.constant c).normalize.coeffs.length ≤ b + 1
            rw [← hNormAdd]
            rw [DensePolynomial.degreeCount_normalize, DensePolynomial.degreeCount_normalize] at hAdd
            have hC1 := DensePolynomial.degreeCount_constant_le_one c
            have hMax : max (acc * ⟨[1, -a]⟩).degreeCount (DensePolynomial.constant c).degreeCount ≤ b + 1 := by
              change (if _ ≤ _ then _ else _) ≤ b + 1
              by_cases hC : (acc * ⟨[1, -a]⟩).degreeCount ≤ (DensePolynomial.constant c).degreeCount
              · rw [ite_eq_left hC]; omega0
              · rw [ite_eq_right hC]; omega0
            exact Nat.le_trans hAdd hMax
          have hR := ih _ (b + 1) hStep; omega0
    change (shiftPoly a g).normalize.coeffs.length ≤ k + 1
    rw [hEqN]
    have h0 := hFoldLe g.normalize.coeffs 0 0 (Nat.zero_le 0)
    have hLen : g.normalize.coeffs.length = k + 1 :=
      (DensePolynomial.natDegree_add_one_eq_degreeCount hgNz).symm
    change (shiftPoly a g.normalize).degreeCount ≤ k + 1
    unfold shiftPoly substPoly; omega0
  have hCoeffRead : ∀ (cs : List K) (idx : Nat) (hIdx : idx ≤ D),
      (evalAscRing (cs.map ψ.toFun) TruncPoly.varY).coeff ⟨idx, Nat.lt_succ_of_le hIdx⟩ = cs.getD idx 0 := by
    intro cs
    induction cs with
    | nil => intro _ _; exact TruncPoly.coeff_zero _
    | cons c rest ih =>
        intro idx hIdx; rw [List.map_cons]
        change (TruncPoly.const c + TruncPoly.varY * evalAscRing (rest.map ψ.toFun) TruncPoly.varY).coeff
          ⟨idx, Nat.lt_succ_of_le hIdx⟩ = (c :: rest).getD idx 0
        rw [TruncPoly.coeff_add, TruncPoly.coeff_const, TruncPoly.coeff_mul]
        cases idx with
        | zero =>
            rw [ite_eq_left rfl, sumFin_succ, TruncPoly.coeff_varY]
            have h0Ne : (⟨(0 : Fin 1).val, by omega0⟩ : Fin (D + 1)).val ≠ 1 := by change 0 ≠ 1; omega0
            rw [ite_eq_right h0Ne, zero_mul]; change c + (0 + 0) = c; ring1
        | succ idx' =>
            rw [ite_eq_right (Nat.succ_ne_zero idx'), zero_add]
            calc sumFin (fun r : Fin (idx' + 2) =>
                  (TruncPoly.varY (D := D) : TruncPoly K D).coeff ⟨r.val, by omega0⟩ *
                  (evalAscRing (rest.map ψ.toFun) TruncPoly.varY).coeff ⟨idx' + 1 - r.val, by omega0⟩)
                = sumFin (fun r : Fin (idx' + 2) =>
                    if r = ⟨1, by omega0⟩ then
                      (evalAscRing (rest.map ψ.toFun) TruncPoly.varY).coeff ⟨idx', by omega0⟩
                    else 0) := by
                  apply sumFin_congr; intro r; rw [TruncPoly.coeff_varY]
                  by_cases hr : r = ⟨1, by omega0⟩
                  · subst hr
                    have h1Eq : (⟨(⟨1, by omega0⟩ : Fin (idx' + 2)).val, by omega0⟩ : Fin (D + 1)).val = 1 := rfl
                    rw [ite_eq_left h1Eq, ite_eq_left rfl, one_mul]
                    exact congrArg _ (Fin.ext (by change idx' + 1 - 1 = idx'; omega0))
                  · rw [ite_eq_right hr, ite_eq_right (fun h => hr (Fin.ext h)), zero_mul]
              _ = (evalAscRing (rest.map ψ.toFun) TruncPoly.varY).coeff ⟨idx', by omega0⟩ :=
                  sumFin_ite_eq ⟨1, by omega0⟩ _
              _ = rest.getD idx' 0 := ih idx' (by omega0)
  have hGetK : (shiftPoly a g).normalize.coeffs.reverse.getD k 0 = 1 := by
    have hTop := hShiftTop.2
    rw [← evalPolyRing_normalize ψ (shiftPoly a g) TruncPoly.varY] at hTop
    unfold evalPolyRing at hTop; rw [evalRingCoeffs_eq_evalAscRing_reverse] at hTop
    have hMapRev : ((shiftPoly a g).normalize.coeffs.map ψ.toFun).reverse =
        (shiftPoly a g).normalize.coeffs.reverse.map ψ.toFun := by
      have hGen : ∀ ls : List K, (ls.map ψ.toFun).reverse = ls.reverse.map ψ.toFun := by
        intro ls
        induction ls with
        | nil => rfl
        | cons u us ihu =>
            rw [List.map_cons, list_reverse_cons_lift (ψ.toFun u) (us.map ψ.toFun),
              list_reverse_cons_lift u us, list_map_append_lift, ihu]; rfl
      exact hGen _
    rw [hMapRev, hCoeffRead _ k (Nat.le_succ k)] at hTop; exact hTop
  have hCountEq : (shiftPoly a g).degreeCount = k + 1 := by
    by_cases hLt : (shiftPoly a g).degreeCount ≤ k
    · exfalso
      have hLenRev : (shiftPoly a g).normalize.coeffs.reverse.length = (shiftPoly a g).degreeCount := by
        have hGen : ∀ ls : List K, ls.reverse.length = ls.length := by
          intro ls
          induction ls with
          | nil => rfl
          | cons u us ihu => rw [list_reverse_cons_lift, list_len_append_lift, ihu]; rfl
        exact hGen _
      have hOut : ∀ (ls : List K) (t : Nat), ls.length ≤ t → ls.getD t 0 = 0 := by
        intro ls
        induction ls with
        | nil => intro _ _; rfl
        | cons _ as ih =>
            intro t ht; cases t with
            | zero => exact False.elim (Nat.not_lt_zero _ ht)
            | succ t' => exact ih t' (Nat.le_of_succ_le_succ ht)
      rw [hOut _ k (by omega0)] at hGetK
      exact one_ne_zero_of_charZero hK hGetK.symm
    · omega0
  have hSNz : (shiftPoly a g).isZero = false := by
    cases hZ : (shiftPoly a g).isZero with
    | false => rfl
    | true => exfalso; have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ; omega0
  have hSDeg : (shiftPoly a g).natDegree = k := by
    have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hSNz; omega0
  have hSLc : (shiftPoly a g).leadingCoeff = 1 := by
    obtain ⟨rest, hShape, hRestLen⟩ := DensePolynomial.normalized_coeffs_shape hSNz
    have hRev : (shiftPoly a g).normalize.coeffs.reverse = rest.reverse ++ [(shiftPoly a g).leadingCoeff] := by
      rw [hShape]; exact list_reverse_cons_lift _ _
    have hGetLast : ∀ (xs : List K) (c : K), (xs ++ [c]).getD xs.length 0 = c := by
      intro xs c
      induction xs with
      | nil => rfl
      | cons _ ys ih => exact ih
    have hLenR : rest.reverse.length = k := by
      have hGen : ∀ ls : List K, ls.reverse.length = ls.length := by
        intro ls
        induction ls with
        | nil => rfl
        | cons u us ihu => rw [list_reverse_cons_lift, list_len_append_lift, ihu]; rfl
      rw [hGen, hRestLen, hSDeg]
    rw [hRev, ← hLenR, hGetLast] at hGetK; exact hGetK
  exact ⟨hSNz, hSDeg, hSLc⟩

/-- `shiftPoly a g` preserves `isZero` and `natDegree`. -/
theorem shiftPoly_isZero_natDegree {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (a : K) (g : DensePolynomial K) :
    (shiftPoly a g).isZero = g.isZero ∧ (shiftPoly a g).natDegree = g.natDegree := by
  cases hgZ : g.isZero with
  | true =>
      have hNorm0 : (shiftPoly a g).normalize = (0 : DensePolynomial K).normalize :=
        charZero_normalize_eq_of_eval_eq hK fun t => by
          rw [eval_shiftPoly, DensePolynomial.eval_eq_zero_of_isZero hgZ, DensePolynomial.eval_zero]
      have hSZ : (shiftPoly a g).isZero = true := by
        unfold DensePolynomial.isZero; rw [hNorm0, DensePolynomial.normalize_zero]; rfl
      have hSD : (shiftPoly a g).natDegree = 0 := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount
        rw [hNorm0, DensePolynomial.normalize_zero]; rfl
      have hGD : g.natDegree = 0 := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount
        rw [DensePolynomial.normalize_eq_zero_of_isZero hgZ]; rfl
      exact ⟨hSZ, hSD.trans hGD.symm⟩
  | false =>
      have hLcNz : g.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgZ
      have hM := shiftPoly_monic_degree hK a (makeMonic g) (makeMonic_isZero_false hgZ) (makeMonic_leadingCoeff hgZ)
      have hEqN : (shiftPoly a g).normalize =
          (DensePolynomial.scale g.leadingCoeff (shiftPoly a (makeMonic g))).normalize :=
        charZero_normalize_eq_of_eval_eq hK fun t => by
          rw [eval_shiftPoly, DensePolynomial.eval_scale, eval_shiftPoly, eval_makeMonic, ← mul_assoc,
            ExplicitField.mul_inv_cancel g.leadingCoeff hLcNz, one_mul]
      obtain ⟨rest, hShape, hRestLen⟩ := DensePolynomial.normalized_coeffs_shape hM.1
      have hScC := DensePolynomial.scale_coeffs_of_ne_zero hLcNz (shiftPoly a (makeMonic g))
      have hHeadNz : g.leadingCoeff * (shiftPoly a (makeMonic g)).leadingCoeff ≠ 0 := by
        rw [hM.2.2, mul_one]; exact hLcNz
      have hDrop : ((g.leadingCoeff * (shiftPoly a (makeMonic g)).leadingCoeff) ::
          rest.map (g.leadingCoeff * ·)).dropWhile (fun c => decide (c = 0)) =
          (g.leadingCoeff * (shiftPoly a (makeMonic g)).leadingCoeff) :: rest.map (g.leadingCoeff * ·) := by
        unfold List.dropWhile; rw [decide_eq_false hHeadNz]
      have hScNz : (DensePolynomial.scale g.leadingCoeff (shiftPoly a (makeMonic g))).isZero = false := by
        unfold DensePolynomial.isZero DensePolynomial.normalize
        rw [hScC, hShape, List.map_cons, hDrop]; rfl
      have hSNz : (shiftPoly a g).isZero = false := by
        unfold DensePolynomial.isZero; rw [hEqN]; exact hScNz
      have hScDeg : (DensePolynomial.scale g.leadingCoeff (shiftPoly a (makeMonic g))).natDegree =
          (shiftPoly a (makeMonic g)).natDegree := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
        rw [hScC, hShape, List.map_cons, hDrop]
        change (rest.map (g.leadingCoeff * ·)).length + 1 - 1 = (shiftPoly a (makeMonic g)).natDegree
        rw [length_map, hRestLen]; omega0
      have hSDeg : (shiftPoly a g).natDegree = g.natDegree := by
        have h1 : (shiftPoly a g).natDegree =
            (DensePolynomial.scale g.leadingCoeff (shiftPoly a (makeMonic g))).natDegree := by
          unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hEqN]
        rw [h1, hScDeg, hM.2.1, makeMonic_natDegree hgZ]
      exact ⟨hSNz, hSDeg⟩

private theorem derivative_eq_of_eval_eq {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K} (hEq : ∀ t : K, p.eval t = q.eval t) :
    derivative p = derivative q := by
  rw [← derivative_normalize p, ← derivative_normalize q, charZero_normalize_eq_of_eval_eq hK hEq]

private theorem eval_derivative_shift_const {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (c : K) :
    (k : Nat) → ∀ t : K,
      (derivative (DensePolynomial.shift k (DensePolynomial.constant c))).eval t =
        (k : K) * c * t ^ (k - 1)
  | 0, t => by
      have hEq : derivative (DensePolynomial.shift 0 (DensePolynomial.constant c)) =
          derivative (DensePolynomial.constant c) :=
        derivative_eq_of_eval_eq hK fun u => by rw [DensePolynomial.eval_shift, pow_zero, mul_one]
      rw [hEq, derivative_constant, DensePolynomial.eval_zero, Nat.cast_zero, zero_mul, zero_mul]
  | k + 1, t => by
      have hEq : derivative (DensePolynomial.shift (k + 1) (DensePolynomial.constant c)) =
          derivative (DensePolynomial.shift 1 (DensePolynomial.shift k (DensePolynomial.constant c))) :=
        derivative_eq_of_eval_eq hK fun u => by
          rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_shift,
            pow_one, mul_assoc, ← pow_succ]
      rw [hEq, eval_derivative_shift_one, eval_derivative_shift_const hK c k t,
        DensePolynomial.eval_shift, DensePolynomial.eval_constant]
      cases k with
      | zero =>
          change ((0 : Nat) : K) * c * t ^ (0 - 1) * t + c * t ^ 0 = ((1 : Nat) : K) * c * t ^ 0
          rw [Nat.cast_zero, Nat.cast_one, pow_zero]; ring1
      | succ k' =>
          have hC1 : ((k' + 1 : Nat) : K) = (k' : K) + 1 := Nat.cast_succ k'
          have hC2 : ((k' + 2 : Nat) : K) = (k' : K) + 1 + 1 := by rw [Nat.cast_succ, Nat.cast_succ]
          change ((k' + 1 : Nat) : K) * c * t ^ k' * t + c * t ^ (k' + 1) =
            ((k' + 2 : Nat) : K) * c * t ^ (k' + 1)
          rw [hC1, hC2, pow_succ]; ring1

private theorem eval_polyOfAscCoeffs_succ {K : Type*} [ExplicitField K] [DecidableEq K]
    {s : Nat} (w : Fin (s + 1) → K) (v : K) :
    (polyOfAscCoeffs w).eval v =
      (DensePolynomial.constant (w 0) +
        DensePolynomial.shift 1 (polyOfAscCoeffs fun i : Fin s => w i.succ)).eval v := by
  rw [eval_polyOfAscCoeffs, DensePolynomial.eval_add, DensePolynomial.eval_constant,
    DensePolynomial.eval_shift, eval_polyOfAscCoeffs, sumFin_succ]
  change w 0 * v ^ 0 + sumFin (fun i : Fin s => w i.succ * v ^ (i.val + 1)) =
    w 0 + sumFin (fun i : Fin s => w i.succ * v ^ i.val) * v ^ 1
  rw [pow_zero, mul_one, pow_one]
  congr 1; rw [← sumFin_mul_right]; apply sumFin_congr; intro i; rw [pow_succ]; ring1

private theorem evalPolyRing_shift1 {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) (q : DensePolynomial K) (x : W) :
    evalPolyRing φ (DensePolynomial.shift 1 q) x = evalPolyRing φ q x * x := by
  have hE1 : ∀ u : K, (DensePolynomial.shift 1 q).eval u = (q * ⟨[1, 0]⟩).eval u := fun u => by
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_mul, pow_one]
    change q.eval u * u = q.eval u * ((0 * u + 1) * u + 0); ring1
  rw [evalPolyRing_eval_congr hK φ x hE1, evalPolyRing_mul hK]
  congr 1; unfold evalPolyRing
  rw [List.map_cons, List.map_cons, List.map_nil, evalRingCoeffs_cons, evalRingCoeffs_cons,
    φ.map_one, φ.map_zero]
  change 1 * x ^ 1 + (0 * x ^ 0 + 0) = x
  rw [pow_one, pow_zero]; ring1

private theorem evalPolyRing_shift_const {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) (m : Nat) (c : K) (x : W) :
    evalPolyRing φ (DensePolynomial.shift m (DensePolynomial.constant c)) x = φ.toFun c * x ^ m := by
  have hE : ∀ u : K, (DensePolynomial.shift m (DensePolynomial.constant c)).eval u =
      (⟨c :: List.replicate m 0⟩ : DensePolynomial K).eval u := fun u => by
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant]
    change c * u ^ m = DensePolynomial.evalCoeffs u ([c] ++ List.replicate m 0)
    rw [DensePolynomial.evalCoeffs_append_replicate_zero]
    change c * u ^ m = (0 * u + c) * u ^ m; ring1
  rw [evalPolyRing_eval_congr hK φ x hE]; unfold evalPolyRing
  rw [List.map_cons, evalRingCoeffs_cons, length_map, list_len_replicate_lift]
  have hZ : ∀ s : Nat, evalRingCoeffs ((List.replicate s (0 : K)).map φ.toFun) x = 0 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ihs =>
        change evalRingCoeffs (φ.toFun 0 :: (List.replicate s (0 : K)).map φ.toFun) x = 0
        rw [evalRingCoeffs_cons, φ.map_zero, zero_mul, zero_add, ihs]
  rw [hZ m, add_zero]

private theorem evalPolyRing_polyOfAscCoeffs {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) :
    (s : Nat) → (w : Fin s → K) → (x : W) →
      evalPolyRing φ (polyOfAscCoeffs w) x = sumFin fun i : Fin s => φ.toFun (w i) * x ^ i.val
  | 0, _, _ => rfl
  | s + 1, w, x => by
      rw [evalPolyRing_eval_congr hK φ x (eval_polyOfAscCoeffs_succ w),
        evalPolyRing_add hK, evalPolyRing_constant, evalPolyRing_shift1 hK, sumFin_succ]
      change φ.toFun (w 0) + evalPolyRing φ (polyOfAscCoeffs fun i : Fin s => w i.succ) x * x =
        φ.toFun (w 0) * x ^ 0 + sumFin fun i : Fin s => φ.toFun (w i.succ) * x ^ (i.val + 1)
      rw [pow_zero, mul_one, evalPolyRing_polyOfAscCoeffs hK φ s (fun i => w i.succ) x, ← sumFin_mul_right]
      congr 1; apply sumFin_congr; intro i; rw [pow_succ]; ring1

/-- Pointwise derivative formula for a monic polynomial `p` of degree `k`. -/
theorem eval_derivative_monic {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p : DensePolynomial K} (hpNz : p.isZero = false) (hpMon : p.leadingCoeff = 1)
    (t : K) :
    (derivative p).eval t =
      (p.natDegree : K) * t ^ (p.natDegree - 1) +
        sumFin fun i : Fin p.natDegree => (i.val : K) * monicLowerCoeffs p p.natDegree i * t ^ (i.val - 1) := by
  let k := p.natDegree
  have hEv : ∀ u : K, p.eval u =
      (DensePolynomial.shift k (DensePolynomial.constant 1) +
        polyOfAscCoeffs (monicLowerCoeffs p k)).eval u := fun u => by
    rw [← evalPolyRing_id p u, evalPolyRing_of_monicLowerCoeffs hK (RingMap.id K) hpNz hpMon u,
      DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_mul,
      eval_polyOfAscCoeffs]; rfl
  rw [derivative_eq_of_eval_eq hK hEv, eval_derivative_add, eval_derivative_shift_const hK 1 k t, mul_one]
  congr 1
  have hAsc : ∀ (s : Nat) (w : Fin s → K) (u : K),
      (derivative (polyOfAscCoeffs w)).eval u = sumFin fun i : Fin s => (i.val : K) * w i * u ^ (i.val - 1) := by
    intro s
    induction s with
    | zero =>
        intro _ u; change (derivative (0 : DensePolynomial K)).eval u = 0
        rw [derivative_zero, DensePolynomial.eval_zero]
    | succ s ihs =>
        intro w u
        rw [derivative_eq_of_eval_eq hK (eval_polyOfAscCoeffs_succ w), eval_derivative_add, derivative_constant,
          DensePolynomial.eval_zero, zero_add, eval_derivative_shift_one, ihs, eval_polyOfAscCoeffs, sumFin_succ]
        have hZ0 : ((0 : Fin (s + 1)).val : K) * w 0 * u ^ ((0 : Fin (s + 1)).val - 1) = 0 := by
          change ((0 : Nat) : K) * w 0 * _ = 0; rw [Nat.cast_zero, zero_mul, zero_mul]
        rw [hZ0, zero_add, ← sumFin_mul_right, ← sumFin_add]
        apply sumFin_congr; intro i
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
            change ((0 : Nat) : K) * w ⟨1, _⟩ * u ^ (0 - 1) * u + w ⟨1, _⟩ * u ^ 0 =
              ((1 : Nat) : K) * w ⟨1, _⟩ * u ^ 0
            rw [Nat.cast_zero, Nat.cast_one, pow_zero]; ring1
        | succ iv' =>
            have hC1 : ((iv' + 1 : Nat) : K) = (iv' : K) + 1 := Nat.cast_succ iv'
            have hC2 : ((iv' + 2 : Nat) : K) = (iv' : K) + 1 + 1 := by rw [Nat.cast_succ, Nat.cast_succ]
            change ((iv' + 1 : Nat) : K) * w ⟨iv' + 2, _⟩ * u ^ iv' * u + w ⟨iv' + 2, _⟩ * u ^ (iv' + 1) =
              ((iv' + 2 : Nat) : K) * w ⟨iv' + 2, _⟩ * u ^ (iv' + 1)
            rw [hC1, hC2, pow_succ]; ring1
  exact hAsc k (monicLowerCoeffs p k) t

/-- Evaluating `derivative p` in any ring `W` where monic `p` splits with roots `r : Fin k → W`. -/
theorem evalPolyRing_derivative_of_splits {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) {p : DensePolynomial K}
    (hpNz : p.isZero = false) (hpMon : p.leadingCoeff = 1)
    (r : Fin p.natDegree → W)
    (hSplit : ∀ i : Fin p.natDegree,
      φ.toFun (monicLowerCoeffs p p.natDegree i) = newtonCoeff r p.natDegree (Nat.le_refl _) i.val)
    (x : W) :
    evalPolyRing φ (derivative p) x =
      (p.natDegree : W) * x ^ (p.natDegree - 1) +
        sumFin fun i : Fin p.natDegree =>
          (i.val : W) * newtonCoeff r p.natDegree (Nat.le_refl _) i.val * x ^ (i.val - 1) := by
  have hMapNat : ∀ m : Nat, φ.toFun (m : K) = (m : W) := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero, Nat.cast_zero]; exact φ.map_zero
    | succ m ih => rw [Nat.cast_succ, Nat.cast_succ, φ.map_add, ih, φ.map_one]
  let dp : DensePolynomial K :=
    DensePolynomial.shift (p.natDegree - 1) (DensePolynomial.constant (p.natDegree : K)) +
    polyOfAscCoeffs (fun i : Fin p.natDegree => if hlt : i.val + 1 < p.natDegree then
      ((i.val + 1 : Nat) : K) * monicLowerCoeffs p p.natDegree ⟨i.val + 1, hlt⟩ else 0)
  have hEvDp : ∀ t : K, (derivative p).eval t = dp.eval t := fun t => by
    rw [eval_derivative_monic hK hpNz hpMon t]
    dsimp only [dp]
    rw [DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant, eval_polyOfAscCoeffs]
    congr 1
    have hGen : ∀ (a : Nat) (w : Fin a → K),
        sumFin (fun i : Fin a => (i.val : K) * w i * t ^ (i.val - 1)) =
        sumFin (fun i : Fin a =>
          (if hlt : i.val + 1 < a then ((i.val + 1 : Nat) : K) * w ⟨i.val + 1, hlt⟩ else 0) * t ^ i.val) := by
      intro a w
      cases a with
      | zero => rfl
      | succ k' =>
          rw [sumFin_succ, sumFin_splitLast]
          have hZ0 : ((0 : Fin (k' + 1)).val : K) * w 0 * t ^ ((0 : Fin (k' + 1)).val - 1) = 0 := by
            change ((0 : Nat) : K) * _ * _ = 0; rw [Nat.cast_zero, zero_mul, zero_mul]
          have hLast0 : (if hlt : (⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)).val + 1 < k' + 1 then
              (((⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)).val + 1 : Nat) : K) * w ⟨_, hlt⟩ else 0) * t ^ k' = 0 := by
            rw [dite_eq_right (by change ¬ (k' + 1 < k' + 1); omega0), zero_mul]
          rw [hZ0, zero_add, hLast0, add_zero]
          apply sumFin_congr; intro i
          have hLt : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k' + 1)).val + 1 < k' + 1 := Nat.succ_lt_succ i.isLt
          rw [dite_eq_left hLt]; rfl
    exact hGen p.natDegree (monicLowerCoeffs p p.natDegree)
  rw [evalPolyRing_eval_congr hK φ x hEvDp]
  dsimp only [dp]
  rw [evalPolyRing_add hK, evalPolyRing_shift_const hK, hMapNat, evalPolyRing_polyOfAscCoeffs hK]
  congr 1
  have hGenW : ∀ (a : Nat) (w : Fin a → K) (r' : Fin a → W)
      (_hSp : ∀ i : Fin a, φ.toFun (w i) = newtonCoeff r' a (Nat.le_refl a) i.val),
      sumFin (fun i : Fin a => φ.toFun (if hlt : i.val + 1 < a then
          ((i.val + 1 : Nat) : K) * w ⟨i.val + 1, hlt⟩ else 0) * x ^ i.val) =
      sumFin (fun i : Fin a => (i.val : W) * newtonCoeff r' a (Nat.le_refl a) i.val * x ^ (i.val - 1)) := by
    intro a w r' hSp
    cases a with
    | zero => rfl
    | succ k' =>
        rw [sumFin_splitLast, sumFin_succ]
        have hZ0 : ((0 : Fin (k' + 1)).val : W) * newtonCoeff r' (k' + 1) (Nat.le_refl _) (0 : Fin (k' + 1)).val *
            x ^ ((0 : Fin (k' + 1)).val - 1) = 0 := by
          change ((0 : Nat) : W) * _ * _ = 0; rw [Nat.cast_zero, zero_mul, zero_mul]
        have hLast0 : φ.toFun (if hlt : (⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)).val + 1 < k' + 1 then
            (((⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)).val + 1 : Nat) : K) * w ⟨_, hlt⟩ else 0) * x ^ k' = 0 := by
          rw [dite_eq_right (by change ¬ (k' + 1 < k' + 1); omega0), φ.map_zero, zero_mul]
        rw [hLast0, add_zero, hZ0, zero_add]
        apply sumFin_congr; intro i
        have hLt : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k' + 1)).val + 1 < k' + 1 := Nat.succ_lt_succ i.isLt
        rw [dite_eq_left hLt, φ.map_mul, hMapNat, hSp ⟨i.val + 1, hLt⟩]; rfl
  exact hGenW p.natDegree (monicLowerCoeffs p p.natDegree) r hSplit

/-- If monic `p` satisfies `deg(gcd(p, p')) = 0` and splits in `W` via `φ` with roots `r`,
then every pair of distinct roots has unit difference `r a - r b` in `W`. -/
theorem root_diff_unit_of_coprime_deriv {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) {p : DensePolynomial K}
    (hpNz : p.isZero = false) (hpMon : p.leadingCoeff = 1)
    (hCop : (gcd p (derivative p)).natDegree = 0)
    (r : Fin p.natDegree → W)
    (hSplit : ∀ i : Fin p.natDegree,
      φ.toFun (monicLowerCoeffs p p.natDegree i) = newtonCoeff r p.natDegree (Nat.le_refl _) i.val)
    {a b : Fin p.natDegree} (hab : a ≠ b) :
    ∃ inv : W, inv * (r a - r b) = 1 := by
  let g := gcd p (derivative p)
  have hgNz : g.isZero = false := gcd_isZero_false (Or.inl hpNz)
  let c := g.leadingCoeff
  have hcNz : c ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgNz
  have hgConst : ∀ t : K, g.eval t = c := fun t => by
    obtain ⟨rest, hShape, hRestLen⟩ := DensePolynomial.normalized_coeffs_shape hgNz
    have hNil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => rw [hCop] at hRestLen; cases hRestLen
    rw [← DensePolynomial.eval_normalize g t]
    change DensePolynomial.evalCoeffs t g.normalize.coeffs = c
    rw [hShape, hNil]; change (0 * t + c) = c; ring1
  have hBez : ∀ t : K, (DensePolynomial.constant c).eval t =
      (leftCoefficient p (derivative p) * p + rightCoefficient p (derivative p) * derivative p).eval t := fun t => by
    rw [DensePolynomial.eval_constant, ← hgConst t, DensePolynomial.eval_add, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul]
    exact gcd_eval_identity p (derivative p) t
  have hRoot : evalPolyRing φ p (r a) = 0 := by
    rw [evalPolyRing_of_monicLowerCoeffs hK φ hpNz hpMon (r a)]
    have hEq := sumFin_splitLast (fun i : Fin (p.natDegree + 1) =>
      newtonCoeff r p.natDegree (Nat.le_refl _) i.val * r a ^ i.val)
    rw [newtonCoeff_diag, one_mul] at hEq
    have hSum : sumFin (fun i : Fin p.natDegree => φ.toFun (monicLowerCoeffs p p.natDegree i) * r a ^ i.val) =
        sumFin (fun i : Fin p.natDegree => newtonCoeff r p.natDegree (Nat.le_refl _) i.val * r a ^ i.val) :=
      sumFin_congr fun i => congrArg (· * _) (hSplit i)
    rw [hSum, add_comm, ← hEq, eval_newtonCoeff]
    apply ringProdFin_zero_of_entry _ a; ring1
  have hBezAt := evalPolyRing_eval_congr hK φ (r a) hBez
  rw [evalPolyRing_constant, evalPolyRing_add hK, evalPolyRing_mul hK, evalPolyRing_mul hK,
    hRoot, mul_zero, zero_add] at hBezAt
  have hDerivInv : (φ.toFun c⁻¹ * evalPolyRing φ (rightCoefficient p (derivative p)) (r a)) *
      (ringProdFin fun k : Fin p.natDegree => if k = a then 1 else r a - r k) = 1 := by
    rw [← eval_deriv_newtonCoeff_at_root r a, ← evalPolyRing_derivative_of_splits hK φ hpNz hpMon r hSplit (r a),
      mul_assoc, ← hBezAt, ← φ.map_mul, mul_comm c⁻¹ c, ExplicitField.mul_inv_cancel c hcNz, φ.map_one]
  exact root_diff_unit_of_deriv_unit r hab _ hDerivInv

/-- An irreducible polynomial over a `CharZeroField K` is coprime to its derivative. -/
theorem gcd_makeMonic_derivative_deg_zero_of_irred {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {m : DensePolynomial K} (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    (gcd (makeMonic m) (derivative (makeMonic m))).natDegree = 0 := by
  let mM := makeMonic m
  have hMMNz : mM.isZero = false := makeMonic_isZero_false hNz
  have hMMDeg : mM.natDegree = m.natDegree := makeMonic_natDegree hNz
  have hMMLc : mM.leadingCoeff = 1 := makeMonic_leadingCoeff hNz
  have hDmNz : (derivative mM).isZero = false := by
    cases hZ : (derivative mM).isZero with
    | false => rfl
    | true =>
        exfalso
        let D := mM.natDegree
        let ψ := TruncPoly.constMap K D
        have hEv0 := evalPolyRing_eval_congr hK ψ TruncPoly.varY
          (fun t => (DensePolynomial.eval_eq_zero_of_isZero hZ t).trans (DensePolynomial.eval_zero t).symm)
        rw [evalPolyRing_zero] at hEv0
        have hDp : ∀ t : K, (derivative mM).eval t =
            (DensePolynomial.shift (D - 1) (DensePolynomial.constant (D : K)) +
              polyOfAscCoeffs (fun i : Fin (D - 1) =>
                ((i.val + 1 : Nat) : K) * monicLowerCoeffs mM D ⟨i.val + 1, by omega0⟩)).eval t := fun t => by
          rw [eval_derivative_monic hK hMMNz hMMLc t, DensePolynomial.eval_add, DensePolynomial.eval_shift,
            DensePolynomial.eval_constant, eval_polyOfAscCoeffs]
          congr 1
          have hGen : ∀ (a s : Nat) (ha : a = s + 1) (w : Fin a → K),
              sumFin (fun i : Fin a => (i.val : K) * w i * t ^ (i.val - 1)) =
              sumFin (fun i : Fin s => ((i.val + 1 : Nat) : K) * w ⟨i.val + 1, by omega0⟩ * t ^ i.val) := by
            intro a s ha; subst ha; intro w; rw [sumFin_succ]
            have hZ0 : ((0 : Fin (s + 1)).val : K) * w 0 * t ^ ((0 : Fin (s + 1)).val - 1) = 0 := by
              change ((0 : Nat) : K) * _ * _ = 0; rw [Nat.cast_zero, zero_mul, zero_mul]
            rw [hZ0, zero_add]; rfl
          exact hGen D (D - 1) (by omega0) (monicLowerCoeffs mM D)
        have hCoeffTop : (evalPolyRing ψ (derivative mM) TruncPoly.varY).coeff ⟨D - 1, by omega0⟩ = (D : K) := by
          rw [evalPolyRing_eval_congr hK ψ TruncPoly.varY hDp, evalPolyRing_add hK, TruncPoly.coeff_add,
            evalPolyRing_shift_const hK, evalPolyRing_polyOfAscCoeffs hK]
          have hTail0 : (sumFin fun i : Fin (D - 1) =>
              ψ.toFun (((i.val + 1 : Nat) : K) * monicLowerCoeffs mM D ⟨i.val + 1, by omega0⟩) *
                (TruncPoly.varY (D := D) : TruncPoly K D) ^ i.val).coeff ⟨D - 1, by omega0⟩ = 0 := by
            rw [truncPoly_coeff_sumFin]
            apply sumFin_zero_lift; intro i
            have hC : (ψ.toFun (((i.val + 1 : Nat) : K) * monicLowerCoeffs mM D ⟨i.val + 1, by omega0⟩)).HasDegLe 0 :=
              fun u hu => by
                change (TruncPoly.const _).coeff u = 0; rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
            have hV : ((TruncPoly.varY (D := D) : TruncPoly K D) ^ i.val).HasDegLe i.val := by
              rw [truncPoly_varPow i.val (by omega0)]
              exact fun u hu => by rw [TruncPoly.coeff_ofFn, ite_eq_right (by omega0)]
            exact TruncPoly.hasDegLe_mul hC hV ⟨D - 1, by omega0⟩ (by change 0 + i.val < D - 1; omega0)
          rw [hTail0, add_zero, truncPoly_varPow (D - 1) (by omega0)]
          have hC : (ψ.toFun (D : K)).HasDegLe 0 := fun u hu => by
            change (TruncPoly.const (D : K)).coeff u = 0; rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
          have hV : (TruncPoly.ofFn fun i : Fin (D + 1) => if i.val = D - 1 then (1 : K) else 0).HasDegLe (D - 1) :=
            fun u hu => by rw [TruncPoly.coeff_ofFn, ite_eq_right (by omega0)]
          have hIdx : (⟨D - 1, by omega0⟩ : Fin (D + 1)) = ⟨0 + (D - 1), by omega0⟩ :=
            Fin.ext (Nat.zero_add (D - 1)).symm
          rw [hIdx, TruncPoly.coeff_mul_top hC hV (by omega0)]
          change (TruncPoly.const (D : K)).coeff ⟨0, _⟩ * _ = (D : K)
          rw [TruncPoly.coeff_const, ite_eq_left rfl, TruncPoly.coeff_ofFn, ite_eq_left rfl, mul_one]
        rw [hEv0, TruncPoly.coeff_zero] at hCoeffTop
        exact hK D (by omega0) hCoeffTop.symm
  let g := gcd mM (derivative mM)
  let q := leftFactor mM (derivative mM)
  have hgNz : g.isZero = false := gcd_isZero_false (Or.inl hMMNz)
  have hqNz : q.isZero = false := by
    cases hZ : q.isZero with
    | false => rfl
    | true =>
        exfalso
        have hM0 : ∀ t : K, mM.eval t = (0 : DensePolynomial K).eval t := fun t => by
          rw [leftFactor_eval_identity mM (derivative mM) t, DensePolynomial.eval_eq_zero_of_isZero hZ,
            mul_zero, DensePolynomial.eval_zero]
        have hNorm := charZero_normalize_eq_of_eval_eq hK hM0
        have hZM : mM.isZero = true := by
          unfold DensePolynomial.isZero; rw [hNorm, DensePolynomial.normalize_zero]; rfl
        rw [hMMNz] at hZM; exact Bool.noConfusion hZM
  have hEvM : ∀ t : K, m.eval t = g.eval t * (DensePolynomial.scale m.leadingCoeff q).eval t := fun t => by
    rw [DensePolynomial.eval_scale, ← mul_assoc, mul_comm (g.eval t) m.leadingCoeff, mul_assoc,
      ← leftFactor_eval_identity mM (derivative mM) t, eval_makeMonic, ← mul_assoc,
      ExplicitField.mul_inv_cancel m.leadingCoeff (DensePolynomial.leadingCoeff_ne_zero hNz), one_mul]
  have hScNz : (DensePolynomial.scale m.leadingCoeff q).isZero = false := by
    have hLcNz := DensePolynomial.leadingCoeff_ne_zero hNz
    obtain ⟨rest, hShape, _⟩ := DensePolynomial.normalized_coeffs_shape hqNz
    have hScC := DensePolynomial.scale_coeffs_of_ne_zero hLcNz q
    have hHeadNz : m.leadingCoeff * q.leadingCoeff ≠ 0 := fun h0 => by
      have h1 : q.leadingCoeff = 0 := by
        calc q.leadingCoeff = m.leadingCoeff⁻¹ * (m.leadingCoeff * q.leadingCoeff) := by
              rw [← mul_assoc, mul_comm _ m.leadingCoeff, ExplicitField.mul_inv_cancel _ hLcNz, one_mul]
          _ = 0 := by rw [h0, mul_zero]
      exact DensePolynomial.leadingCoeff_ne_zero hqNz h1
    have hDrop : ((m.leadingCoeff * q.leadingCoeff) :: rest.map (m.leadingCoeff * ·)).dropWhile
        (fun c => decide (c = 0)) = (m.leadingCoeff * q.leadingCoeff) :: rest.map (m.leadingCoeff * ·) := by
      unfold List.dropWhile; rw [decide_eq_false hHeadNz]
    unfold DensePolynomial.isZero DensePolynomial.normalize
    rw [hScC, hShape, List.map_cons, hDrop]; rfl
  rcases hIrred g (DensePolynomial.scale m.leadingCoeff q) hgNz hScNz hEvM with hG0 | hQ0
  · exact hG0
  · exfalso
    have hGLt : g.natDegree < mM.natDegree :=
      Nat.lt_of_le_of_lt ((Purelib.Polynomial.Dense.GCD.extendedGCD mM (derivative mM)).degreeLeRight hDmNz)
        (derivative_natDegree_lt hMMNz (by omega0))
    have hDegEq : m.natDegree = g.natDegree + (DensePolynomial.scale m.leadingCoeff q).natDegree := by
      have hNorm := charZero_normalize_eq_of_eval_eq hK fun t =>
        (hEvM t).trans (DensePolynomial.eval_mul g (DensePolynomial.scale m.leadingCoeff q) t).symm
      have h1 : m.natDegree = (g * DensePolynomial.scale m.leadingCoeff q).natDegree := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]
      rw [h1, charZero_natDegree_mul hgNz hScNz]
    omega0

/-- A square matrix over an explicit field with a nonzero right-kernel vector has determinant `0`. -/
theorem ringDet_eq_zero_of_kernel_vec {K : Type*} [ExplicitField K] [DecidableEq K]
    {n : Nat} (M : Fin n → Fin n → K) (v : Fin n → K) (j0 : Fin n) (hv0 : v j0 ≠ 0)
    (hKer : ∀ i : Fin n, sumFin (fun j : Fin n => M i j * v j) = 0) :
    ringDet M = 0 := by
  have hZeroCol : ∀ {s : Nat} (A : Fin s → Fin s → K) (col : Fin s),
      (∀ i, A i col = 0) → ringDet A = 0 := by
    intro s
    induction s with
    | zero => intro _ col _; exact Fin.elim0 col
    | succ s ihs =>
        intro A col hCol
        rcases col with ⟨cv, hcv⟩
        cases cv with
        | zero =>
            change sumFin (fun row : Fin (s + 1) =>
              (-1 : K) ^ row.val * A row 0 * ringDet (ringFirstColMinor A row)) = 0
            apply sumFin_zero_lift; intro row
            have hZ : A row 0 = 0 := hCol row
            rw [hZ, mul_zero, zero_mul]
        | succ cv' =>
            change sumFin (fun row : Fin (s + 1) =>
              (-1 : K) ^ row.val * A row 0 * ringDet (ringFirstColMinor A row)) = 0
            apply sumFin_zero_lift; intro row
            rw [ihs (ringFirstColMinor A row) ⟨cv', Nat.lt_of_succ_lt_succ hcv⟩ (fun i => hCol (skipIndex row i)),
              mul_zero]
  have hStep : ∀ (k : Nat) (hk : k ≤ n),
      ∃ A : Fin n → Fin n → K, ringDet A = ringDet M ∧
        (∀ i j, j ≠ j0 → A i j = M i j) ∧
        (∀ i, A i j0 = M i j0 + sumFin fun r : Fin k =>
          if (⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ : Fin n) = j0 then 0
          else (v j0)⁻¹ * v ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ * M i ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨M, rfl, fun _ _ _ => rfl, fun i => (add_zero (M i j0)).symm⟩
    | succ k ihk =>
        intro hk
        obtain ⟨A, hDetA, hOtherA, hColA⟩ := ihk (Nat.le_of_succ_le hk)
        let jk : Fin n := ⟨k, hk⟩
        by_cases hEq : jk = j0
        · refine ⟨A, hDetA, hOtherA, fun i => ?_⟩
          rw [sumFin_splitLast, ite_eq_left hEq, add_zero]; exact hColA i
        · let c := (v j0)⁻¹ * v jk
          let B := ringMatMul A (ringShear jk j0 c)
          refine ⟨B, (ringDet_mul_shear A hEq c).trans hDetA, ?_, ?_⟩
          · intro i j hj
            unfold B ringMatMul ringShear
            calc sumFin (fun t : Fin n => A i t * ((if t = j then (1 : K) else 0) +
                  (if t = jk ∧ j = j0 then c else 0)))
                = sumFin (fun t : Fin n => if t = j then A i j else 0) := by
                  apply sumFin_congr; intro t
                  rw [ite_eq_right (fun h : t = jk ∧ j = j0 => hj h.2), add_zero]
                  by_cases ht : t = j
                  · rw [ht, ite_eq_left rfl, ite_eq_left rfl, mul_one]
                  · rw [ite_eq_right ht, ite_eq_right ht, mul_zero]
              _ = A i j := sumFin_ite_eq j _
              _ = M i j := hOtherA i j hj
          · intro i
            have hB0 : B i j0 = A i j0 + c * A i jk := by
              unfold B ringMatMul ringShear
              calc sumFin (fun t : Fin n => A i t * ((if t = j0 then (1 : K) else 0) +
                    (if t = jk ∧ j0 = j0 then c else 0)))
                  = sumFin (fun t : Fin n => if t = j0 then A i j0 else 0) +
                    sumFin (fun t : Fin n => if t = jk then c * A i jk else 0) := by
                    rw [← sumFin_add]; apply sumFin_congr; intro t
                    by_cases ht1 : t = j0
                    · rw [ht1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun h : j0 = jk => hEq h.symm),
                        ite_eq_right (fun h : j0 = jk ∧ j0 = j0 => hEq h.1.symm)]; ring1
                    · rw [ite_eq_right ht1, ite_eq_right ht1]
                      by_cases ht2 : t = jk
                      · rw [ht2, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]; ring1
                      · rw [ite_eq_right ht2, ite_eq_right (fun h : t = jk ∧ j0 = j0 => ht2 h.1)]; ring1
                _ = A i j0 + c * A i jk := by rw [sumFin_ite_eq j0, sumFin_ite_eq jk]
            rw [hB0, hColA i, hOtherA i jk hEq, sumFin_splitLast, ite_eq_right hEq]
            dsimp only [c, jk]; ring1
  obtain ⟨A, hDetA, _, hColA⟩ := hStep n (Nat.le_refl n)
  rw [← hDetA]
  apply hZeroCol A j0; intro i
  rw [hColA i]
  have hFull : M i j0 + sumFin (fun r : Fin n => if r = j0 then 0 else (v j0)⁻¹ * v r * M i r) =
      (v j0)⁻¹ * sumFin (fun r : Fin n => M i r * v r) := by
    rw [← sumFin_mul_left]
    have hSplit : sumFin (fun r : Fin n => (v j0)⁻¹ * (M i r * v r)) =
        sumFin (fun r : Fin n => if r = j0 then M i j0 else 0) +
        sumFin (fun r : Fin n => if r = j0 then 0 else (v j0)⁻¹ * v r * M i r) := by
      rw [← sumFin_add]; apply sumFin_congr; intro r
      by_cases hr : r = j0
      · rw [hr, ite_eq_left rfl, ite_eq_left rfl, add_zero]
        calc (v j0)⁻¹ * (M i j0 * v j0) = M i j0 * (v j0 * (v j0)⁻¹) := by ring1
          _ = M i j0 * 1 := by rw [ExplicitField.mul_inv_cancel (v j0) hv0]
          _ = M i j0 := mul_one _
      · rw [ite_eq_right hr, ite_eq_right hr, zero_add]; ring1
    rw [hSplit, sumFin_ite_eq j0]
  rw [hFull, hKer i, mul_zero]

set_option genInjectivity false in
/-- Simultaneous universal splitting ring for `m` (of degree `d`) and all `d` conjugates of monic `g`
(of degree `k`) over `E = monogenicFieldExt hK m`. -/
structure IteratedSplitWitness {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra)) where
  /-- Carrier commutative ring `W`. -/
  Carrier : Type u
  /-- Commutative ring structure on `W`. -/
  commRing : CommRing Carrier
  /-- Non-triviality `1 ≠ 0` in `W`. -/
  one_ne_zero : (1 : Carrier) ≠ 0
  /-- Base ring homomorphism `φ : K → W`. -/
  ringMap : RingMap K Carrier
  /-- Roots `α_0, ..., α_{d-1} ∈ W` of `makeMonic m`. -/
  alpha : Fin m.natDegree → Carrier
  /-- Splitting identity for `makeMonic m`. -/
  alpha_splits : ∀ i : Fin m.natDegree,
    ringMap.toFun (monicLowerCoeffs (makeMonic m) m.natDegree i) =
      newtonCoeff alpha m.natDegree (Nat.le_refl _) i.val
  /-- Root equations `m(α_j) = 0` in `W`. -/
  alpha_roots : ∀ j : Fin m.natDegree, evalPolyRing ringMap m (alpha j) = 0
  /-- Roots `β_{j,i} ∈ W` of each conjugate `σ_j(g)`. -/
  beta : Fin m.natDegree → Fin g.natDegree → Carrier
  /-- Splitting identity for each conjugate `σ_j(g)`. -/
  beta_splits : ∀ (j : Fin m.natDegree) (i : Fin g.natDegree),
    (monogenicRingMap hK m hNz hDeg hIrred ringMap (alpha j) (alpha_roots j)).toFun
        (monicLowerCoeffs g g.natDegree i) =
      newtonCoeff (beta j) g.natDegree (Nat.le_refl _) i.val

set_option genInjectivity false in
private structure IteratedSplitPartial {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (t : Nat) where
  Carrier : Type u
  commRing : CommRing Carrier
  one_ne_zero : (1 : Carrier) ≠ 0
  ringMap : RingMap K Carrier
  alpha : Fin m.natDegree → Carrier
  alpha_splits : ∀ i : Fin m.natDegree,
    ringMap.toFun (monicLowerCoeffs (makeMonic m) m.natDegree i) =
      newtonCoeff alpha m.natDegree (Nat.le_refl _) i.val
  alpha_roots : ∀ j : Fin m.natDegree, evalPolyRing ringMap m (alpha j) = 0
  beta : (j : Fin m.natDegree) → j.val < t → Fin g.natDegree → Carrier
  beta_splits : ∀ (j : Fin m.natDegree) (hj : j.val < t) (i : Fin g.natDegree),
    (monogenicRingMap hK m hNz hDeg hIrred ringMap (alpha j) (alpha_roots j)).toFun
        (monicLowerCoeffs g g.natDegree i) =
      newtonCoeff (beta j hj) g.natDegree (Nat.le_refl _) i.val

/-- Construct an `IteratedSplitWitness` by splitting `makeMonic m` and then sequentially splitting
all `d` conjugates of `g` via `buildUniversalSplit`. -/
def buildIteratedSplit {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra)) :
    IteratedSplitWitness hK m hNz hDeg hIrred g := by
  let d := m.natDegree
  let k := g.natDegree
  let mc := monicLowerCoeffs (makeMonic m) d
  let W0 := buildUniversalSplit d (one_ne_zero_of_charZero hK) mc
  let := W0.commRing
  have hRootOfSplits : ∀ {W : Type u} [CommRing W] (φ : RingMap K W) (α : Fin d → W),
      (∀ i : Fin d, φ.toFun (mc i) = newtonCoeff α d (Nat.le_refl d) i.val) →
      ∀ j : Fin d, evalPolyRing φ m (α j) = 0 := by
    intro W _ φ α hSp j
    have hMMNz := makeMonic_isZero_false hNz
    have hMMDeg := makeMonic_natDegree hNz
    have hMMLc := makeMonic_leadingCoeff hNz
    have hMMRoot : evalPolyRing φ (makeMonic m) (α j) = 0 := by
      rw [evalPolyRing_of_monicLowerCoeffs hK φ hMMNz hMMLc (α j)]
      have hGen : ∀ (a : Nat) (ha : a = d),
          (α j) ^ a + sumFin (fun i : Fin a => φ.toFun (monicLowerCoeffs (makeMonic m) a i) * (α j) ^ i.val) =
          sumFin (fun i : Fin (d + 1) => newtonCoeff α d (Nat.le_refl d) i.val * (α j) ^ i.val) := by
        intro a ha; subst ha
        rw [sumFin_splitLast, newtonCoeff_diag, one_mul, add_comm]
        congr 1; exact sumFin_congr fun i => congrArg (· * _) (hSp i)
      rw [hGen (makeMonic m).natDegree hMMDeg, eval_newtonCoeff]
      apply ringProdFin_zero_of_entry _ j; ring1
    have hEvM : ∀ t : K, m.eval t = (DensePolynomial.scale m.leadingCoeff (makeMonic m)).eval t := fun t => by
      rw [DensePolynomial.eval_scale, eval_makeMonic, ← mul_assoc,
        ExplicitField.mul_inv_cancel m.leadingCoeff (DensePolynomial.leadingCoeff_ne_zero hNz), one_mul]
    rw [evalPolyRing_eval_congr hK φ _ hEvM, evalPolyRing_scale hK, hMMRoot, mul_zero]
  let rec go : (t : Nat) → (ht : t ≤ d) → IteratedSplitPartial hK m hNz hDeg hIrred g t := fun t ht => by
    cases t with
    | zero =>
        exact
          { Carrier := W0.Carrier
            commRing := W0.commRing
            one_ne_zero := W0.one_ne_zero
            ringMap := W0.ringMap
            alpha := W0.roots
            alpha_splits := W0.splits
            alpha_roots := hRootOfSplits W0.ringMap W0.roots W0.splits
            beta := fun _ hj => False.elim (Nat.not_lt_zero _ hj)
            beta_splits := fun _ hj => False.elim (Nat.not_lt_zero _ hj) }
    | succ t =>
        let prev := go t (Nat.le_of_succ_le ht)
        let := prev.commRing
        let jt : Fin d := ⟨t, ht⟩
        let σt := monogenicRingMap hK m hNz hDeg hIrred prev.ringMap (prev.alpha jt) (prev.alpha_roots jt)
        let gc : Fin k → prev.Carrier := fun i => σt.toFun (monicLowerCoeffs g k i)
        let W' := buildUniversalSplit k prev.one_ne_zero gc
        let := W'.commRing
        let ψ : RingMap prev.Carrier W'.Carrier := W'.ringMap
        let φ' : RingMap K W'.Carrier := ψ.comp prev.ringMap
        let α' : Fin d → W'.Carrier := fun j => ψ.toFun (prev.alpha j)
        have hSp' : ∀ i : Fin d, φ'.toFun (mc i) = newtonCoeff α' d (Nat.le_refl d) i.val := fun i => by
          change ψ.toFun (prev.ringMap.toFun (mc i)) = _
          rw [prev.alpha_splits i, map_newtonCoeff ψ prev.alpha d (Nat.le_refl d) i.val]
        let β' : (j : Fin d) → j.val < t + 1 → Fin k → W'.Carrier := fun j hj =>
          if hlt : j.val < t then fun i => ψ.toFun (prev.beta j hlt i) else W'.roots
        have hBeta' : ∀ (j : Fin d) (hj : j.val < t + 1) (i : Fin k),
            (monogenicRingMap hK m hNz hDeg hIrred φ' (α' j) (hRootOfSplits φ' α' hSp' j)).toFun
              (monicLowerCoeffs g k i) =
            newtonCoeff (β' j hj) k (Nat.le_refl k) i.val := by
          intro j hj i
          have hComp : (monogenicRingMap hK m hNz hDeg hIrred φ' (α' j) (hRootOfSplits φ' α' hSp' j)).toFun
                (monicLowerCoeffs g k i) =
              ψ.toFun ((monogenicRingMap hK m hNz hDeg hIrred prev.ringMap (prev.alpha j) (prev.alpha_roots j)).toFun
                (monicLowerCoeffs g k i)) := by
            rw [monogenicRingMap_apply, monogenicRingMap_apply,
              evalPolyRing_comp ψ prev.ringMap (polyOfVec (monicLowerCoeffs g k i).val) (prev.alpha j)]
          rw [hComp]
          dsimp only [β']
          by_cases hlt : j.val < t
          · rw [dite_eq_left hlt, prev.beta_splits j hlt i, map_newtonCoeff ψ (prev.beta j hlt) k (Nat.le_refl k) i.val]
          · rw [dite_eq_right hlt]
            have hjEq : j = jt := Fin.ext (by change j.val = t; omega0)
            subst hjEq
            exact W'.splits i
        exact
          { Carrier := W'.Carrier
            commRing := W'.commRing
            one_ne_zero := W'.one_ne_zero
            ringMap := φ'
            alpha := α'
            alpha_splits := hSp'
            alpha_roots := hRootOfSplits φ' α' hSp'
            beta := β'
            beta_splits := hBeta' }
  let res := go d (Nat.le_refl d)
  exact
    { Carrier := res.Carrier
      commRing := res.commRing
      one_ne_zero := res.one_ne_zero
      ringMap := res.ringMap
      alpha := res.alpha
      alpha_splits := res.alpha_splits
      alpha_roots := res.alpha_roots
      beta := fun j => res.beta j j.isLt
      beta_splits := fun j i => res.beta_splits j j.isLt i }

/-! ## Section 2: Trager's constructive squarefree norm-shift existence theorem -/

/-- Bidegree predicate `(deg_X ≤ bx, deg_Y ≤ by_)` on `TruncPoly (TruncPoly K D) n`. -/
private def HasBiDeg {K : Type*} [CommRing K] {D n : Nat}
    (a : TruncPoly (TruncPoly K D) n) (bx by_ : Nat) : Prop :=
  a.HasDegLe bx ∧ ∀ ix : Fin (n + 1), (a.coeff ix).HasDegLe by_

private theorem hasBiDeg_ofK {K : Type*} [CommRing K] {D n : Nat} (c : K) :
    HasBiDeg (TruncPoly.const (D := n) (TruncPoly.const (D := D) c)) 0 0 :=
  ⟨fun ix hix => by rw [TruncPoly.coeff_const, ite_eq_right (by omega0)],
   fun ix iy hiy => by
     rw [TruncPoly.coeff_const]
     by_cases h0 : ix.val = 0
     · rw [ite_eq_left h0, TruncPoly.coeff_const, ite_eq_right (by omega0)]
     · rw [ite_eq_right h0, TruncPoly.coeff_zero]⟩

private theorem hasBiDeg_zero {K : Type*} [CommRing K] {D n : Nat} (bx by_ : Nat) :
    HasBiDeg (0 : TruncPoly (TruncPoly K D) n) bx by_ :=
  ⟨fun ix _ => TruncPoly.coeff_zero ix, fun ix iy _ => by rw [TruncPoly.coeff_zero, TruncPoly.coeff_zero]⟩

private theorem hasBiDeg_mono {K : Type*} [CommRing K] {D n bx1 bx2 by1 by2 : Nat}
    {a : TruncPoly (TruncPoly K D) n} (h : HasBiDeg a bx1 by1) (hx : bx1 ≤ bx2) (hy : by1 ≤ by2) :
    HasBiDeg a bx2 by2 :=
  ⟨fun ix hix => h.1 ix (by omega0), fun ix iy hiy => h.2 ix iy (by omega0)⟩

private theorem hasBiDeg_add {K : Type*} [CommRing K] {D n bx by_ : Nat}
    {a b : TruncPoly (TruncPoly K D) n} (ha : HasBiDeg a bx by_) (hb : HasBiDeg b bx by_) :
    HasBiDeg (a + b) bx by_ :=
  ⟨fun ix hix => by rw [TruncPoly.coeff_add, ha.1 ix hix, hb.1 ix hix, add_zero],
   fun ix iy hiy => by rw [TruncPoly.coeff_add, TruncPoly.coeff_add, ha.2 ix iy hiy, hb.2 ix iy hiy, add_zero]⟩

private theorem hasBiDeg_neg {K : Type*} [CommRing K] {D n bx by_ : Nat}
    {a : TruncPoly (TruncPoly K D) n} (ha : HasBiDeg a bx by_) :
    HasBiDeg (-a) bx by_ :=
  ⟨fun ix hix => by rw [TruncPoly.coeff_neg, ha.1 ix hix, neg_zero],
   fun ix iy hiy => by rw [TruncPoly.coeff_neg, TruncPoly.coeff_neg, ha.2 ix iy hiy, neg_zero]⟩

private theorem hasBiDeg_sumFin {K : Type*} [CommRing K] {D n bx by_ : Nat} :
    {s : Nat} → (f : Fin s → TruncPoly (TruncPoly K D) n) →
      (∀ r, HasBiDeg (f r) bx by_) → HasBiDeg (sumFin f) bx by_
  | 0, _, _ => hasBiDeg_zero bx by_
  | _ + 1, f, hf => by
      rw [sumFin_succ]
      exact hasBiDeg_add (hf 0) (hasBiDeg_sumFin (fun r => f r.succ) (fun r => hf r.succ))

private theorem hasBiDeg_mul {K : Type*} [CommRing K] {D n bx1 bx2 by1 by2 : Nat}
    {a b : TruncPoly (TruncPoly K D) n} (ha : HasBiDeg a bx1 by1) (hb : HasBiDeg b bx2 by2) :
    HasBiDeg (a * b) (bx1 + bx2) (by1 + by2) := by
  refine ⟨TruncPoly.hasDegLe_mul ha.1 hb.1, fun ix iy hiy => ?_⟩
  rw [TruncPoly.coeff_mul]
  exact truncPoly_sumFin_hasDegLe _ (fun r => TruncPoly.hasDegLe_mul (ha.2 _) (hb.2 _)) iy hiy

/-- Universal bivariate shifted-norm polynomial `N_Y(X, Y)` built in `TruncPoly (TruncPoly K D) n`. -/
private def tragerQPoly {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (D n : Nat) : TruncPoly (TruncPoly (TruncPoly K D) n) (m.natDegree + g.natDegree) :=
  let d := m.natDegree
  let k := g.natDegree
  let varX : TruncPoly (TruncPoly K D) n := TruncPoly.varY
  let varY_A : TruncPoly (TruncPoly K D) n := TruncPoly.const TruncPoly.varY
  let ofK : K → TruncPoly (TruncPoly K D) n := fun c => TruncPoly.const (TruncPoly.const c)
  let varT : TruncPoly (TruncPoly (TruncPoly K D) n) (d + k) := TruncPoly.varY
  let Z_T := TruncPoly.const varX - TruncPoly.const varY_A * varT
  let polyT : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra →
      TruncPoly (TruncPoly (TruncPoly K D) n) (d + k) := fun c =>
    sumFin fun r : Fin d => TruncPoly.const (ofK (c.val r)) * varT ^ r.val
  Z_T ^ k + sumFin fun i : Fin k => polyT (monicLowerCoeffs g k i) * Z_T ^ i.val

private def tragerQList {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (D n : Nat) : List (TruncPoly (TruncPoly K D) n) :=
  let q_T := tragerQPoly hK m hNz hDeg hIrred g D n
  List.ofFn fun r : Fin (m.natDegree + g.natDegree) => q_T.coeff ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩

private def tragerNormMatrix {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (D n : Nat) : Fin m.natDegree → Fin m.natDegree → TruncPoly (TruncPoly K D) n :=
  let mc := monicLowerCoeffs (makeMonic m) m.natDegree
  evalAscMatrix (tragerQList hK m hNz hDeg hIrred g D n)
    (companionMatrix fun i => TruncPoly.const (TruncPoly.const (mc i)))

private def tragerNormPoly {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (D n : Nat) : TruncPoly (TruncPoly K D) n :=
  ringDet (tragerNormMatrix hK m hNz hDeg hIrred g D n)

private theorem tragerQPoly_props {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (D n : Nat) :
    let q_T := tragerQPoly hK m hNz hDeg hIrred g D n
    q_T.HasDegLe (m.natDegree + g.natDegree - 1) ∧
    ∀ r : Fin (m.natDegree + g.natDegree + 1), HasBiDeg (q_T.coeff r) g.natDegree g.natDegree := by
  let d := m.natDegree
  let k := g.natDegree
  let YRing := TruncPoly K D
  let A := TruncPoly YRing n
  let varX : A := TruncPoly.varY
  let varY_A : A := TruncPoly.const TruncPoly.varY
  let ofK : K → A := fun c => TruncPoly.const (TruncPoly.const c)
  let T_ring := TruncPoly A (d + k)
  let varT : T_ring := TruncPoly.varY
  let Z_T : T_ring := TruncPoly.const varX - TruncPoly.const varY_A * varT
  let polyT : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra → T_ring := fun c =>
    sumFin fun r : Fin d => TruncPoly.const (ofK (c.val r)) * varT ^ r.val
  have hZ : Z_T.HasDegLe 1 ∧ ∀ r : Fin (d + k + 1), HasBiDeg (Z_T.coeff r) 1 1 := by
    have hX : HasBiDeg varX 1 1 :=
      ⟨fun ix hix => by rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)],
       fun ix iy hiy => by
         rw [TruncPoly.coeff_varY]; by_cases h1 : ix.val = 1
         · rw [ite_eq_left h1]; change (1 : YRing).coeff iy = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)]
         · rw [ite_eq_right h1, TruncPoly.coeff_zero]⟩
    have hY : HasBiDeg varY_A 1 1 :=
      ⟨fun ix hix => by rw [TruncPoly.coeff_const, ite_eq_right (by omega0)],
       fun ix iy hiy => by
         rw [TruncPoly.coeff_const]; by_cases h0 : ix.val = 0
         · rw [ite_eq_left h0, TruncPoly.coeff_varY, ite_eq_right (by omega0)]
         · rw [ite_eq_right h0, TruncPoly.coeff_zero]⟩
    have hCY : (TruncPoly.const (D := d + k) varY_A).HasDegLe 0 := fun r hr => by
      rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
    have hVT : varT.HasDegLe 1 := fun r hr => by rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
    have hProdDeg : (TruncPoly.const (D := d + k) varY_A * varT).HasDegLe 1 := by
      have h := TruncPoly.hasDegLe_mul hCY hVT; rw [Nat.zero_add] at h; exact h
    refine ⟨fun r hr => ?_, fun r => ?_⟩
    · change (TruncPoly.const varX + -(TruncPoly.const varY_A * varT)).coeff r = 0
      rw [TruncPoly.coeff_add, TruncPoly.coeff_neg, TruncPoly.coeff_const, ite_eq_right (by omega0),
        hProdDeg r hr, neg_zero, add_zero]
    · change HasBiDeg ((TruncPoly.const varX + -(TruncPoly.const varY_A * varT)).coeff r) 1 1
      rw [TruncPoly.coeff_add, TruncPoly.coeff_neg]
      apply hasBiDeg_add
      · rw [TruncPoly.coeff_const]; by_cases h0 : r.val = 0
        · rw [ite_eq_left h0]; exact hX
        · rw [ite_eq_right h0]; exact hasBiDeg_zero 1 1
      · apply hasBiDeg_neg; rw [TruncPoly.coeff_mul]
        apply hasBiDeg_sumFin; intro s; rw [TruncPoly.coeff_const, TruncPoly.coeff_varY]
        by_cases hs : s.val = 0
        · rw [ite_eq_left hs]
          by_cases h1 : (⟨r.val - s.val, by omega0⟩ : Fin (d + k + 1)).val = 1
          · rw [ite_eq_left h1, mul_one]; exact hY
          · rw [ite_eq_right h1, mul_zero]; exact hasBiDeg_zero 1 1
        · rw [ite_eq_right hs, zero_mul]; exact hasBiDeg_zero 1 1
  have hZPow : ∀ t : Nat, (Z_T ^ t).HasDegLe t ∧ ∀ r : Fin (d + k + 1), HasBiDeg ((Z_T ^ t).coeff r) t t := by
    intro t
    induction t with
    | zero =>
        rw [pow_zero]
        exact ⟨fun r hr => by change (1 : T_ring).coeff r = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
          fun r => by
            change HasBiDeg ((1 : T_ring).coeff r) 0 0; rw [TruncPoly.coeff_one]
            by_cases h0 : r.val = 0
            · rw [ite_eq_left h0]; exact hasBiDeg_ofK 1
            · rw [ite_eq_right h0]; exact hasBiDeg_zero 0 0⟩
    | succ t iht =>
        rw [pow_succ]
        refine ⟨TruncPoly.hasDegLe_mul iht.1 hZ.1, fun r => ?_⟩
        rw [TruncPoly.coeff_mul]; apply hasBiDeg_sumFin; intro s
        exact hasBiDeg_mul (iht.2 _) (hZ.2 _)
  have hVarTPow : ∀ (t : Nat) (ht : t ≤ d + k),
      (varT ^ t).HasDegLe t ∧ ∀ r : Fin (d + k + 1), HasBiDeg ((varT ^ t).coeff r) 0 0 := by
    intro t
    induction t with
    | zero =>
        intro _; rw [pow_zero]
        exact ⟨fun r hr => by change (1 : T_ring).coeff r = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
          fun r => by
            change HasBiDeg ((1 : T_ring).coeff r) 0 0; rw [TruncPoly.coeff_one]
            by_cases h0 : r.val = 0
            · rw [ite_eq_left h0]; exact hasBiDeg_ofK 1
            · rw [ite_eq_right h0]; exact hasBiDeg_zero 0 0⟩
    | succ t iht =>
        intro ht; rw [pow_succ]
        have hVT : varT.HasDegLe 1 := fun r hr => by rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
        have hRec := iht (Nat.le_of_succ_le ht)
        refine ⟨TruncPoly.hasDegLe_mul hRec.1 hVT, fun r => ?_⟩
        rw [TruncPoly.coeff_mul]; apply hasBiDeg_sumFin; intro s; rw [TruncPoly.coeff_varY]
        by_cases h1 : (⟨r.val - s.val, by omega0⟩ : Fin (d + k + 1)).val = 1
        · rw [ite_eq_left h1, mul_one]; exact hRec.2 _
        · rw [ite_eq_right h1, mul_zero]; exact hasBiDeg_zero 0 0
  have hPolyT : ∀ c : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra,
      (polyT c).HasDegLe (d - 1) ∧ ∀ r : Fin (d + k + 1), HasBiDeg ((polyT c).coeff r) 0 0 := by
    intro c
    have hTerm : ∀ r : Fin d,
        (TruncPoly.const (D := d + k) (ofK (c.val r)) * varT ^ r.val).HasDegLe (d - 1) ∧
        ∀ u : Fin (d + k + 1),
          HasBiDeg ((TruncPoly.const (D := d + k) (ofK (c.val r)) * varT ^ r.val).coeff u) 0 0 := by
      intro r
      have hC : (TruncPoly.const (D := d + k) (ofK (c.val r))).HasDegLe 0 := fun u hu => by
        rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
      have hVP := hVarTPow r.val (by omega0)
      refine ⟨fun u hu => TruncPoly.hasDegLe_mul hC hVP.1 u (by omega0), fun u => ?_⟩
      rw [TruncPoly.coeff_mul]; apply hasBiDeg_sumFin; intro s; rw [TruncPoly.coeff_const]
      by_cases hs : s.val = 0
      · rw [ite_eq_left hs]; exact hasBiDeg_mul (hasBiDeg_ofK (c.val r)) (hVP.2 _)
      · rw [ite_eq_right hs, zero_mul]; exact hasBiDeg_zero 0 0
    refine ⟨truncPoly_sumFin_hasDegLe _ (fun r => (hTerm r).1), fun u => ?_⟩
    dsimp only [polyT]; rw [truncPoly_coeff_sumFin]; exact hasBiDeg_sumFin _ (fun r => (hTerm r).2 u)
  have hLead := hZPow k
  have hTermTail : ∀ i : Fin k,
      (polyT (monicLowerCoeffs g k i) * Z_T ^ i.val).HasDegLe (d + k - 1) ∧
      ∀ r : Fin (d + k + 1), HasBiDeg ((polyT (monicLowerCoeffs g k i) * Z_T ^ i.val).coeff r) k k := by
    intro i
    have hP := hPolyT (monicLowerCoeffs g k i)
    have hZi := hZPow i.val
    refine ⟨fun r hr => TruncPoly.hasDegLe_mul hP.1 hZi.1 r (by omega0), fun r => ?_⟩
    rw [TruncPoly.coeff_mul]; apply hasBiDeg_sumFin; intro s
    exact hasBiDeg_mono (hasBiDeg_mul (hP.2 _) (hZi.2 _)) (by omega0) (by omega0)
  dsimp only [tragerQPoly]
  refine ⟨fun r hr => ?_, fun r => ?_⟩
  · rw [TruncPoly.coeff_add, hLead.1 r (by omega0),
      truncPoly_sumFin_hasDegLe _ (fun i => (hTermTail i).1) r hr, add_zero]
  · rw [TruncPoly.coeff_add]
    exact hasBiDeg_add (hLead.2 r) (by
      rw [truncPoly_coeff_sumFin]; exact hasBiDeg_sumFin _ (fun i => (hTermTail i).2 r))

private theorem tragerNormMatrix_bideg {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (D n : Nat) :
    ∀ i j : Fin m.natDegree, HasBiDeg (tragerNormMatrix hK m hNz hDeg hIrred g D n i j) g.natDegree g.natDegree := by
  let d := m.natDegree
  let k := g.natDegree
  let mc := monicLowerCoeffs (makeMonic m) d
  let C_A : Fin d → Fin d → TruncPoly (TruncPoly K D) n :=
    companionMatrix fun i => TruncPoly.const (TruncPoly.const (mc i))
  have hCA : ∀ i j : Fin d, HasBiDeg (C_A i j) 0 0 := fun i j => by
    unfold C_A companionMatrix
    by_cases h1 : j.val + 1 = d
    · rw [ite_eq_left h1]; exact hasBiDeg_neg (hasBiDeg_ofK (mc i))
    · rw [ite_eq_right h1]
      by_cases h2 : i.val = j.val + 1
      · rw [ite_eq_left h2]; exact hasBiDeg_ofK 1
      · rw [ite_eq_right h2]; exact hasBiDeg_zero 0 0
  have hGen : ∀ (ls : List (TruncPoly (TruncPoly K D) n)), (∀ a ∈ ls, HasBiDeg a k k) →
      ∀ i j : Fin d, HasBiDeg (evalAscMatrix ls C_A i j) k k := by
    intro ls
    induction ls with
    | nil => intro _ _ _; exact hasBiDeg_zero k k
    | cons a as ih =>
        intro hMem i j
        unfold evalAscMatrix ringMatAdd ringMatSmul ringMatId ringMatMul
        apply hasBiDeg_add
        · by_cases hij : i = j
          · rw [ite_eq_left hij, mul_one]; exact hMem a List.mem_cons_self
          · rw [ite_eq_right hij, mul_zero]; exact hasBiDeg_zero k k
        · apply hasBiDeg_sumFin; intro t
          exact hasBiDeg_mono (hasBiDeg_mul (hCA i t) (ih (fun b hb => hMem b (List.mem_cons_of_mem a hb)) t j))
            (by omega0) (by omega0)
  exact hGen _ fun a ha => by
    obtain ⟨r, rfl⟩ := mem_ofFn.mp ha
    exact (tragerQPoly_props hK m hNz hDeg hIrred g D n).2 _

private theorem tragerNormPoly_bideg {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (D n : Nat) :
    HasBiDeg (tragerNormPoly hK m hNz hDeg hIrred g D n) (m.natDegree * g.natDegree) (m.natDegree * g.natDegree) := by
  let k := g.natDegree
  have hDet : ∀ {s : Nat} (M : Fin s → Fin s → TruncPoly (TruncPoly K D) n),
      (∀ i j, HasBiDeg (M i j) k k) → HasBiDeg (ringDet M) (s * k) (s * k) := by
    intro s
    induction s with
    | zero => intro _ _; rw [Nat.zero_mul]; exact hasBiDeg_ofK 1
    | succ s ihs =>
        intro M hM
        have hMulEq : (s + 1) * k = k + s * k := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm, Nat.add_comm]
        have hSign : ∀ t : Nat, HasBiDeg ((-1 : TruncPoly (TruncPoly K D) n) ^ t) 0 0 := by
          intro t
          induction t with
          | zero => rw [pow_zero]; exact hasBiDeg_ofK 1
          | succ t iht => rw [pow_succ]; exact hasBiDeg_mul iht (hasBiDeg_neg (hasBiDeg_ofK 1))
        change HasBiDeg (sumFin fun row : Fin (s + 1) =>
          (-1 : TruncPoly (TruncPoly K D) n) ^ row.val * M row 0 * ringDet (ringFirstColMinor M row))
          ((s + 1) * k) ((s + 1) * k)
        apply hasBiDeg_sumFin; intro row
        have h1 : HasBiDeg ((-1 : TruncPoly (TruncPoly K D) n) ^ row.val * M row 0) k k :=
          hasBiDeg_mono (hasBiDeg_mul (hSign row.val) (hM row 0)) (by omega0) (by omega0)
        have h2 := hasBiDeg_mul h1 (ihs (ringFirstColMinor M row) (fun i j => hM (skipIndex row i) j.succ))
        rw [← hMulEq] at h2; exact h2
  exact hDet _ (tragerNormMatrix_bideg hK m hNz hDeg hIrred g D n)

private theorem tragerQPoly_eval_alg {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (hgNz : g.isZero = false) (hgDeg : 1 ≤ g.natDegree) (hgMon : g.leadingCoeff = 1)
    (D : Nat) (hD : m.natDegree * g.natDegree ≤ D) (s t : K) :
    let α := monogenicGen hK m hNz hDeg hIrred
    let d := m.natDegree
    let k := g.natDegree
    let n := d * k
    let evTS : TruncPoly (TruncPoly K D) n → K := fun a => (a.eval (TruncPoly.const t)).eval s
    let q_T := tragerQPoly hK m hNz hDeg hIrred g D n
    (sumFin fun r : Fin (d + k + 1) => AlgElem.smul (evTS (q_T.coeff r)) (α ^ r.val)) =
      (shiftPoly (AlgElem.smul s α) g).eval (AlgElem.scalar t) := by
  dsimp only
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let hE := charZero_finFieldExt hK E
  let α := monogenicGen hK m hNz hDeg hIrred
  let d := m.natDegree
  let k := g.natDegree
  let n := d * k
  have hnPos : 1 ≤ n := Nat.mul_le_mul hDeg hgDeg
  have hkLeN : k ≤ n := by have h := Nat.mul_le_mul_right k hDeg; rw [Nat.one_mul] at h; exact h
  have hD1 : 1 ≤ D := Nat.le_trans hnPos hD
  let YRing := TruncPoly K D
  let A := TruncPoly YRing n
  let T_ring := TruncPoly A (d + k)
  let evX : A → YRing := fun a => a.eval (TruncPoly.const t)
  let evTS : A → K := fun a => (evX a).eval s
  have hEvX_zero : evX 0 = 0 := by
    unfold evX TruncPoly.eval; apply sumFin_zero_lift; intro i
    rw [TruncPoly.coeff_zero, zero_mul]
  have hEvX_deg : ∀ {a : A} {by_ : Nat}, (∀ ix, (a.coeff ix).HasDegLe by_) → (evX a).HasDegLe by_ := by
    intro a by_ hY
    have hConstPow : ∀ r : Nat, ((TruncPoly.const (D := D) t) ^ r).HasDegLe 0 := by
      intro r
      induction r with
      | zero =>
          rw [pow_zero]
          exact fun u hu => by change (1 : YRing).coeff u = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)]
      | succ r ihr =>
          rw [pow_succ]
          have hC0 : (TruncPoly.const (D := D) t).HasDegLe 0 := fun u hu => by
            rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
          have hM := TruncPoly.hasDegLe_mul ihr hC0
          exact fun u hu => hM u (by omega0)
    exact truncPoly_sumFin_hasDegLe _ fun ix => by
      have hM := TruncPoly.hasDegLe_mul (hY ix) (hConstPow ix.val)
      exact fun u hu => hM u (by omega0)
  have hEvTS_add : ∀ a b : A, evTS (a + b) = evTS a + evTS b := fun a b => by
    dsimp only [evTS, evX]; rw [TruncPoly.eval_add, TruncPoly.eval_add]
  have hEvTS_neg : ∀ a : A, evTS (-a) = -evTS a := fun a => by
    dsimp only [evTS, evX]; rw [TruncPoly.eval_neg, TruncPoly.eval_neg]
  have hEvTS_zero : evTS 0 = 0 := by
    dsimp only [evTS]; rw [hEvX_zero]; unfold TruncPoly.eval
    exact sumFin_zero_lift _ fun i => by rw [TruncPoly.coeff_zero, zero_mul]
  have hEvTS_ofK : ∀ c : K, evTS (TruncPoly.const (TruncPoly.const c)) = c := fun c => by
    dsimp only [evTS, evX]; rw [TruncPoly.eval_const, TruncPoly.eval_const]
  have hEvTS_mul : ∀ {a b : A} {bx1 bx2 by1 by2 : Nat},
      HasBiDeg a bx1 by1 → HasBiDeg b bx2 by2 → bx1 + bx2 ≤ n → by1 + by2 ≤ D →
      evTS (a * b) = evTS a * evTS b := fun ha hb hbx hby => by
    dsimp only [evTS, evX]
    rw [TruncPoly.eval_mul_of_hasDegLe ha.1 hb.1 hbx,
      TruncPoly.eval_mul_of_hasDegLe (hEvX_deg ha.2) (hEvX_deg hb.2) hby]
  let Φ : T_ring → AlgElem E.toFinAlgebra := fun p =>
    sumFin fun r : Fin (d + k + 1) => AlgElem.smul (evTS (p.coeff r)) (α ^ r.val)
  have hPhi_add : ∀ p1 p2 : T_ring, Φ (p1 + p2) = Φ p1 + Φ p2 := fun p1 p2 => by
    dsimp only [Φ]; rw [← sumFin_add]; apply sumFin_congr; intro r
    rw [TruncPoly.coeff_add, hEvTS_add, ← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul,
      ← AlgElem.scalar_mul_eq_smul, AlgElem.scalar_add, add_mul]
  have hPhi_neg : ∀ p : T_ring, Φ (-p) = -Φ p := fun p => by
    dsimp only [Φ]
    have hNegSum : ∀ {m0 : Nat} (f : Fin m0 → AlgElem E.toFinAlgebra), -sumFin f = sumFin fun r => -f r := by
      intro m0
      induction m0 with
      | zero => intro _; change -(0 : AlgElem E.toFinAlgebra) = 0; ring1
      | succ m0 ihm => intro f; rw [sumFin_succ, sumFin_succ, ← ihm]; ring1
    rw [hNegSum]; apply sumFin_congr; intro r
    rw [TruncPoly.coeff_neg, hEvTS_neg, ← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul,
      AlgElem.scalar_neg]; ring1
  have hPhi_sumFin : ∀ {m0 : Nat} (f : Fin m0 → T_ring), Φ (sumFin f) = sumFin fun r => Φ (f r) := by
    intro m0
    induction m0 with
    | zero =>
        intro _; dsimp only [Φ]; apply sumFin_zero_lift; intro r
        change AlgElem.smul (evTS ((0 : T_ring).coeff r)) (α ^ r.val) = 0
        rw [TruncPoly.coeff_zero, hEvTS_zero, ← AlgElem.scalar_mul_eq_smul, AlgElem.scalar_zero, zero_mul]
    | succ m0 ihm => intro f; rw [sumFin_succ, sumFin_succ, hPhi_add, ihm]
  have hPhi_const : ∀ a : A, Φ (TruncPoly.const a) = AlgElem.scalar (evTS a) := fun a => by
    dsimp only [Φ]; rw [sumFin_succ, TruncPoly.coeff_const]
    change AlgElem.smul (evTS (if (0 : Nat) = 0 then a else 0)) (α ^ 0) + _ = _
    rw [ite_eq_left rfl, pow_zero, ← AlgElem.scalar_mul_eq_smul, mul_one]
    have hZ : sumFin (fun r : Fin (d + k) => AlgElem.smul (evTS ((TruncPoly.const a).coeff r.succ))
        (α ^ r.succ.val)) = 0 :=
      sumFin_zero_lift _ fun r => by
        have hNe : r.succ.val ≠ 0 := Nat.succ_ne_zero r.val
        rw [TruncPoly.coeff_const, ite_eq_right hNe, hEvTS_zero,
          ← AlgElem.scalar_mul_eq_smul, AlgElem.scalar_zero, zero_mul]
    rw [hZ, add_zero]
  have hOneA : (1 : A) = TruncPoly.const (TruncPoly.const (1 : K)) := by
    apply TruncPoly.ext; intro ix; rw [TruncPoly.coeff_one, TruncPoly.coeff_const]
    by_cases h0 : ix.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0]; apply TruncPoly.ext; intro iy
      rw [TruncPoly.coeff_one, TruncPoly.coeff_const]
    · rw [ite_eq_right h0, ite_eq_right h0]
  have hOneT : (1 : T_ring) = TruncPoly.const (TruncPoly.const (TruncPoly.const (1 : K))) := by
    apply TruncPoly.ext; intro r; rw [TruncPoly.coeff_one, TruncPoly.coeff_const]
    by_cases hr : r.val = 0
    · rw [ite_eq_left hr, ite_eq_left hr]; exact hOneA
    · rw [ite_eq_right hr, ite_eq_right hr]
  have hPhi_varT : Φ TruncPoly.varY = α := by
    dsimp only [Φ]
    calc sumFin (fun r : Fin (d + k + 1) => AlgElem.smul (evTS (TruncPoly.varY.coeff r)) (α ^ r.val))
        = sumFin (fun r : Fin (d + k + 1) => if r = ⟨1, by omega0⟩ then α else 0) := by
          apply sumFin_congr; intro r; rw [TruncPoly.coeff_varY]
          by_cases hr : r = ⟨1, by omega0⟩
          · subst hr; rw [ite_eq_left rfl, ite_eq_left rfl, hOneA, hEvTS_ofK, pow_one,
              ← AlgElem.scalar_mul_eq_smul, AlgElem.scalar_one, one_mul]
          · rw [ite_eq_right hr, ite_eq_right (fun h => hr (Fin.ext h)), hEvTS_zero,
              ← AlgElem.scalar_mul_eq_smul, AlgElem.scalar_zero, zero_mul]
      _ = α := sumFin_ite_eq ⟨1, by omega0⟩ _
  have hPhi_mul : ∀ {p1 p2 : T_ring} {dt1 dt2 bx1 bx2 by1 by2 : Nat},
      p1.HasDegLe dt1 → p2.HasDegLe dt2 → dt1 + dt2 ≤ d + k →
      (∀ r, HasBiDeg (p1.coeff r) bx1 by1) → (∀ r, HasBiDeg (p2.coeff r) bx2 by2) →
      bx1 + bx2 ≤ n → by1 + by2 ≤ D → Φ (p1 * p2) = Φ p1 * Φ p2 := by
    intro p1 p2 dt1 dt2 bx1 bx2 by1 by2 hdt1 hdt2 hdt hbi1 hbi2 hbx hby
    let e1 : TruncPoly (AlgElem E.toFinAlgebra) (d + k) := TruncPoly.ofFn fun r => AlgElem.scalar (evTS (p1.coeff r))
    let e2 : TruncPoly (AlgElem E.toFinAlgebra) (d + k) := TruncPoly.ofFn fun r => AlgElem.scalar (evTS (p2.coeff r))
    have he1 : e1.HasDegLe dt1 := fun r hr => by rw [TruncPoly.coeff_ofFn, hdt1 r hr, hEvTS_zero, AlgElem.scalar_zero]
    have he2 : e2.HasDegLe dt2 := fun r hr => by rw [TruncPoly.coeff_ofFn, hdt2 r hr, hEvTS_zero, AlgElem.scalar_zero]
    have hProdCoeff : TruncPoly.ofFn (fun r : Fin (d + k + 1) => AlgElem.scalar (evTS ((p1 * p2).coeff r))) =
        e1 * e2 := by
      apply TruncPoly.ext; intro r; rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_mul, TruncPoly.coeff_mul]
      have hSumS : ∀ {m0 : Nat} (f : Fin m0 → A),
          AlgElem.scalar (A := E.toFinAlgebra) (evTS (sumFin f)) = sumFin fun u => AlgElem.scalar (evTS (f u)) := by
        intro m0
        induction m0 with
        | zero => intro _; change AlgElem.scalar (evTS 0) = 0; rw [hEvTS_zero, AlgElem.scalar_zero]
        | succ m0 ihm => intro f; rw [sumFin_succ, sumFin_succ, hEvTS_add, AlgElem.scalar_add, ihm]
      rw [hSumS]; apply sumFin_congr; intro u
      rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn, hEvTS_mul (hbi1 _) (hbi2 _) hbx hby, AlgElem.scalar_mul]
    have hPhiEq : ∀ p : T_ring,
        Φ p = (TruncPoly.ofFn fun r : Fin (d + k + 1) => AlgElem.scalar (evTS (p.coeff r))).eval α := fun p => by
      dsimp only [Φ]; unfold TruncPoly.eval; apply sumFin_congr; intro r
      rw [TruncPoly.coeff_ofFn, AlgElem.scalar_mul_eq_smul]
    rw [hPhiEq (p1 * p2), hProdCoeff, TruncPoly.eval_mul_of_hasDegLe he1 he2 hdt, hPhiEq p1, hPhiEq p2]
  let varX : A := TruncPoly.varY
  let varY_A : A := TruncPoly.const TruncPoly.varY
  let varT : T_ring := TruncPoly.varY
  let Z_T : T_ring := TruncPoly.const varX - TruncPoly.const varY_A * varT
  have hEvVarX : evTS varX = t := by
    dsimp only [evTS, evX, varX]; rw [TruncPoly.eval_varY hnPos, TruncPoly.eval_const]
  have hEvVarY : evTS varY_A = s := by
    dsimp only [evTS, evX, varY_A]; rw [TruncPoly.eval_const, TruncPoly.eval_varY hD1]
  have hZ_bi : Z_T.HasDegLe 1 ∧ ∀ r : Fin (d + k + 1), HasBiDeg (Z_T.coeff r) 1 1 := by
    have hX : HasBiDeg varX 1 1 :=
      ⟨fun ix hix => by rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)],
       fun ix iy hiy => by
         rw [TruncPoly.coeff_varY]; by_cases h1 : ix.val = 1
         · rw [ite_eq_left h1]; change (1 : YRing).coeff iy = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)]
         · rw [ite_eq_right h1, TruncPoly.coeff_zero]⟩
    have hY : HasBiDeg varY_A 1 1 :=
      ⟨fun ix hix => by rw [TruncPoly.coeff_const, ite_eq_right (by omega0)],
       fun ix iy hiy => by
         rw [TruncPoly.coeff_const]; by_cases h0 : ix.val = 0
         · rw [ite_eq_left h0, TruncPoly.coeff_varY, ite_eq_right (by omega0)]
         · rw [ite_eq_right h0, TruncPoly.coeff_zero]⟩
    have hCY : (TruncPoly.const (D := d + k) varY_A).HasDegLe 0 := fun r hr => by
      rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
    have hVT : varT.HasDegLe 1 := fun r hr => by rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
    have hPD : (TruncPoly.const (D := d + k) varY_A * varT).HasDegLe 1 := by
      have h := TruncPoly.hasDegLe_mul hCY hVT; rw [Nat.zero_add] at h; exact h
    refine ⟨fun r hr => ?_, fun r => ?_⟩
    · dsimp only [Z_T]; rw [sub_eq_add_neg, TruncPoly.coeff_add, TruncPoly.coeff_neg, TruncPoly.coeff_const,
        ite_eq_right (by omega0), hPD r hr, neg_zero, add_zero]
    · dsimp only [Z_T]; rw [sub_eq_add_neg, TruncPoly.coeff_add, TruncPoly.coeff_neg]
      apply hasBiDeg_add
      · rw [TruncPoly.coeff_const]; by_cases h0 : r.val = 0
        · rw [ite_eq_left h0]; exact hX
        · rw [ite_eq_right h0]; exact hasBiDeg_zero 1 1
      · apply hasBiDeg_neg; rw [TruncPoly.coeff_mul]; apply hasBiDeg_sumFin; intro u
        rw [TruncPoly.coeff_const, TruncPoly.coeff_varY]; by_cases hu : u.val = 0
        · rw [ite_eq_left hu]
          by_cases h1 : (⟨r.val - u.val, by omega0⟩ : Fin (d + k + 1)).val = 1
          · rw [ite_eq_left h1, mul_one]; exact hY
          · rw [ite_eq_right h1, mul_zero]; exact hasBiDeg_zero 1 1
        · rw [ite_eq_right hu, zero_mul]; exact hasBiDeg_zero 1 1
  have hPhi_Z : Φ Z_T = AlgElem.scalar t - AlgElem.smul s α := by
    dsimp only [Z_T]
    have hCY0 : (TruncPoly.const (D := d + k) varY_A).HasDegLe 0 := fun r hr => by
      rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
    have hVT1 : varT.HasDegLe 1 := fun r hr => by rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
    have hBiY : ∀ r : Fin (d + k + 1), HasBiDeg ((TruncPoly.const (D := d + k) varY_A).coeff r) 0 1 := fun r => by
      rw [TruncPoly.coeff_const]; by_cases hr : r.val = 0
      · rw [ite_eq_left hr]
        exact ⟨fun ix hix => by rw [TruncPoly.coeff_const, ite_eq_right (by omega0)],
          fun ix iy hiy => by
            rw [TruncPoly.coeff_const]; by_cases h0 : ix.val = 0
            · rw [ite_eq_left h0, TruncPoly.coeff_varY, ite_eq_right (by omega0)]
            · rw [ite_eq_right h0, TruncPoly.coeff_zero]⟩
      · rw [ite_eq_right hr]; exact hasBiDeg_zero 0 1
    have hBiVT : ∀ r : Fin (d + k + 1), HasBiDeg (varT.coeff r) 0 0 := fun r => by
      rw [TruncPoly.coeff_varY]; by_cases hr : r.val = 1
      · rw [ite_eq_left hr, hOneA]; exact hasBiDeg_ofK 1
      · rw [ite_eq_right hr]; exact hasBiDeg_zero 0 0
    rw [sub_eq_add_neg, hPhi_add, hPhi_neg, hPhi_const,
      hPhi_mul hCY0 hVT1 (by omega0) hBiY hBiVT (Nat.zero_le n) hD1,
      hPhi_const, hPhi_varT, hEvVarX, hEvVarY, AlgElem.scalar_mul_eq_smul]; ring1
  have hZPow : ∀ (m0 : Nat) (hm : m0 ≤ k),
      (Z_T ^ m0).HasDegLe m0 ∧ (∀ r, HasBiDeg ((Z_T ^ m0).coeff r) m0 m0) ∧
      Φ (Z_T ^ m0) = (AlgElem.scalar t - AlgElem.smul s α) ^ m0 := by
    intro m0
    induction m0 with
    | zero =>
        intro _; rw [pow_zero, pow_zero]
        refine ⟨fun r hr => by change (1 : T_ring).coeff r = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
          fun r => by
            rw [hOneT, TruncPoly.coeff_const]; by_cases hr : r.val = 0
            · rw [ite_eq_left hr]; exact hasBiDeg_ofK 1
            · rw [ite_eq_right hr]; exact hasBiDeg_zero 0 0,
          by rw [hOneT, hPhi_const, hEvTS_ofK, AlgElem.scalar_one]⟩
    | succ m0 ihm =>
        intro hm; have hRec := ihm (Nat.le_of_succ_le hm)
        rw [pow_succ, pow_succ]
        refine ⟨TruncPoly.hasDegLe_mul hRec.1 hZ_bi.1, fun r => by
            rw [TruncPoly.coeff_mul]; apply hasBiDeg_sumFin; intro u; exact hasBiDeg_mul (hRec.2.1 _) (hZ_bi.2 _),
          by
            rw [hPhi_mul hRec.1 hZ_bi.1 (by omega0) hRec.2.1 hZ_bi.2
              (Nat.le_trans hm hkLeN) (Nat.le_trans (Nat.le_trans hm hkLeN) hD), hRec.2.2, hPhi_Z]⟩
  have hVarTPow : ∀ (r : Nat) (hr : r ≤ d + k),
      (varT ^ r).HasDegLe r ∧ (∀ u, HasBiDeg ((varT ^ r).coeff u) 0 0) ∧ Φ (varT ^ r) = α ^ r := by
    intro r
    induction r with
    | zero =>
        intro _; rw [pow_zero, pow_zero]
        refine ⟨fun u hu => by change (1 : T_ring).coeff u = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
          fun u => by
            rw [hOneT, TruncPoly.coeff_const]; by_cases hu : u.val = 0
            · rw [ite_eq_left hu]; exact hasBiDeg_ofK 1
            · rw [ite_eq_right hu]; exact hasBiDeg_zero 0 0,
          by rw [hOneT, hPhi_const, hEvTS_ofK, AlgElem.scalar_one]⟩
    | succ r ihr =>
        intro hr; have hRec := ihr (Nat.le_of_succ_le hr)
        have hVT1 : varT.HasDegLe 1 := fun u hu => by rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
        have hBiVT : ∀ u : Fin (d + k + 1), HasBiDeg (varT.coeff u) 0 0 := fun u => by
          rw [TruncPoly.coeff_varY]; by_cases h1 : u.val = 1
          · rw [ite_eq_left h1, hOneA]; exact hasBiDeg_ofK 1
          · rw [ite_eq_right h1]; exact hasBiDeg_zero 0 0
        rw [pow_succ, pow_succ]
        refine ⟨TruncPoly.hasDegLe_mul hRec.1 hVT1, fun u => by
            rw [TruncPoly.coeff_mul]; apply hasBiDeg_sumFin; intro v; exact hasBiDeg_mul (hRec.2.1 _) (hBiVT _),
          by rw [hPhi_mul hRec.1 hVT1 hr hRec.2.1 hBiVT (Nat.zero_le n) (Nat.zero_le D), hRec.2.2, hPhi_varT]⟩
  let polyT : AlgElem E.toFinAlgebra → T_ring := fun c =>
    sumFin fun r : Fin d => TruncPoly.const (TruncPoly.const (TruncPoly.const (c.val r))) * varT ^ r.val
  have hPolyT : ∀ c : AlgElem E.toFinAlgebra,
      (polyT c).HasDegLe (d - 1) ∧ (∀ u, HasBiDeg ((polyT c).coeff u) 0 0) ∧ Φ (polyT c) = c := by
    intro c
    have hTerm : ∀ r : Fin d,
        (TruncPoly.const (D := d + k) (TruncPoly.const (TruncPoly.const (c.val r))) * varT ^ r.val).HasDegLe (d - 1) ∧
        (∀ u, HasBiDeg ((TruncPoly.const (D := d + k) (TruncPoly.const (TruncPoly.const (c.val r))) *
          varT ^ r.val).coeff u) 0 0) ∧
        Φ (TruncPoly.const (D := d + k) (TruncPoly.const (TruncPoly.const (c.val r))) * varT ^ r.val) =
          AlgElem.smul (c.val r) (AlgElem.basisVec r) := by
      intro r
      have hC0 :
          (TruncPoly.const (D := d + k) (TruncPoly.const (D := n) (TruncPoly.const (D := D) (c.val r)))).HasDegLe 0 :=
        fun u hu => by rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
      have hBiC : ∀ u : Fin (d + k + 1),
          HasBiDeg ((TruncPoly.const (D := d + k) (TruncPoly.const (D := n)
            (TruncPoly.const (D := D) (c.val r)))).coeff u) 0 0 :=
        fun u => by
          rw [TruncPoly.coeff_const]; by_cases h0 : u.val = 0
          · rw [ite_eq_left h0]; exact hasBiDeg_ofK (c.val r)
          · rw [ite_eq_right h0]; exact hasBiDeg_zero 0 0
      have hVP := hVarTPow r.val (by omega0)
      refine ⟨fun u hu => TruncPoly.hasDegLe_mul hC0 hVP.1 u (by omega0),
        fun u => by rw [TruncPoly.coeff_mul]; apply hasBiDeg_sumFin; intro v; exact hasBiDeg_mul (hBiC _) (hVP.2.1 _),
        ?_⟩
      rw [hPhi_mul hC0 hVP.1 (by omega0) hBiC hVP.2.1 (Nat.zero_le n) (Nat.zero_le D),
        hPhi_const, hEvTS_ofK, hVP.2.2, AlgElem.scalar_mul_eq_smul]
      congr 1
      have hBP : AlgElem.basisVec (A := E.toFinAlgebra) r = α ^ r.val := by
        rw [← monogenic_eq_evalPolyAlg hK m hNz hDeg hIrred (AlgElem.basisVec (A := E.toFinAlgebra) r)]
        unfold polyOfVec; rw [evalPolyAlg_polyOfAscCoeffs]
        calc sumFin (fun u : Fin d => AlgElem.scalar ((AlgElem.basisVec (A := E.toFinAlgebra) r).val u) * α ^ u.val)
            = sumFin (fun u : Fin d => if u = r then α ^ r.val else 0) := by
              apply sumFin_congr; intro u; rw [AlgElem.basisVec_val, unitVec_apply]
              by_cases hu : u = r
              · subst hu; rw [ite_eq_left rfl, ite_eq_left rfl, AlgElem.scalar_one, one_mul]
              · rw [ite_eq_right hu, ite_eq_right hu, AlgElem.scalar_zero, zero_mul]
          _ = α ^ r.val := sumFin_ite_eq r _
      exact hBP.symm
    refine ⟨truncPoly_sumFin_hasDegLe _ (fun r => (hTerm r).1),
      fun u => by dsimp only [polyT]; rw [truncPoly_coeff_sumFin]; exact hasBiDeg_sumFin _ (fun r => (hTerm r).2.1 u),
      by dsimp only [polyT]; rw [hPhi_sumFin, sumFin_congr (fun r => (hTerm r).2.2), ← AlgElem.eq_sumFin_basisVec c]⟩
  change Φ (tragerQPoly hK m hNz hDeg hIrred g D n) = _
  dsimp only [tragerQPoly]
  rw [eval_shiftPoly, ← evalPolyRing_id g, evalPolyRing_of_monicLowerCoeffs hE (RingMap.id _) hgNz hgMon,
    hPhi_add, (hZPow k (Nat.le_refl k)).2.2, hPhi_sumFin]
  congr 1; apply sumFin_congr; intro i
  have hP := hPolyT (monicLowerCoeffs g k i)
  have hZi := hZPow i.val (Nat.le_of_lt i.isLt)
  have hiLeN : 0 + i.val ≤ n := by rw [Nat.zero_add]; exact Nat.le_trans (Nat.le_of_lt i.isLt) hkLeN
  rw [hPhi_mul hP.1 hZi.1 (by omega0) hP.2.1 hZi.2.1 hiLeN (Nat.le_trans hiLeN hD), hP.2.2, hZi.2.2]; rfl

/-- Step (A): Evaluating `tragerNormPoly` at `Y = s` recovers the coefficients of `polyNorm E (shiftPoly (s • α) g)`. -/
private theorem tragerNormPoly_eval {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (hgNz : g.isZero = false) (hgDeg : 1 ≤ g.natDegree) (hgMon : g.leadingCoeff = 1)
    (D : Nat) (hD : m.natDegree * g.natDegree ≤ D) (s : K) :
    let E := monogenicFieldExt hK m hNz hDeg hIrred
    let α := monogenicGen hK m hNz hDeg hIrred
    let n := m.natDegree * g.natDegree
    let N_Y := tragerNormPoly hK m hNz hDeg hIrred g D n
    let N_s := polyNorm E (shiftPoly (AlgElem.smul s α) g)
    (∀ i : Fin n, (N_Y.coeff ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).eval s = monicLowerCoeffs N_s n i) ∧
    (N_Y.coeff ⟨n, Nat.lt_succ_self n⟩).eval s = 1 := by
  dsimp only
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let hE := charZero_finFieldExt hK E
  let α := monogenicGen hK m hNz hDeg hIrred
  let d := m.natDegree
  let k := g.natDegree
  let n := d * k
  have hnPos : 1 ≤ n := Nat.mul_le_mul hDeg hgDeg
  have hkLeN : k ≤ n := by have h := Nat.mul_le_mul_right k hDeg; rw [Nat.one_mul] at h; exact h
  let mc := monicLowerCoeffs (makeMonic m) d
  let YRing := TruncPoly K D
  let A := TruncPoly YRing n
  let T_ring := TruncPoly A (d + k)
  let q_T := tragerQPoly hK m hNz hDeg hIrred g D n
  let qList := tragerQList hK m hNz hDeg hIrred g D n
  let M_Y := tragerNormMatrix hK m hNz hDeg hIrred g D n
  let N_Y := tragerNormPoly hK m hNz hDeg hIrred g D n
  have hQ_props := tragerQPoly_props hK m hNz hDeg hIrred g D n
  have hMY_bideg := tragerNormMatrix_bideg hK m hNz hDeg hIrred g D n
  have hNY_bideg := tragerNormPoly_bideg hK m hNz hDeg hIrred g D n
  let g_s := shiftPoly (AlgElem.smul s α) g
  let N_s := polyNorm E g_s
  have hGsProps := shiftPoly_monic_degree hE (AlgElem.smul s α) g hgNz hgMon
  have hNsProps := polyNorm_monic_degree hK m hNz hDeg hIrred g_s hGsProps.1 hGsProps.2.2
  have hNsDeg : N_s.natDegree = n := by rw [hNsProps.2.1, hGsProps.2.1]
  have hEvAt : ∀ t : K, sumFin (fun r : Fin (n + 1) => (N_Y.coeff r).eval s * t ^ r.val) = N_s.eval t := by
    intro t
    let evX : A → YRing := fun a => a.eval (TruncPoly.const t)
    let evTS : A → K := fun a => (evX a).eval s
    have hEvX_zero : evX 0 = 0 := by
      unfold evX TruncPoly.eval; apply sumFin_zero_lift; intro i
      rw [TruncPoly.coeff_zero, zero_mul]
    have hEvX_deg : ∀ {a : A} {by_ : Nat}, (∀ ix, (a.coeff ix).HasDegLe by_) → (evX a).HasDegLe by_ := by
      intro a by_ hY
      have hConstPow : ∀ r : Nat, ((TruncPoly.const (D := D) t) ^ r).HasDegLe 0 := by
        intro r
        induction r with
        | zero =>
            rw [pow_zero]
            exact fun u hu => by change (1 : YRing).coeff u = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)]
        | succ r ihr =>
            rw [pow_succ]
            have hC0 : (TruncPoly.const (D := D) t).HasDegLe 0 := fun u hu => by
              rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
            have hM := TruncPoly.hasDegLe_mul ihr hC0
            exact fun u hu => hM u (by omega0)
      exact truncPoly_sumFin_hasDegLe _ fun ix => by
        have hM := TruncPoly.hasDegLe_mul (hY ix) (hConstPow ix.val)
        exact fun u hu => hM u (by omega0)
    have hEvTS_add : ∀ a b : A, evTS (a + b) = evTS a + evTS b := fun a b => by
      dsimp only [evTS, evX]; rw [TruncPoly.eval_add, TruncPoly.eval_add]
    have hEvTS_neg : ∀ a : A, evTS (-a) = -evTS a := fun a => by
      dsimp only [evTS, evX]; rw [TruncPoly.eval_neg, TruncPoly.eval_neg]
    have hEvTS_zero : evTS 0 = 0 := by
      dsimp only [evTS]; rw [hEvX_zero]; unfold TruncPoly.eval
      exact sumFin_zero_lift _ fun i => by rw [TruncPoly.coeff_zero, zero_mul]
    have hEvTS_ofK : ∀ c : K, evTS (TruncPoly.const (TruncPoly.const c)) = c := fun c => by
      dsimp only [evTS, evX]; rw [TruncPoly.eval_const, TruncPoly.eval_const]
    have hEvTS_mul : ∀ {a b : A} {bx1 bx2 by1 by2 : Nat},
        HasBiDeg a bx1 by1 → HasBiDeg b bx2 by2 → bx1 + bx2 ≤ n → by1 + by2 ≤ D →
        evTS (a * b) = evTS a * evTS b := fun ha hb hbx hby => by
      dsimp only [evTS, evX]
      rw [TruncPoly.eval_mul_of_hasDegLe ha.1 hb.1 hbx,
        TruncPoly.eval_mul_of_hasDegLe (hEvX_deg ha.2) (hEvX_deg hb.2) hby]
    have hLHS : sumFin (fun r : Fin (n + 1) => (N_Y.coeff r).eval s * t ^ r.val) = evTS N_Y := by
      change _ = (sumFin fun r : Fin (n + 1) => N_Y.coeff r * TruncPoly.const t ^ r.val).eval s
      rw [truncPoly_eval_sumFin]
      apply sumFin_congr; intro r
      have hConstPow : ∀ m0 : Nat,
          ((TruncPoly.const (D := D) t) ^ m0).HasDegLe 0 ∧ ((TruncPoly.const (D := D) t) ^ m0).eval s = t ^ m0 := by
        intro m0
        induction m0 with
        | zero =>
            rw [pow_zero, pow_zero]
            exact ⟨fun u hu => by change (1 : YRing).coeff u = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
              TruncPoly.eval_one s⟩
        | succ m0 ihm =>
            rw [pow_succ, pow_succ]
            have hC0 : (TruncPoly.const (D := D) t).HasDegLe 0 := fun u hu => by
              rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
            exact ⟨fun u hu => TruncPoly.hasDegLe_mul ihm.1 hC0 u (by omega0), by
              rw [TruncPoly.eval_mul_of_hasDegLe ihm.1 hC0 (Nat.zero_le D), ihm.2, TruncPoly.eval_const]⟩
      rw [TruncPoly.eval_mul_of_hasDegLe (hNY_bideg.2 r) (hConstPow r.val).1 (by omega0), (hConstPow r.val).2]
    rw [hLHS]
    have hDetX := (TruncPoly.eval_ringDet_of_hasDegLe k M_Y (fun i j => (hMY_bideg i j).1) (Nat.le_refl n)).2
      (TruncPoly.const t)
    have hDetY := (TruncPoly.eval_ringDet_of_hasDegLe k (fun i j => evX (M_Y i j))
      (fun i j => hEvX_deg (hMY_bideg i j).2) hD).2 s
    have hEvDet : evTS N_Y = ringDet (fun i j => evTS (M_Y i j)) := by
      dsimp only [evTS, evX, N_Y, tragerNormPoly]; rw [hDetX]; exact hDetY
    rw [hEvDet]
    let C_A : Fin d → Fin d → A := companionMatrix fun i => TruncPoly.const (TruncPoly.const (mc i))
    have hCA_bideg : ∀ i j : Fin d, HasBiDeg (C_A i j) 0 0 := fun i j => by
      unfold C_A companionMatrix
      by_cases h1 : j.val + 1 = d
      · rw [ite_eq_left h1]; exact hasBiDeg_neg (hasBiDeg_ofK (mc i))
      · rw [ite_eq_right h1]
        by_cases h2 : i.val = j.val + 1
        · rw [ite_eq_left h2]; exact hasBiDeg_ofK 1
        · rw [ite_eq_right h2]; exact hasBiDeg_zero 0 0
    have hMatEv : ∀ i j : Fin d, evTS (M_Y i j) = evalAscMatrix (qList.map evTS) (companionMatrix mc) i j := by
      have hGen : ∀ (ls : List A), (∀ a ∈ ls, HasBiDeg a k k) →
          (∀ i j : Fin d, HasBiDeg (evalAscMatrix ls C_A i j) k k) ∧
          (∀ i j : Fin d, evTS (evalAscMatrix ls C_A i j) = evalAscMatrix (ls.map evTS) (companionMatrix mc) i j) := by
        intro ls
        induction ls with
        | nil => intro _; exact ⟨fun _ _ => hasBiDeg_zero k k, fun _ _ => hEvTS_zero⟩
        | cons a as ih =>
            intro hMem
            have hSub := ih (fun b hb => hMem b (List.mem_cons_of_mem a hb))
            have hSumEvTS : ∀ {m0 : Nat} (f : Fin m0 → A), evTS (sumFin f) = sumFin fun r => evTS (f r) := by
              intro m0
              induction m0 with
              | zero => intro _; exact hEvTS_zero
              | succ m0 ihm => intro f; rw [sumFin_succ, sumFin_succ, hEvTS_add, ihm]
            refine ⟨fun i j => ?_, fun i j => ?_⟩
            · unfold evalAscMatrix ringMatAdd ringMatSmul ringMatId ringMatMul
              apply hasBiDeg_add
              · by_cases hij : i = j
                · rw [ite_eq_left hij, mul_one]; exact hMem a List.mem_cons_self
                · rw [ite_eq_right hij, mul_zero]; exact hasBiDeg_zero k k
              · apply hasBiDeg_sumFin; intro u
                exact hasBiDeg_mono (hasBiDeg_mul (hCA_bideg i u) (hSub.1 u j)) (by omega0) (by omega0)
            · rw [List.map_cons]; unfold evalAscMatrix ringMatAdd ringMatSmul ringMatId ringMatMul
              rw [hEvTS_add, hSumEvTS]
              apply congrArg₂ (· + ·)
              · by_cases hij : i = j
                · rw [ite_eq_left hij, ite_eq_left hij, mul_one, mul_one]
                · rw [ite_eq_right hij, ite_eq_right hij, mul_zero, mul_zero, hEvTS_zero]
              · apply sumFin_congr; intro u
                rw [hEvTS_mul (hCA_bideg i u) (hSub.1 u j) (by rw [Nat.zero_add]; exact hkLeN)
                  (by rw [Nat.zero_add]; exact Nat.le_trans hkLeN hD), hSub.2 u j]
                apply congrArg (· * _); unfold C_A companionMatrix
                by_cases h1 : u.val + 1 = d
                · rw [ite_eq_left h1, ite_eq_left h1, hEvTS_neg, hEvTS_ofK]
                · rw [ite_eq_right h1, ite_eq_right h1]
                  by_cases h2 : i.val = u.val + 1
                  · rw [ite_eq_left h2, ite_eq_left h2]
                    have hOneA : (1 : A) = TruncPoly.const (TruncPoly.const (1 : K)) := by
                      apply TruncPoly.ext; intro ix; rw [TruncPoly.coeff_one, TruncPoly.coeff_const]
                      by_cases h0 : ix.val = 0
                      · rw [ite_eq_left h0, ite_eq_left h0]; apply TruncPoly.ext; intro iy
                        rw [TruncPoly.coeff_one, TruncPoly.coeff_const]
                      · rw [ite_eq_right h0, ite_eq_right h0]
                    rw [hOneA]; exact hEvTS_ofK 1
                  · rw [ite_eq_right h2, ite_eq_right h2, hEvTS_zero]
      exact (hGen qList fun a ha => by obtain ⟨r, rfl⟩ := mem_ofFn.mp ha; exact hQ_props.2 _).2
    let Φq : AlgElem E.toFinAlgebra :=
      sumFin fun r : Fin (d + k + 1) => AlgElem.smul (evTS (q_T.coeff r)) (α ^ r.val)
    have hPhi_qT : Φq = g_s.eval (AlgElem.scalar t) :=
      tragerQPoly_eval_alg hK m hNz hDeg hIrred g hgNz hgDeg hgMon D hD s t
    have hLeftMulPhi : ∀ i j : Fin d,
        evalAscMatrix (qList.map evTS) (companionMatrix mc) i j = leftMulMatrix E Φq i j := by
      have hL_add : ∀ (a b : AlgElem E.toFinAlgebra) (i j : Fin d),
          leftMulMatrix E (a + b) i j = leftMulMatrix E a i j + leftMulMatrix E b i j := fun a b i j => by
        rw [leftMulMatrix_apply, leftMulMatrix_apply, leftMulMatrix_apply, add_mul, AlgElem.add_val, vecAdd_apply]
      have hL_smul : ∀ (c : K) (a : AlgElem E.toFinAlgebra) (i j : Fin d),
          leftMulMatrix E (AlgElem.smul c a) i j = c * leftMulMatrix E a i j := fun c a i j => by
        rw [leftMulMatrix_apply, leftMulMatrix_apply, AlgElem.smul_mul_left, AlgElem.smul_val, vecSmul_apply]
      have hL_mul : ∀ (a b : AlgElem E.toFinAlgebra) (i j : Fin d),
          leftMulMatrix E (a * b) i j =
            ringMatMul (fun r u => leftMulMatrix E a r u) (fun r u => leftMulMatrix E b r u) i j := by
        intro a b i j; unfold ringMatMul; rw [leftMulMatrix_apply]
        have hB := AlgElem.eq_sumFin_basisVec (b * AlgElem.basisVec j)
        have hDist : ∀ {m0 : Nat} (f : Fin m0 → AlgElem E.toFinAlgebra), a * sumFin f = sumFin fun u => a * f u := by
          intro m0
          induction m0 with
          | zero => intro _; exact mul_zero a
          | succ m0 ihm => intro f; rw [sumFin_succ, sumFin_succ, mul_add, ihm]
        have hAB : (a * b) * AlgElem.basisVec j =
            sumFin fun u : Fin d => AlgElem.smul ((b * AlgElem.basisVec j).val u) (a * AlgElem.basisVec u) := by
          conv_lhs => rw [mul_assoc, hB, hDist]
          apply sumFin_congr; intro u; exact AlgElem.smul_mul_right _ _ _
        rw [hAB, sumFin_algElem_val_lift]; apply sumFin_congr; intro u
        dsimp only; rw [AlgElem.smul_val, vecSmul_apply, leftMulMatrix_apply, leftMulMatrix_apply, mul_comm]
      have hL_zero : ∀ i j : Fin d, leftMulMatrix E 0 i j = 0 := fun i j => by
        rw [leftMulMatrix_apply, zero_mul, AlgElem.zero_val, vecZero_apply]
      have hL_one : ∀ i j : Fin d, leftMulMatrix E 1 i j = ringMatId i j := fun i j => by
        rw [leftMulMatrix_apply, one_mul, AlgElem.basisVec_val, unitVec_apply]; rfl
      have hL_alpha := leftMulMatrix_monogenicGen_eq_companion hK m hNz hDeg hIrred
      have hGenFn : ∀ (s0 : Nat) (w : Fin s0 → K) (i j : Fin d),
          evalAscMatrix (List.ofFn w) (companionMatrix mc) i j =
            leftMulMatrix E (sumFin fun r : Fin s0 => AlgElem.smul (w r) (α ^ r.val)) i j := by
        intro s0
        induction s0 with
        | zero => intro _ i j; exact (hL_zero i j).symm
        | succ s0 ihs =>
            intro w i j; rw [ofFn_succ, sumFin_succ]
            have hStep : sumFin (fun r : Fin s0 => AlgElem.smul (w r.succ) (α ^ r.succ.val)) =
                α * sumFin (fun r : Fin s0 => AlgElem.smul (w r.succ) (α ^ r.val)) := by
              have hDist :
                  ∀ {m0 : Nat} (f : Fin m0 → AlgElem E.toFinAlgebra), α * sumFin f = sumFin fun u => α * f u := by
                intro m0
                induction m0 with
                | zero => intro _; exact mul_zero α
                | succ m0 ihm => intro f; rw [sumFin_succ, sumFin_succ, mul_add, ihm]
              rw [hDist]; apply sumFin_congr; intro r
              rw [← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul]
              change AlgElem.scalar (w r.succ) * α ^ (r.val + 1) = α * (AlgElem.scalar (w r.succ) * α ^ r.val)
              rw [pow_succ]; ring1
            have hPow0 : AlgElem.smul (w 0) (α ^ (0 : Fin (s0 + 1)).val) = AlgElem.smul (w 0) 1 := by
              change AlgElem.smul (w 0) (α ^ 0) = _; rw [pow_zero]
            rw [hPow0, hStep, hL_add, hL_smul, hL_one, hL_mul]
            unfold evalAscMatrix ringMatAdd ringMatSmul; congr 1; unfold ringMatMul
            apply sumFin_congr; intro u; dsimp only; rw [hL_alpha i u, ihs (fun r => w r.succ) u j]
      intro i j
      rw [show qList.map evTS = List.ofFn fun r : Fin (d + k) => evTS (q_T.coeff ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) from
        list_map_ofFn_lift evTS _, hGenFn (d + k) _ i j]
      have hPhiTrunc : (sumFin fun r : Fin (d + k) =>
            AlgElem.smul (evTS (q_T.coeff ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)) (α ^ r.val)) = Φq := by
        dsimp only [Φq]; rw [sumFin_splitLast]
        have hLast0 : q_T.coeff ⟨d + k, Nat.lt_succ_self (d + k)⟩ = 0 :=
          hQ_props.1 ⟨d + k, Nat.lt_succ_self (d + k)⟩ (by change d + k - 1 < d + k; omega0)
        rw [hLast0, hEvTS_zero, ← AlgElem.scalar_mul_eq_smul, AlgElem.scalar_zero, zero_mul, add_zero]
      rw [hPhiTrunc]
    rw [ringDet_congr _ _ (fun i j => (hMatEv i j).trans (hLeftMulPhi i j)), hPhi_qT,
      eval_polyNorm hK E g_s t, fieldExtNorm_eq_scalarDeterminant, ringDet_eq_scalarDeterminant]
    apply Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant_congr
    intro i j; exact Purelib.LinearAlgebra.Matrix.matrixOfFn_apply _ i j
  let pLHS : DensePolynomial K := polyOfAscCoeffs fun r : Fin (n + 1) => (N_Y.coeff r).eval s
  let pRHS : DensePolynomial K := polyOfAscCoeffs fun r : Fin (n + 1) =>
    if hlt : r.val < n then monicLowerCoeffs N_s n ⟨r.val, hlt⟩ else 1
  have hEqEv : ∀ t : K, pLHS.eval t = pRHS.eval t := fun t => by
    dsimp only [pLHS, pRHS]
    rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, hEvAt t, ← evalPolyRing_id N_s t,
      evalPolyRing_of_monicLowerCoeffs hK (RingMap.id K) hNsProps.1 hNsProps.2.2 t,
      sumFin_splitLast, dite_eq_right (Nat.lt_irrefl n), one_mul]
    rw [add_comm (t ^ N_s.natDegree)]
    have hGen : ∀ (a : Nat) (ha : a = n),
        (sumFin fun i : Fin a => (RingMap.id K).toFun (monicLowerCoeffs N_s a i) * t ^ i.val) + t ^ a =
        (sumFin fun i : Fin n => (if hlt : i.val < n then monicLowerCoeffs N_s n ⟨i.val, hlt⟩ else 1) * t ^ i.val) +
          t ^ n := by
      intro a ha; subst ha; congr 1; apply sumFin_congr; intro i; rw [dite_eq_left i.isLt]; rfl
    exact hGen N_s.natDegree hNsDeg
  have hCoeffEq : ∀ r : Fin (n + 1),
      (N_Y.coeff r).eval s = if hlt : r.val < n then monicLowerCoeffs N_s n ⟨r.val, hlt⟩ else 1 := by
    let u : Purelib.Data.Vector K (n + 1) := vectorOfFn fun r => (N_Y.coeff r).eval s
    let v : Purelib.Data.Vector K (n + 1) := vectorOfFn fun r =>
      if hlt : r.val < n then monicLowerCoeffs N_s n ⟨r.val, hlt⟩ else 1
    have hUV : u = v := vecOfPoly_polyOfVec_eq hK (n + 1) u v fun t => by
      unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs]
      have hL : (sumFin fun r : Fin (n + 1) => u r * t ^ r.val) = pLHS.eval t := by
        dsimp only [pLHS]; rw [eval_polyOfAscCoeffs]; apply sumFin_congr; intro r; rw [vectorOfFn_apply]
      have hR : (sumFin fun r : Fin (n + 1) => v r * t ^ r.val) = pRHS.eval t := by
        dsimp only [pRHS]; rw [eval_polyOfAscCoeffs]; apply sumFin_congr; intro r; rw [vectorOfFn_apply]
      rw [hL, hR]; exact hEqEv t
    intro r
    have hAt := congrArg (fun w : Purelib.Data.Vector K (n + 1) => w r) hUV
    rw [vectorOfFn_apply, vectorOfFn_apply] at hAt; exact hAt
  refine ⟨fun i => ?_, ?_⟩
  · have h := hCoeffEq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩; rw [dite_eq_left i.isLt] at h; exact h
  · have h := hCoeffEq ⟨n, Nat.lt_succ_self n⟩; rw [dite_eq_right (Nat.lt_irrefl n)] at h; exact h

/-- Step (B): Mapping `tragerNormPoly` into an `IteratedSplitWitness` yields `newtonCoeff` of `β_{j,i} + Y * α_j`. -/
private theorem tragerNormPoly_split {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (hgDeg : 1 ≤ g.natDegree) (D : Nat)
    (W : IteratedSplitWitness hK m hNz hDeg hIrred g) :
    let := W.commRing
    let d := m.natDegree
    let k := g.natDegree
    let n := d * k
    let jOf : Fin n → Fin d := fun a =>
      ⟨a.val / k, div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm d k))⟩
    let iOf : Fin n → Fin k := fun a => ⟨a.val % k, Nat.mod_lt _ hgDeg⟩
    let rootsY : Fin n → TruncPoly W.Carrier D := fun a =>
      TruncPoly.const (W.beta (jOf a) (iOf a)) + TruncPoly.varY * TruncPoly.const (W.alpha (jOf a))
    ∀ r : Fin (n + 1),
      (TruncPoly.mapRingMap D W.ringMap).toFun ((tragerNormPoly hK m hNz hDeg hIrred g D n).coeff r) =
        newtonCoeff rootsY n (Nat.le_refl n) r.val := by
  dsimp only
  let := W.commRing
  let d := m.natDegree
  let k := g.natDegree
  let n := d * k
  let mc := monicLowerCoeffs (makeMonic m) d
  let YRing := TruncPoly K D
  let A := TruncPoly YRing n
  let T_ring := TruncPoly A (d + k)
  let YW := TruncPoly W.Carrier D
  let AW := TruncPoly YW n
  let ψY : RingMap YRing YW := TruncPoly.mapRingMap D W.ringMap
  let ψA : RingMap A AW := TruncPoly.mapRingMap n ψY
  let ofW : RingMap W.Carrier AW := (TruncPoly.constMap YW n).comp (TruncPoly.constMap W.Carrier D)
  let q_T := tragerQPoly hK m hNz hDeg hIrred g D n
  let qList := tragerQList hK m hNz hDeg hIrred g D n
  let N_Y := tragerNormPoly hK m hNz hDeg hIrred g D n
  have hQ_props := tragerQPoly_props hK m hNz hDeg hIrred g D n
  let jOf : Fin n → Fin d := fun a =>
    ⟨a.val / k, div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm d k))⟩
  let iOf : Fin n → Fin k := fun a => ⟨a.val % k, Nat.mod_lt _ hgDeg⟩
  let rootsY : Fin n → YW := fun a =>
    TruncPoly.const (W.beta (jOf a) (iOf a)) + TruncPoly.varY * TruncPoly.const (W.alpha (jOf a))
  have hCompOfK : ∀ c : K, ψA.toFun (TruncPoly.const (TruncPoly.const c)) = ofW.toFun (W.ringMap.toFun c) := fun c => by
    apply TruncPoly.ext; intro ix
    rw [truncPoly_mapRingMap_coeff]
    change ψY.toFun ((TruncPoly.const (TruncPoly.const c)).coeff ix) =
      (TruncPoly.const (TruncPoly.const (W.ringMap.toFun c))).coeff ix
    rw [TruncPoly.coeff_const, TruncPoly.coeff_const]; by_cases h0 : ix.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0]; apply TruncPoly.ext; intro iy
      rw [truncPoly_mapRingMap_coeff, TruncPoly.coeff_const, TruncPoly.coeff_const]; by_cases hy : iy.val = 0
      · rw [ite_eq_left hy, ite_eq_left hy]
      · rw [ite_eq_right hy, ite_eq_right hy, W.ringMap.map_zero]
    · rw [ite_eq_right h0, ite_eq_right h0, ψY.map_zero]
  have hDetMap : ψA.toFun N_Y =
      ringDet (evalAscMatrix (qList.map ψA.toFun) (companionMatrix fun i => ofW.toFun (W.ringMap.toFun (mc i)))) := by
    change ψA.toFun (ringDet (tragerNormMatrix hK m hNz hDeg hIrred g D n)) = _
    rw [ringDet_map ψA.toFun ψA.map_zero ψA.map_one ψA.map_add ψA.map_neg ψA.map_mul]
    apply ringDet_congr; intro i j
    change ψA.toFun (evalAscMatrix qList _ i j) = _
    rw [evalAscMatrix_map ψA]
    apply evalAscMatrix_congr; intro r u; unfold companionMatrix
    by_cases h1 : u.val + 1 = d
    · rw [ite_eq_left h1, ite_eq_left h1, ψA.map_neg, hCompOfK]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : r.val = u.val + 1
      · rw [ite_eq_left h2, ite_eq_left h2, ψA.map_one]
      · rw [ite_eq_right h2, ite_eq_right h2, ψA.map_zero]
  have hSplitAW : ∀ i : Fin d, ofW.toFun (W.ringMap.toFun (mc i)) =
      newtonCoeff (fun j => ofW.toFun (W.alpha j)) d (Nat.le_refl d) i.val := fun i => by
    rw [W.alpha_splits i, map_newtonCoeff ofW W.alpha d (Nat.le_refl d) i.val]
  have hProdDet : ψA.toFun N_Y =
      ringProdFin fun j : Fin d => evalAscRing (qList.map ψA.toFun) (ofW.toFun (W.alpha j)) := by
    rw [hDetMap]
    exact ringDet_evalAsc_companion (r := fun j => ofW.toFun (W.alpha j))
      (c := fun i => ofW.toFun (W.ringMap.toFun (mc i))) hSplitAW (qList.map ψA.toFun)
  let varXW : AW := TruncPoly.varY
  let varYW : AW := TruncPoly.const TruncPoly.varY
  have hFactorJ : ∀ j : Fin d,
      evalAscRing (qList.map ψA.toFun) (ofW.toFun (W.alpha j)) =
        ringProdFin fun i : Fin k =>
          varXW - TruncPoly.const (TruncPoly.const (W.beta j i) + TruncPoly.varY * TruncPoly.const (W.alpha j)) := by
    intro j
    let αj : AW := ofW.toFun (W.alpha j)
    let mapT : RingMap T_ring (TruncPoly AW (d + k)) := TruncPoly.mapRingMap (d + k) ψA
    have hEvEq : evalAscRing (qList.map ψA.toFun) αj = (mapT.toFun q_T).eval αj := by
      have hML : qList.map ψA.toFun =
          List.ofFn fun r : Fin (d + k) => (mapT.toFun q_T).coeff ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ := by
        rw [show qList.map ψA.toFun =
            List.ofFn fun r : Fin (d + k) => ψA.toFun (q_T.coeff ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) from
          list_map_ofFn_lift ψA.toFun _]
        exact list_ofFn_congr_lift _ _ fun r => (truncPoly_mapRingMap_coeff (d + k) ψA q_T _).symm
      rw [hML, evalAscRing_eq_sumFin]
      unfold TruncPoly.eval; rw [sumFin_splitLast]
      have hLast0 : (mapT.toFun q_T).coeff ⟨d + k, Nat.lt_succ_self (d + k)⟩ = 0 := by
        rw [truncPoly_mapRingMap_coeff,
          hQ_props.1 ⟨d + k, Nat.lt_succ_self (d + k)⟩ (by change d + k - 1 < d + k; omega0), ψA.map_zero]
      rw [hLast0, zero_mul, add_zero]
    rw [hEvEq]
    have hMapDeg : ∀ {p : T_ring} {b : Nat}, p.HasDegLe b → (mapT.toFun p).HasDegLe b := by
      intro p b hp r hr; rw [truncPoly_mapRingMap_coeff, hp r hr, ψA.map_zero]
    have hMapConst : ∀ a : A, mapT.toFun (TruncPoly.const a) = TruncPoly.const (ψA.toFun a) := fun a => by
      apply TruncPoly.ext; intro r; rw [truncPoly_mapRingMap_coeff, TruncPoly.coeff_const, TruncPoly.coeff_const]
      by_cases h0 : r.val = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0, ψA.map_zero]
    have hMapVarT : mapT.toFun TruncPoly.varY = TruncPoly.varY := by
      apply TruncPoly.ext; intro r; rw [truncPoly_mapRingMap_coeff, TruncPoly.coeff_varY, TruncPoly.coeff_varY]
      by_cases h1 : r.val = 1
      · rw [ite_eq_left h1, ite_eq_left h1, ψA.map_one]
      · rw [ite_eq_right h1, ite_eq_right h1, ψA.map_zero]
    have hMapVarX : ψA.toFun TruncPoly.varY = varXW := by
      apply TruncPoly.ext; intro ix; rw [truncPoly_mapRingMap_coeff, TruncPoly.coeff_varY, TruncPoly.coeff_varY]
      by_cases h1 : ix.val = 1
      · rw [ite_eq_left h1, ite_eq_left h1, ψY.map_one]
      · rw [ite_eq_right h1, ite_eq_right h1, ψY.map_zero]
    have hMapVarY : ψA.toFun (TruncPoly.const TruncPoly.varY) = varYW := by
      apply TruncPoly.ext; intro ix; rw [truncPoly_mapRingMap_coeff, TruncPoly.coeff_const, TruncPoly.coeff_const]
      by_cases h0 : ix.val = 0
      · rw [ite_eq_left h0, ite_eq_left h0]; apply TruncPoly.ext; intro iy
        rw [truncPoly_mapRingMap_coeff, TruncPoly.coeff_varY, TruncPoly.coeff_varY]
        by_cases h1 : iy.val = 1
        · rw [ite_eq_left h1, ite_eq_left h1, W.ringMap.map_one]
        · rw [ite_eq_right h1, ite_eq_right h1, W.ringMap.map_zero]
      · rw [ite_eq_right h0, ite_eq_right h0, ψY.map_zero]
    let Z_T : T_ring :=
      TruncPoly.const TruncPoly.varY - TruncPoly.const (TruncPoly.const TruncPoly.varY) * TruncPoly.varY
    have hZDeg : (mapT.toFun Z_T).HasDegLe 1 := by
      have hCY :
          (TruncPoly.const (D := d + k) (TruncPoly.const (D := n) (TruncPoly.varY (D := D) : YRing))).HasDegLe 0 :=
        fun r hr => by rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
      have hVT : (TruncPoly.varY (D := d + k) : T_ring).HasDegLe 1 := fun r hr => by
        rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
      have hPD : (TruncPoly.const (D := d + k) (TruncPoly.const (D := n) (TruncPoly.varY (D := D) : YRing)) *
          (TruncPoly.varY (D := d + k) : T_ring)).HasDegLe 1 := by
        have h := TruncPoly.hasDegLe_mul hCY hVT; rw [Nat.zero_add] at h; exact h
      apply hMapDeg; intro r hr
      dsimp only [Z_T]; rw [sub_eq_add_neg, TruncPoly.coeff_add, TruncPoly.coeff_neg, TruncPoly.coeff_const,
        ite_eq_right (by omega0), hPD r hr, neg_zero, add_zero]
    have hEvZ : (mapT.toFun Z_T).eval αj = varXW - varYW * αj := by
      dsimp only [Z_T]
      rw [mapT.map_sub, mapT.map_mul, hMapConst, hMapConst, hMapVarT, hMapVarX, hMapVarY]
      change (TruncPoly.const varXW + -(TruncPoly.const varYW * TruncPoly.varY)).eval αj = _
      have hC0 : (TruncPoly.const (D := d + k) varYW).HasDegLe 0 := fun r hr => by
        rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
      have hV1 : (TruncPoly.varY (D := d + k) : TruncPoly AW (d + k)).HasDegLe 1 := fun r hr => by
        rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
      rw [TruncPoly.eval_add, TruncPoly.eval_neg, TruncPoly.eval_const,
        TruncPoly.eval_mul_of_hasDegLe hC0 hV1 (by omega0), TruncPoly.eval_const,
        TruncPoly.eval_varY (by omega0)]; ring1
    have hEvZPow : ∀ (m0 : Nat) (hm : m0 ≤ k),
        (mapT.toFun (Z_T ^ m0)).HasDegLe m0 ∧ (mapT.toFun (Z_T ^ m0)).eval αj = (varXW - varYW * αj) ^ m0 := by
      intro m0
      induction m0 with
      | zero =>
          intro _; rw [pow_zero, pow_zero, mapT.map_one]
          exact ⟨fun r hr => by rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
            TruncPoly.eval_one αj⟩
      | succ m0 ihm =>
          intro hm; have hRec := ihm (Nat.le_of_succ_le hm)
          rw [pow_succ, pow_succ, mapT.map_mul]
          exact ⟨TruncPoly.hasDegLe_mul hRec.1 hZDeg, by
            rw [TruncPoly.eval_mul_of_hasDegLe hRec.1 hZDeg (by omega0), hRec.2, hEvZ]⟩
    have hEvVarTPow : ∀ (r : Nat) (hr : r ≤ d + k),
        (mapT.toFun ((TruncPoly.varY (D := d + k) : T_ring) ^ r)).HasDegLe r ∧
        (mapT.toFun ((TruncPoly.varY (D := d + k) : T_ring) ^ r)).eval αj = αj ^ r := by
      intro r
      induction r with
      | zero =>
          intro _; rw [pow_zero, pow_zero, mapT.map_one]
          exact ⟨fun u hu => by rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
            TruncPoly.eval_one αj⟩
      | succ r ihr =>
          intro hr; have hRec := ihr (Nat.le_of_succ_le hr)
          have hV1 : (TruncPoly.varY (D := d + k) : TruncPoly AW (d + k)).HasDegLe 1 := fun u hu => by
            rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
          rw [pow_succ, pow_succ, mapT.map_mul, hMapVarT]
          exact ⟨TruncPoly.hasDegLe_mul hRec.1 hV1, by
            rw [TruncPoly.eval_mul_of_hasDegLe hRec.1 hV1 hr, hRec.2, TruncPoly.eval_varY (by omega0)]⟩
    have hSumM : ∀ {m0 : Nat} (f : Fin m0 → T_ring), mapT.toFun (sumFin f) = sumFin fun r => mapT.toFun (f r) := by
      intro m0
      induction m0 with
      | zero => intro _; exact mapT.map_zero
      | succ m0 ihm => intro f; rw [sumFin_succ, sumFin_succ, mapT.map_add, ihm]
    let polyT : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra → T_ring := fun c =>
      sumFin fun r : Fin d => TruncPoly.const (TruncPoly.const (TruncPoly.const (c.val r))) * TruncPoly.varY ^ r.val
    have hEvPolyT : ∀ c : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra,
        (mapT.toFun (polyT c)).HasDegLe (d - 1) ∧
        (mapT.toFun (polyT c)).eval αj =
          ofW.toFun ((monogenicRingMap hK m hNz hDeg hIrred W.ringMap (W.alpha j) (W.alpha_roots j)).toFun c) := by
      intro c
      have hTerm : ∀ r : Fin d,
          (mapT.toFun (TruncPoly.const (D := d + k) (TruncPoly.const (TruncPoly.const (c.val r))) *
            TruncPoly.varY ^ r.val)).HasDegLe (d - 1) ∧
          (mapT.toFun (TruncPoly.const (D := d + k) (TruncPoly.const (TruncPoly.const (c.val r))) *
            TruncPoly.varY ^ r.val)).eval αj = ofW.toFun (W.ringMap.toFun (c.val r) * W.alpha j ^ r.val) := by
        intro r
        have hC0 : (TruncPoly.const (D := d + k) (ofW.toFun (W.ringMap.toFun (c.val r)))).HasDegLe 0 := fun u hu => by
          rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
        have hVP := hEvVarTPow r.val (by omega0)
        rw [mapT.map_mul, hMapConst, hCompOfK]
        refine ⟨fun u hu => TruncPoly.hasDegLe_mul hC0 hVP.1 u (by omega0), by
          rw [TruncPoly.eval_mul_of_hasDegLe hC0 hVP.1 (by omega0), TruncPoly.eval_const, hVP.2,
            ofW.map_mul, ofW.map_pow]⟩
      have hMapSumW :
          ∀ {m0 : Nat} (f : Fin m0 → W.Carrier), ofW.toFun (sumFin f) = sumFin fun r => ofW.toFun (f r) := by
        intro m0
        induction m0 with
        | zero => intro _; exact ofW.map_zero
        | succ m0 ihm => intro f; rw [sumFin_succ, sumFin_succ, ofW.map_add, ihm]
      dsimp only [polyT]; rw [hSumM, truncPoly_eval_sumFin]
      refine ⟨truncPoly_sumFin_hasDegLe _ (fun r => (hTerm r).1), ?_⟩
      rw [sumFin_congr (fun r => (hTerm r).2), ← hMapSumW, monogenicRingMap_eq_evalAsc, evalAscRing_eq_sumFin]
    dsimp only [q_T, tragerQPoly]
    rw [mapT.map_add, TruncPoly.eval_add, (hEvZPow k (Nat.le_refl k)).2, hSumM, truncPoly_eval_sumFin]
    have hTerms : sumFin (fun i : Fin k => (mapT.toFun (polyT (monicLowerCoeffs g k i) * Z_T ^ i.val)).eval αj) =
        sumFin (fun i : Fin k =>
          newtonCoeff (fun r => ofW.toFun (W.beta j r)) k (Nat.le_refl k) i.val * (varXW - varYW * αj) ^ i.val) := by
      apply sumFin_congr; intro i
      have hP := hEvPolyT (monicLowerCoeffs g k i)
      have hZi := hEvZPow i.val (Nat.le_of_lt i.isLt)
      rw [mapT.map_mul, TruncPoly.eval_mul_of_hasDegLe hP.1 hZi.1 (by omega0), hP.2, hZi.2,
        W.beta_splits j i, map_newtonCoeff ofW (W.beta j) k (Nat.le_refl k) i.val]
    rw [hTerms]
    have hFull := sumFin_splitLast (fun i : Fin (k + 1) =>
      newtonCoeff (fun r => ofW.toFun (W.beta j r)) k (Nat.le_refl k) i.val * (varXW - varYW * αj) ^ i.val)
    rw [newtonCoeff_diag, one_mul] at hFull
    rw [add_comm, ← hFull, eval_newtonCoeff]
    apply ringProdFin_congr; intro i
    have hEqC : TruncPoly.const (D := n) (TruncPoly.const (D := D) (W.beta j i) +
          TruncPoly.varY * TruncPoly.const (D := D) (W.alpha j)) =
        ofW.toFun (W.beta j i) + varYW * αj := by
      let cMap := TruncPoly.constMap YW n
      have hAdd := cMap.map_add (TruncPoly.const (D := D) (W.beta j i))
        (TruncPoly.varY * TruncPoly.const (D := D) (W.alpha j))
      have hMul := cMap.map_mul (TruncPoly.varY (D := D)) (TruncPoly.const (D := D) (W.alpha j))
      exact hAdd.trans (congrArg (ofW.toFun (W.beta j i) + ·) hMul)
    rw [hEqC]; ring1
  have hProdAll : ψA.toFun N_Y =
      sumFin fun r : Fin (n + 1) => TruncPoly.const (newtonCoeff rootsY n (Nat.le_refl n) r.val) * varXW ^ r.val := by
    rw [hProdDet, ringProdFin_congr _ _ hFactorJ, ringProdFin_reindex_mul d k]
    have hMapN : ∀ r : Fin (n + 1), TruncPoly.const (D := n) (newtonCoeff rootsY n (Nat.le_refl n) r.val) =
        newtonCoeff (fun a => TruncPoly.const (D := n) (rootsY a)) n (Nat.le_refl n) r.val := fun r =>
      map_newtonCoeff (TruncPoly.constMap YW n) rootsY n (Nat.le_refl n) r.val
    rw [sumFin_congr fun r : Fin (n + 1) => congrArg (· * varXW ^ r.val) (hMapN r), eval_newtonCoeff]
  intro r
  have hAt := congrArg (fun p : AW => p.coeff r) hProdAll
  rw [truncPoly_mapRingMap_coeff] at hAt
  rw [hAt, truncPoly_coeff_sumFin]
  calc sumFin (fun u : Fin (n + 1) =>
        (TruncPoly.const (newtonCoeff rootsY n (Nat.le_refl n) u.val) * varXW ^ u.val).coeff r)
      = sumFin (fun u : Fin (n + 1) => if u = r then newtonCoeff rootsY n (Nat.le_refl n) r.val else 0) := by
        apply sumFin_congr; intro u
        rw [truncPoly_varPow u.val (Nat.le_of_lt_succ u.isLt), TruncPoly.coeff_mul]
        calc sumFin (fun v : Fin (r.val + 1) =>
              (TruncPoly.const (newtonCoeff rootsY n (Nat.le_refl n) u.val)).coeff
                ⟨v.val, Nat.lt_of_lt_of_le v.isLt r.isLt⟩ *
              (TruncPoly.ofFn fun ix : Fin (n + 1) => if ix.val = u.val then (1 : YW) else 0).coeff
                ⟨r.val - v.val, Nat.lt_of_le_of_lt (Nat.sub_le r.val v.val) r.isLt⟩)
            = sumFin (fun v : Fin (r.val + 1) =>
                if v = ⟨0, Nat.zero_lt_succ r.val⟩ then
                  newtonCoeff rootsY n (Nat.le_refl n) u.val * (if r.val = u.val then 1 else 0)
                else 0) := by
              apply sumFin_congr; intro v; rw [TruncPoly.coeff_const, TruncPoly.coeff_ofFn]
              by_cases hv : v = ⟨0, Nat.zero_lt_succ r.val⟩
              · subst hv; rw [ite_eq_left rfl, ite_eq_left rfl]; change _ * (if r.val - 0 = u.val then 1 else 0) = _
                rw [Nat.sub_zero]
              · rw [ite_eq_right hv, ite_eq_right (fun h => hv (Fin.ext h)), zero_mul]
          _ = newtonCoeff rootsY n (Nat.le_refl n) u.val * (if r.val = u.val then 1 else 0) :=
              sumFin_ite_eq ⟨0, Nat.zero_lt_succ r.val⟩ _
          _ = if u = r then newtonCoeff rootsY n (Nat.le_refl n) r.val else 0 := by
              by_cases hur : u = r
              · subst hur; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
              · rw [ite_eq_right hur, ite_eq_right (fun h => hur (Fin.ext h.symm)), mul_zero]
    _ = newtonCoeff rootsY n (Nat.le_refl n) r.val := sumFin_ite_eq r _

/-- **Trager's constructive squarefree norm-shift existence theorem**:
For irreducible `m ∈ K[X]` (`d = deg m ≥ 1`) over `CharZeroField K`, `E = monogenicFieldExt hK m`,
and squarefree monic `g ∈ E[X]` (`k = deg g ≥ 1`), there exists `s ≤ (d * k)^3` such that
`polyNorm E (shiftPoly (s • α) g)` is squarefree in `K[X]`. -/
theorem exists_squarefree_norm_shift {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (hgNz : g.isZero = false) (hgDeg : 1 ≤ g.natDegree) (hgMon : g.leadingCoeff = 1)
    (hgSq : (gcd g (derivative g)).natDegree = 0) :
    let E := monogenicFieldExt hK m hNz hDeg hIrred
    let α := monogenicGen hK m hNz hDeg hIrred
    let n := m.natDegree * g.natDegree
    let D := n * (n * n)
    ∃ s : Nat, s ≤ D ∧
      (gcd (polyNorm E (shiftPoly (AlgElem.smul (s : K) α) g))
           (derivative (polyNorm E (shiftPoly (AlgElem.smul (s : K) α) g)))).natDegree = 0 := by
  dsimp only
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let hE := charZero_finFieldExt hK E
  let α := monogenicGen hK m hNz hDeg hIrred
  let d := m.natDegree
  let k := g.natDegree
  let n := d * k
  let D := n * (n * n)
  have hnPos : 1 ≤ n := Nat.mul_le_mul hDeg hgDeg
  have hnLeD : n ≤ D := by
    have h1 : 1 ≤ n * n := Nat.mul_le_mul hnPos hnPos
    have h2 := Nat.mul_le_mul_left n h1; rw [Nat.mul_one] at h2; exact h2
  have hnSqLeD : n * n ≤ D := by
    have h1 := Nat.mul_le_mul_right (n * n) hnPos; rw [Nat.one_mul] at h1; exact h1
  let YRing := TruncPoly K D
  let N_Y := tragerNormPoly hK m hNz hDeg hIrred g D n
  have hNY_bideg := tragerNormPoly_bideg hK m hNz hDeg hIrred g D n
  let N_Y_lower : Fin n → YRing := fun i => N_Y.coeff ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let N_Y_deriv : List YRing := List.ofFn fun i : Fin n =>
    ((i.val + 1 : Nat) : YRing) * N_Y.coeff ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  let R_Y : Fin n → Fin n → YRing := evalAscMatrix N_Y_deriv (companionMatrix N_Y_lower)
  let Δ_K : YRing := ringDet R_Y
  let W := buildIteratedSplit hK m hNz hDeg hIrred g
  let := W.commRing
  let YW := TruncPoly W.Carrier D
  let ψY : RingMap YRing YW := TruncPoly.mapRingMap D W.ringMap
  let jOf : Fin n → Fin d := fun a =>
    ⟨a.val / k, div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm d k))⟩
  let iOf : Fin n → Fin k := fun a => ⟨a.val % k, Nat.mod_lt _ hgDeg⟩
  let rootsY : Fin n → YW := fun a =>
    TruncPoly.const (W.beta (jOf a) (iOf a)) + TruncPoly.varY * TruncPoly.const (W.alpha (jOf a))
  have hMapNY := tragerNormPoly_split hK m hNz hDeg hIrred g hgDeg D W
  have hMapDelta : ψY.toFun Δ_K =
      ringProdFin fun a : Fin n => ringProdFin fun b : Fin n => if b = a then 1 else rootsY a - rootsY b := by
    have hMapNatY : ∀ t : Nat, ψY.toFun (t : YRing) = (t : YW) := by
      intro t
      induction t with
      | zero => rw [Nat.cast_zero, Nat.cast_zero]; exact ψY.map_zero
      | succ t iht => rw [Nat.cast_succ, Nat.cast_succ, ψY.map_add, iht, ψY.map_one]
    have hDetMap : ψY.toFun Δ_K =
        ringDet (evalAscMatrix (N_Y_deriv.map ψY.toFun)
          (companionMatrix fun i : Fin n => newtonCoeff rootsY n (Nat.le_refl n) i.val)) := by
      change ψY.toFun (ringDet R_Y) = _
      rw [ringDet_map ψY.toFun ψY.map_zero ψY.map_one ψY.map_add ψY.map_neg ψY.map_mul]
      apply ringDet_congr; intro i j
      rw [evalAscMatrix_map ψY]
      apply evalAscMatrix_congr; intro r u; unfold companionMatrix
      by_cases h1 : u.val + 1 = n
      · rw [ite_eq_left h1, ite_eq_left h1, ψY.map_neg, hMapNY ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : r.val = u.val + 1
        · rw [ite_eq_left h2, ite_eq_left h2, ψY.map_one]
        · rw [ite_eq_right h2, ite_eq_right h2, ψY.map_zero]
    rw [hDetMap, ringDet_evalAsc_companion (r := rootsY)
      (c := fun i : Fin n => newtonCoeff rootsY n (Nat.le_refl n) i.val) (fun _ => rfl)]
    apply ringProdFin_congr; intro a
    rw [← eval_deriv_newtonCoeff_at_root rootsY a]
    have hML : N_Y_deriv.map ψY.toFun = List.ofFn fun i : Fin n =>
        ((i.val + 1 : Nat) : YW) * newtonCoeff rootsY n (Nat.le_refl n) (i.val + 1) := by
      rw [list_map_ofFn_lift]; apply list_ofFn_congr_lift; intro i
      rw [ψY.map_mul, hMapNatY, hMapNY ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩]
    rw [hML, evalAscRing_eq_sumFin]
    have hGen : ∀ (s0 : Nat) (hs : s0 + 1 = n),
        sumFin (fun i : Fin n =>
          ((i.val + 1 : Nat) : YW) * newtonCoeff rootsY n (Nat.le_refl n) (i.val + 1) * rootsY a ^ i.val) =
        (n : YW) * rootsY a ^ (n - 1) +
          sumFin (fun i : Fin n =>
            (i.val : YW) * newtonCoeff rootsY n (Nat.le_refl n) i.val * rootsY a ^ (i.val - 1)) := by
      intro s0 hs
      have hCastSum : ∀ (a0 b0 : Nat) (hab : a0 = b0) (f : Fin a0 → YW) (h : Fin b0 → YW),
          (∀ i : Fin a0, f i = h ⟨i.val, hab ▸ i.isLt⟩) → sumFin f = sumFin h := by
        intro a0 b0 hab; subst hab; intro f h hfh; exact sumFin_congr hfh
      have hL1 := hCastSum n (s0 + 1) hs.symm
        (fun i : Fin n =>
          ((i.val + 1 : Nat) : YW) * newtonCoeff rootsY n (Nat.le_refl n) (i.val + 1) * rootsY a ^ i.val)
        (fun i : Fin (s0 + 1) =>
          ((i.val + 1 : Nat) : YW) * newtonCoeff rootsY n (Nat.le_refl n) (i.val + 1) * rootsY a ^ i.val)
        (fun _ => rfl)
      have hR1 := hCastSum n (s0 + 1) hs.symm
        (fun i : Fin n => (i.val : YW) * newtonCoeff rootsY n (Nat.le_refl n) i.val * rootsY a ^ (i.val - 1))
        (fun i : Fin (s0 + 1) => (i.val : YW) * newtonCoeff rootsY n (Nat.le_refl n) i.val * rootsY a ^ (i.val - 1))
        (fun _ => rfl)
      rw [hL1, sumFin_splitLast, hR1, sumFin_succ]
      have hZ0 : ((0 : Fin (s0 + 1)).val : YW) * newtonCoeff rootsY n (Nat.le_refl n) (0 : Fin (s0 + 1)).val *
          rootsY a ^ ((0 : Fin (s0 + 1)).val - 1) = 0 := by
        change ((0 : Nat) : YW) * _ * _ = 0; rw [Nat.cast_zero, zero_mul, zero_mul]
      have hNDiag : newtonCoeff rootsY n (Nat.le_refl n) (s0 + 1) = 1 := by rw [hs]; exact newtonCoeff_diag _ _ _
      rw [hZ0, zero_add, add_comm, hNDiag, mul_one, show n - 1 = s0 from by omega0]
      congr 1; exact congrArg (fun x : Nat => (x : YW) * rootsY a ^ s0) hs
    exact hGen (n - 1) (by omega0)
  have hAlphaUnit : ∀ {j1 j2 : Fin d}, j1 ≠ j2 → ∃ inv : W.Carrier, inv * (W.alpha j1 - W.alpha j2) = 1 := by
    intro j1 j2 hj
    have hMMNz := makeMonic_isZero_false hNz
    have hMMDeg := makeMonic_natDegree hNz
    have hMMLc := makeMonic_leadingCoeff hNz
    have hCop := gcd_makeMonic_derivative_deg_zero_of_irred hK hNz hDeg hIrred
    let rMM : Fin (makeMonic m).natDegree → W.Carrier := fun i => W.alpha ⟨i.val, by rw [← hMMDeg]; exact i.isLt⟩
    have hSpMM : ∀ i : Fin (makeMonic m).natDegree,
        W.ringMap.toFun (monicLowerCoeffs (makeMonic m) (makeMonic m).natDegree i) =
          newtonCoeff rMM (makeMonic m).natDegree (Nat.le_refl _) i.val := by
      intro i
      have hC : monicLowerCoeffs (makeMonic m) (makeMonic m).natDegree i =
          monicLowerCoeffs (makeMonic m) d ⟨i.val, by change i.val < m.natDegree; rw [← hMMDeg]; exact i.isLt⟩ := by
        have hE : ∀ (x y : Nat) (hxy : x = y) (u : Fin x),
            monicLowerCoeffs (makeMonic m) x u =
              monicLowerCoeffs (makeMonic m) y ⟨u.val, by rw [← hxy]; exact u.isLt⟩ := by
          intro x y hxy; subst hxy; intro _; rfl
        exact hE _ _ hMMDeg i
      rw [hC, W.alpha_splits ⟨i.val, by rw [← hMMDeg]; exact i.isLt⟩]
      have hN : ∀ (x y : Nat) (hxy : x = y) (f : Fin x → W.Carrier) (r : Nat),
          newtonCoeff f x (Nat.le_refl x) r =
            newtonCoeff (fun u : Fin y => f ⟨u.val, by rw [hxy]; exact u.isLt⟩) y (Nat.le_refl y) r := by
        intro x y hxy; subst hxy; intro _ _; rfl
      exact hN d (makeMonic m).natDegree hMMDeg.symm W.alpha i.val
    exact root_diff_unit_of_coprime_deriv hK W.ringMap hMMNz hMMLc hCop rMM hSpMM
      (a := ⟨j1.val, by rw [hMMDeg]; exact j1.isLt⟩) (b := ⟨j2.val, by rw [hMMDeg]; exact j2.isLt⟩)
      (fun h => hj (Fin.ext (congrArg (Fin.val : Fin (makeMonic m).natDegree → Nat) h)))
  have hBetaUnit : ∀ (j : Fin d) {i1 i2 : Fin k}, i1 ≠ i2 →
      ∃ inv : W.Carrier, inv * (W.beta j i1 - W.beta j i2) = 1 := fun j i1 i2 hi =>
    root_diff_unit_of_coprime_deriv hE
      (monogenicRingMap hK m hNz hDeg hIrred W.ringMap (W.alpha j) (W.alpha_roots j))
      hgNz hgMon hgSq (W.beta j) (W.beta_splits j) hi
  have hDeltaUnit : ∃ idx : Fin (D + 1), ∃ inv : W.Carrier, inv * (ψY.toFun Δ_K).coeff idx = 1 := by
    let fRow : Fin n → YW := fun a => ringProdFin fun b : Fin n => if b = a then 1 else rootsY a - rootsY b
    let degCell : Fin n → Fin n → Nat := fun a b => if jOf a = jOf b then 0 else 1
    let degRow : Fin n → Nat := fun a => sumFinNat (degCell a)
    have hRowLeN : ∀ a : Fin n, degRow a ≤ n := by
      intro a
      have hLe : ∀ {m0 : Nat} (f : Fin m0 → Nat), (∀ r, f r ≤ 1) → sumFinNat f ≤ m0 := by
        intro m0
        induction m0 with
        | zero => intro _ _; exact Nat.zero_le 0
        | succ m0 ihm =>
            intro f hf; change f 0 + sumFinNat (fun r => f r.succ) ≤ m0 + 1
            have h1 := hf 0; have h2 := ihm (fun r => f r.succ) (fun r => hf r.succ); omega0
      exact hLe (degCell a) fun b => by
        dsimp only [degCell]; by_cases h : jOf a = jOf b
        · rw [ite_eq_left h]; exact Nat.zero_le 1
        · rw [ite_eq_right h]
    have hTotLe : sumFinNat degRow ≤ D := by
      have hLe : ∀ {m0 : Nat} (f : Fin m0 → Nat), (∀ r, f r ≤ n) → sumFinNat f ≤ m0 * n := by
        intro m0
        induction m0 with
        | zero => intro _ _; rw [Nat.zero_mul]; exact Nat.zero_le 0
        | succ m0 ihm =>
            intro f hf; change f 0 + sumFinNat (fun r => f r.succ) ≤ (m0 + 1) * n
            have h1 := hf 0; have h2 := ihm (fun r => f r.succ) (fun r => hf r.succ)
            have hM : (m0 + 1) * n = m0 * n + n := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm]
            omega0
      exact Nat.le_trans (hLe degRow hRowLeN) hnSqLeD
    have hRowProps : ∀ a : Fin n, (fRow a).HasDegLe (degRow a) ∧
        ∃ inv : W.Carrier, inv * (fRow a).coeff ⟨degRow a, Nat.lt_succ_of_le (Nat.le_trans (hRowLeN a) hnLeD)⟩ = 1 := by
      intro a
      apply TruncPoly.prodFin_unit_leading (fun b => if b = a then 1 else rootsY a - rootsY b) (degCell a)
        (Nat.le_trans (hRowLeN a) hnLeD)
      · intro b; dsimp only [degCell]
        by_cases hba : b = a
        · subst hba; rw [ite_eq_left rfl, ite_eq_left rfl]
          exact fun u hu => by change (1 : YW).coeff u = 0; rw [TruncPoly.coeff_one, ite_eq_right (by omega0)]
        · rw [ite_eq_right hba]
          by_cases hj : jOf a = jOf b
          · rw [ite_eq_left hj]
            have hDiff : rootsY a - rootsY b = TruncPoly.const (W.beta (jOf a) (iOf a) - W.beta (jOf b) (iOf b)) := by
              dsimp only [rootsY]; rw [hj]
              apply TruncPoly.ext; intro u
              change TruncPoly.coeff ((TruncPoly.const _ + TruncPoly.varY * TruncPoly.const _ : YW) +
                -(TruncPoly.const _ + TruncPoly.varY * TruncPoly.const _)) u = _
              rw [TruncPoly.coeff_add, TruncPoly.coeff_neg, TruncPoly.coeff_add, TruncPoly.coeff_add,
                TruncPoly.coeff_const, TruncPoly.coeff_const, TruncPoly.coeff_const]
              by_cases hu0 : u.val = 0
              · rw [ite_eq_left hu0, ite_eq_left hu0, ite_eq_left hu0]; ring1
              · rw [ite_eq_right hu0, ite_eq_right hu0, ite_eq_right hu0]; ring1
            rw [hDiff]; exact fun u hu => by rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
          · rw [ite_eq_right hj]; intro u hu; dsimp only [rootsY]
            have hC0 : ∀ c : W.Carrier, (TruncPoly.const (D := D) c).HasDegLe 0 := fun c r hr => by
              rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
            have hV1 : (TruncPoly.varY (D := D) : YW).HasDegLe 1 := fun r hr => by
              rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
            have h1 : (TruncPoly.varY * TruncPoly.const (D := D) (W.alpha (jOf a))).HasDegLe 1 := by
              have h := TruncPoly.hasDegLe_mul hV1 (hC0 (W.alpha (jOf a))); rw [Nat.add_zero] at h; exact h
            have h2 : (TruncPoly.varY * TruncPoly.const (D := D) (W.alpha (jOf b))).HasDegLe 1 := by
              have h := TruncPoly.hasDegLe_mul hV1 (hC0 (W.alpha (jOf b))); rw [Nat.add_zero] at h; exact h
            change TruncPoly.coeff ((TruncPoly.const _ + TruncPoly.varY * TruncPoly.const _ : YW) +
              -(TruncPoly.const _ + TruncPoly.varY * TruncPoly.const _)) u = 0
            rw [TruncPoly.coeff_add, TruncPoly.coeff_neg, TruncPoly.coeff_add, TruncPoly.coeff_add,
              hC0 _ u (by omega0), hC0 _ u (by omega0), h1 u hu, h2 u hu]; ring1
      · intro b; dsimp only [degCell]
        have hIdx0 : ∀ {x : Nat} (hx : x < D + 1), x = 0 → (⟨x, hx⟩ : Fin (D + 1)) = ⟨0, Nat.zero_lt_succ D⟩ :=
          fun _ h => Fin.ext h
        have hIdx1 : ∀ {x : Nat} (hx : x < D + 1), x = 1 → (⟨x, hx⟩ : Fin (D + 1)) = ⟨1, by omega0⟩ :=
          fun _ h => Fin.ext h
        by_cases hba : b = a
        · subst hba; rw [ite_eq_left rfl]; refine ⟨1, ?_⟩
          rw [hIdx0 _ (ite_eq_left rfl)]
          change 1 * (1 : YW).coeff ⟨0, _⟩ = 1; rw [TruncPoly.coeff_one, ite_eq_left rfl, mul_one]
        · rw [ite_eq_right hba]
          by_cases hj : jOf a = jOf b
          · have hiNe : iOf a ≠ iOf b := fun hiEq => by
              apply hba; apply Fin.ext
              have hDiv : a.val / k = b.val / k := congrArg Fin.val hj
              have hMod : a.val % k = b.val % k := congrArg Fin.val hiEq
              have hA := mod_add_div a.val k
              have hB := mod_add_div b.val k
              rw [hDiv, hMod] at hA; omega0
            obtain ⟨inv, hInv⟩ := hBetaUnit (jOf a) (i1 := iOf a) (i2 := iOf b) hiNe
            refine ⟨inv, ?_⟩
            rw [hIdx0 _ (ite_eq_left hj)]
            have hAt0 : (rootsY a - rootsY b).coeff ⟨0, Nat.zero_lt_succ D⟩ =
                W.beta (jOf a) (iOf a) - W.beta (jOf a) (iOf b) := by
              dsimp only [rootsY]; rw [hj]
              change TruncPoly.coeff ((TruncPoly.const _ + TruncPoly.varY * TruncPoly.const _ : YW) +
                -(TruncPoly.const _ + TruncPoly.varY * TruncPoly.const _)) ⟨0, _⟩ = _
              rw [TruncPoly.coeff_add, TruncPoly.coeff_neg, TruncPoly.coeff_add, TruncPoly.coeff_add,
                TruncPoly.coeff_const, TruncPoly.coeff_const, ite_eq_left rfl, ite_eq_left rfl]; ring1
            rw [hAt0, hInv]
          · obtain ⟨inv, hInv⟩ := hAlphaUnit hj
            refine ⟨inv, ?_⟩
            rw [hIdx1 _ (ite_eq_right hj)]
            have hAt1 : (rootsY a - rootsY b).coeff ⟨1, by omega0⟩ = W.alpha (jOf a) - W.alpha (jOf b) := by
              dsimp only [rootsY]
              have hVC : ∀ c : W.Carrier, (TruncPoly.varY * TruncPoly.const (D := D) c).coeff ⟨1, by omega0⟩ = c := by
                intro c
                have hV1 : (TruncPoly.varY (D := D) : YW).HasDegLe 1 := fun u hu => by
                  rw [TruncPoly.coeff_varY, ite_eq_right (by omega0)]
                have hC0 : (TruncPoly.const (D := D) c).HasDegLe 0 := fun u hu => by
                  rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
                have h10 : (⟨1, by omega0⟩ : Fin (D + 1)) = ⟨1 + 0, by omega0⟩ := Fin.ext (Nat.add_zero 1).symm
                rw [h10, TruncPoly.coeff_mul_top hV1 hC0 (by omega0), TruncPoly.coeff_varY, ite_eq_left rfl,
                  TruncPoly.coeff_const, ite_eq_left rfl, one_mul]
              change TruncPoly.coeff ((TruncPoly.const _ + TruncPoly.varY * TruncPoly.const _ : YW) +
                -(TruncPoly.const _ + TruncPoly.varY * TruncPoly.const _)) ⟨1, _⟩ = _
              rw [TruncPoly.coeff_add, TruncPoly.coeff_neg, TruncPoly.coeff_add, TruncPoly.coeff_add,
                TruncPoly.coeff_const, TruncPoly.coeff_const,
                ite_eq_right (fun h : (1 : Nat) = 0 => Nat.noConfusion h),
                ite_eq_right (fun h : (1 : Nat) = 0 => Nat.noConfusion h), hVC, hVC]; ring1
            rw [hAt1, hInv]
    have hAll := TruncPoly.prodFin_unit_leading fRow degRow hTotLe (fun a => (hRowProps a).1) (fun a => (hRowProps a).2)
    rw [← hMapDelta] at hAll
    exact ⟨⟨sumFinNat degRow, Nat.lt_succ_of_le hTotLe⟩, hAll.2⟩
  have hExistsS : ∃ s : Nat, s ≤ D ∧ Δ_K.eval (s : K) ≠ 0 := by
    obtain ⟨idx, inv, hInv⟩ := hDeltaUnit
    have hCoeffNz : Δ_K.coeff idx ≠ 0 := fun h0 => by
      have hW0 : (ψY.toFun Δ_K).coeff idx = 0 := by
        rw [truncPoly_mapRingMap_coeff, h0, W.ringMap.map_zero]
      rw [hW0, mul_zero] at hInv; exact W.one_ne_zero hInv.symm
    let pΔ : DensePolynomial K := polyOfAscCoeffs fun i : Fin (D + 1) => Δ_K.coeff i
    have hPΔ_nz : pΔ.isZero = false := by
      cases hZ : pΔ.isZero with
      | false => rfl
      | true =>
          exfalso
          let u : Purelib.Data.Vector K (D + 1) := vectorOfFn fun i => Δ_K.coeff i
          let z : Purelib.Data.Vector K (D + 1) := vectorOfFn fun _ => 0
          have hUZ : u = z := vecOfPoly_polyOfVec_eq hK (D + 1) u z fun t => by
            unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs]
            have hL : (sumFin fun i : Fin (D + 1) => u i * t ^ i.val) = pΔ.eval t := by
              dsimp only [pΔ]; rw [eval_polyOfAscCoeffs]; apply sumFin_congr; intro i; rw [vectorOfFn_apply]
            have hR : (sumFin fun i : Fin (D + 1) => z i * t ^ i.val) = 0 :=
              sumFin_zero_lift _ fun i => by rw [vectorOfFn_apply, zero_mul]
            rw [hL, hR]; exact DensePolynomial.eval_eq_zero_of_isZero hZ t
          have hAt := congrArg (fun w : Purelib.Data.Vector K (D + 1) => w idx) hUZ
          rw [vectorOfFn_apply, vectorOfFn_apply] at hAt; exact hCoeffNz hAt
    have hPΔ_deg : pΔ.degreeCount ≤ D + 1 :=
      Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length pΔ) (Nat.le_of_eq length_ofFn)
    let rec findS : (t : Nat) → t ≤ D + 1 →
        PSum { s : Nat // s < t ∧ Δ_K.eval (s : K) ≠ 0 } (∀ s : Nat, s < t → Δ_K.eval (s : K) = 0)
      | 0, _ => PSum.inr fun _ hs => False.elim (Nat.not_lt_zero _ hs)
      | t + 1, ht =>
          if hT : Δ_K.eval (t : K) ≠ 0 then PSum.inl ⟨t, Nat.lt_succ_self t, hT⟩
          else match findS t (Nat.le_of_succ_le ht) with
            | PSum.inl ⟨s, hlt, hne⟩ => PSum.inl ⟨s, Nat.lt_succ_of_lt hlt, hne⟩
            | PSum.inr hAll =>
                PSum.inr fun s hs => by
                  by_cases hst : s = t
                  · subst hst
                    by_cases h0 : Δ_K.eval (s : K) = 0
                    · exact h0
                    · exact False.elim (hT h0)
                  · exact hAll s (by omega0)
    match findS (D + 1) (Nat.le_refl _) with
    | PSum.inl ⟨s, hlt, hne⟩ => exact ⟨s, Nat.le_of_lt_succ hlt, hne⟩
    | PSum.inr hAll0 =>
        exfalso
        let pts : List K := List.ofFn fun i : Fin (D + 1) => (i.val : K)
        have hNodup : pts.Nodup := by
          have hGen : ∀ (s0 off : Nat), (List.ofFn fun i : Fin s0 => ((i.val + off : Nat) : K)).Nodup := by
            intro s0
            induction s0 with
            | zero => intro _; exact List.Pairwise.nil
            | succ s0 ihs =>
                intro off; rw [ofFn_succ]; apply List.Pairwise.cons
                · intro a ha hEq; obtain ⟨j, rfl⟩ := mem_ofFn.mp ha
                  have hN := charZero_nat_inj_lift hK hEq; change 0 + off = j.val + 1 + off at hN; omega0
                · have hSh : (List.ofFn fun i : Fin s0 => ((i.succ.val + off : Nat) : K)) =
                      List.ofFn fun i : Fin s0 => ((i.val + (off + 1) : Nat) : K) :=
                    list_ofFn_congr_lift _ _ fun i => by
                      have hA : i.succ.val + off = i.val + (off + 1) := by change i.val + 1 + off = _; omega0
                      rw [hA]
                  rw [hSh]; exact ihs (off + 1)
          have h0 := hGen (D + 1) 0
          rw [list_ofFn_congr_lift _ (fun i : Fin (D + 1) => (i.val : K)) fun i => by rw [Nat.add_zero]] at h0
          exact h0
        have hAllZ : ∀ r ∈ pts, pΔ.eval r = 0 := fun r hr => by
          obtain ⟨i, rfl⟩ := mem_ofFn.mp hr; rw [eval_polyOfAscCoeffs]; exact hAll0 i.val i.isLt
        have hLt := nodup_zeros_length_lt_degreeCount pΔ hPΔ_nz pts hNodup hAllZ
        have hLen : pts.length = D + 1 := length_ofFn
        omega0
  obtain ⟨s, hsLe, hDeltaNz⟩ := hExistsS
  refine ⟨s, hsLe, ?_⟩
  let g_s := shiftPoly (AlgElem.smul (s : K) α) g
  let N_s := polyNorm E g_s
  have hGsProps := shiftPoly_monic_degree hE (AlgElem.smul (s : K) α) g hgNz hgMon
  have hNsProps := polyNorm_monic_degree hK m hNz hDeg hIrred g_s hGsProps.1 hGsProps.2.2
  have hNsDeg : N_s.natDegree = n := by rw [hNsProps.2.1, hGsProps.2.1]
  have hNsCoeffs := tragerNormPoly_eval hK m hNz hDeg hIrred g hgNz hgDeg hgMon D hnLeD (s : K)
  have hCompDeg : ∀ i j : Fin n, (companionMatrix N_Y_lower i j).HasDegLe n := fun i j => by
    unfold companionMatrix
    by_cases h1 : j.val + 1 = n
    · rw [ite_eq_left h1]; exact TruncPoly.hasDegLe_neg (hNY_bideg.2 _)
    · rw [ite_eq_right h1]
      by_cases h2 : i.val = j.val + 1
      · rw [ite_eq_left h2]
        exact fun u hu => by rw [TruncPoly.coeff_one, ite_eq_right (by omega0)]
      · rw [ite_eq_right h2]; exact fun u _ => TruncPoly.coeff_zero u
  have hRY_deg_eval : ∀ (ls : List YRing), ls.length ≤ n → (∀ a ∈ ls, a.HasDegLe n) →
      (∀ i j : Fin n, (evalAscMatrix ls (companionMatrix N_Y_lower) i j).HasDegLe (ls.length * n)) ∧
      (∀ i j : Fin n, (evalAscMatrix ls (companionMatrix N_Y_lower) i j).eval (s : K) =
        evalAscMatrix (ls.map (·.eval (s : K))) (companionMatrix (monicLowerCoeffs N_s n)) i j) := by
    intro ls
    induction ls with
    | nil =>
        intro _ _
        refine ⟨fun _ _ u _ => TruncPoly.coeff_zero u, fun _ _ => ?_⟩
        unfold evalAscMatrix TruncPoly.eval
        exact sumFin_zero_lift _ fun u => by rw [TruncPoly.coeff_zero, zero_mul]
    | cons a as ih =>
        intro hLen hMem
        have hSub := ih (Nat.le_of_succ_le hLen) (fun b hb => hMem b (List.mem_cons_of_mem a hb))
        have hMulEq : (as.length + 1) * n = n + as.length * n := by
          rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm, Nat.add_comm]
        have hBound : n + as.length * n ≤ D := by
          have h1 : (as.length + 1) * n ≤ n * n := Nat.mul_le_mul_right n hLen; omega0
        have hCompEval : ∀ r u : Fin n,
            (companionMatrix N_Y_lower r u).eval (s : K) = companionMatrix (monicLowerCoeffs N_s n) r u := fun r u => by
          unfold companionMatrix; by_cases h1 : u.val + 1 = n
          · rw [ite_eq_left h1, ite_eq_left h1, TruncPoly.eval_neg, hNsCoeffs.1 r]
          · rw [ite_eq_right h1, ite_eq_right h1]; by_cases h2 : r.val = u.val + 1
            · rw [ite_eq_left h2, ite_eq_left h2, TruncPoly.eval_one]
            · rw [ite_eq_right h2, ite_eq_right h2]; unfold TruncPoly.eval
              exact sumFin_zero_lift _ fun v => by rw [TruncPoly.coeff_zero, zero_mul]
        refine ⟨fun i j u hu => ?_, fun i j => ?_⟩
        · unfold evalAscMatrix ringMatAdd ringMatSmul ringMatId ringMatMul; rw [TruncPoly.coeff_add]
          have hT1 : (a * if i = j then (1 : YRing) else 0).HasDegLe ((as.length + 1) * n) := by
            by_cases hij : i = j
            · rw [ite_eq_left hij, mul_one]; exact fun v hv => hMem a List.mem_cons_self v (by omega0)
            · rw [ite_eq_right hij, mul_zero]; exact fun v _ => TruncPoly.coeff_zero v
          have hT2 : (sumFin fun v : Fin n => companionMatrix N_Y_lower i v *
              evalAscMatrix as (companionMatrix N_Y_lower) v j).HasDegLe ((as.length + 1) * n) := by
            apply truncPoly_sumFin_hasDegLe; intro v
            have hM := TruncPoly.hasDegLe_mul (hCompDeg i v) (hSub.1 v j); rw [← hMulEq] at hM; exact hM
          rw [hT1 u hu, hT2 u hu, add_zero]
        · rw [List.map_cons]; unfold evalAscMatrix ringMatAdd ringMatSmul ringMatId ringMatMul
          rw [TruncPoly.eval_add, truncPoly_eval_sumFin]
          congr 1
          · by_cases hij : i = j
            · rw [ite_eq_left hij, ite_eq_left hij, mul_one, mul_one]
            · rw [ite_eq_right hij, ite_eq_right hij, mul_zero, mul_zero]; unfold TruncPoly.eval
              exact sumFin_zero_lift _ fun v => by rw [TruncPoly.coeff_zero, zero_mul]
          · apply sumFin_congr; intro v
            rw [TruncPoly.eval_mul_of_hasDegLe (hCompDeg i v) (hSub.1 v j) hBound, hCompEval i v, hSub.2 v j]
  have hNDerivLen : N_Y_deriv.length = n := length_ofFn
  have hNDerivDeg : ∀ a ∈ N_Y_deriv, a.HasDegLe n := fun a ha => by
    obtain ⟨i, rfl⟩ := mem_ofFn.mp ha
    have hNat0 : ∀ t : Nat, ((t : YRing)).HasDegLe 0 := by
      intro t
      induction t with
      | zero => rw [Nat.cast_zero]; exact fun u _ => TruncPoly.coeff_zero u
      | succ t iht =>
          rw [Nat.cast_succ]; exact fun u hu => by
            rw [TruncPoly.coeff_add, iht u hu, TruncPoly.coeff_one, ite_eq_right (by omega0), add_zero]
    have hM := TruncPoly.hasDegLe_mul (hNat0 (i.val + 1)) (hNY_bideg.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [Nat.zero_add] at hM; exact hM
  have hRY := hRY_deg_eval N_Y_deriv (Nat.le_of_eq hNDerivLen) hNDerivDeg
  have hRY_deg : ∀ i j : Fin n, (R_Y i j).HasDegLe (n * n) := fun i j => by
    have h := hRY.1 i j; rw [hNDerivLen] at h; exact h
  have hDetEv := (TruncPoly.eval_ringDet_of_hasDegLe (n * n) R_Y hRY_deg (Nat.le_refl D)).2 (s : K)
  have hResNz :
      ringDet (evalAscMatrix (N_Y_deriv.map (·.eval (s : K))) (companionMatrix (monicLowerCoeffs N_s n))) ≠ 0 := by
    intro h0; apply hDeltaNz; rw [hDetEv, ringDet_congr _ _ hRY.2, h0]
  by_cases hGcd0 : (gcd N_s (derivative N_s)).natDegree = 0
  · exact hGcd0
  · exfalso; apply hResNz
    let gD := gcd N_s (derivative N_s)
    let h := leftFactor N_s (derivative N_s)
    let u := rightFactor N_s (derivative N_s)
    have hGDNz : gD.isZero = false := gcd_isZero_false (Or.inl hNsProps.1)
    have hhNz : h.isZero = false := by
      cases hZ : h.isZero with
      | false => rfl
      | true =>
          exfalso
          have hN0 : ∀ x : K, N_s.eval x = (0 : DensePolynomial K).eval x := fun x => by
            rw [leftFactor_eval_identity N_s (derivative N_s) x, DensePolynomial.eval_eq_zero_of_isZero hZ,
              mul_zero, DensePolynomial.eval_zero]
          have hNorm := charZero_normalize_eq_of_eval_eq hK hN0
          have hZN : N_s.isZero = true := by
            unfold DensePolynomial.isZero; rw [hNorm, DensePolynomial.normalize_zero]; rfl
          rw [hNsProps.1] at hZN; exact Bool.noConfusion hZN
    have hhDegLt : h.natDegree < n := by
      have hNorm := charZero_normalize_eq_of_eval_eq hK fun x =>
        (leftFactor_eval_identity N_s (derivative N_s) x).trans (DensePolynomial.eval_mul gD h x).symm
      have hDegEq : N_s.natDegree = (gD * h).natDegree := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]
      rw [hNsDeg, charZero_natDegree_mul hGDNz hhNz] at hDegEq
      change gD.natDegree ≠ 0 at hGcd0; omega0
    have hhCount : h.degreeCount ≤ n := by
      have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hhNz; omega0
    let n1 := n - 1
    have hnEq : n1 + 1 = n := by omega0
    let cNs : Fin (n1 + 1) → K := fun i => monicLowerCoeffs N_s n ⟨i.val, by omega0⟩
    let S := MonicQuot K n1 cNs
    let ofB : RingMap K S :=
      { toFun := MonicQuot.ofBase (c := cNs)
        map_zero := MonicQuot.ofBase_zero
        map_one := MonicQuot.ofBase_one
        map_add := MonicQuot.ofBase_add
        map_neg := MonicQuot.ofBase_neg
        map_mul := MonicQuot.ofBase_mul }
    let tS : S := MonicQuot.gen (c := cNs)
    have hNsRoot : evalPolyRing ofB N_s tS = 0 := by
      rw [evalPolyRing_of_monicLowerCoeffs hK ofB hNsProps.1 hNsProps.2.2 tS]
      have hGen : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → S) (f2 : Fin b → S),
          (∀ i : Fin a, f1 i = f2 ⟨i.val, hab ▸ i.isLt⟩) → tS ^ a + sumFin f1 = tS ^ b + sumFin f2 := by
        intro a b hab; subst hab; intro f1 f2 hf; congr 1; exact sumFin_congr hf
      rw [hGen N_s.natDegree (n1 + 1) (hNsDeg.trans hnEq.symm) _
        (fun i : Fin (n1 + 1) => MonicQuot.ofBase (c := cNs) (cNs i) * tS ^ i.val)
        (fun i => by
          have hC : monicLowerCoeffs N_s N_s.natDegree i = monicLowerCoeffs N_s n ⟨i.val, by omega0⟩ := by
            have hE : ∀ (x y : Nat) (hxy : x = y) (r : Fin x),
                monicLowerCoeffs N_s x r = monicLowerCoeffs N_s y ⟨r.val, hxy ▸ r.isLt⟩ := by
              intro x y hxy; subst hxy; intro _; rfl
            exact hE _ _ hNsDeg i
          rw [hC])]
      exact MonicQuot.gen_is_root cNs
    let aS : S := evalPolyRing ofB (derivative N_s) tS
    let bS : S := evalPolyRing ofB h tS
    have habZero : aS * bS = 0 := by
      have hEvEq : ∀ x : K, (derivative N_s * h).eval x = (u * N_s).eval x := fun x => by
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul,
          rightFactor_eval_identity N_s (derivative N_s) x, leftFactor_eval_identity N_s (derivative N_s) x]; ring1
      dsimp only [aS, bS]
      rw [← evalPolyRing_mul hK, evalPolyRing_eval_congr hK ofB tS hEvEq, evalPolyRing_mul hK, hNsRoot, mul_zero]
    have hbVec : ∀ i : Fin (n1 + 1), bS.vec i = (vecOfPoly n h) ⟨i.val, by omega0⟩ := by
      dsimp only [bS]; rw [← evalPolyRing_eval_congr hK ofB tS (eval_polyOfVec_vecOfPoly n h hhCount)]
      unfold polyOfVec; rw [evalPolyRing_polyOfAscCoeffs hK]
      have hGen : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → S) (f2 : Fin b → S),
          (∀ r : Fin a, f1 r = f2 ⟨r.val, hab ▸ r.isLt⟩) → sumFin f1 = sumFin f2 := by
        intro a b hab; subst hab; intro f1 f2 hf; exact sumFin_congr hf
      rw [hGen n (n1 + 1) hnEq.symm _
        (fun r : Fin (n1 + 1) => MonicQuot.ofBase (c := cNs) ((vecOfPoly n h) ⟨r.val, by omega0⟩) * tS ^ r.val)
        (fun _ => rfl)]
      intro i; exact MonicQuot.sum_ofBase_gen_pow_vec _ i
    have haVec : ∀ i : Fin (n1 + 1), aS.vec i =
        (((i.val + 1 : Nat) : YRing) * N_Y.coeff ⟨i.val + 1, by omega0⟩).eval (s : K) := by
      have hEvD : ∀ x : K, (derivative N_s).eval x =
          (polyOfAscCoeffs fun i : Fin (n1 + 1) =>
            (((i.val + 1 : Nat) : YRing) * N_Y.coeff ⟨i.val + 1, by omega0⟩).eval (s : K)).eval x := fun x => by
        rw [eval_derivative_monic hK hNsProps.1 hNsProps.2.2 x, eval_polyOfAscCoeffs]
        have hNatEv : ∀ t : Nat, ((t : YRing)).HasDegLe 0 ∧ ((t : YRing)).eval (s : K) = (t : K) := by
          intro t
          induction t with
          | zero =>
              rw [Nat.cast_zero, Nat.cast_zero]
              exact ⟨fun u _ => TruncPoly.coeff_zero u, by
                unfold TruncPoly.eval; exact sumFin_zero_lift _ fun u => by
                  change (0 : YRing).coeff u * _ = 0; rw [TruncPoly.coeff_zero, zero_mul]⟩
          | succ t iht =>
              rw [Nat.cast_succ, Nat.cast_succ]
              exact ⟨fun u hu => by
                  rw [TruncPoly.coeff_add, iht.1 u hu, TruncPoly.coeff_one, ite_eq_right (by omega0), add_zero],
                by rw [TruncPoly.eval_add, iht.2, TruncPoly.eval_one]⟩
        have hTermEq : ∀ i : Fin (n1 + 1),
            (((i.val + 1 : Nat) : YRing) * N_Y.coeff ⟨i.val + 1, by omega0⟩).eval (s : K) =
              if hlt : i.val + 1 < n then ((i.val + 1 : Nat) : K) * monicLowerCoeffs N_s n ⟨i.val + 1, hlt⟩
              else (n : K) := fun i => by
          rw [TruncPoly.eval_mul_of_hasDegLe (hNatEv (i.val + 1)).1 (hNY_bideg.2 _) (by rw [Nat.zero_add]; exact hnLeD),
            (hNatEv (i.val + 1)).2]
          by_cases hlt : i.val + 1 < n
          · rw [dite_eq_left hlt, hNsCoeffs.1 ⟨i.val + 1, hlt⟩]
          · rw [dite_eq_right hlt]
            have hEqN : i.val + 1 = n := by omega0
            have hFin : (⟨i.val + 1, by omega0⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hEqN
            rw [hFin, hNsCoeffs.2, mul_one, hEqN]
        rw [sumFin_congr fun i => congrArg (· * x ^ i.val) (hTermEq i), sumFin_splitLast,
          dite_eq_right (by change ¬ (n1 + 1 < n); omega0), add_comm, hNsDeg, show n - 1 = n1 from by omega0]
        congr 1
        have hGen : ∀ (a : Nat) (ha : a = n1 + 1),
            sumFin (fun i : Fin a => (i.val : K) * monicLowerCoeffs N_s a i * x ^ (i.val - 1)) =
            sumFin (fun i : Fin n1 =>
              (if hlt : i.val + 1 < n then
                ((i.val + 1 : Nat) : K) * monicLowerCoeffs N_s n ⟨i.val + 1, hlt⟩ else (n : K)) *
                x ^ i.val) := by
          intro a ha; subst ha; rw [sumFin_succ]
          have hZ0 : ((0 : Fin (n1 + 1)).val : K) * monicLowerCoeffs N_s (n1 + 1) 0 *
              x ^ ((0 : Fin (n1 + 1)).val - 1) = 0 := by
            change ((0 : Nat) : K) * _ * _ = 0; rw [Nat.cast_zero, zero_mul, zero_mul]
          rw [hZ0, zero_add]; apply sumFin_congr; intro i
          have hLt : i.val + 1 < n := by omega0
          rw [dite_eq_left hLt]
          have hC : monicLowerCoeffs N_s (n1 + 1) i.succ = monicLowerCoeffs N_s n ⟨i.val + 1, hLt⟩ := by
            have hE : ∀ (a0 b0 : Nat) (hab : a0 = b0) (r : Fin a0),
                monicLowerCoeffs N_s a0 r = monicLowerCoeffs N_s b0 ⟨r.val, hab ▸ r.isLt⟩ := by
              intro a0 b0 hab; subst hab; intro _; rfl
            exact hE (n1 + 1) n hnEq i.succ
          rw [hC]; rfl
        exact hGen n hnEq.symm
      dsimp only [aS]; rw [evalPolyRing_eval_congr hK ofB tS hEvD, evalPolyRing_polyOfAscCoeffs hK]
      intro i; exact MonicQuot.sum_ofBase_gen_pow_vec _ i
    have hExistsNz : ∃ j0 : Fin n, (vecOfPoly n h) j0 ≠ 0 := by
      let rec findJ : (t : Nat) → t ≤ n →
          PSum { j : Fin n // j.val < t ∧ (vecOfPoly n h) j ≠ 0 } (∀ j : Fin n, j.val < t → (vecOfPoly n h) j = 0)
        | 0, _ => PSum.inr fun _ hj => False.elim (Nat.not_lt_zero _ hj)
        | t + 1, ht =>
            if hT : (vecOfPoly n h) ⟨t, ht⟩ ≠ 0 then PSum.inl ⟨⟨t, ht⟩, Nat.lt_succ_self t, hT⟩
            else match findJ t (Nat.le_of_succ_le ht) with
              | PSum.inl ⟨j, hlt, hne⟩ => PSum.inl ⟨j, Nat.lt_succ_of_lt hlt, hne⟩
              | PSum.inr hAll =>
                  PSum.inr fun j hj => by
                    by_cases hjt : j.val = t
                    · have hjEq : j = ⟨t, ht⟩ := Fin.ext hjt; subst hjEq
                      by_cases h0 : (vecOfPoly n h) ⟨t, ht⟩ = 0
                      · exact h0
                      · exact False.elim (hT h0)
                    · exact hAll j (by omega0)
      match findJ n (Nat.le_refl n) with
      | PSum.inl ⟨j0, _, hne⟩ => exact ⟨j0, hne⟩
      | PSum.inr hAll0 =>
          exfalso
          have hEv0 : ∀ x : K, h.eval x = (0 : DensePolynomial K).eval x := fun x => by
            rw [← eval_polyOfVec_vecOfPoly n h hhCount, DensePolynomial.eval_zero]
            unfold polyOfVec; rw [eval_polyOfAscCoeffs]
            exact sumFin_zero_lift _ fun j => by rw [hAll0 j j.isLt, zero_mul]
          have hNorm := charZero_normalize_eq_of_eval_eq hK hEv0
          have hZh : h.isZero = true := by
            unfold DensePolynomial.isZero; rw [hNorm, DensePolynomial.normalize_zero]; rfl
          rw [hhNz] at hZh; exact Bool.noConfusion hZh
    obtain ⟨j0, hj0Nz⟩ := hExistsNz
    apply ringDet_eq_zero_of_kernel_vec _ (fun j => (vecOfPoly n h) j) j0 hj0Nz
    intro i
    have hKerS := congrArg (fun x : S => x.vec ⟨i.val, by omega0⟩) habZero
    rw [MonicQuot.vec_zero] at hKerS
    have hMulVec : (aS * bS).vec ⟨i.val, by omega0⟩ =
        sumFin (fun j : Fin (n1 + 1) => aS.toMat ⟨i.val, by omega0⟩ j * bS.vec j) := by
      change (aS.mul bS).vec ⟨i.val, by omega0⟩ = _; unfold MonicQuot.mul; dsimp only; exact vectorOfFn_apply _ _
    rw [hMulVec] at hKerS
    have hMatCast : ∀ (a0 b0 : Nat) (hab : a0 = b0) (ls1 ls2 : List K) (hls : ls1 = ls2)
        (c1 : Fin a0 → K) (c2 : Fin b0 → K) (hc : ∀ r : Fin a0, c1 r = c2 ⟨r.val, hab ▸ r.isLt⟩)
        (v1 : Fin a0 → K) (v2 : Fin b0 → K) (hv : ∀ r : Fin a0, v1 r = v2 ⟨r.val, hab ▸ r.isLt⟩)
        (row : Fin a0),
        sumFin (fun j : Fin a0 => evalAscMatrix ls1 (companionMatrix c1) row j * v1 j) =
        sumFin (fun j : Fin b0 => evalAscMatrix ls2 (companionMatrix c2) ⟨row.val, hab ▸ row.isLt⟩ j * v2 j) := by
      intro a0 b0 hab; subst hab; intro ls1 ls2 hls; subst hls; intro c1 c2 hc v1 v2 hv row
      apply sumFin_congr; intro j
      rw [evalAscMatrix_congr ls1 (companionMatrix c1) (companionMatrix c2) (fun r u => by
        unfold companionMatrix; by_cases h1 : u.val + 1 = a0
        · rw [ite_eq_left h1, ite_eq_left h1, hc r]
        · rw [ite_eq_right h1, ite_eq_right h1]) row j, hv j]
    have hLsEq : (List.ofFn fun r : Fin (n1 + 1) => aS.vec r) = N_Y_deriv.map (·.eval (s : K)) := by
      rw [list_map_ofFn_lift]
      have hCastFn : ∀ (a0 b0 : Nat) (hab : a0 = b0) (f1 : Fin a0 → K) (f2 : Fin b0 → K),
          (∀ r : Fin a0, f1 r = f2 ⟨r.val, hab ▸ r.isLt⟩) → List.ofFn f1 = List.ofFn f2 := by
        intro a0 b0 hab; subst hab; intro f1 f2 hf; exact list_ofFn_congr_lift f1 f2 hf
      exact hCastFn (n1 + 1) n hnEq _ _ fun r => haVec r
    have hEqSum := hMatCast (n1 + 1) n hnEq
      (List.ofFn fun r : Fin (n1 + 1) => aS.vec r) (N_Y_deriv.map (·.eval (s : K))) hLsEq
      cNs (monicLowerCoeffs N_s n) (fun _ => rfl)
      (fun j => bS.vec j) (fun j => (vecOfPoly n h) j) hbVec ⟨i.val, by omega0⟩
    rw [← hEqSum]; exact hKerS

end Purelib.Algebra.Galois

end
