module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.KummerDescent
public import Purelib.Algebra.Galois.RealRadical
public import Purelib.Algebra.Galois.RingDet
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Algebra.Galois.UniversalSplit
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Polynomial ring-hom evaluation and polynomial norm over monogenic extensions

Constructs `RingMap`, `evalPolyRing`, the polynomial norm `polyNorm E g` over
finite field extensions, `monogenicRingMap`, the universal-splitting factorization
of `polyNorm`, its monic degree theorem (`polyNorm_monic_degree`), and divisibility
by `g` (`polyNorm_divisible_by_self`).
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_succ sumFin_congr sumFin_add sumFin_mul_left sumFin_mul_right sumFin_ite_eq)
open Purelib.Data.Fin (skipIndex)
open Purelib.Data.List.Map (length_map)
open Purelib.Data.List.OfFn.Basic (ofFn_succ length_ofFn)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Map coefficients of a dense polynomial along a function `φ : A → B`. -/
@[expose] def mapDensePoly {A B : Type*} (φ : A → B) (p : DensePolynomial A) : DensePolynomial B :=
  ⟨p.coeffs.map φ⟩

/-! ## Section 1: Ring-hom polynomial evaluation and polynomial norm `polyNorm` -/

set_option genInjectivity false in
/-- Minimal ring homomorphism bundle into any `[CommRing W]`. -/
structure RingMap (R : Type*) [CommRing R] (W : Type*) [CommRing W] where
  /-- Underlying function `R → W`. -/
  toFun : R → W
  /-- Preserves `0`. -/
  map_zero : toFun 0 = 0
  /-- Preserves `1`. -/
  map_one : toFun 1 = 1
  /-- Preserves `+`. -/
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  /-- Preserves `-`. -/
  map_neg : ∀ a, toFun (-a) = -toFun a
  /-- Preserves `*`. -/
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

/-- Identity ring map. -/
@[expose] def RingMap.id (R : Type*) [CommRing R] : RingMap R R where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_mul := fun _ _ => rfl

/-- Composition of ring maps. -/
@[expose] def RingMap.comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : RingMap S T) (f : RingMap R S) : RingMap R T where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_neg := fun a => by rw [f.map_neg, g.map_neg]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

/-- Ring map from a `SplitWitness`. -/
@[expose] def SplitWitness.ringMap {R : Type*} [CommRing R] {n : Nat} {c : Fin n → R}
    (W : SplitWitness R n c) : @RingMap R _ W.Carrier W.commRing :=
  let := W.commRing
  { toFun := W.hom
    map_zero := W.hom_zero
    map_one := W.hom_one
    map_add := W.hom_add
    map_neg := W.hom_neg
    map_mul := W.hom_mul }

/-- Constant ring map `R → TruncPoly R D`. -/
@[expose] def TruncPoly.constMap (R : Type*) [CommRing R] (D : Nat) : RingMap R (TruncPoly R D) where
  toFun := TruncPoly.const
  map_zero := TruncPoly.ext fun i => by
    rw [TruncPoly.coeff_const, TruncPoly.coeff_zero]
    by_cases h : i.val = 0 <;> [rw [ite_eq_left h]; rw [ite_eq_right h]]
  map_one := rfl
  map_add := fun a b => TruncPoly.ext fun i => by
    rw [TruncPoly.coeff_const, TruncPoly.coeff_add, TruncPoly.coeff_const, TruncPoly.coeff_const]
    by_cases h : i.val = 0
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]
  map_neg := fun a => TruncPoly.ext fun i => by
    rw [TruncPoly.coeff_const, TruncPoly.coeff_neg, TruncPoly.coeff_const]
    by_cases h : i.val = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, neg_zero]
  map_mul := fun a b => TruncPoly.ext fun k => by
    rw [TruncPoly.coeff_const, TruncPoly.coeff_mul]
    rw [sumFin_succ, TruncPoly.coeff_const]
    have h0Eq : (0 : Fin (k.val + 1)).val = 0 := rfl
    rw [ite_eq_left h0Eq]
    have hRest : sumFin (fun i : Fin k.val =>
        (TruncPoly.const (D := D) a).coeff ⟨i.succ.val, Nat.lt_of_lt_of_le i.succ.isLt k.isLt⟩ *
          (TruncPoly.const (D := D) b).coeff ⟨k.val - i.succ.val, by omega0⟩) = 0 := by
      apply sumFin_zero'; intro i
      rw [TruncPoly.coeff_const]
      have hS : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
      rw [ite_eq_right hS, zero_mul]
    rw [hRest, add_zero, TruncPoly.coeff_const]
    by_cases hk : k.val = 0
    · have hk0 : (⟨k.val - (0 : Fin (k.val + 1)).val, by omega0⟩ : Fin (D + 1)).val = 0 := by
        change k.val - 0 = 0; omega0
      rw [ite_eq_left hk, ite_eq_left hk0]
    · have hkNe : (⟨k.val - (0 : Fin (k.val + 1)).val, by omega0⟩ : Fin (D + 1)).val ≠ 0 := by
        change k.val - 0 ≠ 0; omega0
      rw [ite_eq_right hk, ite_eq_right hkNe, mul_zero]

/-- Induced ring map `TruncPoly R D → TruncPoly S D`. -/
@[expose] def TruncPoly.mapRingMap {R S : Type*} [CommRing R] [CommRing S] (D : Nat)
    (φ : RingMap R S) : RingMap (TruncPoly R D) (TruncPoly S D) where
  toFun := TruncPoly.map φ.toFun
  map_zero := TruncPoly.map_zero φ.toFun φ.map_zero
  map_one := TruncPoly.map_one φ.toFun φ.map_zero φ.map_one
  map_add := TruncPoly.map_add φ.toFun φ.map_add
  map_neg := TruncPoly.map_neg φ.toFun φ.map_neg
  map_mul := TruncPoly.map_mul φ.toFun φ.map_zero φ.map_add φ.map_mul

/-- Ring map from an `AlgHom`. -/
@[expose] def AlgHom.ringMap {K : Type*} [CommRing K] {d1 d2 : Nat}
    {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2} (φ : AlgHom A1 A2) :
    RingMap (AlgElem A1) (AlgElem A2) where
  toFun := φ.toFun
  map_zero := φ.map_zero
  map_one := φ.map_one
  map_add := φ.map_add
  map_neg := φ.map_neg
  map_mul := φ.map_mul

/-- Scalar embedding ring map `K → AlgElem A`. -/
@[expose] def AlgElem.scalarRingMap {K : Type*} [CommRing K] {d : Nat} (A : FinAlgebra K d) :
    RingMap K (AlgElem A) where
  toFun := AlgElem.scalar
  map_zero := AlgElem.scalar_zero
  map_one := AlgElem.scalar_one
  map_add := AlgElem.scalar_add
  map_neg := AlgElem.scalar_neg
  map_mul := AlgElem.scalar_mul

theorem RingMap.map_sub {R W : Type*} [CommRing R] [CommRing W] (φ : RingMap R W) (a b : R) :
    φ.toFun (a - b) = φ.toFun a - φ.toFun b := by
  have h1 : a - b = a + -b := by ring1
  have h2 : φ.toFun a + -φ.toFun b = φ.toFun a - φ.toFun b := by ring1
  rw [h1, φ.map_add, φ.map_neg, h2]

theorem RingMap.map_pow {R W : Type*} [CommRing R] [CommRing W] (φ : RingMap R W) (a : R) :
    (k : Nat) → φ.toFun (a ^ k) = (φ.toFun a) ^ k
  | 0 => by rw [pow_zero, pow_zero, φ.map_one]
  | k + 1 => by rw [pow_succ, pow_succ, φ.map_mul, φ.map_pow a k]

theorem RingMap.map_natCast {R W : Type*} [CommRing R] [CommRing W] (φ : RingMap R W) :
    (n : Nat) → φ.toFun (n : R) = (n : W)
  | 0 => by rw [Nat.cast_zero, Nat.cast_zero, φ.map_zero]
  | n + 1 => by rw [Nat.cast_succ, Nat.cast_succ, φ.map_add, φ.map_natCast n, φ.map_one]

theorem RingMap.map_sumFin {R W : Type*} [CommRing R] [CommRing W] (φ : RingMap R W) :
    {m : Nat} → (f : Fin m → R) → φ.toFun (sumFin f) = sumFin (fun i => φ.toFun (f i))
  | 0, _ => φ.map_zero
  | _ + 1, f => by rw [sumFin_succ, sumFin_succ, φ.map_add, φ.map_sumFin (fun i => f i.succ)]

theorem RingMap.map_ringProdFin {R W : Type*} [CommRing R] [CommRing W] (φ : RingMap R W) :
    {m : Nat} → (f : Fin m → R) → φ.toFun (ringProdFin f) = ringProdFin (fun i => φ.toFun (f i))
  | 0, _ => φ.map_one
  | _ + 1, f => by
      change φ.toFun (f 0 * ringProdFin fun i => f i.succ) = φ.toFun (f 0) * ringProdFin (fun i => φ.toFun (f i.succ))
      rw [φ.map_mul, φ.map_ringProdFin (fun i => f i.succ)]

/-- Any ring map out of an `ExplicitField K` into a non-degenerate commutative ring (`1 ≠ 0`) is injective. -/
theorem RingMap.injective_of_field {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (φ : RingMap K W) (h1 : (1 : W) ≠ 0) {a b : K} (h : φ.toFun a = φ.toFun b) : a = b := by
  by_cases hab : a = b
  · exact hab
  · exfalso
    have hDiff : a - b ≠ 0 := fun h0 => hab (by calc a = (a - b) + b := by ring1
                                                  _ = 0 + b := by rw [h0]
                                                  _ = b := zero_add b)
    have hInv := ExplicitField.mul_inv_cancel (a - b) hDiff
    have hMap := congrArg φ.toFun hInv
    rw [φ.map_mul, φ.map_sub, h, φ.map_one] at hMap
    have hZ : (φ.toFun b - φ.toFun b) * φ.toFun (a - b)⁻¹ = 0 := by ring1
    rw [hZ] at hMap
    exact h1 hMap.symm

/-- Evaluate `p : DensePolynomial K` at `x : W` along any `RingMap K W`. -/
@[expose] def evalPolyRing {K W : Type*} [CommRing K] [CommRing W]
    (φ : RingMap K W) (p : DensePolynomial K) (x : W) : W :=
  evalRingCoeffs (p.coeffs.map φ.toFun) x

private theorem list_len_append {α : Type*} : (a b : List α) → (a ++ b).length = a.length + b.length
  | [], b => by change b.length = 0 + b.length; rw [Nat.zero_add]
  | _ :: as, b => by
      change (as ++ b).length + 1 = (as.length + 1) + b.length
      rw [list_len_append as b]; omega0

private theorem list_len_replicate {α : Type*} (a : α) : (n : Nat) → (List.replicate n a).length = n
  | 0 => rfl
  | n + 1 => by change (List.replicate n a).length + 1 = n + 1; rw [list_len_replicate a n]

private theorem list_map_append' {α β : Type*} (f : α → β) :
    (a b : List α) → (a ++ b).map f = a.map f ++ b.map f
  | [], _ => rfl
  | x :: xs, b => congrArg (f x :: ·) (list_map_append' f xs b)

private theorem list_map_comp' {α β γ : Type*} (g : β → γ) (f : α → β) :
    (l : List α) → (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | _ :: xs => congrArg (_ :: ·) (list_map_comp' g f xs)

private theorem list_reverse_append' {α : Type*} :
    (a b : List α) → (a ++ b).reverse = b.reverse ++ a.reverse := by
  have hAux : ∀ (l acc : List α), l.reverseAux acc = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro acc
        change xs.reverseAux (x :: acc) = xs.reverseAux [x] ++ acc
        rw [ih (x :: acc), ih [x]]
        have hAssoc : ∀ (u v w : List α), (u ++ v) ++ w = u ++ (v ++ w) := by
          intro u
          induction u with
          | nil => intro _ _; rfl
          | cons y ys ihy => intro v w; exact congrArg (y :: ·) (ihy v w)
        rw [hAssoc]; rfl
  have hCons : ∀ (x : α) (xs : List α), (x :: xs).reverse = xs.reverse ++ [x] :=
    fun x xs => hAux xs [x]
  have hNil : ∀ (u : List α), u ++ [] = u := by
    intro u
    induction u with
    | nil => rfl
    | cons y ys ihy => exact congrArg (y :: ·) ihy
  have hAssoc : ∀ (u v w : List α), (u ++ v) ++ w = u ++ (v ++ w) := by
    intro u
    induction u with
    | nil => intro _ _; rfl
    | cons y ys ihy => intro v w; exact congrArg (y :: ·) (ihy v w)
  intro a
  induction a with
  | nil => intro b; exact (hNil b.reverse).symm
  | cons x xs ih =>
      intro b
      change (x :: (xs ++ b)).reverse = b.reverse ++ (x :: xs).reverse
      rw [hCons, hCons, ih b, hAssoc]

private theorem list_reverse_cons' {α : Type*} (a : α) (as : List α) :
    (a :: as).reverse = as.reverse ++ [a] :=
  list_reverse_append' [a] as

private theorem evalRingCoeffs_dropWhile_zero {K W : Type*} [CommRing K] [DecidableEq K] [CommRing W]
    (φ : RingMap K W) (cs : List K) (x : W) :
    evalRingCoeffs ((cs.dropWhile fun c => decide (c = 0)).map φ.toFun) x =
      evalRingCoeffs (cs.map φ.toFun) x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      unfold List.dropWhile
      by_cases hc : c = 0
      · subst hc
        rw [decide_eq_true rfl, ih, List.map_cons, evalRingCoeffs_cons, φ.map_zero, zero_mul, zero_add]
      · rw [decide_eq_false hc]

theorem evalPolyRing_normalize {K W : Type*} [CommRing K] [DecidableEq K] [CommRing W]
    (φ : RingMap K W) (p : DensePolynomial K) (x : W) :
    evalPolyRing φ p.normalize x = evalPolyRing φ p x :=
  evalRingCoeffs_dropWhile_zero φ p.coeffs x

theorem evalPolyRing_zero {K W : Type*} [CommRing K] [CommRing W] (φ : RingMap K W) (x : W) :
    evalPolyRing φ 0 x = 0 := rfl

theorem evalPolyRing_constant {K W : Type*} [CommRing K] [CommRing W] (φ : RingMap K W) (c : K) (x : W) :
    evalPolyRing φ (DensePolynomial.constant c) x = φ.toFun c := by
  unfold evalPolyRing DensePolynomial.constant
  rw [List.map_cons, List.map_nil, evalRingCoeffs_cons]
  change φ.toFun c * x ^ 0 + 0 = φ.toFun c
  rw [pow_zero, mul_one, add_zero]

theorem evalPolyRing_comp {K S W : Type*} [CommRing K] [CommRing S] [CommRing W]
    (ψ : RingMap S W) (φ : RingMap K S) (p : DensePolynomial K) (x : S) :
    ψ.toFun (evalPolyRing φ p x) = evalPolyRing (ψ.comp φ) p (ψ.toFun x) := by
  unfold evalPolyRing
  have hGo : ∀ (cs : List K), ψ.toFun (evalRingCoeffs (cs.map φ.toFun) x) =
      evalRingCoeffs (cs.map (ψ.comp φ).toFun) (ψ.toFun x) := by
    intro cs
    induction cs with
    | nil => exact ψ.map_zero
    | cons c rest ih =>
        rw [List.map_cons, List.map_cons, evalRingCoeffs_cons, evalRingCoeffs_cons,
          ψ.map_add, ψ.map_mul, ψ.map_pow, ih, length_map, length_map]
        rfl
  exact hGo p.coeffs

theorem evalPolyRing_id {K : Type*} [CommRing K] (p : DensePolynomial K) (x : K) :
    evalPolyRing (RingMap.id K) p x = p.eval x := by
  unfold evalPolyRing DensePolynomial.eval evalRingCoeffs DensePolynomial.evalCoeffs
  have hMapId : ∀ (ls : List K), ls.map (fun t => t) = ls := by
    intro ls
    induction ls with
    | nil => rfl
    | cons a as ih => exact congrArg (a :: ·) ih
  change (p.coeffs.map (fun t => t)).foldl (fun acc c => acc * x + c) 0 = _
  rw [hMapId]

/-- Evaluating at an embedded scalar preserves the original polynomial value. -/
theorem evalPolyRing_at_scalar {K L : Type*} [CommRing K] [CommRing L]
    (embedding : RingMap K L) (polynomial : DensePolynomial K) (x : K) :
    evalPolyRing embedding polynomial (embedding.toFun x) = embedding.toFun (polynomial.eval x) := by
  have mapped := evalPolyRing_comp embedding (RingMap.id K) polynomial x
  rw [evalPolyRing_id] at mapped
  exact mapped.symm

/-- A scalar is a root after an injective coefficient embedding exactly when it was a root before embedding. -/
theorem evalPolyRing_at_scalar_zero_iff {K L : Type*} [CommRing K] [CommRing L]
    (embedding : RingMap K L) (injective : Function.Injective embedding.toFun) (polynomial : DensePolynomial K)
    (x : K) : evalPolyRing embedding polynomial (embedding.toFun x) = 0 ↔ polynomial.eval x = 0 := by
  rw [evalPolyRing_at_scalar]
  exact ⟨fun zero => injective (zero.trans embedding.map_zero.symm),
    fun zero => (congrArg embedding.toFun zero).trans embedding.map_zero⟩

theorem evalPolyRing_eval_congr {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) {p q : DensePolynomial K} (x : W)
    (hEq : ∀ t : K, p.eval t = q.eval t) :
    evalPolyRing φ p x = evalPolyRing φ q x := by
  rw [← evalPolyRing_normalize φ p x, ← evalPolyRing_normalize φ q x,
    charZero_normalize_eq_of_eval_eq hK hEq]

theorem evalPolyRing_add {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) (p q : DensePolynomial K) (x : W) :
    evalPolyRing φ (p + q) x = evalPolyRing φ p x + evalPolyRing φ q x := by
  have hPad : ∀ (n : Nat) (cs : List K),
      evalRingCoeffs ((List.replicate n (0 : K) ++ cs).map φ.toFun) x = evalRingCoeffs (cs.map φ.toFun) x := by
    intro n cs
    induction n with
    | zero => rfl
    | succ n ih =>
        change evalRingCoeffs (φ.toFun 0 :: (List.replicate n (0 : K) ++ cs).map φ.toFun) x = _
        rw [evalRingCoeffs_cons, φ.map_zero, zero_mul, zero_add, ih]
  have hZip : ∀ (as bs : List K), as.length = bs.length →
      evalRingCoeffs ((List.zipWith (· + ·) as bs).map φ.toFun) x =
        evalRingCoeffs (as.map φ.toFun) x + evalRingCoeffs (bs.map φ.toFun) x := by
    intro as
    induction as with
    | nil =>
        intro bs hLen
        cases bs with
        | nil => change (0 : W) = 0 + 0; ring1
        | cons _ _ => cases hLen
    | cons a as ih =>
        intro bs hLen
        cases bs with
        | nil => cases hLen
        | cons b bs =>
            have hSub : as.length = bs.length := Nat.succ.inj hLen
            have hZipLen : (List.zipWith (· + ·) as bs).length = as.length := by
              have hGen : ∀ (xs ys : List K),
                  xs.length = ys.length → (List.zipWith (· + ·) xs ys).length = xs.length := by
                intro xs
                induction xs with
                | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => cases h
                | cons u us ihu =>
                    intro ys h; cases ys with
                    | nil => cases h
                    | cons v vs => exact congrArg Nat.succ (ihu vs (Nat.succ.inj h))
              exact hGen as bs hSub
            change evalRingCoeffs (φ.toFun (a + b) :: (List.zipWith (· + ·) as bs).map φ.toFun) x = _
            rw [evalRingCoeffs_cons, List.map_cons, List.map_cons, evalRingCoeffs_cons, evalRingCoeffs_cons,
              length_map, length_map, length_map, hZipLen, hSub, φ.map_add, ih bs hSub]
            ring1
  let m := if p.coeffs.length ≤ q.coeffs.length then q.coeffs.length else p.coeffs.length
  let ps := List.replicate (m - p.coeffs.length) (0 : K) ++ p.coeffs
  let qs := List.replicate (m - q.coeffs.length) (0 : K) ++ q.coeffs
  have hPLen : ps.length = m := by
    dsimp only [ps]; rw [list_len_append, list_len_replicate]
    have hLe : p.coeffs.length ≤ m := by
      dsimp only [m]; by_cases h : p.coeffs.length ≤ q.coeffs.length
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]
    omega0
  have hQLen : qs.length = m := by
    dsimp only [qs]; rw [list_len_append, list_len_replicate]
    have hLe : q.coeffs.length ≤ m := by
      dsimp only [m]; by_cases h : p.coeffs.length ≤ q.coeffs.length
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; omega0
    omega0
  have hEvEq : ∀ t : K, (p + q).eval t = (⟨List.zipWith (· + ·) ps qs⟩ : DensePolynomial K).eval t := fun t => by
    rw [DensePolynomial.eval_add]
    change p.eval t + q.eval t = DensePolynomial.evalCoeffs t (List.zipWith (· + ·) ps qs)
    rw [DensePolynomial.evalCoeffs_zipWith_add t ps qs (hPLen.trans hQLen.symm)]
    dsimp only [ps, qs]
    rw [DensePolynomial.evalCoeffs_replicate_zero_append, DensePolynomial.evalCoeffs_replicate_zero_append]; rfl
  rw [evalPolyRing_eval_congr hK φ x hEvEq]
  unfold evalPolyRing
  rw [hZip ps qs (hPLen.trans hQLen.symm), hPad, hPad]

theorem evalPolyRing_scale {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) (c : K) (p : DensePolynomial K) (x : W) :
    evalPolyRing φ (DensePolynomial.scale c p) x = φ.toFun c * evalPolyRing φ p x := by
  have hEv : ∀ t : K, (DensePolynomial.scale c p).eval t =
      (⟨p.coeffs.map (c * ·)⟩ : DensePolynomial K).eval t := fun t => by
    rw [DensePolynomial.eval_scale]
    change c * DensePolynomial.evalCoeffs t p.coeffs = DensePolynomial.evalCoeffs t (p.coeffs.map (c * ·))
    induction p.coeffs with
    | nil => exact mul_zero c
    | cons a as ih =>
        rw [List.map_cons, DensePolynomial.evalCoeffs_cons_expansion, DensePolynomial.evalCoeffs_cons_expansion,
          length_map, ← ih]; ring1
  rw [evalPolyRing_eval_congr hK φ x hEv]
  unfold evalPolyRing
  induction p.coeffs with
  | nil => exact (mul_zero _).symm
  | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, evalRingCoeffs_cons, evalRingCoeffs_cons,
        length_map, length_map, length_map, φ.map_mul, ih]; ring1

theorem evalPolyRing_neg {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) (p : DensePolynomial K) (x : W) :
    evalPolyRing φ (-p) x = -evalPolyRing φ p x := by
  have hEv : ∀ t : K, (-p).eval t = (DensePolynomial.scale (-1) p).eval t := fun t => by
    rw [DensePolynomial.eval_neg, DensePolynomial.eval_scale]; ring1
  rw [evalPolyRing_eval_congr hK φ x hEv, evalPolyRing_scale hK, φ.map_neg, φ.map_one]; ring1

theorem evalPolyRing_sub {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) (p q : DensePolynomial K) (x : W) :
    evalPolyRing φ (p - q) x = evalPolyRing φ p x - evalPolyRing φ q x := by
  have hEv : ∀ t : K, (p - q).eval t = (p + -q).eval t := fun t => by
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_add, DensePolynomial.eval_neg]; ring1
  rw [evalPolyRing_eval_congr hK φ x hEv, evalPolyRing_add hK, evalPolyRing_neg hK]; ring1

theorem evalPolyRing_mul {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) (p q : DensePolynomial K) (x : W) :
    evalPolyRing φ (p * q) x = evalPolyRing φ p x * evalPolyRing φ q x := by
  have hShiftScale : ∀ (c : K) (k : Nat) (ls : List K),
      evalPolyRing φ (DensePolynomial.scale c (DensePolynomial.shift k ⟨ls⟩)) x =
        (φ.toFun c * x ^ k) * evalRingCoeffs (ls.map φ.toFun) x := by
    intro c k ls
    have hEv : ∀ t : K, (DensePolynomial.scale c (DensePolynomial.shift k ⟨ls⟩)).eval t =
        (⟨ls.map (c * ·) ++ List.replicate k 0⟩ : DensePolynomial K).eval t := fun t => by
      rw [DensePolynomial.eval_scale, DensePolynomial.eval_shift]
      change c * (DensePolynomial.evalCoeffs t ls * t ^ k) =
        DensePolynomial.evalCoeffs t (ls.map (c * ·) ++ List.replicate k 0)
      rw [DensePolynomial.evalCoeffs_append_replicate_zero]
      have hSc : DensePolynomial.evalCoeffs t (ls.map (c * ·)) = c * DensePolynomial.evalCoeffs t ls := by
        induction ls with
        | nil => exact (mul_zero c).symm
        | cons a as ih =>
            rw [List.map_cons, DensePolynomial.evalCoeffs_cons_expansion, DensePolynomial.evalCoeffs_cons_expansion,
              length_map, ih]; ring1
      rw [hSc]; ring1
    rw [evalPolyRing_eval_congr hK φ x hEv]
    unfold evalPolyRing
    have hMapRep : ∀ t : Nat, (List.replicate t (0 : K)).map φ.toFun = List.replicate t (0 : W) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => change φ.toFun 0 :: _ = 0 :: _; rw [φ.map_zero, ih]
    rw [list_map_append', hMapRep k, list_map_comp']
    have hEvalRep0 : ∀ t : Nat, evalRingCoeffs (List.replicate t (0 : W)) x = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht =>
          change evalRingCoeffs (0 :: List.replicate t (0 : W)) x = 0
          rw [evalRingCoeffs_cons, zero_mul, zero_add]; exact iht
    have hEvalApp : ∀ (xs : List K),
        evalRingCoeffs (xs.map (fun a => φ.toFun (c * a)) ++ List.replicate k (0 : W)) x =
          (φ.toFun c * x ^ k) * evalRingCoeffs (xs.map φ.toFun) x := by
      intro xs
      induction xs with
      | nil =>
          change evalRingCoeffs (List.replicate k (0 : W)) x = (φ.toFun c * x ^ k) * 0
          rw [mul_zero]; exact hEvalRep0 k
      | cons a as ih =>
          rw [List.map_cons, List.cons_append, evalRingCoeffs_cons, List.map_cons, evalRingCoeffs_cons,
            list_len_append, length_map, list_len_replicate, length_map, φ.map_mul, ih, pow_add]
          ring1
    exact hEvalApp ls
  have hList : ∀ cs : List K,
      evalPolyRing φ (⟨cs⟩ * q) x = evalRingCoeffs (cs.map φ.toFun) x * evalPolyRing φ q x := by
    intro cs
    induction cs with
    | nil =>
        have hZ : ∀ t : K, (⟨[]⟩ * q).eval t = (0 : DensePolynomial K).eval t := fun t => by
          rw [DensePolynomial.eval_mul, DensePolynomial.eval_zero]; exact zero_mul _
        rw [evalPolyRing_eval_congr hK φ x hZ, evalPolyRing_zero]
        change (0 : W) = 0 * _; exact (zero_mul _).symm
    | cons c rest ih =>
        have hDecomp : ∀ t : K, (⟨c :: rest⟩ * q).eval t =
            (DensePolynomial.scale c (DensePolynomial.shift rest.length q) + ⟨rest⟩ * q).eval t := fun t => by
          rw [DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_scale,
            DensePolynomial.eval_shift, DensePolynomial.eval_mul]
          change DensePolynomial.evalCoeffs t (c :: rest) * q.eval t =
            c * (q.eval t * t ^ rest.length) + DensePolynomial.evalCoeffs t rest * q.eval t
          rw [DensePolynomial.evalCoeffs_cons_expansion]; ring1
        rw [evalPolyRing_eval_congr hK φ x hDecomp, evalPolyRing_add hK, ih, hShiftScale c rest.length q.coeffs,
          List.map_cons, evalRingCoeffs_cons, length_map]
        change (φ.toFun c * x ^ rest.length) * evalPolyRing φ q x +
            evalRingCoeffs (rest.map φ.toFun) x * evalPolyRing φ q x = _
        ring1
  exact hList p.coeffs

theorem evalPolyRing_mapDensePoly {K E W : Type*} [ExplicitField K] [DecidableEq K]
    [ExplicitField E] [DecidableEq E] [CommRing W]
    (ι : RingMap K E) (σ : RingMap E W) (p : DensePolynomial K) (x : W) :
    evalPolyRing σ (mapDensePoly ι.toFun p) x = evalPolyRing (σ.comp ι) p x := by
  unfold evalPolyRing mapDensePoly
  rw [list_map_comp']; rfl

/-- Bridge between descending `evalRingCoeffs` and ascending `evalAscRing`. -/
theorem evalRingCoeffs_eq_evalAscRing_reverse {W : Type*} [CommRing W] (cs : List W) (x : W) :
    evalRingCoeffs cs x = evalAscRing cs.reverse x := by
  have hAppend : ∀ (as bs : List W),
      evalAscRing (as ++ bs) x = evalAscRing as x + x ^ as.length * evalAscRing bs x := by
    intro as
    induction as with
    | nil => intro bs; change evalAscRing bs x = 0 + x ^ 0 * evalAscRing bs x; rw [pow_zero, one_mul, zero_add]
    | cons a as ih =>
        intro bs
        change a + x * evalAscRing (as ++ bs) x = (a + x * evalAscRing as x) + x ^ (as.length + 1) * evalAscRing bs x
        rw [ih bs, pow_succ]; ring1
  have hLenRev : ∀ (l : List W), l.reverse.length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        have hCons : (a :: as).reverse = as.reverse ++ [a] := by
          have h := list_reverse_append' [a] as
          exact h
        rw [hCons, list_len_append, ih]; rfl
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      have hCons : (c :: rest).reverse = rest.reverse ++ [c] := list_reverse_append' [c] rest
      rw [evalRingCoeffs_cons, hCons, hAppend, hLenRev, ih]
      change c * x ^ rest.length + evalAscRing rest.reverse x =
        evalAscRing rest.reverse x + x ^ rest.length * (c + x * 0)
      ring1

/-- Finite sum of `DensePolynomial K` indexed by `Fin n`. -/
@[expose] def polySumFin {K : Type*} [ExplicitField K] [DecidableEq K] :
    {n : Nat} → (Fin n → DensePolynomial K) → DensePolynomial K
  | 0, _ => 0
  | _ + 1, f => f 0 + polySumFin fun i => f i.succ

theorem evalPolyRing_polySumFin {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) :
    {n : Nat} → (f : Fin n → DensePolynomial K) → (x : W) →
      evalPolyRing φ (polySumFin f) x = sumFin fun i => evalPolyRing φ (f i) x
  | 0, _, _ => rfl
  | _ + 1, f, x => by
      change evalPolyRing φ (f 0 + polySumFin fun i => f i.succ) x = _
      rw [evalPolyRing_add hK, sumFin_succ, evalPolyRing_polySumFin hK φ (fun i => f i.succ) x]

/-- Determinant of a matrix of polynomials over `K`, defined by first-column Laplace expansion. -/
@[expose] def polyDet {K : Type*} [ExplicitField K] [DecidableEq K] :
    {n : Nat} → (Fin n → Fin n → DensePolynomial K) → DensePolynomial K
  | 0, _ => DensePolynomial.constant 1
  | _ + 1, M =>
      polySumFin fun row =>
        DensePolynomial.scale ((-1 : K) ^ row.val) (M row 0) * polyDet (ringFirstColMinor M row)

theorem evalPolyRing_polyDet {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) :
    {n : Nat} → (M : Fin n → Fin n → DensePolynomial K) → (x : W) →
      evalPolyRing φ (polyDet M) x = ringDet fun i j => evalPolyRing φ (M i j) x
  | 0, _, x => by
      change evalPolyRing φ (DensePolynomial.constant 1) x = 1
      rw [evalPolyRing_constant, φ.map_one]
  | _ + 1, M, x => by
      change evalPolyRing φ (polySumFin fun row =>
          DensePolynomial.scale ((-1 : K) ^ row.val) (M row 0) * polyDet (ringFirstColMinor M row)) x = _
      rw [evalPolyRing_polySumFin hK]
      change sumFin _ = sumFin _
      apply sumFin_congr; intro row
      rw [evalPolyRing_mul hK, evalPolyRing_scale hK, φ.map_pow, φ.map_neg, φ.map_one,
        evalPolyRing_polyDet hK φ (ringFirstColMinor M row) x]
      rfl

theorem eval_polyDet {K : Type*} [ExplicitField K] [DecidableEq K] (hK : CharZeroField K) {n : Nat}
    (M : Fin n → Fin n → DensePolynomial K) (x : K) :
    (polyDet M).eval x = ringDet fun i j => (M i j).eval x := by
  rw [← evalPolyRing_id, evalPolyRing_polyDet hK (RingMap.id K) M x]
  apply ringDet_congr; intro i j; exact evalPolyRing_id (M i j) x

/-- Left-multiplication polynomial matrix `L_g(X) ∈ M_d(K[X])` for `g ∈ E[X]`. -/
@[expose] def leftMulPolyMatrix {K : Type*} [ExplicitField K] [DecidableEq K] {d : Nat}
    (E : FinFieldExt K d) (g : DensePolynomial (AlgElem E.toFinAlgebra)) :
    Fin d → Fin d → DensePolynomial K :=
  fun i j => ⟨g.coeffs.map fun c => (c * AlgElem.basisVec j).val i⟩

/-- Polynomial norm `N_{E/K}(g) = det(L_g(X)) ∈ K[X]` for `g ∈ E[X]`. -/
@[expose] def polyNorm {K : Type*} [ExplicitField K] [DecidableEq K] {d : Nat}
    (E : FinFieldExt K d) (g : DensePolynomial (AlgElem E.toFinAlgebra)) : DensePolynomial K :=
  polyDet (leftMulPolyMatrix E g)

theorem eval_leftMulPolyMatrix {K : Type*} [ExplicitField K] [DecidableEq K] {d : Nat}
    (E : FinFieldExt K d) (g : DensePolynomial (AlgElem E.toFinAlgebra)) (t : K) (i j : Fin d) :
    (leftMulPolyMatrix E g i j).eval t = (leftMulMatrix E (g.eval (AlgElem.scalar t))) i j := by
  unfold leftMulPolyMatrix
  rw [leftMulMatrix_apply]
  have hList : ∀ cs : List (AlgElem E.toFinAlgebra),
      (⟨cs.map fun c => (c * AlgElem.basisVec j).val i⟩ : DensePolynomial K).eval t =
        ((⟨cs⟩ : DensePolynomial (AlgElem E.toFinAlgebra)).eval (AlgElem.scalar t) * AlgElem.basisVec j).val i := by
    intro cs
    induction cs with
    | nil =>
        change (0 : K) = (0 * AlgElem.basisVec j).val i
        rw [zero_mul, AlgElem.zero_val, vecZero_apply]
    | cons c rest ih =>
        change DensePolynomial.evalCoeffs t ((c * AlgElem.basisVec j).val i ::
            rest.map fun a => (a * AlgElem.basisVec j).val i) =
          (DensePolynomial.evalCoeffs (AlgElem.scalar t) (c :: rest) * AlgElem.basisVec j).val i
        rw [DensePolynomial.evalCoeffs_cons_expansion, DensePolynomial.evalCoeffs_cons_expansion,
          length_map, add_mul, AlgElem.add_val, vecAdd_apply]
        congr 1
        · rw [← AlgElem.scalar_pow, mul_assoc, mul_comm (AlgElem.scalar (t ^ rest.length)),
            ← mul_assoc, mul_comm _ (AlgElem.scalar (t ^ rest.length)), AlgElem.scalar_mul_eq_smul,
            AlgElem.smul_val, vecSmul_apply, mul_comm]
  exact hList g.coeffs

theorem eval_polyNorm {K : Type*} [ExplicitField K] [DecidableEq K] (hK : CharZeroField K) {d : Nat}
    (E : FinFieldExt K d) (g : DensePolynomial (AlgElem E.toFinAlgebra)) (t : K) :
    (polyNorm E g).eval t = fieldExtNorm E (g.eval (AlgElem.scalar t)) := by
  unfold polyNorm
  rw [fieldExtNorm_eq_scalarDeterminant, eval_polyDet hK]
  have hMatEq : leftMulMatrix E (g.eval (AlgElem.scalar t)) =
      Purelib.LinearAlgebra.Matrix.matrixOfFn fun i j => (leftMulPolyMatrix E g i j).eval t := by
    apply vector_ext; intro i; apply vector_ext; intro j
    rw [Purelib.LinearAlgebra.Matrix.matrixOfFn_apply, eval_leftMulPolyMatrix]
  rw [hMatEq, ringDet_eq_scalarDeterminant]

theorem eval_polyNorm_mul {K : Type*} [ExplicitField K] [DecidableEq K] (hK : CharZeroField K) {d : Nat}
    (E : FinFieldExt K d) (g h : DensePolynomial (AlgElem E.toFinAlgebra)) (t : K) :
    (polyNorm E (g * h)).eval t = (polyNorm E g).eval t * (polyNorm E h).eval t := by
  rw [eval_polyNorm hK, eval_polyNorm hK, eval_polyNorm hK, DensePolynomial.eval_mul, fieldExtNorm_mul]

theorem eval_polyNorm_mapScalar {K : Type*} [ExplicitField K] [DecidableEq K] (hK : CharZeroField K) {d : Nat}
    (E : FinFieldExt K d) (P : DensePolynomial K) (t : K) :
    (polyNorm E (mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) P)).eval t = (P.eval t) ^ d := by
  rw [eval_polyNorm hK]
  have hMapEval : (mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) P).eval (AlgElem.scalar t) =
      AlgElem.scalar (P.eval t) := by
    have h1 := evalPolyRing_id (mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) P) (AlgElem.scalar t)
    have h2 := evalPolyRing_comp (AlgElem.scalarRingMap E.toFinAlgebra) (RingMap.id K) P t
    rw [evalPolyRing_id] at h2
    rw [← h1]
    change evalPolyRing (RingMap.id (AlgElem E.toFinAlgebra))
        (mapDensePoly (AlgElem.scalarRingMap E.toFinAlgebra).toFun P) (AlgElem.scalar t) = _
    rw [evalPolyRing_mapDensePoly (AlgElem.scalarRingMap E.toFinAlgebra) (RingMap.id _) P]
    exact h2.symm
  rw [hMapEval, fieldExtNorm_scalar]

/-! ## Section 2: Monic coefficients, companion matrix of `monogenicFieldExt`, and norm factorization -/

/-- Scale a nonzero polynomial `p` by `p.leadingCoeff⁻¹` so its leading coefficient is `1`. -/
@[expose] def makeMonic {K : Type*} [ExplicitField K] [DecidableEq K] (p : DensePolynomial K) :
    DensePolynomial K :=
  (DensePolynomial.scale p.leadingCoeff⁻¹ p).normalize

theorem makeMonic_isZero_false {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} (hp : p.isZero = false) : (makeMonic p).isZero = false := by
  have hLc : p.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hp
  have hInv : p.leadingCoeff⁻¹ ≠ 0 := ExplicitField.inv_ne_zero hLc
  unfold makeMonic
  rw [DensePolynomial.isZero_normalize]
  have hCoeffs := DensePolynomial.scale_coeffs_of_ne_zero hInv p
  have hLen : (DensePolynomial.scale p.leadingCoeff⁻¹ p).degreeCount = p.degreeCount := by
    unfold DensePolynomial.degreeCount
    rw [DensePolynomial.normalize_scale, hCoeffs, length_map]
  cases hZ : (DensePolynomial.scale p.leadingCoeff⁻¹ p).isZero with
  | false => rfl
  | true =>
      exfalso
      have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ
      have hPos := DensePolynomial.degreeCount_pos_of_isZero_false hp
      omega0

theorem makeMonic_natDegree {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} (hp : p.isZero = false) : (makeMonic p).natDegree = p.natDegree := by
  have hLc : p.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hp
  have hInv : p.leadingCoeff⁻¹ ≠ 0 := ExplicitField.inv_ne_zero hLc
  have hCoeffs := DensePolynomial.scale_coeffs_of_ne_zero hInv p
  have hLen : (makeMonic p).degreeCount = p.degreeCount := by
    unfold makeMonic DensePolynomial.degreeCount
    rw [DensePolynomial.normalize_normalize, DensePolynomial.normalize_scale, hCoeffs, length_map]
  have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount (makeMonic_isZero_false hp)
  have h2 := DensePolynomial.natDegree_add_one_eq_degreeCount hp
  omega0

theorem makeMonic_leadingCoeff {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} (hp : p.isZero = false) : (makeMonic p).leadingCoeff = 1 := by
  have hLc : p.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hp
  have hInv : p.leadingCoeff⁻¹ ≠ 0 := ExplicitField.inv_ne_zero hLc
  obtain ⟨rest, hShape, _⟩ := DensePolynomial.normalized_coeffs_shape hp
  have hNorm : (makeMonic p).coeffs =
      (p.leadingCoeff⁻¹ * p.leadingCoeff) :: rest.map (p.leadingCoeff⁻¹ * ·) := by
    unfold makeMonic
    rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hInv p, hShape, List.map_cons]
  have hMul1 : p.leadingCoeff⁻¹ * p.leadingCoeff = 1 := by
    rw [mul_comm]; exact ExplicitField.mul_inv_cancel p.leadingCoeff hLc
  unfold DensePolynomial.leadingCoeff
  have hNN : (makeMonic p).normalize = makeMonic p := DensePolynomial.normalize_normalize _
  rw [hNN, hNorm, hMul1]; rfl

theorem eval_makeMonic {K : Type*} [ExplicitField K] [DecidableEq K]
    (p : DensePolynomial K) (x : K) : (makeMonic p).eval x = p.leadingCoeff⁻¹ * p.eval x := by
  unfold makeMonic; rw [DensePolynomial.eval_normalize, DensePolynomial.eval_scale]

/-- Lower coefficients `c : Fin d → K` of a monic degree-`d` polynomial (`X^d + ∑ c_i X^i`). -/
@[expose] def monicLowerCoeffs {K : Type*} [ExplicitField K] [DecidableEq K]
    (p : DensePolynomial K) (d : Nat) : Fin d → K :=
  fun i => (vecOfPoly d p) i

theorem evalPolyRing_of_monicLowerCoeffs {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (φ : RingMap K W) {p : DensePolynomial K} (hp : p.isZero = false)
    (hMon : p.leadingCoeff = 1) (x : W) :
    evalPolyRing φ p x = x ^ p.natDegree +
      sumFin fun i : Fin p.natDegree => φ.toFun (monicLowerCoeffs p p.natDegree i) * x ^ i.val := by
  let d := p.natDegree
  have hCount : p.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hp).symm
  obtain ⟨rest, hShape, hRestLen⟩ := DensePolynomial.normalized_coeffs_shape hp
  rw [hMon] at hShape
  have hRestDeg : (⟨rest⟩ : DensePolynomial K).degreeCount ≤ d :=
    Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length _) (by rw [hRestLen])
  have hVecEq : ∀ i : Fin d, monicLowerCoeffs p d i = vecOfPoly d ⟨rest⟩ i := by
    intro i
    unfold monicLowerCoeffs vecOfPoly
    rw [vectorOfFn_apply, vectorOfFn_apply]
    unfold coeffAsc
    have hEqL : ∀ (l1 l2 : List K) (k : Nat), l1 = l2 →
        (if h : k < l1.length then l1.get ⟨l1.length - 1 - k, by omega0⟩ else (0 : K)) =
        (if h : k < l2.length then l2.get ⟨l2.length - 1 - k, by omega0⟩ else (0 : K)) := by
      intro l1 l2 _ heq; subst heq; rfl
    have hGetDrop : ∀ (ls : List K) (k : Nat),
        (if h : k < (ls.dropWhile fun c => decide (c = 0)).length then
          (ls.dropWhile fun c => decide (c = 0)).get ⟨(ls.dropWhile fun c => decide (c = 0)).length - 1 - k, by omega0⟩
         else (0 : K)) =
        (if h : k < ls.length then ls.get ⟨ls.length - 1 - k, by omega0⟩ else 0) := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons a as ih =>
          intro k
          by_cases ha : a = 0
          · subst ha
            have hDrop0 : ((0 : K) :: as).dropWhile (fun c => decide (c = 0)) =
                as.dropWhile (fun c => decide (c = 0)) := by
              change (match decide ((0 : K) = 0) with
                | true => as.dropWhile (fun c => decide (c = 0))
                | false => (0 : K) :: as) = _
              rw [decide_eq_true rfl]
            rw [hEqL _ _ k hDrop0, ih k]
            by_cases hk : k < as.length
            · have hk1 : k < (0 :: as).length := Nat.lt_succ_of_lt hk
              rw [dite_eq_left hk, dite_eq_left hk1]
              have hIdx : (0 :: as).length - 1 - k = (as.length - 1 - k) + 1 := by
                change (as.length + 1) - 1 - k = _; omega0
              have hEqG : ∀ (idx : Nat) (h1 : idx < (0 :: as).length) (h2 : as.length - 1 - k < as.length),
                  idx = (as.length - 1 - k) + 1 → (0 :: as).get ⟨idx, h1⟩ = as.get ⟨as.length - 1 - k, h2⟩ := by
                intro idx h1 h2 heq; subst heq; rfl
              exact (hEqG _ _ _ hIdx).symm
            · rw [dite_eq_right hk]
              by_cases hk2 : k < (0 :: as).length
              · rw [dite_eq_left hk2]
                have hIdx0 : (0 :: as).length - 1 - k = 0 := by
                  change (as.length + 1) - 1 - k = 0; omega0
                have hEq0 : ∀ (idx : Nat) (h1 : idx < (0 :: as).length), idx = 0 → (0 :: as).get ⟨idx, h1⟩ = 0 := by
                  intro idx h1 heq; subst heq; rfl
                exact (hEq0 _ _ hIdx0).symm
              · rw [dite_eq_right hk2]
          · have hDropNe : (a :: as).dropWhile (fun c => decide (c = 0)) = a :: as := by
              change (match decide (a = 0) with | true => as.dropWhile (fun c => decide (c = 0)) | false => a :: as) = _
              rw [decide_eq_false ha]
            exact hEqL _ _ k hDropNe
    have hRHS := hGetDrop rest i.val
    have hLHS := hEqL p.normalize.coeffs (1 :: rest) i.val hShape
    change (if h : i.val < p.normalize.coeffs.length then
        p.normalize.coeffs.get ⟨p.normalize.coeffs.length - 1 - i.val, by omega0⟩ else 0) =
      if h : i.val < (rest.dropWhile fun c => decide (c = 0)).length then
        (rest.dropWhile fun c => decide (c = 0)).get
          ⟨(rest.dropWhile fun c => decide (c = 0)).length - 1 - i.val, by omega0⟩
      else 0
    rw [hLHS, hRHS]
    have hLt1 : i.val < (1 :: rest).length := by change i.val < rest.length + 1; omega0
    have hLt2 : i.val < rest.length := by omega0
    rw [dite_eq_left hLt1, dite_eq_left hLt2]
    have hIdx : (1 :: rest).length - 1 - i.val = (rest.length - 1 - i.val) + 1 := by
      change (rest.length + 1) - 1 - i.val = _; omega0
    have hEqG : ∀ (idx : Nat) (h1 : idx < (1 :: rest).length) (h2 : rest.length - 1 - i.val < rest.length),
        idx = (rest.length - 1 - i.val) + 1 → (1 :: rest).get ⟨idx, h1⟩ = rest.get ⟨rest.length - 1 - i.val, h2⟩ := by
      intro idx h1 h2 heq; subst heq; rfl
    exact hEqG _ _ _ hIdx
  have hEvRest : ∀ t : K, p.eval t = (DensePolynomial.shift d (DensePolynomial.constant 1) +
      polyOfVec (vecOfPoly d ⟨rest⟩)).eval t := fun t => by
    rw [← DensePolynomial.eval_normalize p t, DensePolynomial.eval_add, DensePolynomial.eval_shift,
      DensePolynomial.eval_constant, one_mul, eval_polyOfVec_vecOfPoly d ⟨rest⟩ hRestDeg]
    change DensePolynomial.evalCoeffs t p.normalize.coeffs = _
    rw [hShape, DensePolynomial.evalCoeffs_cons_expansion, one_mul, hRestLen]; rfl
  rw [evalPolyRing_eval_congr hK φ x hEvRest, evalPolyRing_add hK]
  have hShift1 : evalPolyRing φ (DensePolynomial.shift d (DensePolynomial.constant 1)) x = x ^ d := by
    have hEv1 : ∀ t : K, (DensePolynomial.shift d (DensePolynomial.constant 1)).eval t =
        (⟨1 :: List.replicate d 0⟩ : DensePolynomial K).eval t := fun t => by
      rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_mul]
      change t ^ d = DensePolynomial.evalCoeffs t ([1] ++ List.replicate d 0)
      rw [DensePolynomial.evalCoeffs_append_replicate_zero]
      change t ^ d = (0 * t + 1) * t ^ d; ring1
    rw [evalPolyRing_eval_congr hK φ x hEv1]
    unfold evalPolyRing
    rw [List.map_cons, evalRingCoeffs_cons, φ.map_one, one_mul, length_map, list_len_replicate]
    have hZ : ∀ t : Nat, evalRingCoeffs ((List.replicate t (0 : K)).map φ.toFun) x = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
          change evalRingCoeffs (φ.toFun 0 :: (List.replicate t (0 : K)).map φ.toFun) x = 0
          rw [evalRingCoeffs_cons, φ.map_zero, zero_mul, zero_add, ih]
    rw [hZ d, add_zero]
  have hPolyVec : ∀ (v : Purelib.Data.Vector K d),
      evalPolyRing φ (polyOfVec v) x = sumFin fun i : Fin d => φ.toFun (v i) * x ^ i.val := by
    intro v
    have hGen : ∀ (k : Nat) (w : Fin k → K),
        evalPolyRing φ (polyOfAscCoeffs w) x = sumFin fun i : Fin k => φ.toFun (w i) * x ^ i.val := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro w
          have hEvS : ∀ t : K, (polyOfAscCoeffs w).eval t =
              (DensePolynomial.constant (w 0) +
                DensePolynomial.shift 1 (polyOfAscCoeffs fun i : Fin k => w i.succ)).eval t := fun t => by
            rw [eval_polyOfAscCoeffs, DensePolynomial.eval_add, DensePolynomial.eval_constant,
              DensePolynomial.eval_shift, eval_polyOfAscCoeffs, sumFin_succ]
            change w 0 * t ^ 0 + sumFin (fun i : Fin k => w i.succ * t ^ (i.val + 1)) =
              w 0 + sumFin (fun i : Fin k => w i.succ * t ^ i.val) * t ^ 1
            rw [pow_zero, mul_one, pow_one]
            congr 1
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro i; rw [pow_succ]; ring1
          rw [evalPolyRing_eval_congr hK φ x hEvS, evalPolyRing_add hK, evalPolyRing_constant, sumFin_succ]
          change φ.toFun (w 0) + _ =
            φ.toFun (w 0) * x ^ 0 + sumFin (fun i : Fin k => φ.toFun (w i.succ) * x ^ (i.val + 1))
          rw [pow_zero, mul_one]
          congr 1
          have hSh : ∀ q : DensePolynomial K, evalPolyRing φ (DensePolynomial.shift 1 q) x =
              evalPolyRing φ q x * x := fun q => by
            have hE : ∀ t : K, (DensePolynomial.shift 1 q).eval t =
                (q * DensePolynomial.shift 1 (DensePolynomial.constant 1)).eval t := fun t => by
              rw [DensePolynomial.eval_shift, DensePolynomial.eval_mul, DensePolynomial.eval_shift,
                DensePolynomial.eval_constant, pow_one, one_mul]
            rw [evalPolyRing_eval_congr hK φ x hE, evalPolyRing_mul hK]
            have hX : evalPolyRing φ (DensePolynomial.shift 1 (DensePolynomial.constant 1)) x = x := by
              have hEx : ∀ t : K, (DensePolynomial.shift 1 (DensePolynomial.constant 1)).eval t =
                  (⟨[1, 0]⟩ : DensePolynomial K).eval t := fun t => by
                rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, pow_one, one_mul]
                change t = (0 * t + 1) * t + 0; ring1
              rw [evalPolyRing_eval_congr hK φ x hEx]
              unfold evalPolyRing
              rw [List.map_cons, List.map_cons, List.map_nil, evalRingCoeffs_cons, evalRingCoeffs_cons,
                φ.map_one, φ.map_zero]
              change 1 * x ^ 1 + (0 * x ^ 0 + 0) = x; rw [pow_one]; ring1
            rw [hX]
          rw [hSh, ih (fun i => w i.succ), ← sumFin_mul_right]
          apply sumFin_congr; intro i; rw [pow_succ]; ring1
    exact hGen d (fun i => v i)
  rw [hShift1, hPolyVec]
  congr 1; apply sumFin_congr; intro i; rw [hVecEq i]

/-- Two vectors whose `polyOfVec` polynomials agree pointwise over a `CharZeroField` are equal. -/
theorem vecOfPoly_polyOfVec_eq {K : Type*} [ExplicitField K] [DecidableEq K] (hK : CharZeroField K)
    (d : Nat) (u v : Purelib.Data.Vector K d)
    (hEv : ∀ t : K, (polyOfVec u).eval t = (polyOfVec v).eval t) : u = v := by
  apply vector_ext; intro idx
  by_cases hEqIdx : u idx = v idx
  · exact hEqIdx
  · exfalso
    let w : Purelib.Data.Vector K d := vecSub u v
    have hEv0 : ∀ t : K, (polyOfVec w).eval t = 0 := fun t => by
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      have hSub := hEv t
      unfold polyOfVec at hSub
      rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs] at hSub
      have hS : sumFin (fun i : Fin d => (vecSub u v) i * t ^ i.val) =
          sumFin (fun i : Fin d => u i * t ^ i.val) - sumFin (fun i : Fin d => v i * t ^ i.val) := by
        have hSubSum : ∀ {m : Nat} (f g : Fin m → K), sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
          intro m
          induction m with
          | zero => intro _ _; change (0 : K) = 0 - 0; ring1
          | succ m ihm => intro f g; rw [sumFin_succ, sumFin_succ, sumFin_succ, ihm]; ring1
        rw [← hSubSum]; apply sumFin_congr; intro i; rw [vecSub_apply]; ring1
      rw [hS, hSub]; ring1
    have hZ := charZero_isZero_of_eval_zero hK hEv0
    have hPolyEval : evalPolyRing (TruncPoly.constMap K d) (polyOfVec w) TruncPoly.varY = 0 := by
      rw [← evalPolyRing_normalize, DensePolynomial.normalize_eq_zero_of_isZero hZ]; rfl
    have hCoeff : (evalPolyRing (TruncPoly.constMap K d) (polyOfVec w) TruncPoly.varY).coeff
        ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ = w idx := by
      have hGen : ∀ (k : Nat) (hk : k ≤ d) (a : Fin k → K),
          evalPolyRing (TruncPoly.constMap K d) (polyOfAscCoeffs a) TruncPoly.varY =
            TruncPoly.ofFn fun i : Fin (d + 1) => if hi : i.val < k then a ⟨i.val, hi⟩ else 0 := by
        intro k
        induction k with
        | zero =>
            intro _ a
            have hZ0 : evalPolyRing (TruncPoly.constMap K d) (polyOfAscCoeffs a) TruncPoly.varY = 0 := by
              rw [evalPolyRing_eval_congr hK (TruncPoly.constMap K d) TruncPoly.varY
                (q := (0 : DensePolynomial K)) (fun t => by rw [eval_polyOfAscCoeffs, DensePolynomial.eval_zero]; rfl)]
              exact evalPolyRing_zero _ _
            rw [hZ0]
            apply TruncPoly.ext; intro i
            rw [TruncPoly.coeff_zero, TruncPoly.coeff_ofFn, dite_eq_right (Nat.not_lt_zero i.val)]
        | succ k ih =>
            intro hk a
            have hEvS : ∀ t : K, (polyOfAscCoeffs a).eval t =
                (DensePolynomial.constant (a 0) +
                  DensePolynomial.shift 1 (polyOfAscCoeffs fun i : Fin k => a i.succ)).eval t := fun t => by
              rw [eval_polyOfAscCoeffs, DensePolynomial.eval_add, DensePolynomial.eval_constant,
                DensePolynomial.eval_shift, eval_polyOfAscCoeffs, sumFin_succ]
              change a 0 * t ^ 0 + sumFin (fun i : Fin k => a i.succ * t ^ (i.val + 1)) =
                a 0 + sumFin (fun i : Fin k => a i.succ * t ^ i.val) * t ^ 1
              rw [pow_zero, mul_one, pow_one]
              congr 1; rw [← sumFin_mul_right]; apply sumFin_congr; intro i; rw [pow_succ]; ring1
            rw [evalPolyRing_eval_congr hK (TruncPoly.constMap K d) TruncPoly.varY hEvS,
              evalPolyRing_add hK, evalPolyRing_constant]
            have hSh : ∀ q : DensePolynomial K,
                evalPolyRing (TruncPoly.constMap K d) (DensePolynomial.shift 1 q) TruncPoly.varY =
                  evalPolyRing (TruncPoly.constMap K d) q TruncPoly.varY * TruncPoly.varY := fun q => by
              have hE : ∀ t : K, (DensePolynomial.shift 1 q).eval t =
                  (q * ⟨[1, 0]⟩).eval t := fun t => by
                rw [DensePolynomial.eval_shift, DensePolynomial.eval_mul, pow_one]
                change q.eval t * t = q.eval t * ((0 * t + 1) * t + 0); ring1
              rw [evalPolyRing_eval_congr hK _ _ hE, evalPolyRing_mul hK]
              congr 1
              unfold evalPolyRing
              rw [List.map_cons, List.map_cons, List.map_nil, evalRingCoeffs_cons, evalRingCoeffs_cons]
              change (1 : TruncPoly K d) * TruncPoly.varY ^ 1 + (0 * TruncPoly.varY ^ 0 + 0) = TruncPoly.varY
              rw [pow_one]; ring1
            rw [hSh, ih (Nat.le_of_succ_le hk) (fun i => a i.succ)]
            apply TruncPoly.ext; intro i
            rw [TruncPoly.coeff_add, TruncPoly.coeff_ofFn, TruncPoly.coeff_mul]
            change (TruncPoly.const (a 0)).coeff i + _ = _
            rw [TruncPoly.coeff_const]
            rcases i with ⟨iv, hiv⟩
            cases iv with
            | zero =>
                rw [ite_eq_left rfl, dite_eq_left (Nat.zero_lt_succ k), sumFin_succ, TruncPoly.coeff_varY]
                have h0Ne : (⟨0 - (0 : Fin 1).val, by omega0⟩ : Fin (d + 1)).val ≠ 1 := by
                  change 0 - 0 ≠ 1; omega0
                rw [ite_eq_right h0Ne, mul_zero]; change a 0 + (0 + 0) = a 0; ring1
            | succ iv' =>
                rw [ite_eq_right (Nat.succ_ne_zero iv'), zero_add]
                calc sumFin (fun r : Fin (iv' + 2) =>
                      (TruncPoly.ofFn fun j : Fin (d + 1) =>
                        if hj : j.val < k then a ⟨j.val + 1, Nat.succ_lt_succ hj⟩ else 0).coeff
                        ⟨r.val, Nat.lt_of_lt_of_le r.isLt hiv⟩ *
                      (TruncPoly.varY (D := d) : TruncPoly K d).coeff ⟨iv' + 1 - r.val, by omega0⟩)
                    = sumFin (fun r : Fin (iv' + 2) =>
                        if r = ⟨iv', by omega0⟩ then
                          (if hlt : iv' < k then a ⟨iv' + 1, Nat.succ_lt_succ hlt⟩ else 0)
                        else 0) := by
                      apply sumFin_congr; intro r
                      rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_varY]
                      by_cases hr : r = ⟨iv', by omega0⟩
                      · subst hr
                        have h1Eq : (⟨iv' + 1 - (⟨iv', by omega0⟩ : Fin (iv' + 2)).val, by omega0⟩ :
                            Fin (d + 1)).val = 1 := by
                          change iv' + 1 - iv' = 1; omega0
                        rw [ite_eq_left rfl, ite_eq_left h1Eq, mul_one]
                      · have hNe : (⟨iv' + 1 - r.val, by omega0⟩ : Fin (d + 1)).val ≠ 1 := by
                          intro h1; change iv' + 1 - r.val = 1 at h1; exact hr (Fin.ext (by change r.val = iv'; omega0))
                        rw [ite_eq_right hr, ite_eq_right hNe, mul_zero]
                  _ = if hlt : iv' < k then a ⟨iv' + 1, Nat.succ_lt_succ hlt⟩ else 0 :=
                      sumFin_ite_eq ⟨iv', by omega0⟩ _
                  _ = if hlt : iv' + 1 < k + 1 then a ⟨iv' + 1, hlt⟩ else 0 := by
                      by_cases hlt : iv' < k
                      · rw [dite_eq_left hlt, dite_eq_left (Nat.succ_lt_succ hlt)]
                      · rw [dite_eq_right hlt, dite_eq_right (fun h => hlt (Nat.lt_of_succ_lt_succ h))]
      unfold polyOfVec
      rw [hGen d (Nat.le_refl d) (fun i => w i), TruncPoly.coeff_ofFn, dite_eq_left idx.isLt]
    rw [hPolyEval, TruncPoly.coeff_zero] at hCoeff
    have hSub0 : u idx - v idx = 0 := by
      have hW : w idx = u idx - v idx := vecSub_apply u v idx
      rw [← hW]; exact hCoeff.symm
    exact hEqIdx (by calc u idx = (u idx - v idx) + v idx := by ring1
                       _ = 0 + v idx := by rw [hSub0]
                       _ = v idx := zero_add _)

/-- Companion matrix identity: in `E = monogenicFieldExt hK m`, left multiplication by `monogenicGen`
equals `companionMatrix (monicLowerCoeffs (makeMonic m) m.natDegree)`. -/
theorem leftMulMatrix_monogenicGen_eq_companion {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    let E := monogenicFieldExt hK m hNz hDeg hIrred
    let α := monogenicGen hK m hNz hDeg hIrred
    let mc := monicLowerCoeffs (makeMonic m) m.natDegree
    ∀ i j : Fin m.natDegree, leftMulMatrix E α i j = companionMatrix mc i j := by
  dsimp only
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  let α := monogenicGen hK m hNz hDeg hIrred
  let mM := makeMonic m
  let mc := monicLowerCoeffs mM d
  have hMMNz : mM.isZero = false := makeMonic_isZero_false hNz
  have hMMDeg : mM.natDegree = d := makeMonic_natDegree hNz
  have hMMLc : mM.leadingCoeff = 1 := makeMonic_leadingCoeff hNz
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hBasisPow : ∀ j : Fin d, AlgElem.basisVec (A := E.toFinAlgebra) j =
      monogenicProj hK m hNz hDeg hIrred (DensePolynomial.shift j.val (DensePolynomial.constant (1 : K))) := by
    intro j
    have hEv : ∀ t : K, (polyOfVec (unitVec (K := K) j)).eval t =
        (DensePolynomial.shift j.val (DensePolynomial.constant (1 : K))).eval t := fun t => by
      rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_mul]
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      calc sumFin (fun i : Fin d => (unitVec (K := K) j) i * t ^ i.val)
          = sumFin (fun i : Fin d => if i = j then t ^ j.val else 0) := by
            apply sumFin_congr; intro i; rw [unitVec_apply]
            by_cases hi : i = j
            · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
            · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
        _ = t ^ j.val := sumFin_ite_eq j _
    rw [← evalPolyAlg_monogenicGen_eq_proj, ← monogenic_eq_evalPolyAlg hK m hNz hDeg hIrred (AlgElem.basisVec j)]
    rw [AlgElem.basisVec_val, ← evalPolyAlg_normalize, ← evalPolyAlg_normalize (DensePolynomial.shift j.val _),
      charZero_normalize_eq_of_eval_eq hK hEv]
  intro i j
  rw [leftMulMatrix_apply]
  have hProd : α * AlgElem.basisVec (A := E.toFinAlgebra) j =
      monogenicProj hK m hNz hDeg hIrred (DensePolynomial.shift (j.val + 1) (DensePolynomial.constant (1 : K))) := by
    have hAlphaEq : α = evalPolyAlg (DensePolynomial.shift 1 (DensePolynomial.constant (1 : K))) α := by
      rw [evalPolyAlg_shift, evalPolyAlg_constant, AlgElem.scalar_one, one_mul, pow_one]
    rw [hBasisPow j, ← evalPolyAlg_monogenicGen_eq_proj, ← evalPolyAlg_monogenicGen_eq_proj]
    conv_lhs => arg 1; rw [hAlphaEq]
    rw [← evalPolyAlg_mul]
    have hE : ∀ t : K, (DensePolynomial.shift 1 (DensePolynomial.constant (1 : K)) *
        DensePolynomial.shift j.val (DensePolynomial.constant (1 : K))).eval t =
        (DensePolynomial.shift (j.val + 1) (DensePolynomial.constant (1 : K))).eval t := fun t => by
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_shift, DensePolynomial.eval_shift,
        DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_mul, one_mul, one_mul, pow_one, pow_succ]
      ring1
    rw [← evalPolyAlg_normalize, ← evalPolyAlg_normalize (DensePolynomial.shift (j.val + 1) _),
      charZero_normalize_eq_of_eval_eq hK hE]
  rw [hProd]
  unfold companionMatrix
  by_cases hTop : j.val + 1 = d
  · rw [ite_eq_left hTop]
    have hEvMod : ∀ t : K, (DensePolynomial.shift (j.val + 1) (DensePolynomial.constant 1) -
        polyOfVec (vectorOfFn fun r : Fin d => -(mc r))).eval t = (m.leadingCoeff⁻¹ * m.eval t) := fun t => by
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_mul, hTop]
      have hM := evalPolyRing_of_monicLowerCoeffs hK (RingMap.id K) hMMNz hMMLc t
      rw [evalPolyRing_id, eval_makeMonic] at hM
      have hPoly : (polyOfVec (vectorOfFn fun r : Fin d => -(mc r))).eval t =
          -(sumFin fun r : Fin d => mc r * t ^ r.val) := by
        unfold polyOfVec; rw [eval_polyOfAscCoeffs]
        have hNegSum : ∀ {k : Nat} (f : Fin k → K), sumFin (fun r => -f r) = -sumFin f := by
          intro k
          induction k with
          | zero => intro _; change (0 : K) = -0; ring1
          | succ k ihk => intro f; rw [sumFin_succ, sumFin_succ, ihk]; ring1
        rw [← hNegSum]; apply sumFin_congr; intro r; rw [vectorOfFn_apply]; ring1
      rw [hPoly, hM]
      have hEqSum : t ^ mM.natDegree +
            sumFin (fun r : Fin mM.natDegree => (RingMap.id K).toFun (monicLowerCoeffs mM mM.natDegree r) * t ^ r.val) =
          t ^ d + sumFin (fun r : Fin d => mc r * t ^ r.val) := by
        have hGen : ∀ (a : Nat) (hab : a = d),
            t ^ a + sumFin (fun r : Fin a => monicLowerCoeffs mM a r * t ^ r.val) =
            t ^ d + sumFin (fun r : Fin d => mc r * t ^ r.val) := by
          intro a hab; subst hab; rfl
        exact hGen mM.natDegree hMMDeg
      rw [hEqSum]; ring1
    have hProjEq : monogenicProj hK m hNz hDeg hIrred (DensePolynomial.shift (j.val + 1) (DensePolynomial.constant 1)) =
        ⟨vectorOfFn fun r : Fin d => -(mc r)⟩ := by
      have hRoot : evalPolyAlg m α = 0 := evalPolyAlg_monogenicGen hK m hNz hDeg hIrred
      rw [← evalPolyAlg_monogenicGen_eq_proj]
      have hDiff0 : evalPolyAlg (DensePolynomial.shift (j.val + 1) (DensePolynomial.constant 1) -
          polyOfVec (vectorOfFn fun r : Fin d => -(mc r))) α = 0 := by
        have hSc : ∀ t : K, (DensePolynomial.shift (j.val + 1) (DensePolynomial.constant 1) -
            polyOfVec (vectorOfFn fun r : Fin d => -(mc r))).eval t =
            (DensePolynomial.scale m.leadingCoeff⁻¹ m).eval t := fun t => by
          rw [DensePolynomial.eval_scale]; exact hEvMod t
        rw [← evalPolyAlg_normalize, charZero_normalize_eq_of_eval_eq hK hSc, evalPolyAlg_normalize,
          evalPolyAlg_scale, hRoot, AlgElem.smul_zero]
      rw [evalPolyAlg_sub] at hDiff0
      have hEq1 : evalPolyAlg (DensePolynomial.shift (j.val + 1) (DensePolynomial.constant 1)) α =
          evalPolyAlg (polyOfVec (vectorOfFn fun r : Fin d => -(mc r))) α := by
        calc evalPolyAlg (DensePolynomial.shift (j.val + 1) (DensePolynomial.constant 1)) α
            = (evalPolyAlg (DensePolynomial.shift (j.val + 1) (DensePolynomial.constant 1)) α -
                evalPolyAlg (polyOfVec (vectorOfFn fun r : Fin d => -(mc r))) α) +
                evalPolyAlg (polyOfVec (vectorOfFn fun r : Fin d => -(mc r))) α := by ring1
          _ = 0 + _ := by rw [hDiff0]
          _ = _ := zero_add _
      rw [hEq1]
      exact (monogenic_eq_evalPolyAlg hK m hNz hDeg hIrred ⟨vectorOfFn fun r : Fin d => -(mc r)⟩).symm.symm
    rw [hProjEq]; exact vectorOfFn_apply _ i
  · rw [ite_eq_right hTop]
    have hLt : j.val + 1 < d := by omega0
    rw [← hBasisPow ⟨j.val + 1, hLt⟩, AlgElem.basisVec_val, unitVec_apply]
    by_cases hi : i.val = j.val + 1
    · rw [ite_eq_left (Fin.ext hi), ite_eq_left hi]
    · rw [ite_eq_right (fun h => hi (congrArg Fin.val h)), ite_eq_right hi]

/-- In `E = monogenicFieldExt hK m`, left multiplication by `h` equals `evalAscMatrix h.val (companionMatrix mc)`. -/
theorem leftMulMatrix_monogenic_eq_evalAsc {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (h : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) :
    let E := monogenicFieldExt hK m hNz hDeg hIrred
    let mc := monicLowerCoeffs (makeMonic m) m.natDegree
    ∀ i j : Fin m.natDegree,
      leftMulMatrix E h i j =
        evalAscMatrix (List.ofFn fun r : Fin m.natDegree => h.val r) (companionMatrix mc) i j := by
  dsimp only
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  let α := monogenicGen hK m hNz hDeg hIrred
  let mc := monicLowerCoeffs (makeMonic m) d
  have hAlpha := leftMulMatrix_monogenicGen_eq_companion hK m hNz hDeg hIrred
  have hLinear : ∀ (a b : AlgElem E.toFinAlgebra) (i j : Fin d),
      leftMulMatrix E (a + b) i j = leftMulMatrix E a i j + leftMulMatrix E b i j := fun a b i j => by
    rw [leftMulMatrix_apply, leftMulMatrix_apply, leftMulMatrix_apply, add_mul,
      AlgElem.add_val, vecAdd_apply]
  have hSmul : ∀ (c : K) (a : AlgElem E.toFinAlgebra) (i j : Fin d),
      leftMulMatrix E (AlgElem.smul c a) i j = c * leftMulMatrix E a i j := fun c a i j => by
    rw [leftMulMatrix_apply, leftMulMatrix_apply, AlgElem.smul_mul_left,
      AlgElem.smul_val, vecSmul_apply]
  have hMul : ∀ (a b : AlgElem E.toFinAlgebra) (i j : Fin d),
      leftMulMatrix E (a * b) i j =
        ringMatMul (fun r s => leftMulMatrix E a r s) (fun r s => leftMulMatrix E b r s) i j := by
    intro a b i j
    unfold ringMatMul; rw [leftMulMatrix_apply]
    have hB := AlgElem.eq_sumFin_basisVec (b * AlgElem.basisVec j)
    have hDist : ∀ {k : Nat} (f : Fin k → AlgElem E.toFinAlgebra),
        a * sumFin f = sumFin fun t => a * f t := by
      intro k f
      induction k with
      | zero => exact mul_zero a
      | succ k ih => rw [sumFin_succ, sumFin_succ, mul_add, ih (fun t => f t.succ)]
    have hAB : (a * b) * AlgElem.basisVec j =
        sumFin fun k : Fin d => AlgElem.smul ((b * AlgElem.basisVec j).val k) (a * AlgElem.basisVec k) := by
      conv_lhs => rw [mul_assoc, hB, hDist]
      apply sumFin_congr; intro k
      rw [← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul]
      rw [mul_left_comm]
    have hSumVal : ∀ {k : Nat} (f : Fin k → AlgElem E.toFinAlgebra),
        (sumFin f).val i = sumFin fun t => (f t).val i := by
      intro k
      induction k with
      | zero => intro _; change (0 : AlgElem E.toFinAlgebra).val i = 0; rw [AlgElem.zero_val, vecZero_apply]
      | succ k ih => intro f; rw [sumFin_succ, sumFin_succ, AlgElem.add_val, vecAdd_apply, ih]
    rw [hAB, hSumVal]
    apply sumFin_congr; intro k
    dsimp only; rw [leftMulMatrix_apply, leftMulMatrix_apply, AlgElem.smul_val, vecSmul_apply, mul_comm]
  have hOne : ∀ i j : Fin d, leftMulMatrix E 1 i j = ringMatId i j := fun i j => by
    unfold ringMatId; rw [leftMulMatrix_apply, one_mul, AlgElem.basisVec_val, unitVec_apply]
  have hZero : ∀ i j : Fin d, leftMulMatrix E 0 i j = 0 := fun i j => by
    rw [leftMulMatrix_apply, zero_mul, AlgElem.zero_val, vecZero_apply]
  have hEvalAsc : ∀ (ls : List K) (i j : Fin d),
      leftMulMatrix E (evalAscRing (ls.map AlgElem.scalar) α) i j = evalAscMatrix ls (companionMatrix mc) i j := by
    intro ls
    induction ls with
    | nil => intro i j; exact hZero i j
    | cons a as ih =>
        intro i j
        change leftMulMatrix E (AlgElem.scalar a + α * evalAscRing (as.map AlgElem.scalar) α) i j =
          a * ringMatId i j + ringMatMul (companionMatrix mc) (evalAscMatrix as (companionMatrix mc)) i j
        rw [hLinear, AlgElem.scalar, hSmul, hOne, hMul]
        congr 1
        unfold ringMatMul; apply sumFin_congr; intro k
        dsimp only; rw [hAlpha i k, ih k j]
  have hElemEq : h = evalAscRing ((List.ofFn fun r : Fin d => h.val r).map AlgElem.scalar) α := by
    have hGen : ∀ (k : Nat) (w : Fin k → K),
        evalPolyAlg (polyOfAscCoeffs w) α = evalAscRing ((List.ofFn w).map AlgElem.scalar) α := by
      intro k
      induction k with
      | zero => intro _; exact evalPolyAlg_zero α
      | succ k ih =>
          intro w
          rw [ofFn_succ, List.map_cons]
          change evalPolyAlg (polyOfAscCoeffs w) α =
            AlgElem.scalar (w 0) + α * evalAscRing ((List.ofFn fun t => w t.succ).map AlgElem.scalar) α
          have hEvS : ∀ t : K, (polyOfAscCoeffs w).eval t =
              (DensePolynomial.constant (w 0) +
                DensePolynomial.shift 1 (polyOfAscCoeffs fun i : Fin k => w i.succ)).eval t := fun t => by
            rw [eval_polyOfAscCoeffs, DensePolynomial.eval_add, DensePolynomial.eval_constant,
              DensePolynomial.eval_shift, eval_polyOfAscCoeffs, sumFin_succ]
            change w 0 * t ^ 0 + sumFin (fun i : Fin k => w i.succ * t ^ (i.val + 1)) =
              w 0 + sumFin (fun i : Fin k => w i.succ * t ^ i.val) * t ^ 1
            rw [pow_zero, mul_one, pow_one]
            congr 1; rw [← sumFin_mul_right]; apply sumFin_congr; intro i; rw [pow_succ]; ring1
          rw [← evalPolyAlg_normalize, charZero_normalize_eq_of_eval_eq hK hEvS, evalPolyAlg_normalize,
            evalPolyAlg_add, evalPolyAlg_constant, evalPolyAlg_shift, pow_one, ih, mul_comm]
    conv_lhs => rw [← monogenic_eq_evalPolyAlg hK m hNz hDeg hIrred h]
    exact hGen d (fun r => h.val r)
  intro i j
  conv_lhs => rw [hElemEq]
  exact hEvalAsc (List.ofFn fun r : Fin d => h.val r) i j

/-- Construct the conjugate ring homomorphism `E = K[X]/(m) → W` sending `α ↦ r` for any root `r : W`
of `makeMonic m` along `φ : RingMap K W`. -/
def monogenicRingMap {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (φ : RingMap K W) (r : W) (hr : evalPolyRing φ m r = 0) :
    RingMap (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) W :=
  let d := m.natDegree
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : ∀ p : DensePolynomial K, (DensePolynomial.divMod p m).remainder.degreeCount ≤ d := fun p => by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt p m hNz
    rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
  have hEvalRem : ∀ p : DensePolynomial K,
      evalPolyRing φ (polyOfVec (vecOfPoly d (DensePolynomial.divMod p m).remainder)) r =
        evalPolyRing φ p r := fun p => by
    rw [evalPolyRing_eval_congr hK φ r (eval_polyOfVec_vecOfPoly d _ (hRemDeg p))]
    have hDiv : evalPolyRing φ ((DensePolynomial.divMod p m).remainder +
        m * (DensePolynomial.divMod p m).quotient) r = evalPolyRing φ p r :=
      evalPolyRing_eval_congr hK φ r fun t => by
        rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
        exact DensePolynomial.divMod_eval_equation p m t
    rw [evalPolyRing_add hK, evalPolyRing_mul hK, hr, zero_mul, add_zero] at hDiv
    exact hDiv
  { toFun := fun x => evalPolyRing φ (polyOfVec x.val) r
    map_zero := by
      have hZ : ∀ t : K, (polyOfVec (0 : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra).val).eval t =
          (0 : DensePolynomial K).eval t := fun t => by
        rw [DensePolynomial.eval_zero]; unfold polyOfVec; rw [eval_polyOfAscCoeffs]
        apply sumFin_zero'; intro i; rw [AlgElem.zero_val, vecZero_apply, zero_mul]
      rw [evalPolyRing_eval_congr hK φ r hZ, evalPolyRing_zero]
    map_one := by
      have h1 : ∀ t : K, (polyOfVec (1 : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra).val).eval t =
          (DensePolynomial.constant 1).eval t := fun t => by
        rw [DensePolynomial.eval_constant]
        change (polyOfVec (monogenicFieldExt hK m hNz hDeg hIrred).one).eval t = 1
        rw [monogenicFieldExt_one]; unfold polyOfVec; rw [eval_polyOfAscCoeffs]
        calc sumFin (fun i : Fin d => (unitVec (K := K) ⟨0, hDeg⟩) i * t ^ i.val)
            = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then (1 : K) else 0) := by
              apply sumFin_congr; intro i; rw [unitVec_apply]
              by_cases hi : i = ⟨0, hDeg⟩
              · subst hi; rw [ite_eq_left rfl]; change (1 : K) * t ^ 0 = 1; rw [pow_zero, mul_one]
              · rw [ite_eq_right hi, zero_mul]
          _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
      rw [evalPolyRing_eval_congr hK φ r h1, evalPolyRing_constant, φ.map_one]
    map_add := fun a b => by
      have hA : ∀ t : K, (polyOfVec (a + b).val).eval t = (polyOfVec a.val + polyOfVec b.val).eval t := fun t => by
        rw [DensePolynomial.eval_add]; unfold polyOfVec
        rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
        apply sumFin_congr; intro i; rw [AlgElem.add_val, vecAdd_apply]; ring1
      rw [evalPolyRing_eval_congr hK φ r hA, evalPolyRing_add hK]
    map_neg := fun a => by
      have hN : ∀ t : K, (polyOfVec (-a).val).eval t = (-(polyOfVec a.val)).eval t := fun t => by
        rw [DensePolynomial.eval_neg]; unfold polyOfVec
        rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs]
        have hNegSum : ∀ {k : Nat} (f : Fin k → K), sumFin (fun i => -f i) = -sumFin f := by
          intro k
          induction k with
          | zero => intro _; change (0 : K) = -0; ring1
          | succ k ihk => intro f; rw [sumFin_succ, sumFin_succ, ihk]; ring1
        rw [← hNegSum]; apply sumFin_congr; intro i; rw [AlgElem.neg_val, vecNeg_apply]; ring1
      rw [evalPolyRing_eval_congr hK φ r hN, evalPolyRing_neg hK]
    map_mul := fun a b => by
      rw [AlgElem.mul_val, monogenicFieldExt_mul, hEvalRem, evalPolyRing_mul hK] }

theorem monogenicRingMap_apply {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (φ : RingMap K W) (r : W) (hr : evalPolyRing φ m r = 0)
    (x : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) :
    (monogenicRingMap hK m hNz hDeg hIrred φ r hr).toFun x = evalPolyRing φ (polyOfVec x.val) r := by rfl

theorem monogenicRingMap_scalar {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (φ : RingMap K W) (r : W) (hr : evalPolyRing φ m r = 0) (c : K) :
    (monogenicRingMap hK m hNz hDeg hIrred φ r hr).toFun (AlgElem.scalar c) = φ.toFun c := by
  have hEv : ∀ t : K,
      (polyOfVec (AlgElem.scalar (A := (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) c).val).eval t =
      (DensePolynomial.constant c).eval t := fun t => by
    rw [DensePolynomial.eval_constant]
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    calc sumFin (fun i : Fin m.natDegree =>
          (AlgElem.scalar (A := (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) c).val i * t ^ i.val)
        = sumFin (fun i : Fin m.natDegree => if i = ⟨0, hDeg⟩ then c else 0) := by
          apply sumFin_congr; intro i
          rw [AlgElem.scalar, AlgElem.smul_val, vecSmul_apply]
          change c * (monogenicFieldExt hK m hNz hDeg hIrred).one i * t ^ i.val = _
          rw [monogenicFieldExt_one, unitVec_apply]
          by_cases hi : i = ⟨0, hDeg⟩
          · subst hi; rw [ite_eq_left rfl]; change c * 1 * t ^ 0 = c; rw [pow_zero, mul_one, mul_one]
          · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, zero_mul]
      _ = c := sumFin_ite_eq ⟨0, hDeg⟩ _
  rw [monogenicRingMap_apply, evalPolyRing_eval_congr hK φ r hEv, evalPolyRing_constant]

theorem monogenicRingMap_eq_evalAsc {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (φ : RingMap K W) (r : W) (hr : evalPolyRing φ m r = 0)
    (x : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) :
    (monogenicRingMap hK m hNz hDeg hIrred φ r hr).toFun x =
      evalAscRing (List.ofFn fun i : Fin m.natDegree => φ.toFun (x.val i)) r := by
  rw [monogenicRingMap_apply]
  have hGen : ∀ (k : Nat) (w : Fin k → K),
      evalPolyRing φ (polyOfAscCoeffs w) r = evalAscRing (List.ofFn fun i : Fin k => φ.toFun (w i)) r := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro w
        rw [ofFn_succ]
        have hEvS : ∀ t : K, (polyOfAscCoeffs w).eval t =
            (DensePolynomial.constant (w 0) +
              DensePolynomial.shift 1 (polyOfAscCoeffs fun i : Fin k => w i.succ)).eval t := fun t => by
          rw [eval_polyOfAscCoeffs, DensePolynomial.eval_add, DensePolynomial.eval_constant,
            DensePolynomial.eval_shift, eval_polyOfAscCoeffs, sumFin_succ]
          change w 0 * t ^ 0 + sumFin (fun i : Fin k => w i.succ * t ^ (i.val + 1)) =
            w 0 + sumFin (fun i : Fin k => w i.succ * t ^ i.val) * t ^ 1
          rw [pow_zero, mul_one, pow_one]
          congr 1; rw [← sumFin_mul_right]; apply sumFin_congr; intro i; rw [pow_succ]; ring1
        rw [evalPolyRing_eval_congr hK φ r hEvS, evalPolyRing_add hK, evalPolyRing_constant]
        have hSh : ∀ q : DensePolynomial K,
            evalPolyRing φ (DensePolynomial.shift 1 q) r = r * evalPolyRing φ q r := fun q => by
          have hE : ∀ t : K, (DensePolynomial.shift 1 q).eval t = (⟨[1, 0]⟩ * q).eval t := fun t => by
            rw [DensePolynomial.eval_shift, DensePolynomial.eval_mul, pow_one]
            change q.eval t * t = ((0 * t + 1) * t + 0) * q.eval t; ring1
          rw [evalPolyRing_eval_congr hK φ r hE, evalPolyRing_mul hK]
          congr 1
          unfold evalPolyRing
          rw [List.map_cons, List.map_cons, List.map_nil, evalRingCoeffs_cons, evalRingCoeffs_cons,
            φ.map_one, φ.map_zero]
          change 1 * r ^ 1 + (0 * r ^ 0 + 0) = r; rw [pow_one]; ring1
        rw [hSh, ih (fun i => w i.succ)]; rfl
  exact hGen m.natDegree (fun i => x.val i)

/-- **Universal splitting factorization of `polyNorm`**: whenever `makeMonic m` splits into `αW : Fin d → W`
along `φ : RingMap K W`, `evalPolyRing φ (polyNorm E g) x = ∏_{j : Fin d} evalPolyRing (σ_j) g x`! -/
theorem evalPolyRing_polyNorm_of_splits {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (φ : RingMap K W) (αW : Fin m.natDegree → W)
    (hSplit : ∀ i : Fin m.natDegree,
      φ.toFun (monicLowerCoeffs (makeMonic m) m.natDegree i) =
        newtonCoeff αW m.natDegree (Nat.le_refl m.natDegree) i.val)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (x : W) :
    have hRoots : ∀ j : Fin m.natDegree, evalPolyRing φ m (αW j) = 0 := fun j => by
      have hMMNz := makeMonic_isZero_false hNz
      have hMMDeg := makeMonic_natDegree hNz
      have hMMLc := makeMonic_leadingCoeff hNz
      have hMMRoot : evalPolyRing φ (makeMonic m) (αW j) = 0 := by
        rw [evalPolyRing_of_monicLowerCoeffs hK φ hMMNz hMMLc (αW j)]
        have hEqSum : (αW j) ^ (makeMonic m).natDegree +
            sumFin (fun i : Fin (makeMonic m).natDegree =>
              φ.toFun (monicLowerCoeffs (makeMonic m) (makeMonic m).natDegree i) * (αW j) ^ i.val) =
            sumFin (fun i : Fin (m.natDegree + 1) =>
              newtonCoeff αW m.natDegree (Nat.le_refl m.natDegree) i.val * (αW j) ^ i.val) := by
          have hSplitLast : ∀ {t : Nat} (f : Fin (t + 1) → W),
              sumFin f = sumFin (fun i : Fin t => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨t, Nat.lt_succ_self t⟩ := by
            intro t
            induction t with
            | zero => intro f; rw [sumFin_succ]; change f 0 + 0 = 0 + f 0; ring1
            | succ t iht =>
                intro f; rw [sumFin_succ, iht (fun i => f i.succ),
                  sumFin_succ (fun i : Fin (t + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
                change f 0 + (sumFin (fun i : Fin t => f ⟨i.val + 1, _⟩) + f ⟨t + 1, _⟩) =
                  (f 0 + sumFin (fun i : Fin t => f ⟨i.val + 1, _⟩)) + f ⟨t + 1, _⟩
                ring1
          rw [hSplitLast, newtonCoeff_diag, one_mul]
          have hGen : ∀ (a : Nat), a = m.natDegree →
              (αW j) ^ a + sumFin (fun i : Fin a => φ.toFun (monicLowerCoeffs (makeMonic m) a i) * (αW j) ^ i.val) =
              sumFin (fun i : Fin m.natDegree =>
                newtonCoeff αW m.natDegree (Nat.le_refl m.natDegree) i.val * (αW j) ^ i.val) +
                (αW j) ^ m.natDegree := by
            intro a hab; subst hab
            rw [add_comm]; congr 1; apply sumFin_congr; intro i; rw [hSplit i]
          exact hGen (makeMonic m).natDegree hMMDeg
        rw [hEqSum, eval_newtonCoeff]
        have hProdZero : ∀ {t : Nat} (f : Fin t → W) (idx : Fin t), f idx = 0 → ringProdFin f = 0 := by
          intro t
          induction t with
          | zero => intro _ idx; exact Fin.elim0 idx
          | succ t iht =>
              intro f idx h0
              rcases idx with ⟨iv, hiv⟩
              cases iv with
              | zero => change f 0 * ringProdFin (fun k => f k.succ) = 0; rw [show f 0 = 0 from h0, zero_mul]
              | succ iv' =>
                  change f 0 * ringProdFin (fun k => f k.succ) = 0
                  rw [iht (fun k => f k.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ h0, mul_zero]
        apply hProdZero _ j; ring1
      have hEvM : ∀ t : K, m.eval t = (DensePolynomial.scale m.leadingCoeff (makeMonic m)).eval t := fun t => by
        rw [DensePolynomial.eval_scale, eval_makeMonic, ← mul_assoc,
          ExplicitField.mul_inv_cancel m.leadingCoeff (DensePolynomial.leadingCoeff_ne_zero hNz), one_mul]
      rw [evalPolyRing_eval_congr hK φ (αW j) hEvM, evalPolyRing_scale hK, hMMRoot, mul_zero]
    evalPolyRing φ (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred) g) x =
      ringProdFin fun j : Fin m.natDegree =>
        evalPolyRing (monogenicRingMap hK m hNz hDeg hIrred φ (αW j) (hRoots j)) g x := by
  intro hRoots
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  let mc := monicLowerCoeffs (makeMonic m) d
  let mcW : Fin d → W := fun i => φ.toFun (mc i)
  let qList : List W := List.ofFn fun r : Fin d =>
    evalRingCoeffs (g.coeffs.map fun c => φ.toFun (c.val r)) x
  unfold polyNorm
  rw [evalPolyRing_polyDet hK φ]
  have hMatEq : ∀ i j : Fin d,
      evalPolyRing φ (leftMulPolyMatrix E g i j) x = evalAscMatrix qList (companionMatrix mcW) i j := by
    intro i j
    -- Prove by induction on `g.coeffs`!
    have hMatAdd : ∀ (A B : Fin d → Fin d → W), ringMatAdd A B i j = A i j + B i j := fun _ _ => rfl
    have hEvalAscMap : ∀ (c : AlgElem E.toFinAlgebra),
        φ.toFun ((c * AlgElem.basisVec j).val i) =
          evalAscMatrix (List.ofFn fun r : Fin d => φ.toFun (c.val r)) (companionMatrix mcW) i j := by
      intro c
      have hC := leftMulMatrix_monogenic_eq_evalAsc hK m hNz hDeg hIrred c i j
      rw [leftMulMatrix_apply] at hC
      rw [hC]
      have hMapAsc : ∀ (ls : List K) (M : Fin d → Fin d → K) (u v : Fin d),
          φ.toFun (evalAscMatrix ls M u v) = evalAscMatrix (ls.map φ.toFun) (fun a b => φ.toFun (M a b)) u v := by
        intro ls M
        induction ls with
        | nil => intro u v; exact φ.map_zero
        | cons a as ih =>
            intro u v
            change φ.toFun (a * ringMatId u v + ringMatMul M (evalAscMatrix as M) u v) =
              φ.toFun a * ringMatId u v +
                ringMatMul (fun a b => φ.toFun (M a b))
                  (evalAscMatrix (as.map φ.toFun) (fun a b => φ.toFun (M a b))) u v
            rw [φ.map_add, φ.map_mul]
            congr 1
            · unfold ringMatId
              by_cases huv : u = v
              · rw [ite_eq_left huv, ite_eq_left huv, φ.map_one]
              · rw [ite_eq_right huv, ite_eq_right huv, φ.map_zero]
            · unfold ringMatMul; rw [φ.map_sumFin]
              apply sumFin_congr; intro k; rw [φ.map_mul, ih k v]
      rw [hMapAsc]
      have hListEq : (List.ofFn fun r : Fin d => c.val r).map φ.toFun =
          List.ofFn fun r : Fin d => φ.toFun (c.val r) := by
        have hGen : ∀ (k : Nat) (w : Fin k → K), (List.ofFn w).map φ.toFun = List.ofFn fun r => φ.toFun (w r) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk => intro w; rw [ofFn_succ, ofFn_succ, List.map_cons, ihk]
        exact hGen d (fun r => c.val r)
      have hCompEq : ∀ a b : Fin d, φ.toFun (companionMatrix mc a b) = companionMatrix mcW a b := by
        intro a b; unfold companionMatrix
        by_cases hb : b.val + 1 = d
        · rw [ite_eq_left hb, ite_eq_left hb, φ.map_neg]
        · rw [ite_eq_right hb, ite_eq_right hb]
          by_cases ha : a.val = b.val + 1
          · rw [ite_eq_left ha, ite_eq_left ha, φ.map_one]
          · rw [ite_eq_right ha, ite_eq_right ha, φ.map_zero]
      have hCongr : ∀ (ls : List W) (M1 M2 : Fin d → Fin d → W), (∀ a b, M1 a b = M2 a b) →
          ∀ u v, evalAscMatrix ls M1 u v = evalAscMatrix ls M2 u v := by
        intro ls M1 M2 hM
        induction ls with
        | nil => intro _ _; rfl
        | cons a as ih =>
            intro u v
            change a * ringMatId u v + ringMatMul M1 (evalAscMatrix as M1) u v =
              a * ringMatId u v + ringMatMul M2 (evalAscMatrix as M2) u v
            congr 1; unfold ringMatMul; apply sumFin_congr; intro k; rw [hM u k, ih k v]
      rw [hListEq]; exact hCongr _ _ _ hCompEq i j
    have hAscAdd : ∀ (l1 l2 : List W) (M : Fin d → Fin d → W), l1.length = l2.length →
        ∀ u v, evalAscMatrix (List.zipWith (· + ·) l1 l2) M u v = evalAscMatrix l1 M u v + evalAscMatrix l2 M u v := by
      intro l1
      induction l1 with
      | nil =>
          intro l2 M hLen u v
          cases l2 with
          | nil => change (0 : W) = 0 + 0; ring1
          | cons _ _ => cases hLen
      | cons a as ih =>
          intro l2 M hLen u v
          cases l2 with
          | nil => cases hLen
          | cons b bs =>
              change (a + b) * ringMatId u v + ringMatMul M (evalAscMatrix (List.zipWith (· + ·) as bs) M) u v =
                (a * ringMatId u v + ringMatMul M (evalAscMatrix as M) u v) +
                (b * ringMatId u v + ringMatMul M (evalAscMatrix bs M) u v)
              have hMulAdd : ringMatMul M (evalAscMatrix (List.zipWith (· + ·) as bs) M) u v =
                  ringMatMul M (evalAscMatrix as M) u v + ringMatMul M (evalAscMatrix bs M) u v := by
                unfold ringMatMul; rw [← sumFin_add]; apply sumFin_congr; intro k
                rw [ih bs M (Nat.succ.inj hLen) k v]; ring1
              rw [hMulAdd]; ring1
    have hAscScale : ∀ (s : W) (ls : List W) (M : Fin d → Fin d → W) (u v : Fin d),
        evalAscMatrix (ls.map (s * ·)) M u v = s * evalAscMatrix ls M u v := by
      intro s ls M
      induction ls with
      | nil => intro _ _; exact (mul_zero s).symm
      | cons a as ih =>
          intro u v
          change (s * a) * ringMatId u v + ringMatMul M (evalAscMatrix (as.map (s * ·)) M) u v =
            s * (a * ringMatId u v + ringMatMul M (evalAscMatrix as M) u v)
          have hM : ringMatMul M (evalAscMatrix (as.map (s * ·)) M) u v =
              s * ringMatMul M (evalAscMatrix as M) u v := by
            unfold ringMatMul; rw [← sumFin_mul_left]; apply sumFin_congr; intro k; rw [ih k v]; ring1
          rw [hM]; ring1
    have hZeroOfFn : ∀ (k : Nat) (M : Fin d → Fin d → W) (u v : Fin d),
        evalAscMatrix (List.ofFn fun _ : Fin k => (0 : W)) M u v = 0 := by
      intro k M
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro u v; rw [ofFn_succ]
          change 0 * ringMatId u v + ringMatMul M (evalAscMatrix (List.ofFn fun _ : Fin k => (0 : W)) M) u v = 0
          rw [zero_mul, zero_add]; unfold ringMatMul; exact sumFin_zero' _ fun t => by rw [ih t v, mul_zero]
    have hGo : ∀ (cs : List (AlgElem E.toFinAlgebra)),
        evalRingCoeffs ((cs.map fun c => (c * AlgElem.basisVec j).val i).map φ.toFun) x =
          evalAscMatrix (List.ofFn fun r : Fin d => evalRingCoeffs (cs.map fun c => φ.toFun (c.val r)) x)
            (companionMatrix mcW) i j := by
      intro cs
      induction cs with
      | nil => exact (hZeroOfFn d (companionMatrix mcW) i j).symm
      | cons c rest ih =>
          rw [List.map_cons, List.map_cons, evalRingCoeffs_cons, length_map, length_map, hEvalAscMap c, ih]
          have hZipEq : (List.ofFn fun r : Fin d => evalRingCoeffs ((c :: rest).map fun a => φ.toFun (a.val r)) x) =
              List.zipWith (· + ·)
                ((List.ofFn fun r : Fin d => φ.toFun (c.val r)).map (x ^ rest.length * ·))
                (List.ofFn fun r : Fin d => evalRingCoeffs (rest.map fun a => φ.toFun (a.val r)) x) := by
            have hGen : ∀ (k : Nat) (f g : Fin k → W),
                List.ofFn (fun r => x ^ rest.length * f r + g r) =
                  List.zipWith (· + ·) ((List.ofFn f).map (x ^ rest.length * ·)) (List.ofFn g) := by
              intro k
              induction k with
              | zero => intro _ _; rfl
              | succ k ihk =>
                  intro f g; rw [ofFn_succ, ofFn_succ, ofFn_succ, List.map_cons]
                  exact congrArg (_ :: ·) (ihk (fun r => f r.succ) (fun r => g r.succ))
            have hOfFnCongr : ∀ {k : Nat} (f1 f2 : Fin k → W), (∀ r, f1 r = f2 r) → List.ofFn f1 = List.ofFn f2 := by
              intro k
              induction k with
              | zero => intro _ _ _; rfl
              | succ k ihk =>
                  intro f1 f2 hf; rw [ofFn_succ, ofFn_succ, hf 0]
                  exact congrArg (_ :: ·) (ihk _ _ fun r => hf r.succ)
            rw [hOfFnCongr _ (fun r : Fin d => x ^ rest.length * φ.toFun (c.val r) +
                evalRingCoeffs (rest.map fun a => φ.toFun (a.val r)) x) (fun r => by
              rw [List.map_cons, evalRingCoeffs_cons, length_map]; ring1)]
            exact hGen d _ _
          rw [hZipEq, hAscAdd _ _ _ (by rw [length_map, length_ofFn, length_ofFn]), hAscScale]; ring1
    exact hGo g.coeffs
  rw [ringDet_congr _ _ hMatEq, ringDet_evalAsc_companion αW mcW hSplit qList]
  apply ringProdFin_congr; intro j
  -- Show `evalAscRing qList (αW j) = evalPolyRing (σ_j) g x`!
  have hSwap : ∀ (cs : List (AlgElem E.toFinAlgebra)),
      evalAscRing (List.ofFn fun r : Fin d => evalRingCoeffs (cs.map fun c => φ.toFun (c.val r)) x) (αW j) =
        evalRingCoeffs (cs.map (monogenicRingMap hK m hNz hDeg hIrred φ (αW j) (hRoots j)).toFun) x := by
    intro cs
    have hAscZero : ∀ (k : Nat), evalAscRing (List.ofFn fun _ : Fin k => (0 : W)) (αW j) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [ofFn_succ]; change 0 + αW j * evalAscRing _ (αW j) = 0; rw [ih, mul_zero, add_zero]
    have hAscAddR : ∀ (l1 l2 : List W), l1.length = l2.length →
        evalAscRing (List.zipWith (· + ·) l1 l2) (αW j) = evalAscRing l1 (αW j) + evalAscRing l2 (αW j) := by
      intro l1
      induction l1 with
      | nil => intro l2 h; cases l2 with | nil => change (0 : W) = 0 + 0; ring1 | cons _ _ => cases h
      | cons a as ih =>
          intro l2 h; cases l2 with
          | nil => cases h
          | cons b bs =>
              change (a + b) + αW j * evalAscRing (List.zipWith (· + ·) as bs) (αW j) =
                (a + αW j * evalAscRing as (αW j)) + (b + αW j * evalAscRing bs (αW j))
              rw [ih bs (Nat.succ.inj h)]; ring1
    have hAscScaleR : ∀ (s : W) (ls : List W), evalAscRing (ls.map (s * ·)) (αW j) = s * evalAscRing ls (αW j) := by
      intro s ls
      induction ls with
      | nil => exact (mul_zero s).symm
      | cons a as ih =>
          change s * a + αW j * evalAscRing (as.map (s * ·)) (αW j) = s * (a + αW j * evalAscRing as (αW j))
          rw [ih]; ring1
    induction cs with
    | nil => exact hAscZero d
    | cons c rest ih =>
        rw [List.map_cons, evalRingCoeffs_cons, length_map, ← ih,
          monogenicRingMap_eq_evalAsc hK m hNz hDeg hIrred φ (αW j) (hRoots j) c]
        have hOfFnCongr : ∀ {k : Nat} (f1 f2 : Fin k → W), (∀ r, f1 r = f2 r) → List.ofFn f1 = List.ofFn f2 := by
          intro k
          induction k with
          | zero => intro _ _ _; rfl
          | succ k ihk =>
              intro f1 f2 hf; rw [ofFn_succ, ofFn_succ, hf 0]
              exact congrArg (_ :: ·) (ihk _ _ fun r => hf r.succ)
        have hGen : ∀ (k : Nat) (f g : Fin k → W),
            List.ofFn (fun r => x ^ rest.length * f r + g r) =
              List.zipWith (· + ·) ((List.ofFn f).map (x ^ rest.length * ·)) (List.ofFn g) := by
          intro k
          induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
              intro f g; rw [ofFn_succ, ofFn_succ, ofFn_succ, List.map_cons]
              exact congrArg (_ :: ·) (ihk _ _)
        rw [hOfFnCongr _ (fun r : Fin d => x ^ rest.length * φ.toFun (c.val r) +
            evalRingCoeffs (rest.map fun a => φ.toFun (a.val r)) x) (fun r => by
          rw [List.map_cons, evalRingCoeffs_cons, length_map]; ring1),
          hGen d, hAscAddR _ _ (by rw [length_map, length_ofFn, length_ofFn]), hAscScaleR]
        ring1
  exact hSwap g.coeffs

/-- Degree and monicity of `polyNorm E g` for any monic polynomial `g ∈ E[X]` of degree `k` over
`E = monogenicFieldExt hK m`. -/
theorem polyNorm_monic_degree {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (hgNz : g.isZero = false) (hgMon : g.leadingCoeff = 1) :
    let E := monogenicFieldExt hK m hNz hDeg hIrred
    let N := polyNorm E g
    N.isZero = false ∧ N.natDegree = m.natDegree * g.natDegree ∧ N.leadingCoeff = 1 := by
  dsimp only
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  let k := g.natDegree
  let n := d * k
  let mc := monicLowerCoeffs (makeMonic m) d
  let W0 := buildUniversalSplit d (one_ne_zero_of_charZero hK) mc
  let := W0.commRing
  let φ0 : RingMap K W0.Carrier := W0.ringMap
  -- Work in `TruncPoly W0.Carrier n` (`n = d * k`) with `X = TruncPoly.varY` (or if `n = 0`, `TruncPoly W0.Carrier 1`)!
  let D := n + 1
  let ψC : RingMap K (TruncPoly W0.Carrier D) := (TruncPoly.constMap W0.Carrier D).comp φ0
  have hSplitT : ∀ i : Fin d, ψC.toFun (mc i) =
      newtonCoeff (fun j => TruncPoly.const (W0.roots j)) d (Nat.le_refl d) i.val := by
    intro i
    change TruncPoly.const (D := D) (W0.hom (mc i)) = _
    rw [W0.splits i]
    have hConstNewton : ∀ (s : Nat) (hs : s ≤ d) (r : Nat),
        (TruncPoly.constMap W0.Carrier D).toFun (newtonCoeff W0.roots s hs r) =
          newtonCoeff (fun j => TruncPoly.const (W0.roots j)) s hs r := by
      let cMap := TruncPoly.constMap W0.Carrier D
      intro s
      induction s with
      | zero =>
          intro _ r
          cases r with
          | zero => rfl
          | succ _ => exact cMap.map_zero
      | succ s ihs =>
          intro hs r
          cases r with
          | zero =>
              unfold newtonCoeff
              rw [cMap.map_mul, cMap.map_neg, ihs (Nat.le_of_succ_le hs) 0]
              rfl
          | succ r' =>
              unfold newtonCoeff
              rw [cMap.map_sub, cMap.map_mul, ihs (Nat.le_of_succ_le hs) r', ihs (Nat.le_of_succ_le hs) (r' + 1)]
              rfl
    exact hConstNewton d (Nat.le_refl d) i.val
  have hFact := evalPolyRing_polyNorm_of_splits hK m hNz hDeg hIrred ψC
    (fun j => TruncPoly.const (W0.roots j)) hSplitT g TruncPoly.varY
  have hKLeD : k ≤ D := by
    have hMul : 1 * k ≤ d * k := Nat.mul_le_mul_right k hDeg
    rw [Nat.one_mul] at hMul; omega0
  -- Each factor `evalPolyRing σ_j g varY` in `TruncPoly W0.Carrier D` has `HasDegLe k` and coeff `k` equal to `1`!
  have hFactorProps : ∀ (σ : RingMap (AlgElem E.toFinAlgebra) (TruncPoly W0.Carrier D)),
      (∀ c, (σ.toFun c).HasDegLe 0) →
      (evalPolyRing σ g TruncPoly.varY).HasDegLe k ∧
      (evalPolyRing σ g TruncPoly.varY).coeff ⟨k, Nat.lt_succ_of_le hKLeD⟩ = 1 := by
    intro σ hConst
    have hE := charZero_finFieldExt hK E
    rw [evalPolyRing_of_monicLowerCoeffs hE σ hgNz hgMon TruncPoly.varY]
    have hVarPow : ∀ (t : Nat) (ht : t ≤ D),
        (TruncPoly.varY (D := D) : TruncPoly W0.Carrier D) ^ t =
          TruncPoly.ofFn fun i : Fin (D + 1) => if i.val = t then (1 : W0.Carrier) else 0 := by
      intro t
      induction t with
      | zero =>
          intro _
          rw [pow_zero]; apply TruncPoly.ext; intro i
          rw [TruncPoly.coeff_one, TruncPoly.coeff_ofFn]
      | succ t iht =>
          intro ht
          rw [pow_succ, iht (Nat.le_of_succ_le ht)]
          apply TruncPoly.ext; intro i
          rw [TruncPoly.coeff_mul, TruncPoly.coeff_ofFn]
          rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero =>
              rw [ite_eq_right (fun h : 0 = t + 1 => Nat.noConfusion h), sumFin_succ, TruncPoly.coeff_varY]
              have h0Ne : (⟨0 - (0 : Fin 1).val, by omega0⟩ : Fin (D + 1)).val ≠ 1 := by
                change 0 - 0 ≠ 1; omega0
              rw [ite_eq_right h0Ne, mul_zero]; change (0 : W0.Carrier) + 0 = 0; ring1
          | succ iv' =>
              calc sumFin (fun r : Fin (iv' + 2) =>
                    (TruncPoly.ofFn fun u : Fin (D + 1) => if u.val = t then (1 : W0.Carrier) else 0).coeff
                      ⟨r.val, Nat.lt_of_lt_of_le r.isLt hiv⟩ *
                    (TruncPoly.varY (D := D) : TruncPoly W0.Carrier D).coeff ⟨iv' + 1 - r.val, by omega0⟩)
                  = sumFin (fun r : Fin (iv' + 2) =>
                      if r = ⟨iv', by omega0⟩ then (if iv' = t then (1 : W0.Carrier) else 0) else 0) := by
                    apply sumFin_congr; intro r
                    rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_varY]
                    by_cases hr : r = ⟨iv', by omega0⟩
                    · subst hr
                      have h1Eq : iv' + 1 - iv' = 1 := by omega0
                      rw [ite_eq_left rfl, ite_eq_left h1Eq, mul_one]
                    · have hNe : iv' + 1 - r.val ≠ 1 := fun h1 => hr (Fin.ext (by change r.val = iv'; omega0))
                      rw [ite_eq_right hr, ite_eq_right hNe, mul_zero]
                _ = if iv' = t then (1 : W0.Carrier) else 0 := sumFin_ite_eq ⟨iv', by omega0⟩ _
                _ = if iv' + 1 = t + 1 then (1 : W0.Carrier) else 0 := by
                    by_cases hEq : iv' = t
                    · subst hEq; rw [ite_eq_left rfl, ite_eq_left rfl]
                    · rw [ite_eq_right hEq, ite_eq_right (fun h => hEq (Nat.succ.inj h))]
    have hTermDeg : ∀ (i : Fin k),
        (σ.toFun (monicLowerCoeffs g k i) *
          (TruncPoly.varY (D := D) : TruncPoly W0.Carrier D) ^ i.val).HasDegLe i.val := by
      intro i
      have hVP : ((TruncPoly.varY (D := D) : TruncPoly W0.Carrier D) ^ i.val).HasDegLe i.val := by
        rw [hVarPow i.val (by omega0)]; intro u hu; rw [TruncPoly.coeff_ofFn, ite_eq_right (by omega0)]
      have hM := TruncPoly.hasDegLe_mul (hConst (monicLowerCoeffs g k i)) hVP
      rw [Nat.zero_add] at hM; exact hM
    have hSumDeg : ∀ (m0 : Nat) (f : Fin m0 → TruncPoly W0.Carrier D),
        (∀ r, (f r).HasDegLe (k - 1)) → (sumFin f).HasDegLe (k - 1) := by
      intro m0
      induction m0 with
      | zero => intro _ _ i _; exact TruncPoly.coeff_zero i
      | succ m0 ihm =>
          intro f hf
          rw [sumFin_succ]
          have h := TruncPoly.hasDegLe_add (hf 0) (ihm (fun r => f r.succ) (fun r => hf r.succ))
          have hMax : max (k - 1) (k - 1) = k - 1 := by
            change (if k - 1 ≤ k - 1 then k - 1 else k - 1) = k - 1; rw [ite_eq_left (Nat.le_refl _)]
          rw [hMax] at h; exact h
    have hTailDeg : (sumFin fun i : Fin k => σ.toFun (monicLowerCoeffs g k i) *
        (TruncPoly.varY (D := D) : TruncPoly W0.Carrier D) ^ i.val).HasDegLe (k - 1) :=
      hSumDeg k _ fun i u hu => hTermDeg i u (by omega0)
    constructor
    · intro u hu
      rw [TruncPoly.coeff_add, hVarPow k hKLeD, TruncPoly.coeff_ofFn, ite_eq_right (by omega0),
        hTailDeg u (by omega0), add_zero]
    · rw [TruncPoly.coeff_add, hVarPow k hKLeD, TruncPoly.coeff_ofFn, ite_eq_left rfl]
      by_cases hk0 : k = 0
      · have hZero : (sumFin fun i : Fin k =>
            σ.toFun (monicLowerCoeffs g k i) * (TruncPoly.varY (D := D) : TruncPoly W0.Carrier D) ^ i.val) = 0 := by
          have hGen : ∀ (a : Nat) (ha : a = 0) (f : Fin a → TruncPoly W0.Carrier D), sumFin f = 0 := by
            intro a ha; subst ha; intro _; rfl
          exact hGen k hk0 _
        rw [hZero, TruncPoly.coeff_zero, add_zero]
      · have hZ := hTailDeg ⟨k, Nat.lt_succ_of_le hKLeD⟩ (by change k - 1 < k; omega0)
        rw [hZ, add_zero]
  -- Apply `TruncPoly.prodFin_unit_leading` (actually even better: exact leading coeff = 1)!
  have hConstSigma : ∀ (j : Fin d) (hr : evalPolyRing ψC m (TruncPoly.const (W0.roots j)) = 0)
      (c : AlgElem E.toFinAlgebra),
      ((monogenicRingMap hK m hNz hDeg hIrred ψC (TruncPoly.const (W0.roots j)) hr).toFun c).HasDegLe 0 := by
    intro j hr c
    rw [monogenicRingMap_eq_evalAsc]
    have hGen : ∀ (t : Nat) (w : Fin t → W0.Carrier),
        (evalAscRing (List.ofFn fun i : Fin t => TruncPoly.const (D := D) (w i))
          (TruncPoly.const (D := D) (W0.roots j))).HasDegLe 0 := by
      intro t
      induction t with
      | zero => intro _ i _; exact TruncPoly.coeff_zero i
      | succ t iht =>
          intro w; rw [ofFn_succ]
          change (TruncPoly.const (w 0) + TruncPoly.const (W0.roots j) * _).HasDegLe 0
          have hC : ∀ a : W0.Carrier, (TruncPoly.const (D := D) a).HasDegLe 0 := fun a i hi => by
            rw [TruncPoly.coeff_const, ite_eq_right (by omega0)]
          have h1 := TruncPoly.hasDegLe_mul (hC (W0.roots j)) (iht fun i => w i.succ)
          have h2 := TruncPoly.hasDegLe_add (hC (w 0)) h1
          exact h2
    exact hGen d (fun i => W0.hom (c.val i))
  have hProdOne : ∀ (t : Nat) (f : Fin t → TruncPoly W0.Carrier D) (ht : t * k ≤ D),
      (∀ r, (f r).HasDegLe k ∧ (f r).coeff ⟨k, Nat.lt_succ_of_le hKLeD⟩ = 1) →
      (ringProdFin f).HasDegLe (t * k) ∧ (ringProdFin f).coeff ⟨t * k, Nat.lt_succ_of_le ht⟩ = 1 := by
    intro t
    induction t with
    | zero =>
        intro _ ht _
        refine ⟨fun i hi => by
            change (1 : TruncPoly W0.Carrier D).coeff i = 0
            rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
          by
            have hIdx : (⟨0 * k, Nat.lt_succ_of_le ht⟩ : Fin (D + 1)) = ⟨0, Nat.zero_lt_succ D⟩ :=
              Fin.ext (Nat.zero_mul k)
            rw [hIdx]
            change (1 : TruncPoly W0.Carrier D).coeff ⟨0, Nat.zero_lt_succ D⟩ = 1
            rw [TruncPoly.coeff_one, ite_eq_left rfl]⟩
    | succ t iht =>
        intro f hLe hf
        have hMul : (t + 1) * k = k + t * k := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm, Nat.add_comm]
        have hRec := iht (fun r => f r.succ) (by omega0) (fun r => hf r.succ)
        have hDegP := TruncPoly.hasDegLe_mul (hf 0).1 hRec.1
        rw [← hMul] at hDegP
        refine ⟨hDegP, ?_⟩
        have hTop := TruncPoly.coeff_mul_top (hf 0).1 hRec.1 (by omega0)
        have hIdx : (⟨(t + 1) * k, Nat.lt_succ_of_le hLe⟩ : Fin (D + 1)) = ⟨k + t * k, by omega0⟩ := Fin.ext hMul
        change (f 0 * ringProdFin fun r => f r.succ).coeff ⟨(t + 1) * k, _⟩ = 1
        rw [hIdx, hTop, (hf 0).2, hRec.2, one_mul]
  have hRootsT : ∀ j : Fin d, evalPolyRing ψC m (TruncPoly.const (W0.roots j)) = 0 := by
    intro j
    have hMMNz := makeMonic_isZero_false hNz
    have hMMDeg := makeMonic_natDegree hNz
    have hMMLc := makeMonic_leadingCoeff hNz
    have hMMRoot : evalPolyRing ψC (makeMonic m) (TruncPoly.const (W0.roots j)) = 0 := by
      rw [evalPolyRing_of_monicLowerCoeffs hK ψC hMMNz hMMLc (TruncPoly.const (W0.roots j))]
      have hSplitLast : ∀ {t : Nat} (f : Fin (t + 1) → TruncPoly W0.Carrier D),
          sumFin f = sumFin (fun i : Fin t => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨t, Nat.lt_succ_self t⟩ := by
        intro t
        induction t with
        | zero => intro f; rw [sumFin_succ]; change f 0 + 0 = 0 + f 0; ring1
        | succ t iht =>
            intro f; rw [sumFin_succ, iht (fun i => f i.succ),
              sumFin_succ (fun i : Fin (t + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
            change f 0 + (sumFin (fun i : Fin t => f ⟨i.val + 1, _⟩) + f ⟨t + 1, _⟩) =
              (f 0 + sumFin (fun i : Fin t => f ⟨i.val + 1, _⟩)) + f ⟨t + 1, _⟩
            ring1
      have hGen : ∀ (a : Nat), a = d →
          (TruncPoly.const (D := D) (W0.roots j)) ^ a +
            sumFin (fun i : Fin a => ψC.toFun (monicLowerCoeffs (makeMonic m) a i) *
              (TruncPoly.const (D := D) (W0.roots j)) ^ i.val) =
          sumFin (fun i : Fin d => newtonCoeff (fun u => TruncPoly.const (W0.roots u)) d (Nat.le_refl d) i.val *
            (TruncPoly.const (D := D) (W0.roots j)) ^ i.val) + (TruncPoly.const (D := D) (W0.roots j)) ^ d := by
        intro a ha; subst ha; rw [add_comm]; congr 1; apply sumFin_congr; intro i; rw [hSplitT i]
      have hEq := hSplitLast (fun i : Fin (d + 1) =>
        newtonCoeff (fun u => TruncPoly.const (W0.roots u)) d (Nat.le_refl d) i.val *
          (TruncPoly.const (D := D) (W0.roots j)) ^ i.val)
      rw [newtonCoeff_diag, one_mul] at hEq
      rw [hGen (makeMonic m).natDegree hMMDeg, ← hEq, eval_newtonCoeff]
      have hProdZero : ∀ {t : Nat} (f : Fin t → TruncPoly W0.Carrier D) (idx : Fin t),
          f idx = 0 → ringProdFin f = 0 := by
        intro t
        induction t with
        | zero => intro _ idx; exact Fin.elim0 idx
        | succ t iht =>
            intro f idx h0; rcases idx with ⟨iv, hiv⟩; cases iv with
            | zero => change f 0 * ringProdFin (fun u => f u.succ) = 0; rw [show f 0 = 0 from h0, zero_mul]
            | succ iv' =>
                change f 0 * ringProdFin (fun u => f u.succ) = 0
                rw [iht (fun u => f u.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ h0, mul_zero]
      apply hProdZero _ j; ring1
    have hEvM : ∀ t : K, m.eval t = (DensePolynomial.scale m.leadingCoeff (makeMonic m)).eval t := fun t => by
      rw [DensePolynomial.eval_scale, eval_makeMonic, ← mul_assoc,
        ExplicitField.mul_inv_cancel m.leadingCoeff (DensePolynomial.leadingCoeff_ne_zero hNz), one_mul]
    rw [evalPolyRing_eval_congr hK ψC _ hEvM, evalPolyRing_scale hK, hMMRoot, mul_zero]
  have hProd := hProdOne d
    (fun j : Fin d => evalPolyRing
      (monogenicRingMap hK m hNz hDeg hIrred ψC (TruncPoly.const (W0.roots j)) (hRootsT j)) g TruncPoly.varY)
    (by omega0) (fun j => hFactorProps _ (hConstSigma j (hRootsT j)))
  rw [← hFact] at hProd
  -- `polyNorm E g` has the same evaluation as `polyNorm E g.normalize`, hence `degreeCount ≤ d * k + 1`.
  have hNormEq : (polyNorm E g).normalize = (polyNorm E g.normalize).normalize :=
    charZero_normalize_eq_of_eval_eq hK fun t => by
      rw [eval_polyNorm hK, eval_polyNorm hK, DensePolynomial.eval_normalize]
  have hDegBound : (polyNorm E g).degreeCount ≤ n + 1 := by
    -- Each entry of `leftMulPolyMatrix E g.normalize` has `coeffs.length = g.degreeCount = k + 1`.
    have hEntryLe : ∀ i j : Fin d, (leftMulPolyMatrix E g.normalize i j).degreeCount ≤ k + 1 := by
      intro i j
      have h1 := DensePolynomial.degreeCount_le_coeffs_length (leftMulPolyMatrix E g.normalize i j)
      have h2 : (leftMulPolyMatrix E g.normalize i j).coeffs.length = g.degreeCount := by
        unfold leftMulPolyMatrix DensePolynomial.degreeCount; exact length_map _ _
      have h3 := DensePolynomial.natDegree_add_one_eq_degreeCount hgNz
      omega0
    have hDetLe : ∀ {s : Nat} (M : Fin s → Fin s → DensePolynomial K),
        (∀ i j, (M i j).degreeCount ≤ k + 1) → (polyDet M).degreeCount ≤ s * k + 1 := by
      intro s
      induction s with
      | zero =>
          intro _ _
          change (DensePolynomial.constant (1 : K)).degreeCount ≤ 0 * k + 1
          rw [Nat.zero_mul, Nat.zero_add]
          exact DensePolynomial.degreeCount_constant_le_one (1 : K)
      | succ s ihs =>
          intro M hM
          have hTerm : ∀ row : Fin (s + 1),
              (DensePolynomial.scale ((-1 : K) ^ row.val) (M row 0) * polyDet (ringFirstColMinor M row)).degreeCount ≤
                (s + 1) * k + 1 := by
            intro row
            have hSub := ihs (ringFirstColMinor M row) (fun i j => hM (skipIndex row i) j.succ)
            have hSc : (DensePolynomial.scale ((-1 : K) ^ row.val) (M row 0)).degreeCount ≤ k + 1 := by
              have hA := DensePolynomial.degreeCount_le_coeffs_length
                (DensePolynomial.scale ((-1 : K) ^ row.val) (M row 0).normalize)
              have hB := DensePolynomial.coeffs_length_scale_le ((-1 : K) ^ row.val) (M row 0).normalize
              have hEqN : (DensePolynomial.scale ((-1 : K) ^ row.val) (M row 0)).degreeCount =
                  (DensePolynomial.scale ((-1 : K) ^ row.val) (M row 0).normalize).degreeCount := by
                unfold DensePolynomial.degreeCount; rw [DensePolynomial.scale_normalize]
              rw [hEqN]
              have hC : (M row 0).normalize.degreeCount ≤ k + 1 := by
                rw [DensePolynomial.degreeCount_normalize]; exact hM row 0
              exact Nat.le_trans hA (Nat.le_trans hB hC)
            have hProdLe := DensePolynomial.degreeCount_mul_le
              (DensePolynomial.scale ((-1 : K) ^ row.val) (M row 0)) (polyDet (ringFirstColMinor M row))
            have hMulEq : (s + 1) * k = s * k + k := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm]
            omega0
          have hSumLe : ∀ {t : Nat} (f : Fin t → DensePolynomial K),
              (∀ r, (f r).degreeCount ≤ (s + 1) * k + 1) → (polySumFin f).degreeCount ≤ (s + 1) * k + 1 := by
            intro t
            induction t with
            | zero => intro _ _; exact Nat.zero_le _
            | succ t iht =>
                intro f hf
                change (f 0 + polySumFin fun r => f r.succ).degreeCount ≤ (s + 1) * k + 1
                have hAdd := DensePolynomial.degreeCount_add_le_of_normalized
                  (DensePolynomial.normalize_normalize (f 0))
                  (DensePolynomial.normalize_normalize (polySumFin fun r => f r.succ))
                have hEqN : ((f 0).normalize + (polySumFin fun r => f r.succ).normalize).normalize =
                    (f 0 + polySumFin fun r => f r.succ).normalize :=
                  charZero_normalize_eq_of_eval_eq hK fun t => by
                    rw [DensePolynomial.eval_add, DensePolynomial.eval_add,
                      DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
                change (f 0 + polySumFin fun r => f r.succ).normalize.coeffs.length ≤ _
                rw [← hEqN]
                have h1 := hf 0
                have h2 := iht (fun r => f r.succ) (fun r => hf r.succ)
                rw [DensePolynomial.degreeCount_normalize, DensePolynomial.degreeCount_normalize] at hAdd
                have hMax : max (f 0).degreeCount (polySumFin fun r => f r.succ).degreeCount ≤ (s + 1) * k + 1 := by
                  change (if _ ≤ _ then _ else _) ≤ _
                  by_cases hC : (f 0).degreeCount ≤ (polySumFin fun r => f r.succ).degreeCount
                  · rw [ite_eq_left hC]; exact h2
                  · rw [ite_eq_right hC]; exact h1
                exact Nat.le_trans hAdd hMax
          exact hSumLe _ hTerm
    change (polyNorm E g).normalize.coeffs.length ≤ n + 1
    rw [hNormEq]
    exact hDetLe (leftMulPolyMatrix E g.normalize) hEntryLe
  -- Since `evalPolyRing ψC N varY` has degree-`n` coefficient `1 ≠ 0`, `N` has `degreeCount = n + 1`.
  let N := polyNorm E g
  have hCoeffN : ∀ (p : DensePolynomial K) (hpLe : p.degreeCount ≤ D),
      (evalPolyRing ψC p TruncPoly.varY).coeff ⟨n, by omega0⟩ =
        W0.hom (p.normalize.coeffs.reverse.getD n 0) := by
    intro p hpLe
    rw [← evalPolyRing_normalize ψC p TruncPoly.varY]
    have hGen : ∀ (cs : List K), cs.length ≤ D →
        (evalRingCoeffs (cs.map ψC.toFun) TruncPoly.varY).coeff ⟨n, by omega0⟩ =
          W0.hom (cs.reverse.getD n 0) := by
      intro cs hcsLe
      rw [evalRingCoeffs_eq_evalAscRing_reverse]
      have hMapRev : (cs.map ψC.toFun).reverse = cs.reverse.map ψC.toFun := by
        induction cs with
        | nil => rfl
        | cons a as ih =>
            rw [List.map_cons, list_reverse_cons' (ψC.toFun a) (as.map ψC.toFun),
              list_reverse_cons' a as, list_map_append', ih (Nat.le_of_succ_le hcsLe)]; rfl
      rw [hMapRev]
      have hAscCoeff : ∀ (ls : List K) (idx : Nat) (hIdx : idx ≤ D),
          (evalAscRing (ls.map ψC.toFun) TruncPoly.varY).coeff ⟨idx, Nat.lt_succ_of_le hIdx⟩ =
            W0.hom (ls.getD idx 0) := by
        intro ls
        induction ls with
        | nil =>
            intro idx hIdx
            change (0 : TruncPoly W0.Carrier D).coeff _ = W0.hom 0
            rw [TruncPoly.coeff_zero, W0.hom_zero]
        | cons a as ih =>
            intro idx hIdx
            rw [List.map_cons]
            change (TruncPoly.const (W0.hom a) + TruncPoly.varY * evalAscRing (as.map ψC.toFun) TruncPoly.varY).coeff
              ⟨idx, Nat.lt_succ_of_le hIdx⟩ = W0.hom ((a :: as).getD idx 0)
            rw [TruncPoly.coeff_add, TruncPoly.coeff_const, TruncPoly.coeff_mul]
            cases idx with
            | zero =>
                rw [ite_eq_left rfl, sumFin_succ, TruncPoly.coeff_varY]
                have h0Ne : (⟨(0 : Fin 1).val, by omega0⟩ : Fin (D + 1)).val ≠ 1 := by change 0 ≠ 1; omega0
                rw [ite_eq_right h0Ne, zero_mul]; change W0.hom a + (0 + 0) = W0.hom a; ring1
            | succ idx' =>
                rw [ite_eq_right (Nat.succ_ne_zero idx'), zero_add]
                calc sumFin (fun r : Fin (idx' + 2) =>
                      (TruncPoly.varY (D := D) : TruncPoly W0.Carrier D).coeff ⟨r.val, by omega0⟩ *
                      (evalAscRing (as.map ψC.toFun) TruncPoly.varY).coeff ⟨idx' + 1 - r.val, by omega0⟩)
                    = sumFin (fun r : Fin (idx' + 2) =>
                        if r = ⟨1, by omega0⟩ then
                          (evalAscRing (as.map ψC.toFun) TruncPoly.varY).coeff ⟨idx', by omega0⟩
                        else 0) := by
                      apply sumFin_congr; intro r
                      rw [TruncPoly.coeff_varY]
                      by_cases hr : r = ⟨1, by omega0⟩
                      · subst hr
                        have h1Eq : (⟨(⟨1, by omega0⟩ : Fin (idx' + 2)).val, by omega0⟩ : Fin (D + 1)).val = 1 := rfl
                        rw [ite_eq_left h1Eq, ite_eq_left rfl, one_mul]
                        exact congrArg _ (Fin.ext (by change idx' + 1 - 1 = idx'; omega0))
                      · have hNe : (⟨r.val, by omega0⟩ : Fin (D + 1)).val ≠ 1 := fun h => hr (Fin.ext h)
                        rw [ite_eq_right hr, ite_eq_right hNe, zero_mul]
                  _ = (evalAscRing (as.map ψC.toFun) TruncPoly.varY).coeff ⟨idx', by omega0⟩ :=
                      sumFin_ite_eq ⟨1, by omega0⟩ _
                  _ = W0.hom (as.getD idx' 0) := ih idx' (by omega0)
      exact hAscCoeff cs.reverse n (by omega0)
    exact hGen p.normalize.coeffs hpLe
  have hDegBoundN : N.degreeCount ≤ D := hDegBound
  have hGetN : W0.hom (N.normalize.coeffs.reverse.getD n 0) = 1 := by
    rw [← hCoeffN N hDegBoundN]; exact hProd.2
  have hCountEq : N.degreeCount = n + 1 := by
    by_cases hLt : N.degreeCount ≤ n
    · exfalso
      have hLenRev : N.normalize.coeffs.reverse.length = N.degreeCount := by
        have hGen : ∀ (l : List K), l.reverse.length = l.length := by
          intro l
          induction l with
          | nil => rfl
          | cons a as ih => rw [list_reverse_cons', list_len_append, ih]; rfl
        exact hGen N.normalize.coeffs
      have hOut : ∀ (ls : List K) (t : Nat), ls.length ≤ t → ls.getD t 0 = 0 := by
        intro ls
        induction ls with
        | nil => intro _ _; rfl
        | cons _ as ih =>
            intro t ht; cases t with
            | zero => exact False.elim (Nat.not_lt_zero _ ht)
            | succ t' => exact ih t' (Nat.le_of_succ_le_succ ht)
      rw [hOut N.normalize.coeffs.reverse n (by omega0), W0.hom_zero] at hGetN
      exact W0.one_ne_zero hGetN.symm
    · change N.degreeCount ≤ n + 1 at hDegBoundN; omega0
  have hNNz : N.isZero = false := by
    cases hZ : N.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ
        omega0
  have hNDeg : N.natDegree = n := by
    have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hNNz
    omega0
  have hNLc : N.leadingCoeff = 1 := by
    obtain ⟨rest, hShape, hRestLen⟩ := DensePolynomial.normalized_coeffs_shape hNNz
    have hRestEq : rest.length = n := by rw [hRestLen, hNDeg]
    have hRev : N.normalize.coeffs.reverse = rest.reverse ++ [N.leadingCoeff] := by
      rw [hShape]; exact list_reverse_cons' N.leadingCoeff rest
    have hGetLast : ∀ (xs : List K) (a : K), (xs ++ [a]).getD xs.length 0 = a := by
      intro xs a
      induction xs with
      | nil => rfl
      | cons _ ys ih => exact ih
    have hLenR : rest.reverse.length = n := by
      have hGen : ∀ (l : List K), l.reverse.length = l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons a as ih => rw [list_reverse_cons', list_len_append, ih]; rfl
      rw [hGen, hRestEq]
    rw [hRev, ← hLenR, hGetLast] at hGetN
    exact φ0.injective_of_field W0.one_ne_zero (by change W0.hom N.leadingCoeff = W0.hom 1; rw [hGetN, W0.hom_one])
  exact ⟨hNNz, hNDeg, hNLc⟩

/-- **Self-divisibility of polynomial norm**: for any monic positive-degree `g ∈ E[X]` over
`E = monogenicFieldExt hK m`, `g` divides `mapDensePoly AlgElem.scalar (polyNorm E g)` in `E[X]`. -/
theorem polyNorm_divisible_by_self {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (hgNz : g.isZero = false) (hgDeg : 1 ≤ g.natDegree) (hgMon : g.leadingCoeff = 1) :
    let E := monogenicFieldExt hK m hNz hDeg hIrred
    let N := polyNorm E g
    let q := (DensePolynomial.divMod (mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) N) g).quotient
    ∀ x : AlgElem E.toFinAlgebra,
      (mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) N).eval x = g.eval x * q.eval x := by
  dsimp only
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let hE := charZero_finFieldExt hK E
  let d := m.natDegree
  let k := g.natDegree
  let N := polyNorm E g
  let mapN := mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) N
  let q := (DensePolynomial.divMod mapN g).quotient
  let rem := (DensePolynomial.divMod mapN g).remainder
  have hRemLt : rem.degreeCount < g.degreeCount := DensePolynomial.divMod_remainder_degreeCount_lt mapN g hgNz
  have hGCount : g.degreeCount = k + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hgNz).symm
  -- Build `W0` splitting `m`, take conjugate `σ0 : E → W0`, and form `S := MonicQuot W0 (k - 1) g0_coeffs`!
  let mc := monicLowerCoeffs (makeMonic m) d
  let W0 := buildUniversalSplit d (one_ne_zero_of_charZero hK) mc
  let := W0.commRing
  let φ0 : RingMap K W0.Carrier := W0.ringMap
  have hRoot0 : evalPolyRing φ0 m (W0.roots ⟨0, hDeg⟩) = 0 := by
    have hMMNz := makeMonic_isZero_false hNz
    have hMMDeg := makeMonic_natDegree hNz
    have hMMLc := makeMonic_leadingCoeff hNz
    have hMMRoot : evalPolyRing φ0 (makeMonic m) (W0.roots ⟨0, hDeg⟩) = 0 := by
      rw [evalPolyRing_of_monicLowerCoeffs hK φ0 hMMNz hMMLc (W0.roots ⟨0, hDeg⟩)]
      have hSplitLast : ∀ {t : Nat} (f : Fin (t + 1) → W0.Carrier),
          sumFin f = sumFin (fun i : Fin t => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨t, Nat.lt_succ_self t⟩ := by
        intro t
        induction t with
        | zero => intro f; rw [sumFin_succ]; change f 0 + 0 = 0 + f 0; ring1
        | succ t iht =>
            intro f; rw [sumFin_succ, iht (fun i => f i.succ),
              sumFin_succ (fun i : Fin (t + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
            change f 0 + (sumFin (fun i : Fin t => f ⟨i.val + 1, _⟩) + f ⟨t + 1, _⟩) =
              (f 0 + sumFin (fun i : Fin t => f ⟨i.val + 1, _⟩)) + f ⟨t + 1, _⟩
            ring1
      have hGen : ∀ (a : Nat) (hab : a = d),
          (W0.roots ⟨0, hDeg⟩) ^ a +
            sumFin (fun i : Fin a => φ0.toFun (monicLowerCoeffs (makeMonic m) a i) * (W0.roots ⟨0, hDeg⟩) ^ i.val) =
          (W0.roots ⟨0, hDeg⟩) ^ d +
            sumFin (fun i : Fin d => newtonCoeff W0.roots d (Nat.le_refl d) i.val * (W0.roots ⟨0, hDeg⟩) ^ i.val) := by
        intro a hab; subst hab
        congr 1; apply sumFin_congr; intro i; exact congrArg (· * _) (W0.splits i)
      rw [hGen (makeMonic m).natDegree hMMDeg]
      have hEq : (W0.roots ⟨0, hDeg⟩) ^ d +
            sumFin (fun i : Fin d =>
              newtonCoeff W0.roots d (Nat.le_refl d) i.val * (W0.roots ⟨0, hDeg⟩) ^ i.val) =
          sumFin (fun i : Fin (d + 1) =>
            newtonCoeff W0.roots d (Nat.le_refl d) i.val * (W0.roots ⟨0, hDeg⟩) ^ i.val) := by
        rw [hSplitLast, newtonCoeff_diag, one_mul, add_comm]
      rw [hEq, eval_newtonCoeff]
      have hProdZero : ∀ {t : Nat} (f : Fin t → W0.Carrier) (idx : Fin t), f idx = 0 → ringProdFin f = 0 := by
        intro t
        induction t with
        | zero => intro _ idx; exact Fin.elim0 idx
        | succ t iht =>
            intro f idx h0; rcases idx with ⟨iv, hiv⟩; cases iv with
            | zero => change f 0 * ringProdFin (fun u => f u.succ) = 0; rw [show f 0 = 0 from h0, zero_mul]
            | succ iv' =>
                change f 0 * ringProdFin (fun u => f u.succ) = 0
                rw [iht (fun u => f u.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ h0, mul_zero]
      apply hProdZero _ ⟨0, hDeg⟩; ring1
    have hEvM : ∀ t : K, m.eval t = (DensePolynomial.scale m.leadingCoeff (makeMonic m)).eval t := fun t => by
      rw [DensePolynomial.eval_scale, eval_makeMonic, ← mul_assoc,
        ExplicitField.mul_inv_cancel m.leadingCoeff (DensePolynomial.leadingCoeff_ne_zero hNz), one_mul]
    rw [evalPolyRing_eval_congr hK φ0 _ hEvM, evalPolyRing_scale hK, hMMRoot, mul_zero]
  let σ0 : RingMap (AlgElem E.toFinAlgebra) W0.Carrier :=
    monogenicRingMap hK m hNz hDeg hIrred φ0 (W0.roots ⟨0, hDeg⟩) hRoot0
  let k1 := k - 1
  have hkEq : k1 + 1 = k := by omega0
  let g0c : Fin (k1 + 1) → W0.Carrier := fun i => σ0.toFun (monicLowerCoeffs g k ⟨i.val, by omega0⟩)
  let S := MonicQuot W0.Carrier k1 g0c
  let ofB : RingMap W0.Carrier S :=
    { toFun := MonicQuot.ofBase (c := g0c)
      map_zero := MonicQuot.ofBase_zero
      map_one := MonicQuot.ofBase_one
      map_add := MonicQuot.ofBase_add
      map_neg := MonicQuot.ofBase_neg
      map_mul := MonicQuot.ofBase_mul }
  let σS : RingMap (AlgElem E.toFinAlgebra) S := ofB.comp σ0
  let φS : RingMap K S := ofB.comp φ0
  let tS : S := MonicQuot.gen (c := g0c)
  -- `evalPolyRing σS g tS = 0` by `MonicQuot.gen_is_root`!
  have hgRoot : evalPolyRing σS g tS = 0 := by
    rw [evalPolyRing_of_monicLowerCoeffs hE σS hgNz hgMon tS]
    have hGen : ∀ (a b : Nat) (hab : a = b) (f : Fin a → S) (h : Fin b → S),
        (∀ i : Fin a, f i = h ⟨i.val, hab ▸ i.isLt⟩) →
        tS ^ a + sumFin f = tS ^ b + sumFin h := by
      intro a b hab; subst hab; intro f h hfh; congr 1; exact sumFin_congr hfh
    change tS ^ k + sumFin (fun i : Fin k => σS.toFun (monicLowerCoeffs g k i) * tS ^ i.val) = 0
    rw [hGen k (k1 + 1) hkEq.symm
      (fun i : Fin k => σS.toFun (monicLowerCoeffs g k i) * tS ^ i.val)
      (fun i : Fin (k1 + 1) => MonicQuot.ofBase (c := g0c) (g0c i) * tS ^ i.val)
      (fun _ => rfl)]
    exact MonicQuot.gen_is_root g0c
  -- `evalPolyRing φS N tS = 0` because factor `j = 0` is `evalPolyRing σS g tS = 0`!
  have hSplitS : ∀ i : Fin d, φS.toFun (mc i) =
      newtonCoeff (fun j => ofB.toFun (W0.roots j)) d (Nat.le_refl d) i.val := by
    intro i
    change ofB.toFun (W0.hom (mc i)) = _
    rw [W0.splits i]
    have hMapN : ∀ (s : Nat) (hs : s ≤ d) (r : Nat),
        ofB.toFun (newtonCoeff W0.roots s hs r) = newtonCoeff (fun j => ofB.toFun (W0.roots j)) s hs r := by
      intro s
      induction s with
      | zero =>
          intro _ r; cases r with
          | zero => exact ofB.map_one
          | succ _ => exact ofB.map_zero
      | succ s ihs =>
          intro hs r; cases r with
          | zero => unfold newtonCoeff; rw [ofB.map_mul, ofB.map_neg, ihs (Nat.le_of_succ_le hs) 0]
          | succ r' =>
              unfold newtonCoeff
              rw [ofB.map_sub, ofB.map_mul, ihs (Nat.le_of_succ_le hs) r', ihs (Nat.le_of_succ_le hs) (r' + 1)]
    exact hMapN d (Nat.le_refl d) i.val
  have hNRoot : evalPolyRing φS N tS = 0 := by
    rw [evalPolyRing_polyNorm_of_splits hK m hNz hDeg hIrred φS (fun j => ofB.toFun (W0.roots j)) hSplitS g tS]
    have hProdZero : ∀ {t : Nat} (f : Fin t → S) (idx : Fin t), f idx = 0 → ringProdFin f = 0 := by
      intro t
      induction t with
      | zero => intro _ idx; exact Fin.elim0 idx
      | succ t iht =>
          intro f idx h0; rcases idx with ⟨iv, hiv⟩; cases iv with
          | zero => change f 0 * ringProdFin (fun u => f u.succ) = 0; rw [show f 0 = 0 from h0, zero_mul]
          | succ iv' =>
              change f 0 * ringProdFin (fun u => f u.succ) = 0
              rw [iht (fun u => f u.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ h0, mul_zero]
    apply hProdZero _ ⟨0, hDeg⟩
    have hRootS : evalPolyRing φS m (ofB.toFun (W0.roots ⟨0, hDeg⟩)) = 0 := by
      rw [← evalPolyRing_comp ofB φ0 m (W0.roots ⟨0, hDeg⟩), hRoot0, ofB.map_zero]
    have hMapEq : ∀ c : AlgElem E.toFinAlgebra,
        (monogenicRingMap hK m hNz hDeg hIrred φS (ofB.toFun (W0.roots ⟨0, hDeg⟩)) hRootS).toFun c =
          σS.toFun c := fun c => by
      rw [monogenicRingMap_apply]
      change evalPolyRing (ofB.comp φ0) (polyOfVec c.val) (ofB.toFun (W0.roots ⟨0, hDeg⟩)) =
        ofB.toFun ((monogenicRingMap hK m hNz hDeg hIrred φ0 (W0.roots ⟨0, hDeg⟩) hRoot0).toFun c)
      rw [monogenicRingMap_apply]
      exact (evalPolyRing_comp ofB φ0 (polyOfVec c.val) (W0.roots ⟨0, hDeg⟩)).symm
    have hListEq : ∀ cs : List (AlgElem E.toFinAlgebra),
        cs.map (monogenicRingMap hK m hNz hDeg hIrred φS (ofB.toFun (W0.roots ⟨0, hDeg⟩)) hRootS).toFun =
          cs.map σS.toFun := by
      intro cs
      induction cs with
      | nil => rfl
      | cons a as ih => rw [List.map_cons, List.map_cons, hMapEq a, ih]
    unfold evalPolyRing; rw [hListEq g.coeffs]; exact hgRoot
  -- Evaluate `mapN = g * q + rem` at `tS` via `σS`: `evalPolyRing σS rem tS = 0`!
  have hRemRoot : evalPolyRing σS rem tS = 0 := by
    have hDiv : evalPolyRing σS (rem + g * q) tS = evalPolyRing σS mapN tS :=
      evalPolyRing_eval_congr hE σS tS fun u => by
        rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
        exact DensePolynomial.divMod_eval_equation mapN g u
    rw [evalPolyRing_add hE, evalPolyRing_mul hE, hgRoot, zero_mul, add_zero] at hDiv
    rw [hDiv]
    change evalPolyRing σS (mapDensePoly (AlgElem.scalarRingMap E.toFinAlgebra).toFun N) tS = 0
    rw [evalPolyRing_mapDensePoly (AlgElem.scalarRingMap E.toFinAlgebra) σS N tS]
    have hComp : ∀ c : K, (σS.comp (AlgElem.scalarRingMap E.toFinAlgebra)).toFun c = φS.toFun c := fun c => by
      change ofB.toFun (σ0.toFun (AlgElem.scalar c)) = ofB.toFun (φ0.toFun c)
      rw [monogenicRingMap_scalar]
    have hListEq : ∀ cs : List K,
        cs.map (σS.comp (AlgElem.scalarRingMap E.toFinAlgebra)).toFun = cs.map φS.toFun := by
      intro cs
      induction cs with
      | nil => rfl
      | cons a as ih => rw [List.map_cons, List.map_cons, hComp a, ih]
    unfold evalPolyRing; rw [hListEq N.coeffs]; exact hNRoot
  -- Since `rem.degreeCount ≤ k = k1 + 1`, `evalPolyRing σS rem tS` has coordinate vector `i ↦ σ0(rem_i)`!
  have hRemVec : ∀ i : Fin (k1 + 1),
      (evalPolyRing σS rem tS).vec i = σ0.toFun ((vecOfPoly k rem) ⟨i.val, by omega0⟩) := by
    have hRemLe : rem.degreeCount ≤ k := by omega0
    have hEvR := eval_polyOfVec_vecOfPoly k rem hRemLe
    rw [← evalPolyRing_eval_congr hE σS tS hEvR]
    have hPolySum : ∀ (s : Nat) (w : Fin s → AlgElem E.toFinAlgebra),
        evalPolyRing σS (polyOfAscCoeffs w) tS = sumFin fun r : Fin s => σS.toFun (w r) * tS ^ r.val := by
      intro s
      induction s with
      | zero => intro _; rfl
      | succ s ihs =>
          intro w
          have hEvS : ∀ u : AlgElem E.toFinAlgebra, (polyOfAscCoeffs w).eval u =
              (DensePolynomial.constant (w 0) +
                DensePolynomial.shift 1 (polyOfAscCoeffs fun r : Fin s => w r.succ)).eval u := fun u => by
            rw [eval_polyOfAscCoeffs, DensePolynomial.eval_add, DensePolynomial.eval_constant,
              DensePolynomial.eval_shift, eval_polyOfAscCoeffs, sumFin_succ]
            change w 0 * u ^ 0 + sumFin (fun r : Fin s => w r.succ * u ^ (r.val + 1)) =
              w 0 + sumFin (fun r : Fin s => w r.succ * u ^ r.val) * u ^ 1
            rw [pow_zero, mul_one, pow_one]
            congr 1; rw [← sumFin_mul_right]; apply sumFin_congr; intro r; rw [pow_succ]; ring1
          rw [evalPolyRing_eval_congr hE σS tS hEvS, evalPolyRing_add hE, evalPolyRing_constant, sumFin_succ]
          change σS.toFun (w 0) + _ =
            σS.toFun (w 0) * tS ^ 0 + sumFin (fun r : Fin s => σS.toFun (w r.succ) * tS ^ (r.val + 1))
          rw [pow_zero, mul_one]
          congr 1
          have hSh : ∀ p : DensePolynomial (AlgElem E.toFinAlgebra),
              evalPolyRing σS (DensePolynomial.shift 1 p) tS = evalPolyRing σS p tS * tS := fun p => by
            have hE1 : ∀ u, (DensePolynomial.shift 1 p).eval u = (p * ⟨[1, 0]⟩).eval u := fun u => by
              rw [DensePolynomial.eval_shift, DensePolynomial.eval_mul, pow_one]
              change p.eval u * u = p.eval u * ((0 * u + 1) * u + 0); ring1
            rw [evalPolyRing_eval_congr hE σS tS hE1, evalPolyRing_mul hE]
            congr 1; unfold evalPolyRing
            rw [List.map_cons, List.map_cons, List.map_nil, evalRingCoeffs_cons, evalRingCoeffs_cons,
              σS.map_one, σS.map_zero]
            change 1 * tS ^ 1 + (0 * tS ^ 0 + 0) = tS; rw [pow_one]; ring1
          rw [hSh, ihs (fun r => w r.succ), ← sumFin_mul_right]
          apply sumFin_congr; intro r; rw [pow_succ]; ring1
    rw [polyOfVec, hPolySum k (fun r => (vecOfPoly k rem) r)]
    have hReidx : sumFin (fun r : Fin k => σS.toFun ((vecOfPoly k rem) r) * tS ^ r.val) =
        sumFin (fun r : Fin (k1 + 1) =>
          MonicQuot.ofBase (c := g0c) (σ0.toFun ((vecOfPoly k rem) ⟨r.val, by omega0⟩)) * tS ^ r.val) := by
      have hGen : ∀ (a b : Nat) (hab : a = b) (f : Fin a → S) (g : Fin b → S),
          (∀ r : Fin a, f r = g ⟨r.val, hab ▸ r.isLt⟩) → sumFin f = sumFin g := by
        intro a b hab; subst hab; intro f g hfg; exact sumFin_congr hfg
      exact hGen k (k1 + 1) hkEq.symm _ _ fun _ => rfl
    rw [hReidx]
    intro i
    exact MonicQuot.sum_ofBase_gen_pow_vec
      (fun r : Fin (k1 + 1) => σ0.toFun ((vecOfPoly k rem) ⟨r.val, by omega0⟩)) i
  intro x
  have hRemZero : ∀ u : AlgElem E.toFinAlgebra, rem.eval u = 0 := fun u => by
    rw [← eval_polyOfVec_vecOfPoly k rem (by omega0)]
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    apply sumFin_zero'; intro i
    have hV := hRemVec ⟨i.val, by omega0⟩
    rw [hRemRoot, MonicQuot.vec_zero] at hV
    have h0 : (vecOfPoly k rem) i = 0 :=
      σ0.injective_of_field W0.one_ne_zero (by rw [← hV, σ0.map_zero])
    rw [h0, zero_mul]
  have hDiv := DensePolynomial.divMod_eval_equation mapN g x
  change rem.eval x + g.eval x * q.eval x = mapN.eval x at hDiv
  rw [hRemZero x, zero_add] at hDiv
  exact hDiv.symm

end Purelib.Algebra.Galois

end
