module

import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Galois.CyclotomicRadical
import Purelib.Algebra.Galois.ExplicitAlgebra
import Purelib.Algebra.Galois.KummerDescent
import Purelib.Algebra.Galois.LagrangeResolvent
import Purelib.Algebra.Galois.NormalBasis
import Purelib.Algebra.Galois.SolvableSeries
import Purelib.Algebra.Radical.BallValue
import Purelib.Algebra.Radical.Elimination
import Purelib.Algebra.Radical.Sufficiency
import Purelib.Algebra.Radical.Syntax
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Derived
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Division
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.NumberTheory.Cyclotomic.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Purely rational Galois descent and Kummer tower benchmarks

End-to-end 100%-rational worked benchmarks exercising `cyclotomicRadicalTower`,
`solvable_galois_radical_tower`, `solvable_galois_roots_in_radical_tower`,
`solvable_galois_splits_in_radical_tower`, and `solvable_galois_to_radicalFormula` on:
1. `Φ_5(X)` (`C_4`),
2. `Φ_7(X)` (`C_6`, recursive `ζ_3` + degree-3 step),
3. `X^3 - 3X + 1` (*casus irreducibilis*, cyclic `C_3` over `ℚ`),
4. `X^4 - 2` (`D_4`, order 8, derived length 2),
5. `X^5 - 2` (`F_20 = C_5 ⋊ C_4`, order 20, derived length 2 — solvable quintic).
-/

namespace TestPurelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_succ sumFin_zero sumFin_congr sumFin_add sumFin_mul_left sumFin_ite_eq sumFin_split)
open Purelib.Algebra.Galois
open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.Elimination
open Purelib.Algebra.Radical.Sufficiency
open Purelib.Algebra.Ring
open Purelib.Algebra.Ring.IntCast (intCast_mul intCast_pow)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast (representative_mul_den)
open Purelib.Data.Rat.Fraction.Cast.Order (intCast_injective_direct)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct mul_nonneg_direct)
open Purelib.Data.Rat.Fraction.Order.Basic (le_refl)
open Purelib.Data.Vector.Basic (vector_ext vectorOfFn vectorOfFn_apply)
open Purelib.NumberTheory.Cyclotomic.Basic (cyclotomic)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-! ## Section 0: Shared constructive helpers for explicit solvable Galois benchmarks -/

private theorem prime_two : Purelib.NumberTheory.Prime 2 :=
  Purelib.NumberTheory.Prime.of_divisors (by decide) fun d hd => by
    have hLe := Purelib.Data.Nat.Divisibility.le_of_dvd (by decide : 0 < 2) hd
    obtain ⟨k, hk⟩ := hd
    match d with
    | 0 => rw [Nat.zero_mul] at hk; exact Nat.noConfusion hk
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
    | _ + 3 => exact False.elim (by omega0)

private theorem prime_five : Purelib.NumberTheory.Prime 5 :=
  Purelib.NumberTheory.Prime.of_divisors (by decide) fun d hd => by
    have hLe := Purelib.Data.Nat.Divisibility.le_of_dvd (by decide : 0 < 5) hd
    obtain ⟨k, hk⟩ := hd
    match d with
    | 0 => rw [Nat.zero_mul] at hk; exact Nat.noConfusion hk
    | 1 => exact Or.inl rfl
    | 2 => exact False.elim (by omega0)
    | 3 => exact False.elim (by omega0)
    | 4 => exact False.elim (by omega0)
    | 5 => exact Or.inr rfl
    | _ + 6 => exact False.elim (by omega0)

private theorem prime_seven : Purelib.NumberTheory.Prime 7 :=
  Purelib.NumberTheory.Prime.of_divisors (by decide) fun d hd => by
    have hLe := Purelib.Data.Nat.Divisibility.le_of_dvd (by decide : 0 < 7) hd
    obtain ⟨k, hk⟩ := hd
    match d with
    | 0 => rw [Nat.zero_mul] at hk; exact Nat.noConfusion hk
    | 1 => exact Or.inl rfl
    | 2 => exact False.elim (by omega0)
    | 3 => exact False.elim (by omega0)
    | 4 => exact False.elim (by omega0)
    | 5 => exact False.elim (by omega0)
    | 6 => exact False.elim (by omega0)
    | 7 => exact Or.inr rfl
    | _ + 8 => exact False.elim (by omega0)

/-- Any metabelian finite group `G` — one whose commutators all lie in an abelian subgroup `H` —
has trivial second derived action `derivedAt G.regularAction 2`. -/
private theorem metabelian_derivedAt_two_trivial (G : FinGroup)
    (H : Fin G.order → Prop)
    (hId : H G.id)
    (hMul : ∀ a b, H a → H b → H (G.mul a b))
    (hInv : ∀ a, H a → H (G.inv a))
    (hCommIn : ∀ g h, H (G.mul (G.inv h) (G.mul (G.inv g) (G.mul h g))))
    (hAb : ∀ a b, H a → H b → G.mul a b = G.mul b a) :
    Action.Trivial (derivedAt G.regularAction 2) := by
  have hInvAction : ∀ (e : Bijection G.order G.order) (g : Fin G.order),
      (∀ x, e.forward x = G.mul g x) → ∀ x, e.reverse.forward x = G.mul (G.inv g) x := by
    intro e g hg x
    have hInj : ∀ {a c}, e.forward a = e.forward c → a = c := fun hEq => by
      have h1 := congrArg e.backward hEq
      rw [e.backward_forward, e.backward_forward] at h1; exact h1
    apply hInj
    change e.forward (e.backward x) = e.forward (G.mul (G.inv g) x)
    rw [e.forward_backward, hg, ← G.mul_assoc, G.mul_inv, G.id_mul]
  have hStage1 : ∀ {b : Bijection G.order G.order},
      (derivedAt G.regularAction 1).contains b → ∃ g : Fin G.order, H g ∧ ∀ x, b.forward x = G.mul g x := by
    intro b hb
    induction hb with
    | identity => exact ⟨G.id, hId, fun x => (G.id_mul x).symm⟩
    | @commutator left right hL hR =>
        obtain ⟨g, hg⟩ := hL
        obtain ⟨h, hh⟩ := hR
        refine ⟨G.mul (G.inv h) (G.mul (G.inv g) (G.mul h g)), hCommIn g h, fun x => ?_⟩
        change right.reverse.forward (left.reverse.forward (right.forward (left.forward x))) = _
        rw [hInvAction right h hh, hInvAction left g hg, hh, hg]
        change G.mul (G.inv h) (G.mul (G.inv g) (G.mul h (G.mul g x))) = _
        rw [G.mul_assoc, G.mul_assoc, G.mul_assoc]
    | @reverse v _ ih =>
        obtain ⟨g, hgH, hg⟩ := ih
        exact ⟨G.inv g, hInv g hgH, hInvAction v g hg⟩
    | @comp left right _ _ ihL ihR =>
        obtain ⟨g, hgH, hg⟩ := ihL
        obtain ⟨h, hhH, hh⟩ := ihR
        refine ⟨G.mul h g, hMul h g hhH hgH, fun x => ?_⟩
        change right.forward (left.forward x) = _
        rw [hg, hh, G.mul_assoc]
    | @same left right _ hSame ih =>
        obtain ⟨g, hgH, hg⟩ := ih
        exact ⟨g, hgH, fun x => (hSame x).symm.trans (hg x)⟩
  intro b hb
  induction hb with
  | identity => intro x; rfl
  | @commutator left right hL hR =>
      obtain ⟨g, hgH, hg⟩ := hStage1 hL
      obtain ⟨h, hhH, hh⟩ := hStage1 hR
      intro x
      change right.reverse.forward (left.reverse.forward (right.forward (left.forward x))) = x
      rw [hInvAction right h hh, hInvAction left g hg, hh, hg]
      calc G.mul (G.inv h) (G.mul (G.inv g) (G.mul h (G.mul g x)))
          = G.mul (G.inv h) (G.mul (G.inv g) (G.mul g (G.mul h x))) := by
            rw [← G.mul_assoc h g x, hAb h g hhH hgH, G.mul_assoc g h x]
      _ = G.mul (G.inv h) (G.mul h x) := by rw [← G.mul_assoc (G.inv g) g, G.inv_mul, G.id_mul]
      _ = x := by rw [← G.mul_assoc, G.inv_mul, G.id_mul]
  | @reverse v _ ih =>
      intro x
      change v.backward x = x
      have h1 := congrArg v.backward (ih x)
      rw [v.backward_forward] at h1; exact h1.symm
  | @comp left right _ _ ihL ihR =>
      intro x
      change right.forward (left.forward x) = x
      rw [ihL x, ihR x]
  | @same left right _ hSame ih =>
      intro x; rw [← hSame x, ih x]

private theorem algElem_scalar_two {d : Nat} {A : FinAlgebra Rational d} :
    (AlgElem.scalar 2 : AlgElem A) = 2 := by
  have h2 : (2 : Rational) = 1 + 1 := by decide
  rw [h2, AlgElem.scalar_add, AlgElem.scalar_one]; ring1

private theorem algElem_scalar_three {d : Nat} {A : FinAlgebra Rational d} :
    (AlgElem.scalar 3 : AlgElem A) = 3 := by
  have h3 : (3 : Rational) = 1 + 1 + 1 := by decide
  rw [h3, AlgElem.scalar_add, AlgElem.scalar_add, AlgElem.scalar_one]; ring1

private theorem evalRingCoeffs_polyOfAscCoeffs {K R : Type*} [CommRing K] [CommRing R]
    (f : K → R) {n : Nat} (cs : Fin n → K) (x : R) :
    evalRingCoeffs ((polyOfAscCoeffs cs).coeffs.map f) x = sumFin (fun i : Fin n => f (cs i) * x ^ i.val) := by
  have hLenMap : ∀ (xs : List K), (xs.map f).length = xs.length := by
    intro xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
  induction n with
  | zero => change evalRingCoeffs [] x = 0; rfl
  | succ n ih =>
      have hOfFn : (polyOfAscCoeffs cs).coeffs =
          cs ⟨n, Nat.lt_succ_self n⟩ :: (polyOfAscCoeffs (fun k : Fin n => cs k.castSucc)).coeffs := by
        change List.ofFn (fun i : Fin (n + 1) => cs ⟨n + 1 - 1 - i.val, by omega0⟩) =
          cs ⟨n, Nat.lt_succ_self n⟩ ::
            List.ofFn (fun k : Fin n => cs (⟨n - 1 - k.val, by omega0⟩ : Fin n).castSucc)
        rw [OfFn.Basic.ofFn_succ]
        exact congrArg (List.cons (cs ⟨n, Nat.lt_succ_self n⟩)) (OfFn.Basic.ofFn_congr fun k =>
          congrArg cs (Fin.ext (by change n + 1 - 1 - (k.val + 1) = n - 1 - k.val; omega0)))
      rw [hOfFn, List.map_cons, evalRingCoeffs_cons, ih, hLenMap]
      have hLen : (polyOfAscCoeffs (fun k : Fin n => cs k.castSucc)).coeffs.length = n := by
        unfold polyOfAscCoeffs; exact OfFn.Basic.length_ofFn
      rw [hLen, sumFin_split (left := n) (right := 1)]
      have hLast : sumFin (fun i : Fin 1 => f (cs (Fin.natAdd n i)) * x ^ (Fin.natAdd n i).val) =
          f (cs ⟨n, Nat.lt_succ_self n⟩) * x ^ n := by
        rw [sumFin_succ]
        have hZ : sumFin (fun i : Fin 0 => f (cs (Fin.natAdd n i.succ)) * x ^ (Fin.natAdd n i.succ).val) = 0 := rfl
        rw [hZ, add_zero]; rfl
      rw [hLast, add_comm]
      exact congrArg (· + _) (sumFin_congr fun _ => rfl)

/-- Flatten a relative finite field extension `E` of degree `dE` over `F` (degree `dF` over `ℚ`)
into a single `FinFieldExt Rational (dE * dF)` on `Vec Rational (dE * dF)`. -/
private def towerFieldExt {dF dE : Nat} (F : FinFieldExt Rational dF)
    (E : FinFieldExt (AlgElem F.toFinAlgebra) dE) : FinFieldExt Rational (dE * dF) :=
  let toE (x : Vec Rational (dE * dF)) : Vec (AlgElem F.toFinAlgebra) dE :=
    vectorOfFn fun i => ⟨rowSlice x i⟩
  let fromE (u : Vec (AlgElem F.toFinAlgebra) dE) : Vec Rational (dE * dF) :=
    unflattenVec fun i => (u i).val
  have hFromTo : ∀ x, fromE (toE x) = x := fun x => by
    apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    change unflattenVec (fun i => ((vectorOfFn fun j => (⟨rowSlice x j⟩ : AlgElem F.toFinAlgebra)) i).val)
        (pairIdx (fstIdx idx) (sndIdx idx)) = x (pairIdx (fstIdx idx) (sndIdx idx))
    rw [unflattenVec_pairIdx, vectorOfFn_apply, rowSlice_apply]
  have hToFrom : ∀ u, toE (fromE u) = u := fun u => by
    apply vector_ext; intro i
    change (vectorOfFn fun k => (⟨rowSlice (unflattenVec fun m => (u m).val) k⟩ : AlgElem F.toFinAlgebra)) i = u i
    rw [vectorOfFn_apply]
    apply AlgElem.ext_val; apply vector_ext; intro j
    rw [rowSlice_apply, unflattenVec_pairIdx]
  have hToZero : toE (vecZero (dE * dF)) = vecZero dE := by
    apply vector_ext; intro i
    change (vectorOfFn fun k => (⟨rowSlice (vecZero (dE * dF)) k⟩ : AlgElem F.toFinAlgebra)) i = vecZero dE i
    rw [vectorOfFn_apply, vecZero_apply]
    apply AlgElem.ext_val; apply vector_ext; intro j
    rw [rowSlice_apply, vecZero_apply, AlgElem.zero_val, vecZero_apply]
  have hToAdd : ∀ x y, toE (vecAdd x y) = vecAdd (toE x) (toE y) := fun x y => by
    apply vector_ext; intro i
    change (vectorOfFn fun k => (⟨rowSlice (vecAdd x y) k⟩ : AlgElem F.toFinAlgebra)) i =
      vecAdd (toE x) (toE y) i
    rw [vectorOfFn_apply, vecAdd_apply]
    dsimp only [toE]; rw [vectorOfFn_apply, vectorOfFn_apply]
    apply AlgElem.ext_val; apply vector_ext; intro j
    rw [rowSlice_apply, vecAdd_apply, AlgElem.add_val, vecAdd_apply, rowSlice_apply, rowSlice_apply]
  have hToSmul : ∀ (c : Rational) x, toE (vecSmul c x) = vecSmul (AlgElem.scalar c) (toE x) := fun c x => by
    apply vector_ext; intro i
    change (vectorOfFn fun k => (⟨rowSlice (vecSmul c x) k⟩ : AlgElem F.toFinAlgebra)) i =
      vecSmul (AlgElem.scalar c) (toE x) i
    rw [vectorOfFn_apply, vecSmul_apply]
    dsimp only [toE]; rw [vectorOfFn_apply]
    change (⟨rowSlice (vecSmul c x) i⟩ : AlgElem F.toFinAlgebra) =
      AlgElem.scalar c * ⟨rowSlice x i⟩
    rw [AlgElem.scalar_mul_eq_smul]
    apply AlgElem.ext_val; apply vector_ext; intro j
    rw [rowSlice_apply, vecSmul_apply, AlgElem.smul_val, vecSmul_apply, rowSlice_apply]
  { one := fromE E.one
    mul := fun x y => fromE (E.mul (toE x) (toE y))
    mul_assoc := fun x y z => by rw [hToFrom, hToFrom, E.mul_assoc]
    mul_comm := fun x y => by rw [E.mul_comm]
    one_mul := fun x => by rw [hToFrom, E.one_mul, hFromTo]
    mul_add_left := fun x y z => by
      rw [hToAdd, E.mul_add_left, ← hFromTo (vecAdd _ _), hToAdd, hToFrom, hToFrom]
    mul_smul_left := fun c x y => by
      rw [hToSmul, E.mul_smul_left, ← hFromTo (vecSmul c _), hToSmul, hToFrom]
    inv := fun x => fromE (E.inv (toE x))
    inv_zero := by rw [hToZero, E.inv_zero, ← hToZero, hFromTo]
    mul_inv_cancel := fun x hx => by
      rw [hToFrom]
      have hxE : toE x ≠ vecZero dE := fun h0 => hx (by rw [← hFromTo x, h0, ← hToZero, hFromTo])
      rw [E.mul_inv_cancel (toE x) hxE]
    one_ne_zero := fun h0 => E.one_ne_zero (by
      have h1 := congrArg toE h0; rw [hToFrom, hToZero] at h1; exact h1) }

private def toTowerElem {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} (u : AlgElem E.toFinAlgebra) :
    AlgElem (towerFieldExt F E).toFinAlgebra :=
  ⟨unflattenVec fun i => (u.val i).val⟩

private def fromTowerElem {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} (x : AlgElem (towerFieldExt F E).toFinAlgebra) :
    AlgElem E.toFinAlgebra :=
  ⟨vectorOfFn fun i => ⟨rowSlice x.val i⟩⟩

private theorem fromTower_toTower {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} (u : AlgElem E.toFinAlgebra) :
    fromTowerElem (toTowerElem u) = u := by
  apply AlgElem.ext_val; apply vector_ext; intro i
  unfold fromTowerElem toTowerElem; rw [vectorOfFn_apply]
  apply AlgElem.ext_val; apply vector_ext; intro j
  rw [rowSlice_apply, unflattenVec_pairIdx]

private theorem toTower_fromTower {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} (x : AlgElem (towerFieldExt F E).toFinAlgebra) :
    toTowerElem (fromTowerElem x) = x := by
  apply AlgElem.ext_val; apply vector_ext; intro idx
  rw [← pairIdx_fst_snd idx]
  unfold toTowerElem fromTowerElem
  rw [unflattenVec_pairIdx, vectorOfFn_apply, rowSlice_apply]

private theorem toTower_zero {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} :
    toTowerElem (0 : AlgElem E.toFinAlgebra) = (0 : AlgElem (towerFieldExt F E).toFinAlgebra) := by
  apply AlgElem.ext_val; apply vector_ext; intro idx
  rw [← pairIdx_fst_snd idx]
  unfold toTowerElem
  change unflattenVec (fun i => ((vecZero (K := AlgElem F.toFinAlgebra) dE) i).val) (pairIdx _ _) =
    vecZero (dE * dF) _
  rw [unflattenVec_pairIdx, vecZero_apply, vecZero_apply, AlgElem.zero_val, vecZero_apply]

private theorem toTower_one {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} :
    toTowerElem (1 : AlgElem E.toFinAlgebra) = (1 : AlgElem (towerFieldExt F E).toFinAlgebra) := rfl

private theorem toTower_add {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} (u v : AlgElem E.toFinAlgebra) :
    toTowerElem (u + v) = toTowerElem u + toTowerElem v := by
  apply AlgElem.ext_val; apply vector_ext; intro idx
  rw [← pairIdx_fst_snd idx]
  rw [AlgElem.add_val, vecAdd_apply]
  unfold toTowerElem
  rw [unflattenVec_pairIdx, unflattenVec_pairIdx, unflattenVec_pairIdx,
    AlgElem.add_val, vecAdd_apply, AlgElem.add_val, vecAdd_apply]

private theorem toTower_mul {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} (u v : AlgElem E.toFinAlgebra) :
    toTowerElem (u * v) = toTowerElem u * toTowerElem v := by
  apply AlgElem.ext_val
  change unflattenVec (fun i => ((E.mul u.val v.val) i).val) =
    unflattenVec (fun i => ((E.mul (fromTowerElem (toTowerElem u)).val (fromTowerElem (toTowerElem v)).val) i).val)
  rw [fromTower_toTower, fromTower_toTower]

private theorem toTower_pow {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} (u : AlgElem E.toFinAlgebra) (k : Nat) :
    toTowerElem (u ^ k) = (toTowerElem u) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact toTower_one
  | succ k ih => rw [pow_succ, pow_succ, toTower_mul, ih]

private theorem toTower_sumFin {dF dE n : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} (f : Fin n → AlgElem E.toFinAlgebra) :
    toTowerElem (sumFin f) = sumFin (fun i => toTowerElem (f i)) := by
  induction n with
  | zero => exact toTower_zero
  | succ n ih => rw [sumFin_succ, sumFin_succ, toTower_add, ih]

/-- Canonical `ℚ`-algebra inclusion `F ↪ towerFieldExt F E`. -/
private def towerIncl {dF dE : Nat} (F : FinFieldExt Rational dF)
    (E : FinFieldExt (AlgElem F.toFinAlgebra) dE) :
    AlgHom F.toFinAlgebra (towerFieldExt F E).toFinAlgebra where
  toFun c := toTowerElem (AlgElem.scalar (A := E.toFinAlgebra) c)
  map_one := by rw [AlgElem.scalar_one]; exact toTower_one
  map_add a b := by rw [AlgElem.scalar_add, toTower_add]
  map_mul a b := by rw [AlgElem.scalar_mul, toTower_mul]
  map_smul q a := by
    apply AlgElem.ext_val; apply vector_ext; intro idx
    rw [← pairIdx_fst_snd idx]
    rw [AlgElem.smul_val, vecSmul_apply]
    unfold toTowerElem
    rw [unflattenVec_pairIdx, unflattenVec_pairIdx]
    have hSc : AlgElem.scalar (A := E.toFinAlgebra) (AlgElem.smul q a) =
        AlgElem.smul (AlgElem.scalar q) (AlgElem.scalar (A := E.toFinAlgebra) a) := by
      rw [← AlgElem.scalar_mul_eq_smul (A := F.toFinAlgebra), AlgElem.scalar_mul,
        AlgElem.scalar_mul_eq_smul]
    rw [hSc, AlgElem.smul_val, vecSmul_apply]
    have hSm := AlgElem.scalar_mul_eq_smul (A := F.toFinAlgebra) q
      ((AlgElem.scalar (A := E.toFinAlgebra) a).val (fstIdx idx))
    exact (congrArg (fun v : AlgElem F.toFinAlgebra => v.val (sndIdx idx)) hSm).trans
      (by rw [AlgElem.smul_val, vecSmul_apply])

private theorem toTower_scalar {dF dE : Nat} {F : FinFieldExt Rational dF}
    {E : FinFieldExt (AlgElem F.toFinAlgebra) dE} (c : AlgElem F.toFinAlgebra) :
    toTowerElem (AlgElem.scalar (A := E.toFinAlgebra) c) = (towerIncl F E).toFun c := rfl

/-- Map coefficients of a `DensePolynomial` along a function `f`. -/
private def mapDensePoly {K L : Type*} (f : K → L) (p : DensePolynomial K) : DensePolynomial L :=
  ⟨p.coeffs.map f⟩

/-- Evaluate a polynomial `p ∈ F[X]` inside `L` by applying `φ : F → L` to its coefficients and
substituting `β : L` for `X`. -/
private def evalPolyVia {dF dL : Nat} {F : FinAlgebra Rational dF} {L : FinAlgebra Rational dL}
    (φ : AlgHom F L) (p : DensePolynomial (AlgElem F)) (β : AlgElem L) : AlgElem L :=
  evalRingCoeffs (p.coeffs.map φ.toFun) β

private theorem evalPolyVia_eval_congr {dF dL : Nat} {F : FinFieldExt Rational dF} {L : FinAlgebra Rational dL}
    (φ : AlgHom F.toFinAlgebra L) (β : AlgElem L)
    {p q : DensePolynomial (AlgElem F.toFinAlgebra)}
    (hEq : ∀ t : AlgElem F.toFinAlgebra, p.eval t = q.eval t) :
    evalPolyVia φ p β = evalPolyVia φ q β := by
  have hNorm := charZero_normalize_eq_of_eval_eq (charZero_finFieldExt charZero_rational F) hEq
  have hDrop : ∀ cs : List (AlgElem F.toFinAlgebra),
      evalRingCoeffs ((cs.dropWhile (fun c => decide (c = 0))).map φ.toFun) β =
        evalRingCoeffs (cs.map φ.toFun) β := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
        by_cases hc : c = 0
        · subst hc
          have h1 : ((0 : AlgElem F.toFinAlgebra) :: rest).dropWhile (fun x => decide (x = 0)) =
              rest.dropWhile (fun x => decide (x = 0)) := by
            change (match decide ((0 : AlgElem F.toFinAlgebra) = 0) with | true => _ | false => _) = _
            rw [decide_eq_true rfl]
          rw [h1, ih, List.map_cons, evalRingCoeffs_cons, φ.map_zero, zero_mul, zero_add]
        · have h1 : (c :: rest).dropWhile (fun x => decide (x = 0)) = c :: rest := by
            change (match decide (c = 0) with | true => _ | false => _) = _
            rw [decide_eq_false hc]
          rw [h1]
  unfold evalPolyVia
  rw [← hDrop p.coeffs, ← hDrop q.coeffs]
  exact congrArg (fun r : DensePolynomial (AlgElem F.toFinAlgebra) => evalRingCoeffs (r.coeffs.map φ.toFun) β) hNorm

private theorem evalPolyVia_add {dF dL : Nat} {F : FinFieldExt Rational dF} {L : FinAlgebra Rational dL}
    (φ : AlgHom F.toFinAlgebra L) (β : AlgElem L)
    (p q : DensePolynomial (AlgElem F.toFinAlgebra)) :
    evalPolyVia φ (p + q) β = evalPolyVia φ p β + evalPolyVia φ q β := by
  let maxD := p.coeffs.length + q.coeffs.length
  let cP (i : Fin maxD) : AlgElem F.toFinAlgebra := (vecOfPoly maxD p) i
  let cQ (i : Fin maxD) : AlgElem F.toFinAlgebra := (vecOfPoly maxD q) i
  have hP : ∀ t, p.eval t = (polyOfAscCoeffs cP).eval t := fun t => by
    have hLe : p.degreeCount ≤ maxD :=
      Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length p) (Nat.le_add_right _ _)
    exact (eval_polyOfVec_vecOfPoly maxD p hLe t).symm
  have hQ : ∀ t, q.eval t = (polyOfAscCoeffs cQ).eval t := fun t => by
    have hLe : q.degreeCount ≤ maxD :=
      Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length q) (Nat.le_add_left _ _)
    exact (eval_polyOfVec_vecOfPoly maxD q hLe t).symm
  have hPQ : ∀ t, (p + q).eval t = (polyOfAscCoeffs (fun i => cP i + cQ i)).eval t := fun t => by
    rw [DensePolynomial.eval_add, hP t, hQ t, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs,
      eval_polyOfAscCoeffs, ← sumFin_add]
    apply sumFin_congr; intro i; ring1
  rw [evalPolyVia_eval_congr φ β hPQ, evalPolyVia_eval_congr φ β hP, evalPolyVia_eval_congr φ β hQ]
  unfold evalPolyVia
  rw [evalRingCoeffs_polyOfAscCoeffs φ.toFun,
    evalRingCoeffs_polyOfAscCoeffs φ.toFun,
    evalRingCoeffs_polyOfAscCoeffs φ.toFun, ← sumFin_add]
  apply sumFin_congr; intro i; rw [φ.map_add]; ring1

private theorem evalPolyVia_mul {dF dL : Nat} {F : FinFieldExt Rational dF} {L : FinAlgebra Rational dL}
    (φ : AlgHom F.toFinAlgebra L) (β : AlgElem L)
    (p q : DensePolynomial (AlgElem F.toFinAlgebra)) :
    evalPolyVia φ (p * q) β = evalPolyVia φ p β * evalPolyVia φ q β := by
  have hLenMap : ∀ {α β' : Type} (f : α → β') (xs : List α), (xs.map f).length = xs.length := by
    intro _ _ f xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
  have hLenApp : ∀ {α : Type} (xs ys : List α), (xs ++ ys).length = xs.length + ys.length := by
    intro _ xs ys; induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons _ _ ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
  have hLenRep : ∀ {α : Type} (k : Nat) (a : α), (List.replicate k a).length = k := by
    intro _ k a; induction k with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih
  have hMapApp : ∀ {α β' : Type} (f : α → β') (xs ys : List α),
      (xs ++ ys).map f = xs.map f ++ ys.map f := by
    intro _ _ f xs ys; induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  have hList : ∀ cs : List (AlgElem F.toFinAlgebra),
      evalPolyVia φ (⟨cs⟩ * q) β = evalRingCoeffs (cs.map φ.toFun) β * evalPolyVia φ q β := by
    intro cs
    induction cs with
    | nil =>
        have hZ : ∀ t, (⟨[]⟩ * q).eval t = (0 : DensePolynomial (AlgElem F.toFinAlgebra)).eval t := fun t => by
          rw [DensePolynomial.eval_mul, DensePolynomial.eval_zero]
          change (0 : AlgElem F.toFinAlgebra) * q.eval t = 0; exact zero_mul _
        rw [evalPolyVia_eval_congr φ β hZ]
        change (0 : AlgElem L) = 0 * _; exact (zero_mul _).symm
    | cons c rest ih =>
        have hDecomp : ∀ t, (⟨c :: rest⟩ * q).eval t =
            (DensePolynomial.scale c (DensePolynomial.shift rest.length q) + ⟨rest⟩ * q).eval t := fun t => by
          rw [DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_scale,
            DensePolynomial.eval_shift, DensePolynomial.eval_mul]
          change DensePolynomial.evalCoeffs t (c :: rest) * q.eval t = _
          rw [DensePolynomial.evalCoeffs_cons_expansion]
          change (c * t ^ rest.length + (⟨rest⟩ : DensePolynomial _).eval t) * q.eval t = _
          ring1
        rw [evalPolyVia_eval_congr φ β hDecomp, evalPolyVia_add φ β, ih]
        have hShiftScale : evalPolyVia φ (DensePolynomial.scale c (DensePolynomial.shift rest.length q)) β =
            (φ.toFun c * β ^ rest.length) * evalPolyVia φ q β := by
          have h1 : ∀ ls : List (AlgElem F.toFinAlgebra),
              evalPolyVia φ (DensePolynomial.scale c (DensePolynomial.shift rest.length ⟨ls⟩)) β =
                (φ.toFun c * β ^ rest.length) * evalRingCoeffs (ls.map φ.toFun) β := by
            intro ls
            have hSc : ∀ t, (DensePolynomial.scale c (DensePolynomial.shift rest.length ⟨ls⟩)).eval t =
                (⟨ls.map (c * ·) ++ List.replicate rest.length 0⟩ : DensePolynomial _).eval t := fun t => by
              rw [DensePolynomial.eval_scale, DensePolynomial.eval_shift]
              change c * (DensePolynomial.evalCoeffs t ls * t ^ rest.length) =
                DensePolynomial.evalCoeffs t (ls.map (c * ·) ++ List.replicate rest.length 0)
              have hAux : ∀ (xs : List (AlgElem F.toFinAlgebra)) (k : Nat),
                  DensePolynomial.evalCoeffs t (xs.map (c * ·) ++ List.replicate k 0) =
                    c * (DensePolynomial.evalCoeffs t xs * t ^ k) := by
                intro xs k
                induction xs with
                | nil =>
                    change DensePolynomial.evalCoeffs t (List.replicate k 0) = c * (0 * t ^ k)
                    rw [zero_mul, mul_zero]
                    induction k with
                    | zero => rfl
                    | succ k ihk =>
                        change DensePolynomial.evalCoeffs t (0 :: List.replicate k 0) = 0
                        rw [DensePolynomial.evalCoeffs_cons_expansion, zero_mul, zero_add]; exact ihk
                | cons a as iha =>
                    rw [List.map_cons, List.cons_append, DensePolynomial.evalCoeffs_cons_expansion,
                      DensePolynomial.evalCoeffs_cons_expansion, iha, hLenApp, hLenMap, hLenRep, pow_add]
                    ring1
              exact (hAux ls rest.length).symm
            rw [evalPolyVia_eval_congr φ β hSc]
            unfold evalPolyVia
            have hMap : ((ls.map (c * ·) ++ List.replicate rest.length 0).map φ.toFun) =
                (ls.map (fun a => φ.toFun c * φ.toFun a)) ++ List.replicate rest.length 0 := by
              rw [hMapApp]
              apply congrArg₂ List.append
              · have hML : ∀ xs : List (AlgElem F.toFinAlgebra),
                    (xs.map (c * ·)).map φ.toFun = xs.map (fun a => φ.toFun c * φ.toFun a) := by
                  intro xs
                  induction xs with
                  | nil => rfl
                  | cons a as iha =>
                      change φ.toFun (c * a) :: _ = (φ.toFun c * φ.toFun a) :: _
                      rw [φ.map_mul]; exact congrArg _ iha
                exact hML ls
              · induction rest.length with
                | zero => rfl
                | succ k ihk =>
                    change φ.toFun 0 :: _ = 0 :: _
                    rw [φ.map_zero]; exact congrArg _ ihk
            rw [hMap]
            have hEvalRep : ∀ (xs : List (AlgElem F.toFinAlgebra)) (k : Nat),
                evalRingCoeffs (xs.map (fun a => φ.toFun c * φ.toFun a) ++ List.replicate k 0) β =
                  (φ.toFun c * β ^ k) * evalRingCoeffs (xs.map φ.toFun) β := by
              intro xs k
              induction xs with
              | nil =>
                  change evalRingCoeffs (List.replicate k 0) β = (φ.toFun c * β ^ k) * 0
                  rw [mul_zero]
                  induction k with
                  | zero => rfl
                  | succ k ihk =>
                      change evalRingCoeffs (0 :: List.replicate k 0) β = 0
                      rw [evalRingCoeffs_cons, zero_mul, zero_add]; exact ihk
              | cons a as iha =>
                  rw [List.map_cons, List.cons_append, evalRingCoeffs_cons, List.map_cons, evalRingCoeffs_cons,
                    iha, hLenApp, hLenMap, hLenRep, hLenMap, pow_add]
                  ring1
            exact hEvalRep ls rest.length
          exact h1 q.coeffs
        rw [hShiftScale, List.map_cons, evalRingCoeffs_cons, hLenMap]
        ring1
  exact hList p.coeffs

/-- Build a `ℚ`-algebra endomorphism of `L = towerFieldExt F (monogenicFieldExt m_F)` from any
`τ : AlgHom F F` and any root `β : AlgElem L` of `m` (when `m` has rational coefficients). -/
private def towerMonogenicAut {dF : Nat} (F : FinFieldExt Rational dF)
    (m : DensePolynomial Rational)
    (hNz : (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m).isZero = false)
    (hDeg : 1 ≤ (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m).natDegree)
    (hIrred : PolyIrreducible (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m))
    (τ : AlgHom F.toFinAlgebra F.toFinAlgebra)
    (β : AlgElem (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt charZero_rational F)
      (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m) hNz hDeg hIrred)).toFinAlgebra)
    (hRoot : evalPolyAlg m β = 0) :
    AlgHom (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt charZero_rational F)
      (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m) hNz hDeg hIrred)).toFinAlgebra
      (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt charZero_rational F)
        (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m) hNz hDeg hIrred)).toFinAlgebra :=
  let mF := mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m
  let E := monogenicFieldExt (charZero_finFieldExt charZero_rational F) mF hNz hDeg hIrred
  let L := towerFieldExt F E
  let φ : AlgHom F.toFinAlgebra L.toFinAlgebra := (towerIncl F E).comp τ
  have hMapRoot : evalPolyVia φ mF β = 0 := by
    have hMap : mF.coeffs.map φ.toFun =
        m.coeffs.map (AlgElem.scalar (A := L.toFinAlgebra)) := by
      change (m.coeffs.map (AlgElem.scalar (A := F.toFinAlgebra))).map φ.toFun = _
      induction m.coeffs with
      | nil => rfl
      | cons c rest ih =>
          rw [List.map_cons, List.map_cons, List.map_cons, ih]
          congr 1
          change (towerIncl F E).toFun (τ.toFun (AlgElem.scalar c)) = AlgElem.scalar c
          rw [τ.map_scalar, (towerIncl F E).map_scalar]
    change evalRingCoeffs (mF.coeffs.map φ.toFun) β = 0
    rw [hMap, evalRingCoeffs_map_scalar]; exact hRoot
  have hRem : ∀ p : DensePolynomial (AlgElem F.toFinAlgebra),
      evalPolyVia φ (polyOfVec (vecOfPoly mF.natDegree (DensePolynomial.divMod p mF).remainder)) β =
        evalPolyVia φ p β := fun p => by
    have hMCount : mF.degreeCount = mF.natDegree + 1 :=
      (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
    have hRemDeg : (DensePolynomial.divMod p mF).remainder.degreeCount ≤ mF.natDegree := by
      have hLt := DensePolynomial.divMod_remainder_degreeCount_lt p mF hNz
      rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
    rw [evalPolyVia_eval_congr φ β (eval_polyOfVec_vecOfPoly mF.natDegree _ hRemDeg)]
    have hDivEq : ∀ t, ((DensePolynomial.divMod p mF).remainder +
        mF * (DensePolynomial.divMod p mF).quotient).eval t = p.eval t := fun t => by
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
      exact DensePolynomial.divMod_eval_equation p mF t
    have h2 := evalPolyVia_eval_congr φ β hDivEq
    rw [evalPolyVia_add, evalPolyVia_mul, hMapRoot, zero_mul, add_zero] at h2
    exact h2
  { toFun := fun x => evalPolyVia φ (polyOfVec (fromTowerElem x).val) β
    map_one := by
      have h1 : ∀ t, (polyOfVec (fromTowerElem (1 : AlgElem L.toFinAlgebra)).val).eval t =
          (DensePolynomial.constant (1 : AlgElem F.toFinAlgebra)).eval t := fun t => by
        rw [DensePolynomial.eval_constant]
        have hF1 : fromTowerElem (1 : AlgElem L.toFinAlgebra) = (1 : AlgElem E.toFinAlgebra) :=
          fromTower_toTower 1
        rw [hF1]
        change (polyOfVec E.one).eval t = 1
        rw [monogenicFieldExt_one]
        unfold polyOfVec; rw [eval_polyOfAscCoeffs]
        calc sumFin (fun i : Fin mF.natDegree => (unitVec ⟨0, hDeg⟩) i * t ^ i.val)
            = sumFin (fun i : Fin mF.natDegree => if i = ⟨0, hDeg⟩ then (1 : AlgElem F.toFinAlgebra) else 0) := by
              apply sumFin_congr; intro i; rw [unitVec_apply]
              by_cases hi : i = ⟨0, hDeg⟩
              · subst hi; rw [ite_eq_left rfl]; change (1 : AlgElem F.toFinAlgebra) * t ^ 0 = 1
                rw [pow_zero, mul_one]
              · rw [ite_eq_right hi, zero_mul]
          _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
      rw [evalPolyVia_eval_congr φ β h1]
      change evalRingCoeffs [φ.toFun 1] β = 1
      rw [φ.map_one, evalRingCoeffs_cons, List.length_nil, pow_zero, mul_one]; exact add_zero 1
    map_add := fun x y => by
      have hAdd : ∀ t, (polyOfVec (fromTowerElem (x + y)).val).eval t =
          (polyOfVec (fromTowerElem x).val + polyOfVec (fromTowerElem y).val).eval t := fun t => by
        have hFAdd : fromTowerElem (x + y) = fromTowerElem x + fromTowerElem y := by
          rw [← toTower_fromTower x, ← toTower_fromTower y, ← toTower_add,
            fromTower_toTower, fromTower_toTower, fromTower_toTower]
        rw [hFAdd, DensePolynomial.eval_add]
        unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
        apply sumFin_congr; intro i; rw [AlgElem.add_val, vecAdd_apply]; ring1
      rw [evalPolyVia_eval_congr φ β hAdd, evalPolyVia_add]
    map_mul := fun x y => by
      have hFMul : fromTowerElem (x * y) = fromTowerElem x * fromTowerElem y := by
        rw [← toTower_fromTower x, ← toTower_fromTower y, ← toTower_mul,
          fromTower_toTower, fromTower_toTower, fromTower_toTower]
      rw [hFMul, AlgElem.mul_val, monogenicFieldExt_mul, hRem, evalPolyVia_mul]
    map_smul := fun q x => by
      have hSc : ∀ t, (polyOfVec (fromTowerElem (AlgElem.smul q x)).val).eval t =
          (DensePolynomial.scale (AlgElem.scalar q) (polyOfVec (fromTowerElem x).val)).eval t := fun t => by
        have hFSmul : fromTowerElem (AlgElem.smul q x) = AlgElem.smul (AlgElem.scalar q) (fromTowerElem x) := by
          have h1 : AlgElem.smul q x = (towerIncl F E).toFun (AlgElem.scalar q) * x := by
            rw [(towerIncl F E).map_scalar, AlgElem.scalar_mul_eq_smul]
          conv_lhs =>
            rw [h1, ← toTower_fromTower x, ← toTower_scalar, ← toTower_mul, fromTower_toTower,
              AlgElem.scalar_mul_eq_smul]
        rw [hFSmul, DensePolynomial.eval_scale]
        unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_mul_left]
        apply sumFin_congr; intro i; rw [AlgElem.smul_val, vecSmul_apply]; ring1
      rw [evalPolyVia_eval_congr φ β hSc]
      have hEq1 : ∀ t, (DensePolynomial.scale (AlgElem.scalar q) (polyOfVec (fromTowerElem x).val)).eval t =
          (DensePolynomial.constant (AlgElem.scalar q) * polyOfVec (fromTowerElem x).val).eval t := fun t => by
        rw [DensePolynomial.eval_scale, DensePolynomial.eval_mul, DensePolynomial.eval_constant]
      rw [evalPolyVia_eval_congr φ β hEq1, evalPolyVia_mul]
      have hC : evalPolyVia φ (DensePolynomial.constant (AlgElem.scalar q)) β = AlgElem.scalar q := by
        change evalRingCoeffs [φ.toFun (AlgElem.scalar q)] β = AlgElem.scalar q
        rw [φ.map_scalar, evalRingCoeffs_cons, List.length_nil, pow_zero, mul_one]; exact add_zero _
      rw [hC, AlgElem.scalar_mul_eq_smul] }

private theorem towerMonogenicAut_incl {dF : Nat} (F : FinFieldExt Rational dF)
    (m : DensePolynomial Rational)
    (hNz : (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m).isZero = false)
    (hDeg : 1 ≤ (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m).natDegree)
    (hIrred : PolyIrreducible (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m))
    (τ : AlgHom F.toFinAlgebra F.toFinAlgebra)
    (β : AlgElem (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt charZero_rational F)
      (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m) hNz hDeg hIrred)).toFinAlgebra)
    (hRoot : evalPolyAlg m β = 0) (c : AlgElem F.toFinAlgebra) :
    (towerMonogenicAut F m hNz hDeg hIrred τ β hRoot).toFun ((towerIncl F _).toFun c) =
      (towerIncl F _).toFun (τ.toFun c) := by
  let mF := mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m
  let E := monogenicFieldExt (charZero_finFieldExt charZero_rational F) mF hNz hDeg hIrred
  let φ : AlgHom F.toFinAlgebra (towerFieldExt F E).toFinAlgebra := (towerIncl F E).comp τ
  have h1 : ∀ t, (polyOfVec (fromTowerElem ((towerIncl F E).toFun c)).val).eval t =
      (DensePolynomial.constant c).eval t := fun t => by
    rw [DensePolynomial.eval_constant]
    have hF : fromTowerElem ((towerIncl F E).toFun c) = AlgElem.scalar c := fromTower_toTower _
    rw [hF]
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    calc sumFin (fun i : Fin mF.natDegree => (AlgElem.scalar (A := E.toFinAlgebra) c).val i * t ^ i.val)
        = sumFin (fun i : Fin mF.natDegree => if i = ⟨0, hDeg⟩ then c else 0) := by
          apply sumFin_congr; intro i
          change vecSmul c E.one i * t ^ i.val = _
          rw [vecSmul_apply]; dsimp only [E]; rw [monogenicFieldExt_one, unitVec_apply]
          by_cases hi : i = ⟨0, hDeg⟩
          · subst hi; rw [ite_eq_left rfl, mul_one]; change c * t ^ 0 = c; rw [pow_zero, mul_one]
          · rw [ite_eq_right hi, mul_zero, zero_mul, ite_eq_right hi]
      _ = c := sumFin_ite_eq ⟨0, hDeg⟩ _
  change evalPolyVia φ (polyOfVec (fromTowerElem ((towerIncl F E).toFun c)).val) β = φ.toFun c
  rw [evalPolyVia_eval_congr φ β h1]
  change evalRingCoeffs [φ.toFun c] β = φ.toFun c
  rw [evalRingCoeffs_cons, List.length_nil, pow_zero, mul_one]; exact add_zero _

private theorem towerMonogenicAut_gen {dF : Nat} (F : FinFieldExt Rational dF)
    (m : DensePolynomial Rational)
    (hNz : (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m).isZero = false)
    (hDeg : 1 ≤ (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m).natDegree)
    (hIrred : PolyIrreducible (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m))
    (τ : AlgHom F.toFinAlgebra F.toFinAlgebra)
    (β : AlgElem (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt charZero_rational F)
      (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m) hNz hDeg hIrred)).toFinAlgebra)
    (hRoot : evalPolyAlg m β = 0) :
    (towerMonogenicAut F m hNz hDeg hIrred τ β hRoot).toFun
      (toTowerElem (monogenicGen (charZero_finFieldExt charZero_rational F) _ hNz hDeg hIrred)) = β := by
  let mF := mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m
  let E := monogenicFieldExt (charZero_finFieldExt charZero_rational F) mF hNz hDeg hIrred
  let φ : AlgHom F.toFinAlgebra (towerFieldExt F E).toFinAlgebra := (towerIncl F E).comp τ
  have hMapRoot : evalPolyVia φ mF β = 0 := by
    have hMap : mF.coeffs.map φ.toFun =
        m.coeffs.map (AlgElem.scalar (A := (towerFieldExt F E).toFinAlgebra)) := by
      change (m.coeffs.map (AlgElem.scalar (A := F.toFinAlgebra))).map φ.toFun = _
      induction m.coeffs with
      | nil => rfl
      | cons c rest ih =>
          rw [List.map_cons, List.map_cons, List.map_cons, ih]
          congr 1; change (towerIncl F E).toFun (τ.toFun (AlgElem.scalar c)) = AlgElem.scalar c
          rw [τ.map_scalar, (towerIncl F E).map_scalar]
    change evalRingCoeffs (mF.coeffs.map φ.toFun) β = 0
    rw [hMap, evalRingCoeffs_map_scalar]; exact hRoot
  let αE := monogenicGen (charZero_finFieldExt charZero_rational F) mF hNz hDeg hIrred
  let Xpoly : DensePolynomial (AlgElem F.toFinAlgebra) := DensePolynomial.shift 1 (DensePolynomial.constant 1)
  have hCong : ∀ t, (polyOfVec αE.val).eval t = (Xpoly.divMod mF).remainder.eval t := by
    intro t
    have hDiffAtGen : evalPolyAlg (polyOfVec αE.val - (Xpoly.divMod mF).remainder) αE = 0 := by
      rw [evalPolyAlg_sub, monogenic_eq_evalPolyAlg]
      have hDM : evalPolyAlg Xpoly αE = evalPolyAlg (Xpoly.divMod mF).remainder αE := by
        have hEq : ∀ s, Xpoly.eval s =
            ((Xpoly.divMod mF).remainder + mF * (Xpoly.divMod mF).quotient).eval s := fun s => by
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
          exact (DensePolynomial.divMod_eval_equation Xpoly mF s).symm
        have hN := charZero_normalize_eq_of_eval_eq (charZero_finFieldExt charZero_rational F) hEq
        rw [← evalPolyAlg_normalize Xpoly αE, hN, evalPolyAlg_normalize, evalPolyAlg_add, evalPolyAlg_mul,
          evalPolyAlg_monogenicGen, zero_mul, add_zero]
      have hXAt : evalPolyAlg Xpoly αE = αE := by
        dsimp only [Xpoly]
        rw [evalPolyAlg_shift, evalPolyAlg_constant, AlgElem.scalar_one, one_mul, pow_one]
      rw [← hDM, hXAt]; ring1
    let diff := polyOfVec αE.val - (Xpoly.divMod mF).remainder
    have hDiffZ : diff.isZero = true := by
      cases hd : diff.isZero with
      | true => rfl
      | false =>
          exfalso
          have hMCount : mF.degreeCount = mF.natDegree + 1 :=
            (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
          have hPCount : (polyOfVec αE.val).degreeCount ≤ mF.natDegree :=
            Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length _) (Nat.le_of_eq OfFn.Basic.length_ofFn)
          have hRCount : (Xpoly.divMod mF).remainder.degreeCount ≤ mF.natDegree := by
            have hLt := DensePolynomial.divMod_remainder_degreeCount_lt Xpoly mF hNz
            rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
          have hSubLe : diff.degreeCount ≤ mF.natDegree := by
            have hEqD : diff.degreeCount =
                ((polyOfVec αE.val).normalize - (Xpoly.divMod mF).remainder).degreeCount := by
              have hNormEq := charZero_normalize_eq_of_eval_eq (charZero_finFieldExt charZero_rational F)
                (p := diff) (q := (polyOfVec αE.val).normalize - (Xpoly.divMod mF).remainder) (fun s => by
                  change (polyOfVec αE.val - (Xpoly.divMod mF).remainder).eval s = _
                  rw [DensePolynomial.eval_sub, DensePolynomial.eval_sub, DensePolynomial.eval_normalize])
              unfold DensePolynomial.degreeCount; rw [hNormEq]
            rw [hEqD]
            have h2 := DensePolynomial.degreeCount_sub_le_of_normalized
              (q := (Xpoly.divMod mF).remainder) (DensePolynomial.normalize_normalize (polyOfVec αE.val))
            have hP' : (polyOfVec αE.val).normalize.degreeCount = (polyOfVec αE.val).degreeCount := by
              unfold DensePolynomial.degreeCount; rw [DensePolynomial.normalize_normalize]
            rw [hP'] at h2
            have hMax : max (polyOfVec αE.val).degreeCount (Xpoly.divMod mF).remainder.degreeCount ≤ mF.natDegree := by
              unfold max
              change (if (polyOfVec αE.val).degreeCount ≤ (Xpoly.divMod mF).remainder.degreeCount
                then (Xpoly.divMod mF).remainder.degreeCount else (polyOfVec αE.val).degreeCount) ≤ mF.natDegree
              by_cases hLe : (polyOfVec αE.val).degreeCount ≤ (Xpoly.divMod mF).remainder.degreeCount
              · rw [ite_eq_left hLe]; exact hRCount
              · rw [ite_eq_right hLe]; exact hPCount
            exact Nat.le_trans h2 hMax
          let res := Purelib.Polynomial.Dense.GCD.extendedGCD diff mF
          have hGcdNz : res.gcd.isZero = false := res.nonzero (Or.inr hNz)
          have hQFacNz : res.qFactor.isZero = false := by
            cases hq : res.qFactor.isZero with
            | false => rfl
            | true =>
                exfalso
                have h0 : ∀ s, mF.eval s = 0 := fun s => by
                  rw [res.qIdentity s, DensePolynomial.eval_eq_zero_of_isZero hq s, mul_zero]
                have hZ := charZero_isZero_of_eval_zero (charZero_finFieldExt charZero_rational F) h0
                rw [hZ] at hNz; exact Bool.noConfusion hNz
          have hGcdDeg0 : res.gcd.natDegree = 0 := by
            rcases hIrred res.gcd res.qFactor hGcdNz hQFacNz res.qIdentity with hG0 | hQ0
            · exact hG0
            · exfalso
              have hMDeg : mF.natDegree = res.gcd.natDegree + res.qFactor.natDegree := by
                have hN := charZero_normalize_eq_of_eval_eq (charZero_finFieldExt charZero_rational F) (fun s =>
                  (res.qIdentity s).trans (DensePolynomial.eval_mul res.gcd res.qFactor s).symm)
                rw [← DensePolynomial.natDegree_normalize mF, hN, DensePolynomial.natDegree_normalize]
                exact charZero_natDegree_mul hGcdNz hQFacNz
              rw [hQ0, Nat.add_zero] at hMDeg
              have hLe := res.degreeLeLeft hd
              have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hd
              omega0
          have hGcdConst : res.gcd = DensePolynomial.constant res.gcd.leadingCoeff :=
            res.normalized.symm.trans
              (DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hGcdNz hGcdDeg0)
          have hIdAt : evalPolyAlg res.gcd αE = evalPolyAlg (res.left * diff + res.right * mF) αE := by
            have hN := charZero_normalize_eq_of_eval_eq (charZero_finFieldExt charZero_rational F)
              (p := res.gcd) (q := res.left * diff + res.right * mF) (fun s => by
                rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
                exact res.identity s)
            rw [← evalPolyAlg_normalize res.gcd αE, hN, evalPolyAlg_normalize]
          rw [hGcdConst, evalPolyAlg_constant, evalPolyAlg_add, evalPolyAlg_mul, evalPolyAlg_mul,
            hDiffAtGen, evalPolyAlg_monogenicGen, mul_zero, mul_zero, add_zero] at hIdAt
          have hLCNz : res.gcd.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hGcdNz
          have hOne0 : (1 : AlgElem E.toFinAlgebra) = 0 := by
            calc (1 : AlgElem E.toFinAlgebra) = AlgElem.scalar (res.gcd.leadingCoeff⁻¹ * res.gcd.leadingCoeff) := by
                  rw [mul_comm, ExplicitField.mul_inv_cancel _ hLCNz, AlgElem.scalar_one]
            _ = AlgElem.scalar res.gcd.leadingCoeff⁻¹ * AlgElem.scalar res.gcd.leadingCoeff := AlgElem.scalar_mul _ _
            _ = 0 := by rw [hIdAt, mul_zero]
          exact E.one_ne_zero (congrArg AlgElem.val hOne0)
    have h0 := DensePolynomial.eval_eq_zero_of_isZero hDiffZ t
    rw [DensePolynomial.eval_sub] at h0
    calc (polyOfVec αE.val).eval t = ((polyOfVec αE.val).eval t - (Xpoly.divMod mF).remainder.eval t) +
          (Xpoly.divMod mF).remainder.eval t := by ring1
    _ = (Xpoly.divMod mF).remainder.eval t := by rw [h0, zero_add]
  change evalPolyVia φ (polyOfVec (fromTowerElem (toTowerElem αE)).val) β = β
  rw [fromTower_toTower, evalPolyVia_eval_congr φ β hCong]
  have hSubVia : evalPolyVia φ (Xpoly.divMod mF).remainder β = evalPolyVia φ Xpoly β := by
    have hDivEq : ∀ t, ((Xpoly.divMod mF).remainder + mF * (Xpoly.divMod mF).quotient).eval t =
        Xpoly.eval t := fun t => by
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
      exact DensePolynomial.divMod_eval_equation Xpoly mF t
    have h2 := evalPolyVia_eval_congr φ β hDivEq
    rw [evalPolyVia_add, evalPolyVia_mul, hMapRoot, zero_mul, add_zero] at h2
    exact h2
  rw [hSubVia]
  have hXEq : ∀ t, Xpoly.eval t = (⟨[1, 0]⟩ : DensePolynomial (AlgElem F.toFinAlgebra)).eval t := fun t => by
    dsimp only [Xpoly]
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant]
    change 1 * t ^ 1 = DensePolynomial.evalCoeffs t [1, 0]
    rw [DensePolynomial.evalCoeffs_cons_expansion, DensePolynomial.evalCoeffs_cons_expansion]
    change 1 * t ^ 1 = 1 * t ^ 1 + (0 * t ^ 0 + 0); ring1
  rw [evalPolyVia_eval_congr φ β hXEq]
  change evalRingCoeffs [φ.toFun 1, φ.toFun 0] β = β
  rw [φ.map_one, φ.map_zero, evalRingCoeffs_cons, List.length_singleton, pow_one, one_mul,
    evalRingCoeffs_cons, List.length_nil, pow_zero, zero_mul]
  change β + (0 + 0) = β; ring1

/-- Two `AlgHom`s out of `towerFieldExt F (monogenicFieldExt m_F)` agree everywhere once they
agree on `towerIncl F _` and on the top generator `toTowerElem (monogenicGen ...)`. -/
private theorem towerMonogenic_ext {dF : Nat} (F : FinFieldExt Rational dF)
    (m : DensePolynomial Rational)
    (hNz : (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m).isZero = false)
    (hDeg : 1 ≤ (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m).natDegree)
    (hIrred : PolyIrreducible (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m))
    {dA : Nat} {A : FinAlgebra Rational dA}
    (f g : AlgHom (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt charZero_rational F)
      (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m) hNz hDeg hIrred)).toFinAlgebra A)
    (hIncl : ∀ c, f.toFun ((towerIncl F _).toFun c) = g.toFun ((towerIncl F _).toFun c))
    (hGen : f.toFun (toTowerElem (monogenicGen (charZero_finFieldExt charZero_rational F) _ hNz hDeg hIrred)) =
      g.toFun (toTowerElem (monogenicGen (charZero_finFieldExt charZero_rational F) _ hNz hDeg hIrred))) :
    ∀ x, f.toFun x = g.toFun x := by
  let mF := mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) m
  let E := monogenicFieldExt (charZero_finFieldExt charZero_rational F) mF hNz hDeg hIrred
  let αE := monogenicGen (charZero_finFieldExt charZero_rational F) mF hNz hDeg hIrred
  intro x
  have hx : x = sumFin (fun i : Fin mF.natDegree =>
      (towerIncl F E).toFun ((fromTowerElem x).val i) * (toTowerElem αE) ^ i.val) := by
    have hE := monogenic_eq_evalPolyAlg (charZero_finFieldExt charZero_rational F) mF hNz hDeg hIrred (fromTowerElem x)
    have hAsc : evalPolyAlg (polyOfVec (fromTowerElem x).val) αE =
        sumFin (fun i : Fin mF.natDegree => AlgElem.scalar ((fromTowerElem x).val i) * αE ^ i.val) := by
      unfold evalPolyAlg; rw [← evalRingCoeffs_map_scalar]
      exact evalRingCoeffs_polyOfAscCoeffs (AlgElem.scalar (A := E.toFinAlgebra))
        (fun i : Fin mF.natDegree => (fromTowerElem x).val i) αE
    rw [hAsc] at hE
    calc x = toTowerElem (fromTowerElem x) := (toTower_fromTower x).symm
    _ = toTowerElem (sumFin (fun i : Fin mF.natDegree =>
          AlgElem.scalar ((fromTowerElem x).val i) * αE ^ i.val)) := congrArg toTowerElem hE.symm
    _ = sumFin (fun i : Fin mF.natDegree =>
          (towerIncl F E).toFun ((fromTowerElem x).val i) * (toTowerElem αE) ^ i.val) := by
        rw [toTower_sumFin]
        apply sumFin_congr; intro i; rw [toTower_mul, toTower_scalar, toTower_pow]
  rw [hx, f.map_sumFin, g.map_sumFin]
  apply sumFin_congr; intro i
  rw [f.map_mul, g.map_mul, f.map_pow, g.map_pow, hIncl, hGen]

private theorem natCast_eq_intCast_rat (k : Nat) : ((k : Int) : Rational) = (k : Rational) := by
  induction k with
  | zero => exact IntCast.cast_zero
  | succ k ih =>
      have h1 : (((k + 1 : Nat) : Int) : Rational) = ((k : Int) : Rational) + ((1 : Int) : Rational) :=
        IntCast.add (k : Int) 1
      rw [h1, ih, Nat.cast_succ]
      change (k : Rational) + 1 = (k : Rational) + 1; rfl

private theorem nat_even_or_odd (m : Nat) : (∃ k : Nat, m = 2 * k) ∨ (∃ k : Nat, m = 2 * k + 1) := by
  induction m with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ m ih =>
      rcases ih with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
      · exact Or.inl ⟨k + 1, by omega0⟩

private theorem int_even_or_odd (z : Int) : (∃ k : Int, z = 2 * k) ∨ (∃ k : Int, z = 2 * k + 1) := by
  cases z with
  | ofNat m =>
      rcases nat_even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl ⟨(k : Int), by change ((2 * k : Nat) : Int) = 2 * (k : Int); omega0⟩
      · exact Or.inr ⟨(k : Int), by change ((2 * k + 1 : Nat) : Int) = 2 * (k : Int) + 1; omega0⟩
  | negSucc m =>
      rcases nat_even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inr ⟨-(k : Int) - 1, by omega0⟩
      · exact Or.inl ⟨-(k : Int) - 1, by omega0⟩

private theorem not_both_even_of_reduced (r : Rational)
    (hNum : ∃ a : Int, r.num = 2 * a) (hDen : ∃ b : Int, (r.den : Int) = 2 * b) : False := by
  obtain ⟨⟨u, v, hBez⟩⟩ := r.reduced
  rcases hNum with ⟨a, ha⟩
  rcases hDen with ⟨b, hb⟩
  have hAbs : ∃ a' : Int, (r.num.natAbs : Int) = 2 * a' := by
    cases hz : r.num with
    | ofNat m => rw [hz] at ha; exact ⟨a, ha⟩
    | negSucc m =>
        rw [hz] at ha
        exact ⟨-a, by change (m + 1 : Int) = 2 * (-a); omega0⟩
  rcases hAbs with ⟨a', ha'⟩
  have hBezEq : u * (r.num.natAbs : Int) + v * (r.den : Int) = 1 := hBez
  have h2 : 2 * (u * a' + v * b) = 1 := by
    calc 2 * (u * a' + v * b) = u * (2 * a') + v * (2 * b) := by ring1
    _ = u * (r.num.natAbs : Int) + v * (r.den : Int) := by rw [← ha', ← hb]
    _ = 1 := hBezEq
  omega0

/-- `2` is not a rational square (pure parity proof via `Rational.reduced`). -/
private theorem rat_sq_ne_two (r : Rational) : r * r ≠ 2 := by
  intro hSq
  have hMul := representative_mul_den r
  change r * (r.den : Rational) = (r.num : Rational) at hMul
  have hRat : ((r.num * r.num : Int) : Rational) = ((2 * ((r.den : Int) * (r.den : Int)) : Int) : Rational) := by
    rw [intCast_mul, intCast_mul, intCast_mul, natCast_eq_intCast_rat]
    calc (r.num : Rational) * (r.num : Rational)
        = (r * (r.den : Rational)) * (r * (r.den : Rational)) := by rw [hMul]
    _ = (r * r) * ((r.den : Rational) * (r.den : Rational)) := by ring1
    _ = (2 : Rational) * ((r.den : Rational) * (r.den : Rational)) := by rw [hSq]
  have hInt : r.num * r.num = 2 * ((r.den : Int) * (r.den : Int)) := intCast_injective_direct hRat
  have hSqEven : ∀ z w : Int, z * z = 2 * w → ∃ k : Int, z = 2 * k := fun z w hzw => by
    rcases int_even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, hk⟩
    · exfalso
      have h1 : 2 * (2 * k ^ 2 + 2 * k) + 1 = 2 * w := by
        calc 2 * (2 * k ^ 2 + 2 * k) + 1 = (2 * k + 1) * (2 * k + 1) := by ring1
        _ = z * z := by rw [← hk]
        _ = 2 * w := hzw
      omega0
  obtain ⟨a, ha⟩ := hSqEven r.num _ hInt
  have hDen2 : (r.den : Int) * (r.den : Int) = 2 * (a * a) := by
    have hEq2 : 2 * (2 * (a * a)) = 2 * ((r.den : Int) * (r.den : Int)) := by
      calc 2 * (2 * (a * a)) = (2 * a) * (2 * a) := by ring1
      _ = r.num * r.num := by rw [← ha]
      _ = 2 * ((r.den : Int) * (r.den : Int)) := hInt
    omega0
  obtain ⟨b, hb⟩ := hSqEven (r.den : Int) (a * a) hDen2
  exact not_both_even_of_reduced r ⟨a, ha⟩ ⟨b, hb⟩

/-! ## Section 1: Benchmark 1 — `Φ_5(X)` (`C_4`, height-2 rational quadratic tower) -/

/-- Benchmark 1: `cyclotomicRadicalTower 5` constructs an explicit purely rational radical tower
containing a primitive 5th root of unity `ζ_5` satisfying `evalPolyAlg (cyclotomic 5) ζ_5 = 0`. -/
theorem benchmark_cyclotomic_5 :
    let res := cyclotomicRadicalTower 5 prime_five
    evalPolyAlg (cyclotomic 5) res.2.2.2.2.val = 0 :=
  evalPolyAlg_cyclotomic_eq_zero_of_sumFin prime_five (cyclotomicRadicalTower 5 prime_five).2.2.2.2.property

/-- Compiling `cyclotomicRadicalTower 5` to a denominator-free `RadicalFormula 0 h` satisfies
universal branch soundness across every `RingEval V` (including `BallValue`). -/
theorem benchmark_cyclotomic_5_formula_sound {V : Type*} (R : RingEval V) :
    let res := cyclotomicRadicalTower 5 prime_five
    let Phi := PureRadicalTower.toRadicalFormula res.2.2.2.1 res.2.2.2.2.val
    ∀ u : Fin res.1 → V,
      Phi.tower.ValidIn R.toEvalStructure Fin.elim0 u →
      (∃ val : V, Phi.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
      (∀ val : V, Phi.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val →
        R.isZero (evalDensePolyRing R (cyclotomic 5) val)) :=
  PureRadicalTower.toRadicalFormula_universal_branch_soundness
    (cyclotomicRadicalTower 5 prime_five).2.2.2.1 (cyclotomic 5)
    (cyclotomicRadicalTower 5 prime_five).2.2.2.2.val benchmark_cyclotomic_5 R

/-! ## Section 2: Benchmark 2 — `Φ_7(X)` (`C_6`, recursive `ζ_3` + degree-3 rational tower) -/

/-- Benchmark 2: `cyclotomicRadicalTower 7` recursively adjoins `ζ_3` and descends `C_6 = C_2 × C_3`
purely rationally to produce `ζ_7` satisfying `evalPolyAlg (cyclotomic 7) ζ_7 = 0`. -/
theorem benchmark_cyclotomic_7 :
    let res := cyclotomicRadicalTower 7 prime_seven
    evalPolyAlg (cyclotomic 7) res.2.2.2.2.val = 0 :=
  evalPolyAlg_cyclotomic_eq_zero_of_sumFin prime_seven (cyclotomicRadicalTower 7 prime_seven).2.2.2.2.property

/-- Universal branch soundness of the compiled `RadicalFormula` for `Φ_7(X)` across every `RingEval V`. -/
theorem benchmark_cyclotomic_7_formula_sound {V : Type*} (R : RingEval V) :
    let res := cyclotomicRadicalTower 7 prime_seven
    let Phi := PureRadicalTower.toRadicalFormula res.2.2.2.1 res.2.2.2.2.val
    ∀ u : Fin res.1 → V,
      Phi.tower.ValidIn R.toEvalStructure Fin.elim0 u →
      (∃ val : V, Phi.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
      (∀ val : V, Phi.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val →
        R.isZero (evalDensePolyRing R (cyclotomic 7) val)) :=
  PureRadicalTower.toRadicalFormula_universal_branch_soundness
    (cyclotomicRadicalTower 7 prime_seven).2.2.2.1 (cyclotomic 7)
    (cyclotomicRadicalTower 7 prime_seven).2.2.2.2.val benchmark_cyclotomic_7 R

/-! ## Section 3: Benchmark 3 — `X^3 - 3X + 1` (*casus irreducibilis*, cyclic `C_3` over `ℚ`) -/

/-- The *casus irreducibilis* cyclic cubic `f_3(X) = X^3 - 3X + 1` over `ℚ`. -/
private def cubicCasusPoly : DensePolynomial Rational := ⟨[1, 0, -3, 1]⟩

private theorem cubicCasusPoly_eval (x : Rational) :
    cubicCasusPoly.eval x = x ^ 3 - 3 * x + 1 := by
  change ((((0 * x + 1) * x + 0) * x + (-3)) * x + 1) = x ^ 3 - 3 * x + 1
  ring1

private theorem cubicCasusPoly_evalAlg {d : Nat} {A : FinAlgebra Rational d} (x : AlgElem A) :
    evalPolyAlg cubicCasusPoly x = x ^ 3 - 3 * x + 1 := by
  change ((((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 0) * x + AlgElem.scalar (-3)) * x +
    AlgElem.scalar 1) = x ^ 3 - 3 * x + 1
  rw [AlgElem.scalar_one, AlgElem.scalar_zero, AlgElem.scalar_neg, algElem_scalar_three]
  ring1

private theorem cubicCasusPoly_no_rat_root (r : Rational) : cubicCasusPoly.eval r ≠ 0 := by
  rw [cubicCasusPoly_eval]
  intro hRoot
  have hMul := representative_mul_den r
  change r * (r.den : Rational) = (r.num : Rational) at hMul
  let n : Int := r.num
  let d : Int := r.den
  have hRat : ((n ^ 3 - 3 * n * d ^ 2 + d ^ 3 : Int) : Rational) = ((0 : Int) : Rational) := by
    rw [IntCast.add, IntCast.sub, IntCast.cast_zero, intCast_pow, intCast_pow,
      intCast_mul, intCast_mul, intCast_pow]
    have hdCast : (d : Rational) = (r.den : Rational) := natCast_eq_intCast_rat r.den
    rw [hdCast]
    calc (r.num : Rational) ^ 3 - 3 * (r.num : Rational) * (r.den : Rational) ^ 2 + (r.den : Rational) ^ 3
        = (r * (r.den : Rational)) ^ 3 - 3 * (r * (r.den : Rational)) * (r.den : Rational) ^ 2 +
            (r.den : Rational) ^ 3 := by rw [hMul]
    _ = (r ^ 3 - 3 * r + 1) * (r.den : Rational) ^ 3 := by ring1
    _ = 0 := by rw [hRoot, zero_mul]
  have hInt : n ^ 3 - 3 * n * d ^ 2 + d ^ 3 = 0 := intCast_injective_direct hRat
  rcases int_even_or_odd n with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases int_even_or_odd d with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact not_both_even_of_reduced r ⟨a, ha⟩ ⟨b, hb⟩
  · have hOdd : 2 * (4 * a ^ 3 - 3 * a * (2 * b + 1) ^ 2 + 4 * b ^ 3 + 6 * b ^ 2 + 3 * b) + 1 = 0 := by
      calc 2 * (4 * a ^ 3 - 3 * a * (2 * b + 1) ^ 2 + 4 * b ^ 3 + 6 * b ^ 2 + 3 * b) + 1
          = (2 * a) ^ 3 - 3 * (2 * a) * (2 * b + 1) ^ 2 + (2 * b + 1) ^ 3 := by ring1
      _ = n ^ 3 - 3 * n * d ^ 2 + d ^ 3 := by rw [← ha, ← hb]
      _ = 0 := hInt
    omega0
  · have hOdd : 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * b ^ 2 + 4 * b ^ 3) + 1 = 0 := by
      calc 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 6 * (2 * a + 1) * b ^ 2 + 4 * b ^ 3) + 1
          = (2 * a + 1) ^ 3 - 3 * (2 * a + 1) * (2 * b) ^ 2 + (2 * b) ^ 3 := by ring1
      _ = n ^ 3 - 3 * n * d ^ 2 + d ^ 3 := by rw [← ha, ← hb]
      _ = 0 := hInt
    omega0
  · have hOdd : 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 3 * (2 * a + 1) * (2 * b ^ 2 + 2 * b) -
        3 * a + 4 * b ^ 3 + 6 * b ^ 2 + 3 * b - 1) + 1 = 0 := by
      calc 2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 3 * (2 * a + 1) * (2 * b ^ 2 + 2 * b) -
            3 * a + 4 * b ^ 3 + 6 * b ^ 2 + 3 * b - 1) + 1
          = (2 * a + 1) ^ 3 - 3 * (2 * a + 1) * (2 * b + 1) ^ 2 + (2 * b + 1) ^ 3 := by ring1
      _ = n ^ 3 - 3 * n * d ^ 2 + d ^ 3 := by rw [← ha, ← hb]
      _ = 0 := hInt
    omega0

private theorem cubicCasusPoly_irred : PolyIrreducible cubicCasusPoly := by
  intro a b haNz hbNz hFac
  have hSumDeg : a.natDegree + b.natDegree = 3 := by
    have hNormEq := charZero_normalize_eq_of_eval_eq charZero_rational (fun x =>
      (hFac x).trans (DensePolynomial.eval_mul a b x).symm)
    have hFDeg : cubicCasusPoly.natDegree = 3 := by decide +kernel
    rw [← hFDeg, ← DensePolynomial.natDegree_normalize cubicCasusPoly, hNormEq,
      DensePolynomial.natDegree_normalize]
    exact (charZero_natDegree_mul haNz hbNz).symm
  have hDeg1NoFac : ∀ g : DensePolynomial Rational, g.isZero = false → g.natDegree = 1 →
      (∃ h : DensePolynomial Rational, ∀ x, cubicCasusPoly.eval x = g.eval x * h.eval x) → False := by
    intro g hgNz hgDeg ⟨h, hh⟩
    have hLen : g.normalize.coeffs.length = 2 := by
      have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hgNz
      rw [hgDeg] at hDC; exact hDC.symm
    cases hc : g.normalize.coeffs with
    | nil => rw [hc] at hLen; exact Nat.noConfusion hLen
    | cons c1 rest =>
        cases hr : rest with
        | nil => rw [hc, hr] at hLen; exact Nat.noConfusion (Nat.succ.inj hLen)
        | cons c0 tail =>
            cases ht : tail with
            | cons _ _ => rw [hc, hr, ht] at hLen; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hLen))
            | nil =>
                have hc1Nz : c1 ≠ 0 := by
                  have hLC := DensePolynomial.leadingCoeff_ne_zero hgNz
                  unfold DensePolynomial.leadingCoeff at hLC
                  rw [hc] at hLC; exact hLC
                let r0 : Rational := -c0 * c1⁻¹
                have hgR0 : g.eval r0 = 0 := by
                  rw [← DensePolynomial.eval_normalize]
                  change DensePolynomial.evalCoeffs r0 g.normalize.coeffs = 0
                  rw [hc, hr, ht]
                  change (0 * r0 + c1) * r0 + c0 = 0
                  dsimp only [r0]
                  calc (0 * (-c0 * c1⁻¹) + c1) * (-c0 * c1⁻¹) + c0
                      = -(c0 * (c1 * c1⁻¹)) + c0 := by ring1
                  _ = -(c0 * 1) + c0 := by rw [ExplicitField.mul_inv_cancel c1 hc1Nz]
                  _ = 0 := by ring1
                exact cubicCasusPoly_no_rat_root r0 (by rw [hh r0, hgR0, zero_mul])
  by_cases ha0 : a.natDegree = 0
  · exact Or.inl ha0
  · by_cases hb0 : b.natDegree = 0
    · exact Or.inr hb0
    · exfalso
      by_cases ha1 : a.natDegree = 1
      · exact hDeg1NoFac a haNz ha1 ⟨b, hFac⟩
      · have hb1 : b.natDegree = 1 := by omega0
        exact hDeg1NoFac b hbNz hb1 ⟨a, fun x => (hFac x).trans (mul_comm _ _)⟩

private def cubicCasusField : FinFieldExt Rational 3 :=
  monogenicFieldExt charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel) cubicCasusPoly_irred

private def cubicCasusGen : AlgElem cubicCasusField.toFinAlgebra :=
  monogenicGen charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel) cubicCasusPoly_irred

private theorem cubicCasusGen_root : evalPolyAlg cubicCasusPoly cubicCasusGen = 0 :=
  evalPolyAlg_monogenicGen charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel) cubicCasusPoly_irred

private theorem cubicCasusGen_eq : cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1 = 0 := by
  rw [← cubicCasusPoly_evalAlg]; exact cubicCasusGen_root

private def cubicRoot1 : AlgElem cubicCasusField.toFinAlgebra := cubicCasusGen
private def cubicRoot2 : AlgElem cubicCasusField.toFinAlgebra := cubicCasusGen ^ 2 - 2
private def cubicRoot3 : AlgElem cubicCasusField.toFinAlgebra := -(cubicCasusGen ^ 2) - cubicCasusGen + 2

private theorem cubicRoot2_is_root : evalPolyAlg cubicCasusPoly cubicRoot2 = 0 := by
  rw [cubicCasusPoly_evalAlg]; dsimp only [cubicRoot2]
  calc (cubicCasusGen ^ 2 - 2) ^ 3 - 3 * (cubicCasusGen ^ 2 - 2) + 1
      = (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) * (cubicCasusGen ^ 3 - 3 * cubicCasusGen - 1) := by ring1
  _ = 0 := by rw [cubicCasusGen_eq, zero_mul]

private theorem cubicRoot3_is_root : evalPolyAlg cubicCasusPoly cubicRoot3 = 0 := by
  rw [cubicCasusPoly_evalAlg]; dsimp only [cubicRoot3]
  calc (-(cubicCasusGen ^ 2) - cubicCasusGen + 2) ^ 3 - 3 * (-(cubicCasusGen ^ 2) - cubicCasusGen + 2) + 1
      = (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) *
          (-(cubicCasusGen ^ 3) - 3 * cubicCasusGen ^ 2 + 3) := by ring1
  _ = 0 := by rw [cubicCasusGen_eq, zero_mul]

private def cubicAut (k : Fin 3) : AlgHom cubicCasusField.toFinAlgebra cubicCasusField.toFinAlgebra :=
  match k.val with
  | 0 => AlgHom.id cubicCasusField.toFinAlgebra
  | 1 => monogenicHom charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel)
            cubicCasusPoly_irred cubicRoot2 cubicRoot2_is_root
  | _ => monogenicHom charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel)
            cubicCasusPoly_irred cubicRoot3 cubicRoot3_is_root

private def cubicAutoGroup : AutoGroup cubicCasusField where
  order := 3
  order_pos := by decide
  id := ⟨0, by decide⟩
  mul a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul_assoc a b c := Fin.ext (by dsimp only; have := a.isLt; have := b.isLt; have := c.isLt; omega0)
  id_mul a := Fin.ext (by dsimp only; have := a.isLt; omega0)
  mul_id a := Fin.ext (by dsimp only; have := a.isLt; omega0)
  inv_mul a := Fin.ext (by dsimp only; have := a.isLt; omega0)
  mul_inv a := Fin.ext (by dsimp only; have := a.isLt; omega0)
  aut := cubicAut
  laws := {
    aut_id := fun x => rfl
    aut_mul := fun (a b : Fin 3) x => by
      have hA1 : (cubicAut ⟨1, by decide⟩).toFun cubicCasusGen = cubicRoot2 :=
        monogenicHom_gen charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel)
          cubicCasusPoly_irred cubicRoot2 cubicRoot2_is_root
      have hA2 : (cubicAut ⟨2, by decide⟩).toFun cubicCasusGen = cubicRoot3 :=
        monogenicHom_gen charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel)
          cubicCasusPoly_irred cubicRoot3 cubicRoot3_is_root
      have hStep : ∀ u v : Fin 3,
          (cubicAut ⟨(u.val + v.val) % 3, Nat.mod_lt _ (by decide)⟩).toFun cubicCasusGen =
            (cubicAut u).toFun ((cubicAut v).toFun cubicCasusGen) := by
        intro u v
        rcases u with ⟨uv, huv⟩; rcases v with ⟨vv, hvv⟩
        match uv with
        | 0 =>
            match vv with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
            | _ + 3 => exact False.elim (by omega0)
        | 1 =>
            match vv with
            | 0 => rfl
            | 1 =>
                change (cubicAut ⟨2, by decide⟩).toFun cubicCasusGen =
                  (cubicAut ⟨1, by decide⟩).toFun ((cubicAut ⟨1, by decide⟩).toFun cubicCasusGen)
                rw [hA2, hA1]; unfold cubicRoot2 cubicRoot3
                rw [(cubicAut ⟨1, by decide⟩).map_sub, (cubicAut ⟨1, by decide⟩).map_pow,
                  ← algElem_scalar_two, (cubicAut ⟨1, by decide⟩).map_scalar, algElem_scalar_two, hA1]
                unfold cubicRoot2
                calc -(cubicCasusGen ^ 2) - cubicCasusGen + 2
                    = (cubicCasusGen ^ 2 - 2) ^ 2 - 2 -
                        (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) * cubicCasusGen := by ring1
                _ = (cubicCasusGen ^ 2 - 2) ^ 2 - 2 := by rw [cubicCasusGen_eq]; ring1
            | 2 =>
                have hIdx : (⟨(↑(⟨1, huv⟩ : Fin 3) + ↑(⟨2, hvv⟩ : Fin 3)) % 3,
                    Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext (by change (1 + 2) % 3 = 0; decide)
                rw [hIdx]
                change cubicCasusGen = (cubicAut ⟨1, by decide⟩).toFun ((cubicAut ⟨2, by decide⟩).toFun cubicCasusGen)
                rw [hA2]; unfold cubicRoot3
                rw [(cubicAut ⟨1, by decide⟩).map_add, (cubicAut ⟨1, by decide⟩).map_sub,
                  (cubicAut ⟨1, by decide⟩).map_neg, (cubicAut ⟨1, by decide⟩).map_pow,
                  ← algElem_scalar_two, (cubicAut ⟨1, by decide⟩).map_scalar, algElem_scalar_two, hA1]
                unfold cubicRoot2
                calc cubicCasusGen
                    = -((cubicCasusGen ^ 2 - 2) ^ 2) - (cubicCasusGen ^ 2 - 2) + 2 +
                        (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) * cubicCasusGen := by ring1
                _ = -((cubicCasusGen ^ 2 - 2) ^ 2) - (cubicCasusGen ^ 2 - 2) + 2 := by rw [cubicCasusGen_eq]; ring1
            | _ + 3 => exact False.elim (by omega0)
        | 2 =>
            match vv with
            | 0 => rfl
            | 1 =>
                have hIdx : (⟨(↑(⟨2, huv⟩ : Fin 3) + ↑(⟨1, hvv⟩ : Fin 3)) % 3,
                    Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext (by change (2 + 1) % 3 = 0; decide)
                rw [hIdx]
                change cubicCasusGen = (cubicAut ⟨2, by decide⟩).toFun ((cubicAut ⟨1, by decide⟩).toFun cubicCasusGen)
                rw [hA1]; unfold cubicRoot2
                rw [(cubicAut ⟨2, by decide⟩).map_sub, (cubicAut ⟨2, by decide⟩).map_pow,
                  ← algElem_scalar_two, (cubicAut ⟨2, by decide⟩).map_scalar, algElem_scalar_two, hA2]
                unfold cubicRoot3
                calc cubicCasusGen
                    = (-(cubicCasusGen ^ 2) - cubicCasusGen + 2) ^ 2 - 2 -
                        (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) * (cubicCasusGen + 2) := by ring1
                _ = (-(cubicCasusGen ^ 2) - cubicCasusGen + 2) ^ 2 - 2 := by rw [cubicCasusGen_eq]; ring1
            | 2 =>
                have hIdx : (⟨(↑(⟨2, huv⟩ : Fin 3) + ↑(⟨2, hvv⟩ : Fin 3)) % 3,
                    Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext (by change (2 + 2) % 3 = 1; decide)
                rw [hIdx]
                change (cubicAut ⟨1, by decide⟩).toFun cubicCasusGen =
                  (cubicAut ⟨2, by decide⟩).toFun ((cubicAut ⟨2, by decide⟩).toFun cubicCasusGen)
                rw [hA1, hA2]; unfold cubicRoot2 cubicRoot3
                rw [(cubicAut ⟨2, by decide⟩).map_add, (cubicAut ⟨2, by decide⟩).map_sub,
                  (cubicAut ⟨2, by decide⟩).map_neg, (cubicAut ⟨2, by decide⟩).map_pow,
                  ← algElem_scalar_two, (cubicAut ⟨2, by decide⟩).map_scalar, algElem_scalar_two, hA2]
                unfold cubicRoot3
                calc cubicCasusGen ^ 2 - 2
                    = -((-(cubicCasusGen ^ 2) - cubicCasusGen + 2) ^ 2) -
                        (-(cubicCasusGen ^ 2) - cubicCasusGen + 2) + 2 +
                        (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) * (cubicCasusGen + 2) := by ring1
                _ = -((-(cubicCasusGen ^ 2) - cubicCasusGen + 2) ^ 2) -
                      (-(cubicCasusGen ^ 2) - cubicCasusGen + 2) + 2 := by rw [cubicCasusGen_eq]; ring1
            | _ + 3 => exact False.elim (by omega0)
        | _ + 3 => exact False.elim (by omega0)
      exact monogenicHom_ext charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel)
        cubicCasusPoly_irred (cubicAut ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩)
        ((cubicAut a).comp (cubicAut b)) (hStep a b) x
    faithful := fun (a b : Fin 3) hEq => by
      have hGenEq := hEq cubicCasusGen
      have hA1 : (cubicAut ⟨1, by decide⟩).toFun cubicCasusGen = cubicRoot2 :=
        monogenicHom_gen charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel)
          cubicCasusPoly_irred cubicRoot2 cubicRoot2_is_root
      have hA2 : (cubicAut ⟨2, by decide⟩).toFun cubicCasusGen = cubicRoot3 :=
        monogenicHom_gen charZero_rational cubicCasusPoly (by decide +kernel) (by decide +kernel)
          cubicCasusPoly_irred cubicRoot3 cubicRoot3_is_root
      have hCZ := charZero_finFieldExt charZero_rational cubicCasusField
      have h3Nz : (3 : AlgElem cubicCasusField.toFinAlgebra) ≠ 0 := hCZ 3 (by decide)
      have h1Nz : (1 : AlgElem cubicCasusField.toFinAlgebra) ≠ 0 := by
        rw [← Nat.cast_one]; exact hCZ 1 (by decide)
      have hNe12 : cubicCasusGen ≠ cubicRoot2 := by
        intro h; apply h3Nz
        have hSub : cubicCasusGen ^ 2 - cubicCasusGen - 2 = 0 := by
          unfold cubicRoot2 at h; calc cubicCasusGen ^ 2 - cubicCasusGen - 2
              = (cubicCasusGen ^ 2 - 2) - cubicCasusGen := by ring1
          _ = cubicCasusGen - cubicCasusGen := by rw [← h]
          _ = 0 := by ring1
        calc (3 : AlgElem cubicCasusField.toFinAlgebra)
            = (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) -
                (cubicCasusGen + 1) * (cubicCasusGen ^ 2 - cubicCasusGen - 2) := by ring1
        _ = 0 := by rw [cubicCasusGen_eq, hSub]; ring1
      have hNe13 : cubicCasusGen ≠ cubicRoot3 := by
        intro h; apply h1Nz
        have hSub : cubicCasusGen ^ 2 + 2 * cubicCasusGen - 2 = 0 := by
          unfold cubicRoot3 at h; calc cubicCasusGen ^ 2 + 2 * cubicCasusGen - 2
              = cubicCasusGen - (-(cubicCasusGen ^ 2) - cubicCasusGen + 2) := by ring1
          _ = cubicCasusGen - cubicCasusGen := by rw [← h]
          _ = 0 := by ring1
        have h3x : 3 * (cubicCasusGen - 1) = 0 := by
          calc 3 * (cubicCasusGen - 1)
              = (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) -
                  (cubicCasusGen - 2) * (cubicCasusGen ^ 2 + 2 * cubicCasusGen - 2) := by ring1
          _ = 0 := by rw [cubicCasusGen_eq, hSub]; ring1
        have hx1 : cubicCasusGen = 1 := by
          have hSub1 : cubicCasusGen - 1 = 0 := by
            calc cubicCasusGen - 1 = (3 : AlgElem cubicCasusField.toFinAlgebra)⁻¹ * (3 * (cubicCasusGen - 1)) := by
                  rw [← mul_assoc, mul_comm _ (3 : AlgElem cubicCasusField.toFinAlgebra),
                    ExplicitField.mul_inv_cancel _ h3Nz, one_mul]
            _ = 0 := by rw [h3x, mul_zero]
          calc cubicCasusGen = (cubicCasusGen - 1) + 1 := by ring1
          _ = 1 := by rw [hSub1]; ring1
        have h0 := cubicCasusGen_eq; rw [hx1] at h0
        calc (1 : AlgElem cubicCasusField.toFinAlgebra) = -(1 ^ 3 - 3 * 1 + 1) := by ring1
        _ = -0 := by rw [h0]
        _ = 0 := by ring1
      have hNe23 : cubicRoot2 ≠ cubicRoot3 := by
        intro h; apply h1Nz
        have hSub : 2 * cubicCasusGen ^ 2 + cubicCasusGen - 4 = 0 := by
          unfold cubicRoot2 cubicRoot3 at h
          calc 2 * cubicCasusGen ^ 2 + cubicCasusGen - 4
              = (cubicCasusGen ^ 2 - 2) - (-(cubicCasusGen ^ 2) - cubicCasusGen + 2) := by ring1
          _ = (cubicCasusGen ^ 2 - 2) - (cubicCasusGen ^ 2 - 2) := by rw [← h]
          _ = 0 := by ring1
        have h3x : 3 * cubicCasusGen = 0 := by
          calc 3 * cubicCasusGen
              = (2 * cubicCasusGen - 1) * (2 * cubicCasusGen ^ 2 + cubicCasusGen - 4) -
                  4 * (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) := by ring1
          _ = 0 := by rw [cubicCasusGen_eq, hSub]; ring1
        have hx0 : cubicCasusGen = 0 := by
          calc cubicCasusGen = (3 : AlgElem cubicCasusField.toFinAlgebra)⁻¹ * (3 * cubicCasusGen) := by
                rw [← mul_assoc, mul_comm _ (3 : AlgElem cubicCasusField.toFinAlgebra),
                  ExplicitField.mul_inv_cancel _ h3Nz, one_mul]
          _ = 0 := by rw [h3x, mul_zero]
        have h0 := cubicCasusGen_eq; rw [hx0] at h0
        calc (1 : AlgElem cubicCasusField.toFinAlgebra) = 0 ^ 3 - 3 * 0 + 1 := by ring1
        _ = 0 := h0
      rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
      match av with
      | 0 =>
          match bv with
          | 0 => rfl
          | 1 => rw [hA1] at hGenEq; exact False.elim (hNe12 hGenEq)
          | 2 => rw [hA2] at hGenEq; exact False.elim (hNe13 hGenEq)
          | _ + 3 => exact False.elim (by omega0)
      | 1 =>
          match bv with
          | 0 => rw [hA1] at hGenEq; exact False.elim (hNe12 hGenEq.symm)
          | 1 => rfl
          | 2 => rw [hA1, hA2] at hGenEq; exact False.elim (hNe23 hGenEq)
          | _ + 3 => exact False.elim (by omega0)
      | 2 =>
          match bv with
          | 0 => rw [hA2] at hGenEq; exact False.elim (hNe13 hGenEq.symm)
          | 1 => rw [hA1, hA2] at hGenEq; exact False.elim (hNe23 hGenEq.symm)
          | 2 => rfl
          | _ + 3 => exact False.elim (by omega0)
      | _ + 3 => exact False.elim (by omega0)
  }

private theorem cubicAutoGroup_isGalois : cubicAutoGroup.IsGalois :=
  AutoGroup.isGalois_of_order_eq charZero_rational cubicAutoGroup rfl

private theorem cubicAutoGroup_solvable : Action.Trivial (derivedAt cubicAutoGroup.regularAction 1) :=
  FinGroup.abelian_derivedAt_one_trivial cubicAutoGroup.toFinGroup (fun a b => Fin.ext (by
    change (a.val + b.val) % 3 = (b.val + a.val) % 3; omega0))

/-- Benchmark 3 (*casus irreducibilis*): `X^3 - 3X + 1` splits completely (preserving root
distinctness) inside the 100%-rational pure radical tower produced by
`solvable_galois_radical_tower` (with zero complex numbers!). -/
theorem benchmark_casus_irreducibilis_splits :
    let roots : Fin 3 → AlgElem cubicCasusField.toFinAlgebra := fun i =>
      match i.val with | 0 => cubicRoot1 | 1 => cubicRoot2 | _ => cubicRoot3
    let res := solvable_galois_radical_tower charZero_rational cubicCasusField cubicAutoGroup
      cubicAutoGroup_isGalois cubicAutoGroup_solvable
    let A := res.2.2.1
    let ι := res.2.2.2.2
    (∀ x : AlgElem A, evalPolyAlg cubicCasusPoly x =
      AlgElem.scalar 1 * prodFin (fun i => x - ι.toFun (roots i))) ∧
    (∀ i : Fin 3, evalPolyAlg cubicCasusPoly (ι.toFun (roots i)) = 0) ∧
    (∀ i j : Fin 3, ι.toFun (roots i) = ι.toFun (roots j) → roots i = roots j) := by
  let roots : Fin 3 → AlgElem cubicCasusField.toFinAlgebra := fun i =>
    match i.val with | 0 => cubicRoot1 | 1 => cubicRoot2 | _ => cubicRoot3
  have hSplit : ∀ x : AlgElem cubicCasusField.toFinAlgebra,
      evalPolyAlg cubicCasusPoly x = AlgElem.scalar 1 * prodFin (fun i => x - roots i) := by
    intro x
    rw [cubicCasusPoly_evalAlg, AlgElem.scalar_one]
    change x ^ 3 - 3 * x + 1 =
      1 * ((x - cubicRoot1) * ((x - cubicRoot2) * ((x - cubicRoot3) * 1)))
    dsimp only [cubicRoot1, cubicRoot2, cubicRoot3]
    calc x ^ 3 - 3 * x + 1
        = 1 * ((x - cubicCasusGen) * ((x - (cubicCasusGen ^ 2 - 2)) *
            ((x - (-(cubicCasusGen ^ 2) - cubicCasusGen + 2)) * 1))) +
          (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) *
            ((cubicCasusGen + 1) * x - (cubicCasusGen ^ 2 + cubicCasusGen - 1)) := by ring1
    _ = 1 * ((x - cubicCasusGen) * ((x - (cubicCasusGen ^ 2 - 2)) *
          ((x - (-(cubicCasusGen ^ 2) - cubicCasusGen + 2)) * 1))) := by rw [cubicCasusGen_eq]; ring1
  exact solvable_galois_splits_in_radical_tower charZero_rational cubicCasusField cubicAutoGroup
    cubicAutoGroup_isGalois cubicAutoGroup_solvable cubicCasusPoly 1 roots hSplit

/-- Compiled denominator-free `RadicalFormula` for `X^3 - 3X + 1` with universal branch soundness. -/
theorem benchmark_casus_irreducibilis_formula_sound {V : Type u} (R : RingEval V) :
    let res := solvable_galois_to_radicalFormula.{u} cubicCasusField cubicAutoGroup
      cubicAutoGroup_isGalois cubicAutoGroup_solvable cubicCasusPoly cubicCasusGen cubicCasusGen_root
    ∀ u : Fin res.1 → V,
      res.2.1.tower.ValidIn R.toEvalStructure Fin.elim0 u →
      (∃ val : V, res.2.1.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
      (∀ val : V, res.2.1.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val →
        R.isZero (evalDensePolyRing R cubicCasusPoly val)) :=
  fun u hValid =>
    (solvable_galois_to_radicalFormula.{u} cubicCasusField cubicAutoGroup
      cubicAutoGroup_isGalois cubicAutoGroup_solvable cubicCasusPoly cubicCasusGen cubicCasusGen_root).2.2 R u hValid

/-- Simultaneous splitting compilation for *casus irreducibilis* (`X^3 - 3X + 1`): ONE shared
denominator-free `RadicalTower` produces all 3 roots and completely factors `X^3 - 3X + 1` at
every `x : V` on every valid branch in every `RingEval V`. -/
theorem benchmark_casus_irreducibilis_splitting_formulas {V : Type u} (R : RingEval V) :
    let roots : Fin 3 → AlgElem cubicCasusField.toFinAlgebra := fun i =>
      match i.val with | 0 => cubicRoot1 | 1 => cubicRoot2 | _ => cubicRoot3
    let hSplit : ∀ x : AlgElem cubicCasusField.toFinAlgebra,
        evalPolyAlg cubicCasusPoly x = AlgElem.scalar 1 * prodFin (fun i => x - roots i) := by
      intro x
      rw [cubicCasusPoly_evalAlg, AlgElem.scalar_one]
      change x ^ 3 - 3 * x + 1 =
        1 * ((x - cubicRoot1) * ((x - cubicRoot2) * ((x - cubicRoot3) * 1)))
      dsimp only [cubicRoot1, cubicRoot2, cubicRoot3]
      calc x ^ 3 - 3 * x + 1
          = 1 * ((x - cubicCasusGen) * ((x - (cubicCasusGen ^ 2 - 2)) *
              ((x - (-(cubicCasusGen ^ 2) - cubicCasusGen + 2)) * 1))) +
            (cubicCasusGen ^ 3 - 3 * cubicCasusGen + 1) *
              ((cubicCasusGen + 1) * x - (cubicCasusGen ^ 2 + cubicCasusGen - 1)) := by ring1
      _ = 1 * ((x - cubicCasusGen) * ((x - (cubicCasusGen ^ 2 - 2)) *
            ((x - (-(cubicCasusGen ^ 2) - cubicCasusGen + 2)) * 1))) := by rw [cubicCasusGen_eq]; ring1
    let res := solvable_galois_to_splitting_radicalFormulas.{u} cubicCasusField cubicAutoGroup
      cubicAutoGroup_isGalois cubicAutoGroup_solvable cubicCasusPoly 1 roots hSplit
    ∀ u : Fin res.1 → V,
      res.2.1.1.ValidIn R.toEvalStructure Fin.elim0 u →
      (∀ i : Fin 3, ∃ val : V, (res.2.1.2 i).EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
      (∀ vals : Fin 3 → V,
        (∀ i : Fin 3, (res.2.1.2 i).EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) (vals i)) →
        (∀ x : V, R.eqv (evalDensePolyRing R cubicCasusPoly x)
          (R.mul (R.ofGaussian (ratToGaussian 1)) (prodFinRing R fun i => R.sub x (vals i)))) ∧
        (∀ i : Fin 3, R.isZero (evalDensePolyRing R cubicCasusPoly (vals i)))) :=
  fun u hValid => (solvable_galois_to_splitting_radicalFormulas.{u} cubicCasusField cubicAutoGroup
    cubicAutoGroup_isGalois cubicAutoGroup_solvable cubicCasusPoly 1 _ _).2.2 R u hValid

/-- Full Galois order biconditional check (`AutoGroup.isGalois_iff_order_eq`) on `cubicAutoGroup`. -/
example : cubicAutoGroup.order = cubicCasusPoly.natDegree :=
  (AutoGroup.isGalois_iff_order_eq charZero_rational cubicAutoGroup).mp cubicAutoGroup_isGalois

/-! ## Section 4: Galois-norm irreducibility lift and Benchmark 4 — `X^4 - 2` (`D_4`, order 8) -/

private theorem prodFin_ite_eq {S : Type*} [CommRing S] :
    {n : Nat} → (k : Fin n) → (f : Fin n → S) →
      prodFin (fun i : Fin n => if i = k then f i else 1) = f k
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, f => by
      cases k using Fin.cases with
      | zero =>
          change (if (0 : Fin (n + 1)) = 0 then f 0 else 1) *
            prodFin (fun i : Fin n => if i.succ = 0 then f i.succ else 1) = f 0
          rw [ite_eq_left rfl]
          have hRest : prodFin (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else 1) = 1 := by
            calc _ = prodFin (fun _ : Fin n => (1 : S)) :=
                    prodFin_congr fun i => ite_eq_right (Fin.succ_ne_zero i)
              _ = 1 := prodFin_one n
          rw [hRest, mul_one]
      | succ k' =>
          change (if (0 : Fin (n + 1)) = k'.succ then f 0 else 1) *
            prodFin (fun i : Fin n => if i.succ = k'.succ then f i.succ else 1) = f k'.succ
          rw [ite_eq_right (fun h => Fin.succ_ne_zero k' h.symm), one_mul]
          have hRest : prodFin (fun i : Fin n => if i.succ = k'.succ then f i.succ else 1) =
              prodFin (fun i : Fin n => if i = k' then f i.succ else 1) := by
            apply prodFin_congr; intro i
            by_cases hi : i = k'
            · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right (fun h => hi (Fin.succ_inj.mp h)), ite_eq_right hi]
          rw [hRest]
          exact prodFin_ite_eq k' (fun i => f i.succ)

private theorem prodFin_swap {S : Type*} [CommRing S] :
    {m n : Nat} → (f : Fin m → Fin n → S) →
      prodFin (fun i => prodFin (fun j => f i j)) = prodFin (fun j => prodFin (fun i => f i j))
  | 0, n, _ => by
      change (1 : S) = prodFin (fun _ : Fin n => (1 : S))
      exact (prodFin_one n).symm
  | m + 1, n, f => by
      change prodFin (fun j => f 0 j) * prodFin (fun i : Fin m => prodFin (fun j => f i.succ j)) =
        prodFin (fun j => f 0 j * prodFin (fun i : Fin m => f i.succ j))
      rw [prodFin_swap (fun i j => f i.succ j), prodFin_mul]

private theorem prodFin_bijection {S : Type*} [CommRing S] {n : Nat}
    (e : Bijection n n) (f : Fin n → S) :
    prodFin (fun i => f (e.forward i)) = prodFin f := by
  calc prodFin (fun i => f (e.forward i))
      = prodFin (fun i => prodFin (fun j => if j = e.forward i then f j else 1)) :=
        prodFin_congr fun i => (prodFin_ite_eq (e.forward i) f).symm
  _ = prodFin (fun j => prodFin (fun i => if j = e.forward i then f j else 1)) := prodFin_swap _
  _ = prodFin (fun j => prodFin (fun i => if i = e.backward j then f j else 1)) := by
        apply prodFin_congr; intro j; apply prodFin_congr; intro i
        by_cases h : i = e.backward j
        · subst h; rw [e.forward_backward, ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', e.backward_forward]))]
  _ = prodFin f := prodFin_congr fun j => prodFin_ite_eq (e.backward j) (fun _ => f j)

private def polyPow {K : Type} [ExplicitField K] [DecidableEq K] (p : DensePolynomial K) :
    Nat → DensePolynomial K
  | 0 => DensePolynomial.constant 1
  | k + 1 => p * polyPow p k

private theorem eval_polyPow {K : Type} [ExplicitField K] [DecidableEq K]
    (p : DensePolynomial K) (k : Nat) (x : K) :
    (polyPow p k).eval x = (p.eval x) ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact DensePolynomial.eval_constant 1 x
  | succ k ih =>
      change (p * polyPow p k).eval x = (p.eval x) ^ (k + 1)
      rw [DensePolynomial.eval_mul, ih, pow_succ, mul_comm]

private theorem irred_dvd_mul_rat {f : DensePolynomial Rational}
    (hfNz : f.isZero = false) (hfIrred : PolyIrreducible f)
    {u v q : DensePolynomial Rational}
    (hDvd : ∀ x : Rational, u.eval x * v.eval x = f.eval x * q.eval x) :
    (∃ r : DensePolynomial Rational, ∀ x, u.eval x = f.eval x * r.eval x) ∨
      (∃ r : DensePolynomial Rational, ∀ x, v.eval x = f.eval x * r.eval x) := by
  let res := Purelib.Polynomial.Dense.GCD.extendedGCD f u
  have hGcdNz : res.gcd.isZero = false := res.nonzero (Or.inl hfNz)
  have hPFNz : res.pFactor.isZero = false := by
    cases h : res.pFactor.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 : ∀ x, f.eval x = 0 := fun x => by
          rw [res.pIdentity x, DensePolynomial.eval_eq_zero_of_isZero h x, mul_zero]
        have hZ := charZero_isZero_of_eval_zero charZero_rational h0
        rw [hZ] at hfNz; exact Bool.noConfusion hfNz
  rcases hfIrred res.gcd res.pFactor hGcdNz hPFNz res.pIdentity with hG0 | hP0
  · right
    have hGConst : res.gcd = DensePolynomial.constant res.gcd.leadingCoeff :=
      res.normalized.symm.trans
        (DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hGcdNz hG0)
    have hLCNz : res.gcd.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hGcdNz
    let cInv := res.gcd.leadingCoeff⁻¹
    have hBez : ∀ x, (DensePolynomial.scale cInv res.left).eval x * f.eval x +
        (DensePolynomial.scale cInv res.right).eval x * u.eval x = 1 := fun x => by
      rw [DensePolynomial.eval_scale, DensePolynomial.eval_scale]
      have hId := res.identity x
      rw [hGConst, DensePolynomial.eval_constant] at hId
      calc cInv * res.left.eval x * f.eval x + cInv * res.right.eval x * u.eval x
          = cInv * (res.left.eval x * f.eval x + res.right.eval x * u.eval x) := by ring1
      _ = cInv * res.gcd.leadingCoeff := by rw [← hId]
      _ = 1 := by rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hLCNz
    exact charZero_dvd_right_of_coprime hBez hDvd
  · left
    have hPConst : res.pFactor.normalize = DensePolynomial.constant res.pFactor.leadingCoeff :=
      DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hPFNz hP0
    have hLCNz : res.pFactor.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hPFNz
    refine ⟨DensePolynomial.scale res.pFactor.leadingCoeff⁻¹ res.qFactor, fun x => ?_⟩
    rw [DensePolynomial.eval_scale, res.pIdentity x, res.qIdentity x]
    have hPE : res.pFactor.eval x = res.pFactor.leadingCoeff := by
      rw [← DensePolynomial.eval_normalize, hPConst, DensePolynomial.eval_constant]
    rw [hPE]
    calc res.gcd.eval x * res.qFactor.eval x
        = res.gcd.eval x * (res.pFactor.leadingCoeff * res.pFactor.leadingCoeff⁻¹) * res.qFactor.eval x := by
          rw [ExplicitField.mul_inv_cancel _ hLCNz, mul_one]
    _ = res.gcd.eval x * res.pFactor.leadingCoeff * (res.pFactor.leadingCoeff⁻¹ * res.qFactor.eval x) := by ring1

private theorem irred_dvd_of_dvd_polyPow {f : DensePolynomial Rational}
    (hfNz : f.isZero = false) (hfIrred : PolyIrreducible f) :
    ∀ {k : Nat} {P q : DensePolynomial Rational},
      P.isZero = false → 1 ≤ P.natDegree →
      (∀ x, (polyPow f k).eval x = P.eval x * q.eval x) →
      ∃ r : DensePolynomial Rational, ∀ x, P.eval x = f.eval x * r.eval x := by
  intro k
  induction k with
  | zero =>
      intro P q hPNz hPDeg hEq
      exfalso
      have hQNz : q.isZero = false := by
        cases hq : q.isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 := hEq 0
            rw [eval_polyPow, pow_zero, DensePolynomial.eval_eq_zero_of_isZero hq 0, mul_zero] at h0
            exact one_ne_zero_of_charZero charZero_rational h0
      have hNorm := charZero_normalize_eq_of_eval_eq charZero_rational (fun x =>
        (hEq x).trans (DensePolynomial.eval_mul P q x).symm)
      have hDeg0 : (polyPow f 0).natDegree = 0 := by
        change (DensePolynomial.constant (1 : Rational)).natDegree = 0; decide +kernel
      have hSum := charZero_natDegree_mul hPNz hQNz
      rw [← DensePolynomial.natDegree_normalize (polyPow f 0), hNorm, DensePolynomial.natDegree_normalize,
        hSum] at hDeg0
      omega0
  | succ k ih =>
      intro P q hPNz hPDeg hEq
      have hMul : ∀ x, P.eval x * q.eval x = f.eval x * (polyPow f k).eval x := fun x => by
        rw [← hEq x, eval_polyPow, eval_polyPow, pow_succ, mul_comm]
      rcases irred_dvd_mul_rat hfNz hfIrred hMul with hFP | ⟨q', hq'⟩
      · exact hFP
      · have hEq' : ∀ x, (polyPow f k).eval x = P.eval x * q'.eval x := by
          have hDiff0 : ∀ x, (f * (polyPow f k - P * q')).eval x = 0 := fun x => by
            rw [DensePolynomial.eval_mul, DensePolynomial.eval_sub, DensePolynomial.eval_mul]
            have h1 := hMul x
            rw [hq' x] at h1
            calc f.eval x * ((polyPow f k).eval x - P.eval x * q'.eval x)
                = f.eval x * (polyPow f k).eval x - P.eval x * (f.eval x * q'.eval x) := by ring1
            _ = 0 := by rw [← h1]; ring1
          have hZProd := charZero_isZero_of_eval_zero charZero_rational hDiff0
          have hSubZ : (polyPow f k - P * q').isZero = true := by
            cases hs : (polyPow f k - P * q').isZero with
            | true => rfl
            | false =>
                exfalso
                have hNz := charZero_poly_mul_eq_zero charZero_rational hfNz hs
                rw [hZProd] at hNz; exact Bool.noConfusion hNz
          intro x
          have h0 := DensePolynomial.eval_eq_zero_of_isZero hSubZ x
          rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul] at h0
          calc (polyPow f k).eval x
              = ((polyPow f k).eval x - P.eval x * q'.eval x) + P.eval x * q'.eval x := by ring1
          _ = P.eval x * q'.eval x := by rw [h0, zero_add]
        exact ih hPNz hPDeg hEq'

private theorem irred_pow_dvd_deg_dvd {f : DensePolynomial Rational}
    (hfNz : f.isZero = false) (hfDeg : 1 ≤ f.natDegree) (hfIrred : PolyIrreducible f) :
    ∀ (bound : Nat) (P : DensePolynomial Rational),
      P.natDegree ≤ bound → P.isZero = false →
      (∃ (k : Nat) (q : DensePolynomial Rational), ∀ x, (polyPow f k).eval x = P.eval x * q.eval x) →
      ∃ m : Nat, P.natDegree = m * f.natDegree := by
  intro bound
  induction bound with
  | zero =>
      intro P hLe _ _
      exact ⟨0, by omega0⟩
  | succ bound ih =>
      intro P hLe hPNz ⟨k, q, hEq⟩
      cases hP0 : P.natDegree with
      | zero => exact ⟨0, by omega0⟩
      | succ d' =>
          have hPDegPos : 1 ≤ P.natDegree := by omega0
          obtain ⟨r, hr⟩ := irred_dvd_of_dvd_polyPow hfNz hfIrred hPNz hPDegPos hEq
          have hrNz : r.isZero = false := by
            cases h : r.isZero with
            | false => rfl
            | true =>
                exfalso
                have h0 : ∀ x, P.eval x = 0 := fun x => by
                  rw [hr x, DensePolynomial.eval_eq_zero_of_isZero h x, mul_zero]
                have hZ := charZero_isZero_of_eval_zero charZero_rational h0
                rw [hZ] at hPNz; exact Bool.noConfusion hPNz
          have hDegSum : P.natDegree = f.natDegree + r.natDegree := by
            have hNorm := charZero_normalize_eq_of_eval_eq charZero_rational (fun x =>
              (hr x).trans (DensePolynomial.eval_mul f r x).symm)
            rw [← DensePolynomial.natDegree_normalize P, hNorm, DensePolynomial.natDegree_normalize]
            exact charZero_natDegree_mul hfNz hrNz
          cases k with
          | zero =>
              exfalso
              have hQNz : q.isZero = false := by
                cases hq : q.isZero with
                | false => rfl
                | true =>
                    exfalso
                    have h0 := hEq 0
                    rw [eval_polyPow, pow_zero, DensePolynomial.eval_eq_zero_of_isZero hq 0, mul_zero] at h0
                    exact one_ne_zero_of_charZero charZero_rational h0
              have hNorm := charZero_normalize_eq_of_eval_eq charZero_rational (fun x =>
                (hEq x).trans (DensePolynomial.eval_mul P q x).symm)
              have hDeg0 : (polyPow f 0).natDegree = 0 := by
                change (DensePolynomial.constant (1 : Rational)).natDegree = 0; decide +kernel
              have hSum := charZero_natDegree_mul hPNz hQNz
              rw [← DensePolynomial.natDegree_normalize (polyPow f 0), hNorm,
                DensePolynomial.natDegree_normalize, hSum] at hDeg0
              omega0
          | succ k' =>
              have hEqR : ∀ x, (polyPow f k').eval x = r.eval x * q.eval x := by
                have hDiff0 : ∀ x, (f * (polyPow f k' - r * q)).eval x = 0 := fun x => by
                  rw [DensePolynomial.eval_mul, DensePolynomial.eval_sub, DensePolynomial.eval_mul]
                  have h1 := hEq x
                  rw [hr x, eval_polyPow, pow_succ, mul_comm] at h1
                  rw [eval_polyPow]
                  calc f.eval x * ((f.eval x) ^ k' - r.eval x * q.eval x)
                      = f.eval x * (f.eval x) ^ k' - f.eval x * r.eval x * q.eval x := by ring1
                  _ = 0 := by rw [h1]; ring1
                have hZProd := charZero_isZero_of_eval_zero charZero_rational hDiff0
                have hSubZ : (polyPow f k' - r * q).isZero = true := by
                  cases hs : (polyPow f k' - r * q).isZero with
                  | true => rfl
                  | false =>
                      exfalso
                      have hNz := charZero_poly_mul_eq_zero charZero_rational hfNz hs
                      rw [hZProd] at hNz; exact Bool.noConfusion hNz
                intro x
                have h0 := DensePolynomial.eval_eq_zero_of_isZero hSubZ x
                rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul] at h0
                calc (polyPow f k').eval x
                    = ((polyPow f k').eval x - r.eval x * q.eval x) + r.eval x * q.eval x := by ring1
                _ = r.eval x * q.eval x := by rw [h0, zero_add]
              obtain ⟨m, hm⟩ := ih r (by omega0) hrNz ⟨k', q, hEqR⟩
              refine ⟨m + 1, ?_⟩
              rw [← hP0, hDegSum, hm]; ring1

private def prodFinPoly {K : Type} [ExplicitField K] [DecidableEq K] :
    {n : Nat} → (Fin n → DensePolynomial K) → DensePolynomial K
  | 0, _ => DensePolynomial.constant 1
  | _ + 1, ps => ps 0 * prodFinPoly (fun i => ps i.succ)

private theorem eval_prodFinPoly {K : Type} [ExplicitField K] [DecidableEq K] :
    {n : Nat} → (ps : Fin n → DensePolynomial K) → (x : K) →
      (prodFinPoly ps).eval x = prodFin (fun i => (ps i).eval x)
  | 0, _, x => DensePolynomial.eval_constant 1 x
  | _ + 1, ps, x => by
      change (ps 0 * prodFinPoly (fun i => ps i.succ)).eval x =
        (ps 0).eval x * prodFin (fun i => (ps i.succ).eval x)
      rw [DensePolynomial.eval_mul, eval_prodFinPoly]

private theorem eval_mapDensePoly_hom {dF : Nat} {F : FinFieldExt Rational dF}
    (φ : AlgHom F.toFinAlgebra F.toFinAlgebra) (p : DensePolynomial (AlgElem F.toFinAlgebra))
    (x : AlgElem F.toFinAlgebra) :
    (mapDensePoly φ.toFun p).eval (φ.toFun x) = φ.toFun (p.eval x) := by
  have hGo : ∀ (cs : List (AlgElem F.toFinAlgebra)) (acc : AlgElem F.toFinAlgebra),
      (cs.map φ.toFun).foldl (fun a c => a * φ.toFun x + c) (φ.toFun acc) =
        φ.toFun (cs.foldl (fun a c => a * x + c) acc) := by
    intro cs
    induction cs with
    | nil => intro acc; rfl
    | cons c rest ih =>
        intro acc
        change (rest.map φ.toFun).foldl (fun a c => a * φ.toFun x + c) (φ.toFun acc * φ.toFun x + φ.toFun c) =
          φ.toFun (rest.foldl (fun a c => a * x + c) (acc * x + c))
        rw [← φ.map_mul, ← φ.map_add]
        exact ih (acc * x + c)
  change (p.coeffs.map φ.toFun).foldl (fun a c => a * φ.toFun x + c) 0 =
    φ.toFun (p.coeffs.foldl (fun a c => a * x + c) 0)
  conv_lhs => rw [← φ.map_zero]
  exact hGo p.coeffs 0

private theorem eval_mapDensePoly_scalar {dF : Nat} {F : FinFieldExt Rational dF}
    (p : DensePolynomial Rational) (x : Rational) :
    (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) p).eval (AlgElem.scalar x) =
      AlgElem.scalar (p.eval x) := by
  have hGo : ∀ (cs : List Rational) (acc : Rational),
      (cs.map (AlgElem.scalar (A := F.toFinAlgebra))).foldl
          (fun a c => a * AlgElem.scalar x + c) (AlgElem.scalar acc) =
        AlgElem.scalar (cs.foldl (fun a c => a * x + c) acc) := by
    intro cs
    induction cs with
    | nil => intro acc; rfl
    | cons c rest ih =>
        intro acc
        change (rest.map (AlgElem.scalar (A := F.toFinAlgebra))).foldl
            (fun a c => a * AlgElem.scalar x + c)
            (AlgElem.scalar acc * AlgElem.scalar x + AlgElem.scalar c) =
          AlgElem.scalar (rest.foldl (fun a c => a * x + c) (acc * x + c))
        rw [← AlgElem.scalar_mul, ← AlgElem.scalar_add]
        exact ih (acc * x + c)
  change (p.coeffs.map (AlgElem.scalar (A := F.toFinAlgebra))).foldl
      (fun a c => a * AlgElem.scalar x + c) 0 =
    AlgElem.scalar (p.coeffs.foldl (fun a c => a * x + c) 0)
  conv_lhs => rw [← AlgElem.scalar_zero]
  exact hGo p.coeffs 0

private theorem mapDensePoly_aut_isZero {dF : Nat} {F : FinFieldExt Rational dF}
    (G : AutoGroup F) (g : Fin G.order) (p : DensePolynomial (AlgElem F.toFinAlgebra))
    (hp : p.isZero = false) : (mapDensePoly (G.aut g).toFun p).isZero = false := by
  cases h : (mapDensePoly (G.aut g).toFun p).isZero with
  | false => rfl
  | true =>
      exfalso
      have h0 : ∀ x : AlgElem F.toFinAlgebra, p.eval x = 0 := fun x => by
        have hEv := DensePolynomial.eval_eq_zero_of_isZero h ((G.aut g).toFun x)
        rw [eval_mapDensePoly_hom] at hEv
        have hInv := congrArg (G.aut (G.inv g)).toFun hEv
        rw [← G.aut_mul, G.inv_mul, G.aut_id, (G.aut (G.inv g)).map_zero] at hInv
        exact hInv
      have hZ := charZero_isZero_of_eval_zero (charZero_finFieldExt charZero_rational F) h0
      rw [hZ] at hp; exact Bool.noConfusion hp

private theorem mapDensePoly_aut_natDegree {dF : Nat} {F : FinFieldExt Rational dF}
    (G : AutoGroup F) (g : Fin G.order) (p : DensePolynomial (AlgElem F.toFinAlgebra)) :
    (mapDensePoly (G.aut g).toFun p).natDegree = p.natDegree := by
  have hDrop : ∀ cs : List (AlgElem F.toFinAlgebra),
      (cs.map (G.aut g).toFun).dropWhile (fun c => decide (c = 0)) =
        (cs.dropWhile (fun c => decide (c = 0))).map (G.aut g).toFun := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
        by_cases hc : c = 0
        · subst hc
          have h1 : ((0 : AlgElem F.toFinAlgebra) :: rest).dropWhile (fun x => decide (x = 0)) =
              rest.dropWhile (fun x => decide (x = 0)) := by
            change (match decide ((0 : AlgElem F.toFinAlgebra) = 0) with | true => _ | false => _) = _
            rw [decide_eq_true rfl]
          have h2 : (((G.aut g).toFun 0) :: rest.map (G.aut g).toFun).dropWhile (fun x => decide (x = 0)) =
              (rest.map (G.aut g).toFun).dropWhile (fun x => decide (x = 0)) := by
            rw [(G.aut g).map_zero]
            change (match decide ((0 : AlgElem F.toFinAlgebra) = 0) with | true => _ | false => _) = _
            rw [decide_eq_true rfl]
          rw [List.map_cons, h1, h2, ih]
        · have hgc : (G.aut g).toFun c ≠ 0 := fun h0 => hc (by
            have h1 := congrArg (G.aut (G.inv g)).toFun h0
            rw [← G.aut_mul, G.inv_mul, G.aut_id, (G.aut (G.inv g)).map_zero] at h1
            exact h1)
          have h1 : (c :: rest).dropWhile (fun x => decide (x = 0)) = c :: rest := by
            change (match decide (c = 0) with | true => _ | false => _) = _
            rw [decide_eq_false hc]
          have h2 : (((G.aut g).toFun c) :: rest.map (G.aut g).toFun).dropWhile (fun x => decide (x = 0)) =
              ((G.aut g).toFun c) :: rest.map (G.aut g).toFun := by
            change (match decide ((G.aut g).toFun c = 0) with | true => _ | false => _) = _
            rw [decide_eq_false hgc]
          rw [List.map_cons, h1, h2, List.map_cons]
  have hLenMap : ∀ (f : AlgElem F.toFinAlgebra → AlgElem F.toFinAlgebra) (xs : List (AlgElem F.toFinAlgebra)),
      (xs.map f).length = xs.length := by
    intro f xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
  change ((p.coeffs.map (G.aut g).toFun).dropWhile (fun c => decide (c = 0))).length - 1 =
    (p.coeffs.dropWhile (fun c => decide (c = 0))).length - 1
  rw [hDrop, hLenMap]

/-- Galois-norm irreducibility descent: if `f ∈ ℚ[X]` is irreducible and factors as `f_F = a * b`
over a Galois extension `(F, G)` whose identity element has unit `0`-th coordinate (`F.one j0 = 1`),
then `Pa = descend(N_{F/ℚ}(a))` satisfies `Pa.natDegree = G.order * a.natDegree`, `Pa ∣ f ^ G.order`,
`G.order * a.natDegree = m * f.natDegree`, and `AlgElem.scalar (Pa.eval q) = ∏_g (g a)(q)`. -/
private theorem galois_norm_descent {dF : Nat} (F : FinFieldExt Rational dF) (j0 : Fin dF)
    (hj0 : F.one j0 = 1) (G : AutoGroup F) (hGal : G.IsGalois)
    {f : DensePolynomial Rational} (hfNz : f.isZero = false) (hfDeg : 1 ≤ f.natDegree)
    (hfIrred : PolyIrreducible f)
    {a b : DensePolynomial (AlgElem F.toFinAlgebra)}
    (haNz : a.isZero = false)
    (hFac : ∀ x : AlgElem F.toFinAlgebra,
      (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) f).eval x = a.eval x * b.eval x) :
    ∃ (Pa Pb : DensePolynomial Rational) (m : Nat),
      Pa.isZero = false ∧
      Pa.natDegree = G.order * a.natDegree ∧
      G.order * a.natDegree = m * f.natDegree ∧
      (∀ q : Rational, (polyPow f G.order).eval q = Pa.eval q * Pb.eval q) ∧
      (∀ q : Rational, AlgElem.scalar (A := F.toFinAlgebra) (Pa.eval q) =
        prodFin (fun g : Fin G.order => (mapDensePoly (G.aut g).toFun a).eval (AlgElem.scalar q))) := by
  let normA : DensePolynomial (AlgElem F.toFinAlgebra) :=
    prodFinPoly (fun g : Fin G.order => mapDensePoly (G.aut g).toFun a)
  let normB : DensePolynomial (AlgElem F.toFinAlgebra) :=
    prodFinPoly (fun g : Fin G.order => mapDensePoly (G.aut g).toFun b)
  let Pa : DensePolynomial Rational := ⟨normA.normalize.coeffs.map (fun c => c.val j0)⟩
  let Pb : DensePolynomial Rational := ⟨normB.normalize.coeffs.map (fun c => c.val j0)⟩
  have hDescend : ∀ (p : DensePolynomial (AlgElem F.toFinAlgebra)),
      (∀ (h : Fin G.order) (x : AlgElem F.toFinAlgebra),
        (mapDensePoly (G.aut h).toFun p).eval x = p.eval x) →
      mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra))
        ⟨p.normalize.coeffs.map (fun c => c.val j0)⟩ = p.normalize := by
    intro p hInv
    have hNormInv : ∀ h : Fin G.order,
        mapDensePoly (G.aut h).toFun p.normalize = p.normalize := fun h => by
      have hDrop : ∀ cs : List (AlgElem F.toFinAlgebra),
          (cs.map (G.aut h).toFun).dropWhile (fun c => decide (c = 0)) =
            (cs.dropWhile (fun c => decide (c = 0))).map (G.aut h).toFun := by
        intro cs
        induction cs with
        | nil => rfl
        | cons c rest ih =>
            by_cases hc : c = 0
            · subst hc
              have h1 : ((0 : AlgElem F.toFinAlgebra) :: rest).dropWhile (fun x => decide (x = 0)) =
                  rest.dropWhile (fun x => decide (x = 0)) := by
                change (match decide ((0 : AlgElem F.toFinAlgebra) = 0) with | true => _ | false => _) = _
                rw [decide_eq_true rfl]
              have h2 : (((G.aut h).toFun 0) :: rest.map (G.aut h).toFun).dropWhile (fun x => decide (x = 0)) =
                  (rest.map (G.aut h).toFun).dropWhile (fun x => decide (x = 0)) := by
                rw [(G.aut h).map_zero]
                change (match decide ((0 : AlgElem F.toFinAlgebra) = 0) with | true => _ | false => _) = _
                rw [decide_eq_true rfl]
              rw [List.map_cons, h1, h2, ih]
            · have hgc : (G.aut h).toFun c ≠ 0 := fun h0 => hc (by
                have h1 := congrArg (G.aut (G.inv h)).toFun h0
                rw [← G.aut_mul, G.inv_mul, G.aut_id, (G.aut (G.inv h)).map_zero] at h1
                exact h1)
              have h1 : (c :: rest).dropWhile (fun x => decide (x = 0)) = c :: rest := by
                change (match decide (c = 0) with | true => _ | false => _) = _
                rw [decide_eq_false hc]
              have h2 : (((G.aut h).toFun c) :: rest.map (G.aut h).toFun).dropWhile (fun x => decide (x = 0)) =
                  ((G.aut h).toFun c) :: rest.map (G.aut h).toFun := by
                change (match decide ((G.aut h).toFun c = 0) with | true => _ | false => _) = _
                rw [decide_eq_false hgc]
              rw [List.map_cons, h1, h2, List.map_cons]
      have hNormEq : (mapDensePoly (G.aut h).toFun p).normalize = p.normalize :=
        charZero_normalize_eq_of_eval_eq (charZero_finFieldExt charZero_rational F) (hInv h)
      have hComm : (mapDensePoly (G.aut h).toFun p).normalize =
          mapDensePoly (G.aut h).toFun p.normalize := by
        cases p with
        | mk cs =>
            change (⟨(cs.map (G.aut h).toFun).dropWhile (fun c => decide (c = 0))⟩ :
                DensePolynomial _) =
              ⟨(cs.dropWhile (fun c => decide (c = 0))).map (G.aut h).toFun⟩
            rw [hDrop]
      rw [← hComm, hNormEq]
    have hCoeffInv : ∀ (cs : List (AlgElem F.toFinAlgebra)),
        (∀ h : Fin G.order, cs.map (G.aut h).toFun = cs) →
        (cs.map (fun c => c.val j0)).map (AlgElem.scalar (A := F.toFinAlgebra)) = cs := by
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
          have hcFixed : ∀ h : Fin G.order, (G.aut h).toFun c = c := fun h => by
            have h1 := hcs h
            rw [List.map_cons] at h1
            exact List.cons.inj h1 |>.1
          have hRestFixed : ∀ h : Fin G.order, rest.map (G.aut h).toFun = rest := fun h => by
            have h1 := hcs h
            rw [List.map_cons] at h1
            exact List.cons.inj h1 |>.2
          obtain ⟨q, hq⟩ := hGal c hcFixed
          have hcEq : AlgElem.scalar (A := F.toFinAlgebra) (c.val j0) = c := by
            have hqVal : c.val j0 = q := by
              rw [hq]; change vecSmul q F.one j0 = q; rw [vecSmul_apply, hj0, mul_one]
            rw [hqVal, ← hq]
          rw [List.map_cons, List.map_cons, hcEq, ih hRestFixed]
    change (⟨(p.normalize.coeffs.map (fun c => c.val j0)).map
        (AlgElem.scalar (A := F.toFinAlgebra))⟩ : DensePolynomial _) = p.normalize
    have hEq := hCoeffInv p.normalize.coeffs (fun h => congrArg DensePolynomial.coeffs (hNormInv h))
    cases hp : p.normalize with
    | mk cs => rw [hp] at hEq; exact congrArg DensePolynomial.mk hEq
  have hNormInv : ∀ (u : DensePolynomial (AlgElem F.toFinAlgebra)) (h : Fin G.order)
      (x : AlgElem F.toFinAlgebra),
      (mapDensePoly (G.aut h).toFun
        (prodFinPoly (fun g : Fin G.order => mapDensePoly (G.aut g).toFun u))).eval x =
        (prodFinPoly (fun g : Fin G.order => mapDensePoly (G.aut g).toFun u)).eval x := by
    intro u h x
    have hxEq : x = (G.aut h).toFun ((G.aut (G.inv h)).toFun x) := by
      rw [← G.aut_mul, G.mul_inv, G.aut_id]
    conv_lhs => rw [hxEq]
    rw [eval_mapDensePoly_hom, eval_prodFinPoly]
    have hProdHom : ∀ {n : Nat} (fs : Fin n → AlgElem F.toFinAlgebra),
        (G.aut h).toFun (prodFin fs) = prodFin (fun i => (G.aut h).toFun (fs i)) := by
      intro n fs
      induction n with
      | zero => exact (G.aut h).map_one
      | succ n ih =>
          change (G.aut h).toFun (fs 0 * prodFin (fun i => fs i.succ)) =
            (G.aut h).toFun (fs 0) * prodFin (fun i => (G.aut h).toFun (fs i.succ))
          rw [(G.aut h).map_mul, ih]
    rw [hProdHom, eval_prodFinPoly]
    have hStep : ∀ g : Fin G.order,
        (G.aut h).toFun ((mapDensePoly (G.aut g).toFun u).eval ((G.aut (G.inv h)).toFun x)) =
          (mapDensePoly (G.aut (G.mul h g)).toFun u).eval x := fun g => by
      have hComp : (mapDensePoly (G.aut h).toFun (mapDensePoly (G.aut g).toFun u)) =
          mapDensePoly (G.aut (G.mul h g)).toFun u := by
        cases u with
        | mk cs =>
            apply congrArg DensePolynomial.mk
            change (cs.map (G.aut g).toFun).map (G.aut h).toFun = cs.map (G.aut (G.mul h g)).toFun
            induction cs with
            | nil => rfl
            | cons c rest ih =>
                rw [List.map_cons, List.map_cons, List.map_cons, ih, G.aut_mul]
      rw [← eval_mapDensePoly_hom, ← hxEq, hComp]
    calc prodFin (fun g => (G.aut h).toFun ((mapDensePoly (G.aut g).toFun u).eval ((G.aut (G.inv h)).toFun x)))
        = prodFin (fun g => (mapDensePoly (G.aut (G.mul h g)).toFun u).eval x) := prodFin_congr hStep
    _ = prodFin (fun g => (mapDensePoly (G.aut g).toFun u).eval x) :=
          prodFin_bijection (G.leftMul h) (fun g => (mapDensePoly (G.aut g).toFun u).eval x)
  have hMapPa : mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) Pa = normA.normalize :=
    hDescend normA (hNormInv a)
  have hMapPb : mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) Pb = normB.normalize :=
    hDescend normB (hNormInv b)
  have hProdDeg : ∀ {n : Nat} (ps : Fin n → DensePolynomial (AlgElem F.toFinAlgebra)),
      (∀ i, (ps i).isZero = false) → (∀ i, (ps i).natDegree = a.natDegree) →
      (prodFinPoly ps).isZero = false ∧ (prodFinPoly ps).natDegree = n * a.natDegree := by
    intro n
    induction n with
    | zero =>
        intro ps _ _
        refine ⟨?_, ?_⟩
        · exact DensePolynomial.isZero_false_of_eval_ne (x := (0 : AlgElem F.toFinAlgebra)) (by
            unfold prodFinPoly
            rw [DensePolynomial.eval_constant]
            exact one_ne_zero_of_charZero (charZero_finFieldExt charZero_rational F))
        · unfold prodFinPoly
          have h1Nz : (1 : AlgElem F.toFinAlgebra) ≠ 0 :=
            one_ne_zero_of_charZero (charZero_finFieldExt charZero_rational F)
          have hN : (DensePolynomial.constant (1 : AlgElem F.toFinAlgebra)).normalize.coeffs = [1] := by
            change ([1] : List (AlgElem F.toFinAlgebra)).dropWhile (fun c => decide (c = 0)) = [1]
            change (match decide ((1 : AlgElem F.toFinAlgebra) = 0) with | true => _ | false => _) = [1]
            rw [decide_eq_false h1Nz]
          unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hN, Nat.zero_mul]; rfl
    | succ n ih =>
        intro ps hNz hDeg
        have hTail := ih (fun i => ps i.succ) (fun i => hNz i.succ) (fun i => hDeg i.succ)
        refine ⟨charZero_poly_mul_eq_zero (charZero_finFieldExt charZero_rational F) (hNz 0) hTail.1, ?_⟩
        change (ps 0 * prodFinPoly (fun i => ps i.succ)).natDegree = (n + 1) * a.natDegree
        rw [charZero_natDegree_mul (hNz 0) hTail.1, hDeg 0, hTail.2]
        ring1
  have hNormAProp := hProdDeg (fun g : Fin G.order => mapDensePoly (G.aut g).toFun a)
    (fun g => mapDensePoly_aut_isZero G g a haNz) (fun g => mapDensePoly_aut_natDegree G g a)
  have hPaEval : ∀ q : Rational, AlgElem.scalar (A := F.toFinAlgebra) (Pa.eval q) =
      prodFin (fun g : Fin G.order => (mapDensePoly (G.aut g).toFun a).eval (AlgElem.scalar q)) := fun q => by
    rw [← eval_mapDensePoly_scalar, hMapPa, DensePolynomial.eval_normalize, eval_prodFinPoly]
  have hPbEval : ∀ q : Rational, AlgElem.scalar (A := F.toFinAlgebra) (Pb.eval q) =
      prodFin (fun g : Fin G.order => (mapDensePoly (G.aut g).toFun b).eval (AlgElem.scalar q)) := fun q => by
    rw [← eval_mapDensePoly_scalar, hMapPb, DensePolynomial.eval_normalize, eval_prodFinPoly]
  have hPowEq : ∀ q : Rational, (polyPow f G.order).eval q = Pa.eval q * Pb.eval q := fun q => by
    apply F.scalar_injective
    rw [AlgElem.scalar_mul, hPaEval q, hPbEval q, ← prodFin_mul, eval_polyPow]
    have hEach : ∀ g : Fin G.order,
        (mapDensePoly (G.aut g).toFun a).eval (AlgElem.scalar q) *
          (mapDensePoly (G.aut g).toFun b).eval (AlgElem.scalar q) =
        AlgElem.scalar (A := F.toFinAlgebra) (f.eval q) := fun g => by
      have hSc : (AlgElem.scalar (A := F.toFinAlgebra) q) = (G.aut g).toFun (AlgElem.scalar q) :=
        ((G.aut g).map_scalar q).symm
      conv_lhs => rw [hSc]
      rw [eval_mapDensePoly_hom, eval_mapDensePoly_hom, ← (G.aut g).map_mul, ← hFac,
        eval_mapDensePoly_scalar, (G.aut g).map_scalar]
    rw [prodFin_congr hEach, prodFin_const]
    clear hEach hPaEval hPbEval hMapPa hMapPb hNormInv hDescend
    induction G.order with
    | zero => rw [pow_zero, pow_zero]; exact AlgElem.scalar_one
    | succ k ih => rw [pow_succ, pow_succ, AlgElem.scalar_mul, ih]
  have hPaNz : Pa.isZero = false := by
    cases h : Pa.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 : ∀ q : Rational, (polyPow f G.order).eval q = 0 := fun q => by
          rw [hPowEq q, DensePolynomial.eval_eq_zero_of_isZero h q, zero_mul]
        have hZ := charZero_isZero_of_eval_zero charZero_rational h0
        have hNzPow : ∀ k : Nat, (polyPow f k).isZero = false := by
          intro k; induction k with
          | zero =>
              exact DensePolynomial.isZero_false_of_eval_ne (x := 0) (by
                unfold polyPow
                rw [DensePolynomial.eval_constant]; exact one_ne_zero_of_charZero charZero_rational)
          | succ k ih => exact charZero_poly_mul_eq_zero charZero_rational hfNz ih
        have hNzG := hNzPow G.order
        rw [hZ] at hNzG
        exact Bool.noConfusion hNzG
  have hPaDeg : Pa.natDegree = G.order * a.natDegree := by
    have hMapDeg : ∀ p : DensePolynomial Rational,
        (mapDensePoly (AlgElem.scalar (A := F.toFinAlgebra)) p).natDegree = p.natDegree := by
      intro p
      have hDrop : ∀ cs : List Rational,
          (cs.map (AlgElem.scalar (A := F.toFinAlgebra))).dropWhile (fun c => decide (c = 0)) =
            (cs.dropWhile (fun c => decide (c = 0))).map (AlgElem.scalar (A := F.toFinAlgebra)) := by
        intro cs
        induction cs with
        | nil => rfl
        | cons c rest ih =>
            by_cases hc : c = 0
            · subst hc
              have h1 : ((0 : Rational) :: rest).dropWhile (fun x => decide (x = 0)) =
                  rest.dropWhile (fun x => decide (x = 0)) := by
                change (match decide ((0 : Rational) = 0) with
                  | true => rest.dropWhile (fun x => decide (x = 0))
                  | false => (0 : Rational) :: rest) = _
                rw [decide_eq_true rfl]
              have h2 : ((AlgElem.scalar (A := F.toFinAlgebra) 0) ::
                  rest.map (AlgElem.scalar (A := F.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
                  (rest.map (AlgElem.scalar (A := F.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) := by
                rw [AlgElem.scalar_zero]
                change (match decide ((0 : AlgElem F.toFinAlgebra) = 0) with | true => _ | false => _) = _
                rw [decide_eq_true rfl]
              rw [List.map_cons, h1, h2, ih]
            · have hsc : AlgElem.scalar (A := F.toFinAlgebra) c ≠ 0 := fun h0 => hc (by
                rw [← AlgElem.scalar_zero] at h0; exact F.scalar_injective h0)
              have h1 : (c :: rest).dropWhile (fun x => decide (x = 0)) = c :: rest := by
                change (match decide (c = 0) with | true => _ | false => _) = _
                rw [decide_eq_false hc]
              have h2 : ((AlgElem.scalar (A := F.toFinAlgebra) c) ::
                  rest.map (AlgElem.scalar (A := F.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
                  (AlgElem.scalar (A := F.toFinAlgebra) c) ::
                    rest.map (AlgElem.scalar (A := F.toFinAlgebra)) := by
                change (match decide (AlgElem.scalar (A := F.toFinAlgebra) c = 0) with
                  | true => _ | false => _) = _
                rw [decide_eq_false hsc]
              rw [List.map_cons, h1, h2, List.map_cons]
      have hLenMap : ∀ (xs : List Rational), (xs.map (AlgElem.scalar (A := F.toFinAlgebra))).length = xs.length := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
      change ((p.coeffs.map (AlgElem.scalar (A := F.toFinAlgebra))).dropWhile
          (fun c => decide (c = 0))).length - 1 =
        (p.coeffs.dropWhile (fun c => decide (c = 0))).length - 1
      rw [hDrop, hLenMap]
    rw [← hMapDeg Pa, hMapPa, DensePolynomial.natDegree_normalize, hNormAProp.2]
  obtain ⟨m, hm⟩ := irred_pow_dvd_deg_dvd hfNz hfDeg hfIrred Pa.natDegree Pa (Nat.le_refl _)
    hPaNz ⟨G.order, Pb, hPowEq⟩
  exact ⟨Pa, Pb, m, hPaNz, hPaDeg, hPaDeg ▸ hm, hPowEq, hPaEval⟩

/-! ### Benchmark 4 — `X^4 - 2` (`D_4`, order 8, derived length 2) -/

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat m => exact Int.natCast_nonneg (m * m)
  | negSucc m =>
      have h : Int.negSucc m * Int.negSucc m = ((m + 1) * (m + 1) : Nat) := by
        change (-(m + 1 : Int)) * (-(m + 1 : Int)) = ((m + 1 : Int) * (m + 1 : Int)); ring1
      rw [h]; exact Int.natCast_nonneg _

private theorem int_sq_pos_of_ne_zero {z : Int} (hz : z ≠ 0) : 0 < z * z := by
  cases z with
  | ofNat m =>
      cases m with
      | zero => exact False.elim (hz rfl)
      | succ m =>
          have h : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring1
          change 0 < (((m + 1) * (m + 1) : Nat) : Int); omega0
  | negSucc m =>
      have h : Int.negSucc m * Int.negSucc m = ((m + 1) * (m + 1) : Nat) := by
        change (-(m + 1 : Int)) * (-(m + 1 : Int)) = ((m + 1 : Int) * (m + 1 : Int)); ring1
      rw [h]
      have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring1
      omega0

private theorem rat_sq_nonneg_of_sum_zero {a b : Rational} (h : a * a + b * b = 0) :
    a = 0 ∧ b = 0 := by
  have hMa := representative_mul_den a
  have hMb := representative_mul_den b
  change a * (a.den : Rational) = (a.num : Rational) at hMa
  change b * (b.den : Rational) = (b.num : Rational) at hMb
  let A : Int := a.num * (b.den : Int)
  let B : Int := b.num * (a.den : Int)
  have hRat : ((A * A + B * B : Int) : Rational) = ((0 : Int) : Rational) := by
    rw [IntCast.add, IntCast.cast_zero,
      intCast_mul, intCast_mul, intCast_mul, intCast_mul,
      natCast_eq_intCast_rat, natCast_eq_intCast_rat]
    calc ((a.num : Rational) * (b.den : Rational)) * ((a.num : Rational) * (b.den : Rational)) +
          ((b.num : Rational) * (a.den : Rational)) * ((b.num : Rational) * (a.den : Rational))
        = ((a * (a.den : Rational)) * (b.den : Rational)) *
            ((a * (a.den : Rational)) * (b.den : Rational)) +
          ((b * (b.den : Rational)) * (a.den : Rational)) *
            ((b * (b.den : Rational)) * (a.den : Rational)) := by rw [hMa, hMb]
    _ = (a * a + b * b) * ((a.den : Rational) * (b.den : Rational)) ^ 2 := by ring1
    _ = 0 := by rw [h, zero_mul]
  have hInt : A * A + B * B = 0 := intCast_injective_direct hRat
  have hA0 : A = 0 := by
    by_cases hA : A = 0
    · exact hA
    · exfalso; have := int_sq_pos_of_ne_zero hA; have := int_sq_nonneg B; omega0
  have hB0 : B = 0 := by
    by_cases hB : B = 0
    · exact hB
    · exfalso; have := int_sq_pos_of_ne_zero hB; have := int_sq_nonneg A; omega0
  have hDenANz : (a.den : Rational) ≠ 0 := by
    have := a.den_pos; exact charZero_rational a.den (by omega0)
  have hDenBNz : (b.den : Rational) ≠ 0 := by
    have := b.den_pos; exact charZero_rational b.den (by omega0)
  have ha0 : a = 0 := by
    have hNum : (a.num : Rational) * (b.den : Rational) = 0 := by
      have h1 : ((A : Int) : Rational) = 0 := by rw [hA0]; exact IntCast.cast_zero
      rw [intCast_mul, natCast_eq_intCast_rat] at h1; exact h1
    calc a = a * ((a.den : Rational) * (a.den : Rational)⁻¹) *
            ((b.den : Rational) * (b.den : Rational)⁻¹) := by
          rw [ExplicitField.mul_inv_cancel _ hDenANz, ExplicitField.mul_inv_cancel _ hDenBNz, mul_one, mul_one]
    _ = ((a * (a.den : Rational)) * (b.den : Rational)) *
          ((a.den : Rational)⁻¹ * (b.den : Rational)⁻¹) := by ring1
    _ = 0 := by rw [hMa, hNum, zero_mul]
  have hb0 : b = 0 := by
    have hNum : (b.num : Rational) * (a.den : Rational) = 0 := by
      have h1 : ((B : Int) : Rational) = 0 := by rw [hB0]; exact IntCast.cast_zero
      rw [intCast_mul, natCast_eq_intCast_rat] at h1; exact h1
    calc b = b * ((b.den : Rational) * (b.den : Rational)⁻¹) *
            ((a.den : Rational) * (a.den : Rational)⁻¹) := by
          rw [ExplicitField.mul_inv_cancel _ hDenBNz, ExplicitField.mul_inv_cancel _ hDenANz, mul_one, mul_one]
    _ = ((b * (b.den : Rational)) * (a.den : Rational)) *
          ((b.den : Rational)⁻¹ * (a.den : Rational)⁻¹) := by ring1
    _ = 0 := by rw [hMb, hNum, zero_mul]
  exact ⟨ha0, hb0⟩

private theorem rat_sq_add_one_ne_zero (x : Rational) : x * x + 1 ≠ 0 := by
  intro h
  have h1 := (rat_sq_nonneg_of_sum_zero (a := x) (b := 1) (by rw [mul_one]; exact h)).2
  exact one_ne_zero_of_charZero charZero_rational h1

private theorem rat_sum_sq_add_two_sum_sq_ne_zero {a b s t : Rational}
    (hs : s ≠ 0 ∨ t ≠ 0) : a * a + b * b + 2 * (s * s + t * t) ≠ 0 := by
  intro h
  have hMa := representative_mul_den a; have hMb := representative_mul_den b
  have hMs := representative_mul_den s; have hMt := representative_mul_den t
  change a * (a.den : Rational) = (a.num : Rational) at hMa
  change b * (b.den : Rational) = (b.num : Rational) at hMb
  change s * (s.den : Rational) = (s.num : Rational) at hMs
  change t * (t.den : Rational) = (t.num : Rational) at hMt
  let A : Int := a.num * ((b.den : Int) * (s.den : Int) * (t.den : Int))
  let B : Int := b.num * ((a.den : Int) * (s.den : Int) * (t.den : Int))
  let S : Int := s.num * ((a.den : Int) * (b.den : Int) * (t.den : Int))
  let T : Int := t.num * ((a.den : Int) * (b.den : Int) * (s.den : Int))
  have hRat : ((A * A + B * B + 2 * (S * S + T * T) : Int) : Rational) = ((0 : Int) : Rational) := by
    rw [IntCast.add, IntCast.add, IntCast.cast_zero,
      intCast_mul (2 : Int), IntCast.add,
      intCast_mul, intCast_mul, intCast_mul, intCast_mul,
      intCast_mul, intCast_mul, intCast_mul, intCast_mul, intCast_mul, intCast_mul,
      intCast_mul, intCast_mul, intCast_mul, intCast_mul, intCast_mul, intCast_mul,
      natCast_eq_intCast_rat, natCast_eq_intCast_rat, natCast_eq_intCast_rat, natCast_eq_intCast_rat]
    have h2 : ((2 : Int) : Rational) = 2 := by
      change ((1 + 1 : Int) : Rational) = 1 + 1
      rw [IntCast.add]; rfl
    rw [h2]
    calc ((a.num : Rational) * ((b.den : Rational) * (s.den : Rational) * (t.den : Rational))) *
            ((a.num : Rational) * ((b.den : Rational) * (s.den : Rational) * (t.den : Rational))) +
          ((b.num : Rational) * ((a.den : Rational) * (s.den : Rational) * (t.den : Rational))) *
            ((b.num : Rational) * ((a.den : Rational) * (s.den : Rational) * (t.den : Rational))) +
          2 * (((s.num : Rational) * ((a.den : Rational) * (b.den : Rational) * (t.den : Rational))) *
              ((s.num : Rational) * ((a.den : Rational) * (b.den : Rational) * (t.den : Rational))) +
            ((t.num : Rational) * ((a.den : Rational) * (b.den : Rational) * (s.den : Rational))) *
              ((t.num : Rational) * ((a.den : Rational) * (b.den : Rational) * (s.den : Rational))))
        = ((a * (a.den : Rational)) * ((b.den : Rational) * (s.den : Rational) * (t.den : Rational))) ^ 2 +
          ((b * (b.den : Rational)) * ((a.den : Rational) * (s.den : Rational) * (t.den : Rational))) ^ 2 +
          2 * (((s * (s.den : Rational)) * ((a.den : Rational) * (b.den : Rational) * (t.den : Rational))) ^ 2 +
            ((t * (t.den : Rational)) * ((a.den : Rational) * (b.den : Rational) * (s.den : Rational))) ^ 2) := by
          rw [hMa, hMb, hMs, hMt]; ring1
    _ = (a * a + b * b + 2 * (s * s + t * t)) *
          ((a.den : Rational) * (b.den : Rational) * (s.den : Rational) * (t.den : Rational)) ^ 2 := by ring1
    _ = 0 := by rw [h, zero_mul]
  have hInt : A * A + B * B + 2 * (S * S + T * T) = 0 := intCast_injective_direct hRat
  have hA := int_sq_nonneg A; have hB := int_sq_nonneg B
  have hS := int_sq_nonneg S; have hT := int_sq_nonneg T
  have hS0 : S = 0 := by
    by_cases hSNz : S = 0
    · exact hSNz
    · exfalso; have := int_sq_pos_of_ne_zero hSNz; omega0
  have hT0 : T = 0 := by
    by_cases hTNz : T = 0
    · exact hTNz
    · exfalso; have := int_sq_pos_of_ne_zero hTNz; omega0
  rcases hs with hsNz | htNz
  · apply hsNz
    have hDenA : (a.den : Rational) ≠ 0 := charZero_rational a.den (by have := a.den_pos; omega0)
    have hDenB : (b.den : Rational) ≠ 0 := charZero_rational b.den (by have := b.den_pos; omega0)
    have hDenS : (s.den : Rational) ≠ 0 := charZero_rational s.den (by have := s.den_pos; omega0)
    have hDenT : (t.den : Rational) ≠ 0 := charZero_rational t.den (by have := t.den_pos; omega0)
    have hNum : (s.num : Rational) * ((a.den : Rational) * (b.den : Rational) * (t.den : Rational)) = 0 := by
      have h1 : ((S : Int) : Rational) = 0 := by rw [hS0]; exact IntCast.cast_zero
      rw [intCast_mul, intCast_mul, intCast_mul, natCast_eq_intCast_rat,
        natCast_eq_intCast_rat, natCast_eq_intCast_rat] at h1
      exact h1
    calc s = ((s * (s.den : Rational)) * ((a.den : Rational) * (b.den : Rational) * (t.den : Rational))) *
            ((s.den : Rational)⁻¹ * (a.den : Rational)⁻¹ * (b.den : Rational)⁻¹ * (t.den : Rational)⁻¹) := by
          have hCancel : (s.den : Rational) * (s.den : Rational)⁻¹ *
              ((a.den : Rational) * (a.den : Rational)⁻¹) *
              ((b.den : Rational) * (b.den : Rational)⁻¹) *
              ((t.den : Rational) * (t.den : Rational)⁻¹) = 1 := by
            rw [ExplicitField.mul_inv_cancel _ hDenS, ExplicitField.mul_inv_cancel _ hDenA,
              ExplicitField.mul_inv_cancel _ hDenB, ExplicitField.mul_inv_cancel _ hDenT]; ring1
          calc s = s * ((s.den : Rational) * (s.den : Rational)⁻¹ *
              ((a.den : Rational) * (a.den : Rational)⁻¹) *
              ((b.den : Rational) * (b.den : Rational)⁻¹) *
              ((t.den : Rational) * (t.den : Rational)⁻¹)) := by rw [hCancel, mul_one]
          _ = _ := by ring1
    _ = 0 := by rw [hMs, hNum, zero_mul]
  · apply htNz
    have hDenA : (a.den : Rational) ≠ 0 := charZero_rational a.den (by have := a.den_pos; omega0)
    have hDenB : (b.den : Rational) ≠ 0 := charZero_rational b.den (by have := b.den_pos; omega0)
    have hDenS : (s.den : Rational) ≠ 0 := charZero_rational s.den (by have := s.den_pos; omega0)
    have hDenT : (t.den : Rational) ≠ 0 := charZero_rational t.den (by have := t.den_pos; omega0)
    have hNum : (t.num : Rational) * ((a.den : Rational) * (b.den : Rational) * (s.den : Rational)) = 0 := by
      have h1 : ((T : Int) : Rational) = 0 := by rw [hT0]; exact IntCast.cast_zero
      rw [intCast_mul, intCast_mul, intCast_mul, natCast_eq_intCast_rat,
        natCast_eq_intCast_rat, natCast_eq_intCast_rat] at h1
      exact h1
    calc t = ((t * (t.den : Rational)) * ((a.den : Rational) * (b.den : Rational) * (s.den : Rational))) *
            ((t.den : Rational)⁻¹ * (a.den : Rational)⁻¹ * (b.den : Rational)⁻¹ * (s.den : Rational)⁻¹) := by
          have hCancel : (t.den : Rational) * (t.den : Rational)⁻¹ *
              ((a.den : Rational) * (a.den : Rational)⁻¹) *
              ((b.den : Rational) * (b.den : Rational)⁻¹) *
              ((s.den : Rational) * (s.den : Rational)⁻¹) = 1 := by
            rw [ExplicitField.mul_inv_cancel _ hDenT, ExplicitField.mul_inv_cancel _ hDenA,
              ExplicitField.mul_inv_cancel _ hDenB, ExplicitField.mul_inv_cancel _ hDenS]; ring1
          calc t = t * ((t.den : Rational) * (t.den : Rational)⁻¹ *
              ((a.den : Rational) * (a.den : Rational)⁻¹) *
              ((b.den : Rational) * (b.den : Rational)⁻¹) *
              ((s.den : Rational) * (s.den : Rational)⁻¹)) := by rw [hCancel, mul_one]
          _ = _ := by ring1
    _ = 0 := by rw [hMt, hNum, zero_mul]

/-- The cyclotomic polynomial `X^2 + 1` over `ℚ`. -/
private def polyI : DensePolynomial Rational := ⟨[1, 0, 1]⟩

private theorem polyI_irred : PolyIrreducible polyI := by
  intro a b haNz hbNz hFac
  have hSumDeg : a.natDegree + b.natDegree = 2 := by
    have hNorm := charZero_normalize_eq_of_eval_eq charZero_rational (fun x =>
      (hFac x).trans (DensePolynomial.eval_mul a b x).symm)
    have hD : polyI.natDegree = 2 := by decide +kernel
    rw [← hD, ← DensePolynomial.natDegree_normalize polyI, hNorm, DensePolynomial.natDegree_normalize]
    exact (charZero_natDegree_mul haNz hbNz).symm
  cases ha : a.natDegree with
  | zero => exact Or.inl rfl
  | succ da =>
      cases hb : b.natDegree with
      | zero => exact Or.inr rfl
      | succ db =>
          exfalso
          have hA1 : a.natDegree = 1 := by omega0
          have hLen : a.normalize.coeffs.length = 2 := by
            have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount haNz
            rw [hA1] at hDC; exact hDC.symm
          cases hc : a.normalize.coeffs with
          | nil => rw [hc] at hLen; exact Nat.noConfusion hLen
          | cons c1 rest =>
              cases hr : rest with
              | nil => rw [hc, hr] at hLen; exact Nat.noConfusion (Nat.succ.inj hLen)
              | cons c0 tail =>
                  cases ht : tail with
                  | cons _ _ =>
                      rw [hc, hr, ht] at hLen; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hLen))
                  | nil =>
                      have hc1Nz : c1 ≠ 0 := by
                        have hLC := DensePolynomial.leadingCoeff_ne_zero haNz
                        unfold DensePolynomial.leadingCoeff at hLC; rw [hc] at hLC; exact hLC
                      let r0 : Rational := -c0 * c1⁻¹
                      have ha0 : a.eval r0 = 0 := by
                        rw [← DensePolynomial.eval_normalize]
                        change DensePolynomial.evalCoeffs r0 a.normalize.coeffs = 0
                        rw [hc, hr, ht]
                        change ((0 * r0 + c1) * r0 + c0) = 0
                        dsimp only [r0]
                        calc ((0 * (-c0 * c1⁻¹) + c1) * (-c0 * c1⁻¹) + c0)
                            = -(c0 * (c1 * c1⁻¹)) + c0 := by ring1
                        _ = 0 := by rw [ExplicitField.mul_inv_cancel _ hc1Nz]; ring1
                      have hI0 := hFac r0
                      rw [ha0, zero_mul] at hI0
                      have hEval : polyI.eval r0 = r0 * r0 + 1 := by
                        change (((0 * r0 + 1) * r0 + 0) * r0 + 1) = r0 * r0 + 1; ring1
                      rw [hEval] at hI0
                      exact rat_sq_add_one_ne_zero r0 hI0

/-- Explicit Gaussian rational field `ℚ(i) = ℚ[X]/(X^2 + 1)`. -/
private abbrev Qi : FinFieldExt Rational polyI.natDegree :=
  monogenicFieldExt charZero_rational polyI (by decide +kernel) (by decide +kernel) polyI_irred

private def iGen : AlgElem Qi.toFinAlgebra :=
  monogenicGen charZero_rational polyI (by decide +kernel) (by decide +kernel) polyI_irred

private theorem iGen_sq : iGen ^ 2 + 1 = 0 := by
  have h := evalPolyAlg_monogenicGen charZero_rational polyI (by decide +kernel) (by decide +kernel) polyI_irred
  change ((((0 * iGen + AlgElem.scalar 1) * iGen + AlgElem.scalar 0) * iGen + AlgElem.scalar 1)) = 0 at h
  rw [AlgElem.scalar_one, AlgElem.scalar_zero] at h
  calc iGen ^ 2 + 1 = (((0 * iGen + 1) * iGen + 0) * iGen + 1) := by ring1
  _ = 0 := h

private theorem iGen_sq_eq : iGen ^ 2 = -1 := by
  calc iGen ^ 2 = (iGen ^ 2 + 1) - 1 := by ring1
  _ = -1 := by rw [iGen_sq]; ring1

private def qiConj : AlgHom Qi.toFinAlgebra Qi.toFinAlgebra :=
  monogenicHom charZero_rational polyI (by decide +kernel) (by decide +kernel) polyI_irred (-iGen) (by
    change (((0 * (-iGen) + AlgElem.scalar 1) * (-iGen) + AlgElem.scalar 0) * (-iGen) + AlgElem.scalar 1) = 0
    rw [AlgElem.scalar_one, AlgElem.scalar_zero]
    calc ((0 * -iGen + 1) * -iGen + 0) * -iGen + 1 = iGen ^ 2 + 1 := by ring1
    _ = 0 := iGen_sq)

private theorem qiConj_gen : qiConj.toFun iGen = -iGen :=
  monogenicHom_gen charZero_rational polyI (by decide +kernel) (by decide +kernel) polyI_irred _ _

private theorem qi_elem_decomp (z : AlgElem Qi.toFinAlgebra) :
    z = AlgElem.scalar (z.val ⟨0, by decide⟩) + AlgElem.scalar (z.val ⟨1, by decide⟩) * iGen := by
  have h := monogenic_eq_evalPolyAlg charZero_rational polyI (by decide +kernel) (by decide +kernel) polyI_irred z
  change ((0 * iGen + AlgElem.scalar (z.val ⟨1, by decide⟩)) * iGen +
    AlgElem.scalar (z.val ⟨0, by decide⟩)) = z at h
  calc z = (0 * iGen + AlgElem.scalar (z.val ⟨1, by decide⟩)) * iGen +
        AlgElem.scalar (z.val ⟨0, by decide⟩) := h.symm
  _ = AlgElem.scalar (z.val ⟨0, by decide⟩) + AlgElem.scalar (z.val ⟨1, by decide⟩) * iGen := by ring1

private theorem qi_norm_val (z : AlgElem Qi.toFinAlgebra) :
    z * qiConj.toFun z = AlgElem.scalar (z.val ⟨0, by decide⟩ * z.val ⟨0, by decide⟩ +
      z.val ⟨1, by decide⟩ * z.val ⟨1, by decide⟩) := by
  have hz := qi_elem_decomp z
  have hConj : qiConj.toFun z =
      AlgElem.scalar (z.val ⟨0, by decide⟩) - AlgElem.scalar (z.val ⟨1, by decide⟩) * iGen := by
    conv_lhs => rw [hz]
    rw [qiConj.map_add, qiConj.map_mul, qiConj.map_scalar, qiConj.map_scalar, qiConj_gen]
    ring1
  rw [AlgElem.scalar_add, AlgElem.scalar_mul, AlgElem.scalar_mul]
  calc z * qiConj.toFun z
      = (AlgElem.scalar (z.val ⟨0, by decide⟩) + AlgElem.scalar (z.val ⟨1, by decide⟩) * iGen) *
          (AlgElem.scalar (z.val ⟨0, by decide⟩) - AlgElem.scalar (z.val ⟨1, by decide⟩) * iGen) := by
        rw [hConj]; exact congrArg (· * _) hz
  _ = AlgElem.scalar (z.val ⟨0, by decide⟩) * AlgElem.scalar (z.val ⟨0, by decide⟩) -
        AlgElem.scalar (z.val ⟨1, by decide⟩) * AlgElem.scalar (z.val ⟨1, by decide⟩) * iGen ^ 2 := by ring1
  _ = _ := by rw [iGen_sq_eq]; ring1

private def G_Qi : AutoGroup Qi where
  order := 2
  order_pos := by decide
  mul a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  id := ⟨0, by decide⟩
  inv a := a
  mul_assoc a b c := Fin.ext (by
    change (((a.val + b.val) % 2 + c.val) % 2) = ((a.val + (b.val + c.val) % 2) % 2); omega0)
  id_mul a := Fin.ext (by change (0 + a.val) % 2 = a.val; omega0)
  mul_id a := Fin.ext (by change (a.val + 0) % 2 = a.val; omega0)
  mul_inv a := Fin.ext (by change (a.val + a.val) % 2 = 0; omega0)
  inv_mul a := Fin.ext (by change (a.val + a.val) % 2 = 0; omega0)
  aut a := match a.val with | 0 => AlgHom.id _ | _ => qiConj
  laws := {
    aut_id := fun _ => rfl
    aut_mul := fun (a b : Fin 2) x => by
      exact monogenicHom_ext charZero_rational polyI (by decide +kernel) (by decide +kernel) polyI_irred
        (match ((⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)).val with | 0 => AlgHom.id _ | _ => qiConj)
        ((match a.val with | 0 => AlgHom.id _ | _ => qiConj).comp
          (match b.val with | 0 => AlgHom.id _ | _ => qiConj)) (by
        rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
        match av with
        | 0 =>
            match bv with
            | 0 => rfl
            | 1 => rfl
            | _ + 2 => exact False.elim (by omega0)
        | 1 =>
            match bv with
            | 0 => rfl
            | 1 =>
                have hIdx : (⟨(↑(⟨1, hav⟩ : Fin 2) + ↑(⟨1, hbv⟩ : Fin 2)) % 2,
                    Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨0, by decide⟩ :=
                  Fin.ext (by change (1 + 1) % 2 = 0; decide)
                rw [hIdx]
                change iGen = qiConj.toFun (qiConj.toFun iGen)
                rw [qiConj_gen, qiConj.map_neg, qiConj_gen]; ring1
            | _ + 2 => exact False.elim (by omega0)
        | _ + 2 => exact False.elim (by omega0)) x
    faithful := fun (a b : Fin 2) hEq => by
      have hGen := hEq iGen
      have hNe : iGen ≠ -iGen := by
        intro h
        have h2i : (2 : AlgElem Qi.toFinAlgebra) * iGen = 0 := by
          calc 2 * iGen = iGen - (-iGen) := by ring1
          _ = iGen - iGen := by rw [← h]
          _ = 0 := by ring1
        have h2Nz : (2 : AlgElem Qi.toFinAlgebra) ≠ 0 := charZero_finFieldExt charZero_rational Qi 2 (by decide)
        have hi0 : iGen = 0 := by
          calc iGen = (2 : AlgElem Qi.toFinAlgebra)⁻¹ * (2 * iGen) := by
                rw [← mul_assoc, mul_comm _ (2 : AlgElem Qi.toFinAlgebra),
                  ExplicitField.mul_inv_cancel _ h2Nz, one_mul]
          _ = 0 := by rw [h2i, mul_zero]
        have h10 := iGen_sq; rw [hi0] at h10
        exact one_ne_zero_of_charZero (charZero_finFieldExt charZero_rational Qi) (by
          calc (1 : AlgElem Qi.toFinAlgebra) = 0 ^ 2 + 1 := by ring1
          _ = 0 := h10)
      rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
      match av with
      | 0 =>
          match bv with
          | 0 => rfl
          | 1 => change iGen = qiConj.toFun iGen at hGen; rw [qiConj_gen] at hGen; exact False.elim (hNe hGen)
          | _ + 2 => exact False.elim (by omega0)
      | 1 =>
          match bv with
          | 0 => change qiConj.toFun iGen = iGen at hGen; rw [qiConj_gen] at hGen; exact False.elim (hNe hGen.symm)
          | 1 => rfl
          | _ + 2 => exact False.elim (by omega0)
      | _ + 2 => exact False.elim (by omega0)
  }

private theorem G_Qi_isGalois : G_Qi.IsGalois :=
  AutoGroup.isGalois_of_order_eq charZero_rational G_Qi rfl

/-- The quartic polynomial `X^4 - 2` over `ℚ`. -/
private def quarticPoly : DensePolynomial Rational := ⟨[1, 0, 0, 0, -2]⟩

private theorem quarticPoly_eval (x : Rational) : quarticPoly.eval x = x ^ 4 - 2 := by
  change ((((((0 * x + 1) * x + 0) * x + 0) * x + 0) * x + (-2))) = x ^ 4 - 2; ring1

private theorem quarticPoly_evalAlg {d : Nat} {A : FinAlgebra Rational d} (x : AlgElem A) :
    evalPolyAlg quarticPoly x = x ^ 4 - 2 := by
  change ((((((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 0) * x + AlgElem.scalar 0) * x +
    AlgElem.scalar 0) * x + AlgElem.scalar (-2))) = x ^ 4 - 2
  rw [AlgElem.scalar_one, AlgElem.scalar_zero, AlgElem.scalar_neg, algElem_scalar_two]; ring1

private theorem quarticPoly_irred : PolyIrreducible quarticPoly := by
  let c : Fin 5 → Int := fun k => match k.val with | 4 => 1 | 0 => -2 | _ => 0
  have hEis := eisenstein_irred prime_two (n := 4) (by decide) c rfl
    (fun k hk => by
      rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => exact ⟨-1, rfl⟩
      | 1 => exact ⟨0, rfl⟩
      | 2 => exact ⟨0, rfl⟩
      | 3 => exact ⟨0, rfl⟩
      | n + 4 => exact False.elim (by change n + 4 < 4 at hk; omega0))
    (fun ⟨q, hq⟩ => by change (-2 : Int) = 4 * q at hq; omega0)
  have hEq : ∀ x : Rational, quarticPoly.eval x =
      (polyOfAscCoeffs (fun k : Fin 5 => (c k : Rational))).eval x := fun x => by
    rw [quarticPoly_eval, eval_polyOfAscCoeffs,
      sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
    have hZ0 : sumFin (fun i : Fin 0 => ((c i.succ.succ.succ.succ.succ : Int) : Rational) *
        x ^ i.succ.succ.succ.succ.succ.val) = 0 := rfl
    rw [hZ0]
    have hm2 : ((c ⟨0, by decide⟩ : Int) : Rational) = -2 := by
      change -(((1 + 1 : Int) : Rational)) = -(1 + 1)
      rw [IntCast.add]; rfl
    have hc1 : ((c ⟨1, by decide⟩ : Int) : Rational) = 0 := IntCast.cast_zero
    have hc2 : ((c ⟨2, by decide⟩ : Int) : Rational) = 0 := IntCast.cast_zero
    have hc3 : ((c ⟨3, by decide⟩ : Int) : Rational) = 0 := IntCast.cast_zero
    have hc4 : ((c ⟨4, by decide⟩ : Int) : Rational) = 1 := rfl
    change x ^ 4 - 2 =
      ((c ⟨0, by decide⟩ : Int) : Rational) * x ^ 0 +
      (((c ⟨1, by decide⟩ : Int) : Rational) * x ^ 1 +
        (((c ⟨2, by decide⟩ : Int) : Rational) * x ^ 2 +
          (((c ⟨3, by decide⟩ : Int) : Rational) * x ^ 3 +
            (((c ⟨4, by decide⟩ : Int) : Rational) * x ^ 4 + 0))))
    rw [hm2, hc1, hc2, hc3, hc4]; ring1
  intro a b haNz hbNz hFac
  exact hEis a b haNz hbNz (fun x => (hEq x).symm.trans (hFac x))

private abbrev quarticPolyQi : DensePolynomial (AlgElem Qi.toFinAlgebra) :=
  mapDensePoly (AlgElem.scalar (A := Qi.toFinAlgebra)) quarticPoly

private theorem quarticPolyQi_isZero_false : quarticPolyQi.isZero = false := by
  refine DensePolynomial.isZero_false_of_eval_ne (x := (0 : AlgElem Qi.toFinAlgebra)) ?_
  rw [← AlgElem.scalar_zero]
  change (mapDensePoly (AlgElem.scalar (A := Qi.toFinAlgebra)) quarticPoly).eval (AlgElem.scalar 0) ≠
    AlgElem.scalar 0
  rw [eval_mapDensePoly_scalar, quarticPoly_eval]
  intro h0
  have hRat : (0 : Rational) ^ 4 - 2 = 0 := Qi.scalar_injective h0
  have h20 : (2 : Rational) = 0 := by
    calc (2 : Rational) = -(0 ^ 4 - 2) := by ring1
    _ = 0 := by rw [hRat]; ring1
  exact charZero_rational 2 (by decide) h20

private theorem quarticPolyQi_natDegree : quarticPolyQi.natDegree = 4 := by
  have h1Nz : (AlgElem.scalar (A := Qi.toFinAlgebra) 1) ≠ 0 := by
    rw [AlgElem.scalar_one]; exact one_ne_zero_of_charZero (charZero_finFieldExt charZero_rational Qi)
  have hDrop : quarticPolyQi.normalize.coeffs =
      [AlgElem.scalar 1, AlgElem.scalar 0, AlgElem.scalar 0, AlgElem.scalar 0, AlgElem.scalar (-2)] := by
    change ([AlgElem.scalar (A := Qi.toFinAlgebra) 1, AlgElem.scalar 0, AlgElem.scalar 0,
      AlgElem.scalar 0, AlgElem.scalar (-2)]).dropWhile (fun c => decide (c = 0)) = _
    change (match decide (AlgElem.scalar (A := Qi.toFinAlgebra) 1 = 0) with | true => _ | false => _) = _
    rw [decide_eq_false h1Nz]
  change quarticPolyQi.normalize.coeffs.length - 1 = 4
  rw [hDrop]; rfl

private theorem quarticPolyQi_deg_ge_one : 1 ≤ quarticPolyQi.natDegree := by
  rw [quarticPolyQi_natDegree]; decide

private theorem quarticPolyQi_irred : PolyIrreducible quarticPolyQi := by
  intro a b haNz hbNz hFac
  have hSumDeg : a.natDegree + b.natDegree = 4 := by
    have hNorm := charZero_normalize_eq_of_eval_eq (charZero_finFieldExt charZero_rational Qi) (fun x =>
      (hFac x).trans (DensePolynomial.eval_mul a b x).symm)
    rw [← quarticPolyQi_natDegree, ← DensePolynomial.natDegree_normalize quarticPolyQi,
      hNorm, DensePolynomial.natDegree_normalize]
    exact (charZero_natDegree_mul haNz hbNz).symm
  have hj0 : Qi.one ⟨0, by decide⟩ = 1 := by
    unfold Qi; rw [monogenicFieldExt_one, unitVec_apply, ite_eq_left rfl]
  obtain ⟨Pa, Pb, m, hPaNz, hPaDeg, hDegMul, hPowEq, hPaEval⟩ :=
    galois_norm_descent Qi ⟨0, by decide⟩ hj0 G_Qi G_Qi_isGalois
      (by decide +kernel) (by decide +kernel) quarticPoly_irred haNz hFac
  change 2 * a.natDegree = m * 4 at hDegMul
  change Pa.natDegree = 2 * a.natDegree at hPaDeg
  cases ha0 : a.natDegree with
  | zero => exact Or.inl rfl
  | succ da =>
      cases hb0 : b.natDegree with
      | zero => exact Or.inr rfl
      | succ db =>
          exfalso
          have hADeg2 : a.natDegree = 2 := by omega0
          have hPaDeg4 : Pa.natDegree = 4 := by omega0
          obtain ⟨r, hr⟩ := irred_dvd_of_dvd_polyPow (f := quarticPoly) (by decide +kernel)
            quarticPoly_irred hPaNz (by omega0) hPowEq
          have hrNz : r.isZero = false := by
            cases h : r.isZero with
            | false => rfl
            | true =>
                exfalso
                have h0 : ∀ x, Pa.eval x = 0 := fun x => by
                  rw [hr x, DensePolynomial.eval_eq_zero_of_isZero h x, mul_zero]
                have hZ := charZero_isZero_of_eval_zero charZero_rational h0
                rw [hZ] at hPaNz; exact Bool.noConfusion hPaNz
          have hrDeg0 : r.natDegree = 0 := by
            have hNorm := charZero_normalize_eq_of_eval_eq charZero_rational (fun x =>
              (hr x).trans (DensePolynomial.eval_mul quarticPoly r x).symm)
            have hD := charZero_natDegree_mul (p := quarticPoly) (q := r) (by decide +kernel) hrNz
            rw [← DensePolynomial.natDegree_normalize Pa, hNorm, DensePolynomial.natDegree_normalize,
              hD] at hPaDeg4
            have hQ4 : quarticPoly.natDegree = 4 := by decide +kernel
            omega0
          have hrConst : r.normalize = DensePolynomial.constant r.leadingCoeff :=
            DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hrNz hrDeg0
          let c : Rational := r.leadingCoeff
          have hPaEqC : ∀ q : Rational, Pa.eval q = c * (q ^ 4 - 2) := fun q => by
            rw [hr q, quarticPoly_eval, ← DensePolynomial.eval_normalize r, hrConst,
              DensePolynomial.eval_constant, mul_comm]
          have hPaAt : ∀ q : Rational, AlgElem.scalar (A := Qi.toFinAlgebra) (Pa.eval q) =
              a.eval (AlgElem.scalar q) * qiConj.toFun (a.eval (AlgElem.scalar q)) := fun q => by
            rw [hPaEval q]
            have hP2 : prodFin (fun g : Fin G_Qi.order =>
                (mapDensePoly (G_Qi.aut g).toFun a).eval (AlgElem.scalar q)) =
              (mapDensePoly (AlgHom.id _).toFun a).eval (AlgElem.scalar q) *
                (mapDensePoly qiConj.toFun a).eval (AlgElem.scalar q) := by
              change (mapDensePoly (AlgHom.id _).toFun a).eval (AlgElem.scalar q) *
                ((mapDensePoly qiConj.toFun a).eval (AlgElem.scalar q) * 1) = _
              rw [mul_one]
            rw [hP2]
            have hId : (mapDensePoly (AlgHom.id _).toFun a).eval (AlgElem.scalar q) =
                a.eval (AlgElem.scalar q) :=
              eval_mapDensePoly_hom (AlgHom.id Qi.toFinAlgebra) a (AlgElem.scalar q)
            have hCj : (mapDensePoly qiConj.toFun a).eval (AlgElem.scalar q) =
                qiConj.toFun (a.eval (AlgElem.scalar q)) := by
              have hSc : AlgElem.scalar (A := Qi.toFinAlgebra) q = qiConj.toFun (AlgElem.scalar q) :=
                (qiConj.map_scalar q).symm
              conv_lhs => rw [hSc]
              exact eval_mapDensePoly_hom qiConj a (AlgElem.scalar q)
            rw [hId, hCj]
          -- Compare constant term (`q = 0`) and leading coefficient (`a.normalize = [a2, a1, a0]`)
          have hLen : a.normalize.coeffs.length = 3 := by
            have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount haNz
            rw [hADeg2] at hDC; exact hDC.symm
          cases hc : a.normalize.coeffs with
          | nil => rw [hc] at hLen; exact Nat.noConfusion hLen
          | cons a2 rest1 =>
              cases hr1 : rest1 with
              | nil => rw [hc, hr1] at hLen; exact Nat.noConfusion (Nat.succ.inj hLen)
              | cons a1 rest2 =>
                  cases hr2 : rest2 with
                  | nil => rw [hc, hr1, hr2] at hLen; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hLen))
                  | cons a0 rest3 =>
                      cases hr3 : rest3 with
                      | cons _ _ =>
                          rw [hc, hr1, hr2, hr3] at hLen
                          exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hLen)))
                      | nil =>
                          have ha2Nz : a2 ≠ 0 := by
                            have hLC := DensePolynomial.leadingCoeff_ne_zero haNz
                            unfold DensePolynomial.leadingCoeff at hLC; rw [hc] at hLC; exact hLC
                          have haEval : ∀ x, a.eval x = a2 * x ^ 2 + a1 * x + a0 := fun x => by
                            rw [← DensePolynomial.eval_normalize]
                            change DensePolynomial.evalCoeffs x a.normalize.coeffs = _
                            rw [hc, hr1, hr2, hr3]
                            change (((0 * x + a2) * x + a1) * x + a0) = _; ring1
                          have hNormAt0 : Pa.eval 0 = a0.val ⟨0, by decide⟩ * a0.val ⟨0, by decide⟩ +
                              a0.val ⟨1, by decide⟩ * a0.val ⟨1, by decide⟩ := by
                            apply Qi.scalar_injective
                            rw [hPaAt 0, haEval (AlgElem.scalar 0), AlgElem.scalar_zero]
                            have hZ : a2 * (0 : AlgElem Qi.toFinAlgebra) ^ 2 + a1 * 0 + a0 = a0 := by ring1
                            rw [hZ, qi_norm_val]
                          have hPa0 : -2 * c = a0.val ⟨0, by decide⟩ * a0.val ⟨0, by decide⟩ +
                              a0.val ⟨1, by decide⟩ * a0.val ⟨1, by decide⟩ := by
                            rw [← hNormAt0, hPaEqC 0]; ring1
                          have hCEq : c = a2.val ⟨0, by decide⟩ * a2.val ⟨0, by decide⟩ +
                              a2.val ⟨1, by decide⟩ * a2.val ⟨1, by decide⟩ := by
                            have hDiff4 : ∀ (P0 : Rational → Rational) (d4 d3 d2 d1 d0 : Rational),
                                (∀ q, P0 q = d4 * q ^ 4 + d3 * q ^ 3 + d2 * q ^ 2 + d1 * q + d0) →
                                P0 4 - 4 * P0 3 + 6 * P0 2 - 4 * P0 1 + P0 0 = 24 * d4 := by
                              intro P0 d4 d3 d2 d1 d0 hP0
                              rw [hP0 4, hP0 3, hP0 2, hP0 1, hP0 0]; ring1
                            have hLHS : Pa.eval 4 - 4 * Pa.eval 3 + 6 * Pa.eval 2 - 4 * Pa.eval 1 + Pa.eval 0 =
                                24 * c :=
                              hDiff4 Pa.eval c 0 0 0 (-2 * c) (fun q => by rw [hPaEqC q]; ring1)
                            have hScSub : ∀ x y : Rational,
                                AlgElem.scalar (A := Qi.toFinAlgebra) (x - y) =
                                  AlgElem.scalar x - AlgElem.scalar y := fun x y => by
                              rw [sub_eq_add_neg, sub_eq_add_neg, AlgElem.scalar_add, AlgElem.scalar_neg]
                            have hSc4 : AlgElem.scalar (A := Qi.toFinAlgebra) 4 = 4 := by
                              have h := (AlgElem.natCast_eq_scalar (A := Qi.toFinAlgebra) 4).symm
                              exact h
                            have hSc6 : AlgElem.scalar (A := Qi.toFinAlgebra) 6 = 6 := by
                              have h := (AlgElem.natCast_eq_scalar (A := Qi.toFinAlgebra) 6).symm
                              exact h
                            have hSc24 : AlgElem.scalar (A := Qi.toFinAlgebra) 24 = 24 := by
                              have h := (AlgElem.natCast_eq_scalar (A := Qi.toFinAlgebra) 24).symm
                              exact h
                            have hRHSAlg : AlgElem.scalar (A := Qi.toFinAlgebra)
                                (Pa.eval 4 - 4 * Pa.eval 3 + 6 * Pa.eval 2 - 4 * Pa.eval 1 + Pa.eval 0) =
                                24 * (a2 * qiConj.toFun a2) := by
                              rw [AlgElem.scalar_add, hScSub, AlgElem.scalar_add, hScSub,
                                AlgElem.scalar_mul, AlgElem.scalar_mul, AlgElem.scalar_mul, hSc4, hSc6,
                                hPaAt 4, hPaAt 3, hPaAt 2, hPaAt 1, hPaAt 0,
                                haEval, haEval, haEval, haEval, haEval,
                                hSc4, algElem_scalar_three, algElem_scalar_two, AlgElem.scalar_one,
                                AlgElem.scalar_zero]
                              have hC : ∀ (k : AlgElem Qi.toFinAlgebra),
                                  qiConj.toFun (a2 * k ^ 2 + a1 * k + a0) =
                                    qiConj.toFun a2 * qiConj.toFun k ^ 2 +
                                      qiConj.toFun a1 * qiConj.toFun k + qiConj.toFun a0 := fun k => by
                                rw [qiConj.map_add, qiConj.map_add, qiConj.map_mul, qiConj.map_mul,
                                  qiConj.map_pow]
                              have hC0 : qiConj.toFun (0 : AlgElem Qi.toFinAlgebra) = 0 := qiConj.map_zero
                              have hC1 : qiConj.toFun (1 : AlgElem Qi.toFinAlgebra) = 1 := qiConj.map_one
                              have hC2 : qiConj.toFun (2 : AlgElem Qi.toFinAlgebra) = 2 := by
                                rw [← algElem_scalar_two, qiConj.map_scalar, algElem_scalar_two]
                              have hC3 : qiConj.toFun (3 : AlgElem Qi.toFinAlgebra) = 3 := by
                                rw [← algElem_scalar_three, qiConj.map_scalar, algElem_scalar_three]
                              have hC4 : qiConj.toFun (4 : AlgElem Qi.toFinAlgebra) = 4 := by
                                rw [← hSc4, qiConj.map_scalar, hSc4]
                              rw [hC, hC, hC, hC, hC, hC0, hC1, hC2, hC3, hC4]; ring1
                            rw [hLHS, qi_norm_val, AlgElem.scalar_mul, hSc24] at hRHSAlg
                            have h24Nz : (24 : AlgElem Qi.toFinAlgebra) ≠ 0 :=
                              charZero_finFieldExt charZero_rational Qi 24 (by decide)
                            have hEqAlg : AlgElem.scalar (A := Qi.toFinAlgebra) c =
                                AlgElem.scalar (a2.val ⟨0, by decide⟩ * a2.val ⟨0, by decide⟩ +
                                  a2.val ⟨1, by decide⟩ * a2.val ⟨1, by decide⟩) := by
                              calc AlgElem.scalar (A := Qi.toFinAlgebra) c
                                  = (24 : AlgElem Qi.toFinAlgebra)⁻¹ * (24 * AlgElem.scalar c) := by
                                    rw [← mul_assoc, mul_comm _ (24 : AlgElem Qi.toFinAlgebra),
                                      ExplicitField.mul_inv_cancel _ h24Nz, one_mul]
                              _ = (24 : AlgElem Qi.toFinAlgebra)⁻¹ * (24 * AlgElem.scalar
                                    (a2.val ⟨0, by decide⟩ * a2.val ⟨0, by decide⟩ +
                                      a2.val ⟨1, by decide⟩ * a2.val ⟨1, by decide⟩)) := by rw [hRHSAlg]
                              _ = AlgElem.scalar (a2.val ⟨0, by decide⟩ * a2.val ⟨0, by decide⟩ +
                                    a2.val ⟨1, by decide⟩ * a2.val ⟨1, by decide⟩) := by
                                    rw [← mul_assoc, mul_comm _ (24 : AlgElem Qi.toFinAlgebra),
                                      ExplicitField.mul_inv_cancel _ h24Nz, one_mul]
                            exact Qi.scalar_injective hEqAlg
                          have ha2CoordNz : a2.val ⟨0, by decide⟩ ≠ 0 ∨ a2.val ⟨1, by decide⟩ ≠ 0 := by
                            by_cases h0 : a2.val ⟨0, by decide⟩ = 0
                            · right; intro h1; apply ha2Nz
                              rw [qi_elem_decomp a2, h0, h1, AlgElem.scalar_zero]; ring1
                            · exact Or.inl h0
                          have hSum0 : a0.val ⟨0, by decide⟩ * a0.val ⟨0, by decide⟩ +
                              a0.val ⟨1, by decide⟩ * a0.val ⟨1, by decide⟩ +
                              2 * (a2.val ⟨0, by decide⟩ * a2.val ⟨0, by decide⟩ +
                                a2.val ⟨1, by decide⟩ * a2.val ⟨1, by decide⟩) = 0 := by
                            rw [← hPa0, ← hCEq]; ring1
                          exact rat_sum_sq_add_two_sum_sq_ne_zero ha2CoordNz hSum0

/-- Splitting field `ℚ(i, 2^{1/4})` of `X^4 - 2`, of degree `4 * 2 = 8` over `ℚ`. -/
private abbrev quarticTopExt : FinFieldExt (AlgElem Qi.toFinAlgebra) quarticPolyQi.natDegree :=
  monogenicFieldExt (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
    quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred

private abbrev quarticField : FinFieldExt Rational (quarticPolyQi.natDegree * polyI.natDegree) :=
  towerFieldExt Qi quarticTopExt

private def quarticI : AlgElem quarticField.toFinAlgebra :=
  (towerIncl Qi quarticTopExt).toFun iGen

private def quarticAlpha : AlgElem quarticField.toFinAlgebra :=
  toTowerElem (monogenicGen (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
    quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred)

private theorem quarticI_sq : quarticI ^ 2 = -1 := by
  unfold quarticI
  rw [← (towerIncl Qi quarticTopExt).map_pow, iGen_sq_eq, (towerIncl Qi quarticTopExt).map_neg,
    (towerIncl Qi quarticTopExt).map_one]

private theorem quarticAlpha_pow4 : quarticAlpha ^ 4 = 2 := by
  have h0 := evalPolyAlg_monogenicGen (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
    quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred
  let αE : AlgElem quarticTopExt.toFinAlgebra :=
    monogenicGen (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
      quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred
  have hEq : αE ^ 4 = AlgElem.scalar (A := quarticTopExt.toFinAlgebra) (AlgElem.scalar 2) := by
    change ((((((0 * αE + AlgElem.scalar (AlgElem.scalar 1)) * αE +
      AlgElem.scalar (AlgElem.scalar 0)) * αE + AlgElem.scalar (AlgElem.scalar 0)) * αE +
      AlgElem.scalar (AlgElem.scalar 0)) * αE + AlgElem.scalar (AlgElem.scalar (-2)))) = 0 at h0
    rw [AlgElem.scalar_one, AlgElem.scalar_one, AlgElem.scalar_zero, AlgElem.scalar_zero,
      AlgElem.scalar_neg, AlgElem.scalar_neg] at h0
    calc αE ^ 4 = (((((0 * αE + 1) * αE + 0) * αE + 0) * αE + 0) * αE +
            -AlgElem.scalar (AlgElem.scalar 2)) + AlgElem.scalar (AlgElem.scalar 2) := by ring1
    _ = AlgElem.scalar (AlgElem.scalar 2) := by rw [h0, zero_add]
  have hT := congrArg toTowerElem hEq
  rw [toTower_pow, toTower_scalar, (towerIncl Qi quarticTopExt).map_scalar, algElem_scalar_two] at hT
  exact hT

private theorem quarticRoot_is_root (k : Nat) : evalPolyAlg quarticPoly (quarticI ^ k * quarticAlpha) = 0 := by
  rw [quarticPoly_evalAlg]
  have hi4 : quarticI ^ 4 = 1 := by
    calc quarticI ^ 4 = (quarticI ^ 2) ^ 2 := by ring1
    _ = (-1) ^ 2 := by rw [quarticI_sq]
    _ = 1 := by ring1
  have hPow : (quarticI ^ k) ^ 4 = (quarticI ^ 4) ^ k := by
    rw [← pow_mul, ← pow_mul]
    exact congrArg (quarticI ^ ·) (Nat.mul_comm k 4)
  calc (quarticI ^ k * quarticAlpha) ^ 4 - 2
      = (quarticI ^ k) ^ 4 * quarticAlpha ^ 4 - 2 := by ring1
  _ = (quarticI ^ 4) ^ k * quarticAlpha ^ 4 - 2 := by rw [hPow]
  _ = 1 ^ k * 2 - 2 := by rw [hi4, quarticAlpha_pow4]
  _ = 0 := by rw [one_pow]; ring1

private def d4Aut (g : Fin 8) : AlgHom quarticField.toFinAlgebra quarticField.toFinAlgebra :=
  towerMonogenicAut Qi quarticPoly quarticPolyQi_isZero_false
    quarticPolyQi_deg_ge_one quarticPolyQi_irred
    (G_Qi.aut ⟨g.val / 4, by change g.val / 4 < 2; omega0⟩) (quarticI ^ (g.val % 4) * quarticAlpha)
    (quarticRoot_is_root (g.val % 4))

private theorem d4Aut_i (g : Fin 8) :
    (d4Aut g).toFun quarticI = if g.val / 4 = 0 then quarticI else -quarticI := by
  have hInc := towerMonogenicAut_incl Qi quarticPoly quarticPolyQi_isZero_false
    quarticPolyQi_deg_ge_one quarticPolyQi_irred
    (G_Qi.aut ⟨g.val / 4, by change g.val / 4 < 2; omega0⟩) (quarticI ^ (g.val % 4) * quarticAlpha)
    (quarticRoot_is_root (g.val % 4)) iGen
  change (d4Aut g).toFun quarticI = (towerIncl Qi quarticTopExt).toFun
    ((G_Qi.aut ⟨g.val / 4, by change g.val / 4 < 2; omega0⟩).toFun iGen) at hInc
  rw [hInc]
  by_cases hs : g.val / 4 = 0
  · rw [ite_eq_left hs]
    have h0 : (⟨g.val / 4, by change g.val / 4 < 2; omega0⟩ : Fin G_Qi.order) = ⟨0, by decide⟩ := Fin.ext hs
    rw [h0]; rfl
  · rw [ite_eq_right hs]
    have h1 : (⟨g.val / 4, by change g.val / 4 < 2; omega0⟩ : Fin G_Qi.order) = ⟨1, by decide⟩ :=
      Fin.ext (by change g.val / 4 = 1; omega0)
    rw [h1]
    change (towerIncl Qi quarticTopExt).toFun (qiConj.toFun iGen) = -quarticI
    rw [qiConj_gen, (towerIncl Qi quarticTopExt).map_neg]; rfl

private theorem d4Aut_alpha (g : Fin 8) :
    (d4Aut g).toFun quarticAlpha = quarticI ^ (g.val % 4) * quarticAlpha :=
  towerMonogenicAut_gen Qi quarticPoly quarticPolyQi_isZero_false
    quarticPolyQi_deg_ge_one quarticPolyQi_irred _ _ _

private theorem quarticI_pow_mod4 (k : Nat) : quarticI ^ k = quarticI ^ (k % 4) := by
  have h4 : quarticI ^ 4 = 1 := by
    calc quarticI ^ 4 = (quarticI ^ 2) ^ 2 := by ring1
    _ = (-1) ^ 2 := by rw [quarticI_sq]
    _ = 1 := by ring1
  have hD := Purelib.Data.Nat.Division.mod_add_div k 4
  conv_lhs => rw [← hD, pow_add, pow_mul, h4, one_pow, mul_one]

private theorem d4_mod4 (a s : Nat) (ha : a < 4) : (a + 4 * s) % 4 = a := by omega0
private theorem d4_div4 (a s : Nat) (ha : a < 4) : (a + 4 * s) / 4 = s := by omega0

/-- The dihedral Galois group `D_4 = Gal(ℚ(i, 2^{1/4})/ℚ)` of order 8 and derived length 2. -/
private def quarticAutoGroup : AutoGroup quarticField where
  order := 8
  order_pos := by decide
  mul g h :=
    let a1 := g.val % 4; let s1 := g.val / 4
    let a2 := h.val % 4; let s2 := h.val / 4
    let a := (a1 + if s1 = 0 then a2 else 3 * a2) % 4
    let s := (s1 + s2) % 2
    ⟨a + 4 * s, by omega0⟩
  id := ⟨0, by decide⟩
  inv g :=
    let a := g.val % 4; let s := g.val / 4
    ⟨(if s = 0 then (4 - a) % 4 else a) + 4 * s, by
      by_cases hs : s = 0
      · rw [ite_eq_left hs]; omega0
      · rw [ite_eq_right hs]; omega0⟩
  mul_assoc g h k := Fin.ext (by
    change (((g.val % 4 + if g.val / 4 = 0 then h.val % 4 else 3 * (h.val % 4)) % 4 +
      4 * ((g.val / 4 + h.val / 4) % 2)) % 4 +
      if ((g.val % 4 + if g.val / 4 = 0 then h.val % 4 else 3 * (h.val % 4)) % 4 +
        4 * ((g.val / 4 + h.val / 4) % 2)) / 4 = 0
      then k.val % 4 else 3 * (k.val % 4)) % 4 +
      4 * ((((g.val % 4 + if g.val / 4 = 0 then h.val % 4 else 3 * (h.val % 4)) % 4 +
        4 * ((g.val / 4 + h.val / 4) % 2)) / 4 + k.val / 4) % 2) =
      (g.val % 4 + if g.val / 4 = 0 then
        ((h.val % 4 + if h.val / 4 = 0 then k.val % 4 else 3 * (k.val % 4)) % 4 +
          4 * ((h.val / 4 + k.val / 4) % 2)) % 4
        else 3 * (((h.val % 4 + if h.val / 4 = 0 then k.val % 4 else 3 * (k.val % 4)) % 4 +
          4 * ((h.val / 4 + k.val / 4) % 2)) % 4)) % 4 +
      4 * ((g.val / 4 + ((h.val % 4 + if h.val / 4 = 0 then k.val % 4 else 3 * (k.val % 4)) % 4 +
        4 * ((h.val / 4 + k.val / 4) % 2)) / 4) % 2)
    rw [d4_mod4 _ _ (Nat.mod_lt _ (by decide)), d4_div4 _ _ (Nat.mod_lt _ (by decide)),
      d4_mod4 _ _ (Nat.mod_lt _ (by decide)), d4_div4 _ _ (Nat.mod_lt _ (by decide))]
    by_cases hs1 : g.val / 4 = 0 <;> by_cases hs2 : h.val / 4 = 0
    · rw [ite_eq_left hs1, ite_eq_left hs2, ite_eq_left hs1, ite_eq_left (by omega0)]; omega0
    · rw [ite_eq_left hs1, ite_eq_right hs2, ite_eq_left hs1, ite_eq_right (by omega0)]; omega0
    · rw [ite_eq_right hs1, ite_eq_left hs2, ite_eq_right hs1, ite_eq_right (by omega0)]; omega0
    · rw [ite_eq_right hs1, ite_eq_right hs2, ite_eq_right hs1, ite_eq_left (by omega0)]; omega0)
  id_mul g := Fin.ext (by
    change ((0 % 4 + if 0 / 4 = 0 then g.val % 4 else 3 * (g.val % 4)) % 4 +
      4 * ((0 / 4 + g.val / 4) % 2)) = g.val
    rw [ite_eq_left rfl]; omega0)
  mul_id g := Fin.ext (by
    change ((g.val % 4 + if g.val / 4 = 0 then 0 % 4 else 3 * (0 % 4)) % 4 +
      4 * ((g.val / 4 + 0 / 4) % 2)) = g.val
    by_cases hs : g.val / 4 = 0
    · rw [ite_eq_left hs]; omega0
    · rw [ite_eq_right hs]; omega0)
  mul_inv g := Fin.ext (by
    change ((g.val % 4 + if g.val / 4 = 0 then
        ((if g.val / 4 = 0 then (4 - g.val % 4) % 4 else g.val % 4) + 4 * (g.val / 4)) % 4
      else 3 * (((if g.val / 4 = 0 then (4 - g.val % 4) % 4 else g.val % 4) + 4 * (g.val / 4)) % 4)) % 4 +
      4 * ((g.val / 4 + ((if g.val / 4 = 0 then (4 - g.val % 4) % 4 else g.val % 4) + 4 * (g.val / 4)) / 4) % 2)) = 0
    by_cases hs : g.val / 4 = 0
    · rw [ite_eq_left hs, ite_eq_left hs, d4_mod4 _ _ (Nat.mod_lt _ (by decide)),
        d4_div4 _ _ (Nat.mod_lt _ (by decide))]; omega0
    · rw [ite_eq_right hs, ite_eq_right hs, d4_mod4 _ _ (Nat.mod_lt _ (by decide)),
        d4_div4 _ _ (Nat.mod_lt _ (by decide))]; omega0)
  inv_mul g := Fin.ext (by
    change ((((if g.val / 4 = 0 then (4 - g.val % 4) % 4 else g.val % 4) + 4 * (g.val / 4)) % 4 +
      if ((if g.val / 4 = 0 then (4 - g.val % 4) % 4 else g.val % 4) + 4 * (g.val / 4)) / 4 = 0
      then g.val % 4 else 3 * (g.val % 4)) % 4 +
      4 * (((((if g.val / 4 = 0 then (4 - g.val % 4) % 4 else g.val % 4) + 4 * (g.val / 4)) / 4 +
        g.val / 4) % 2))) = 0
    by_cases hs : g.val / 4 = 0
    · rw [ite_eq_left hs, d4_mod4 _ _ (Nat.mod_lt _ (by decide)), d4_div4 _ _ (Nat.mod_lt _ (by decide)),
        ite_eq_left hs]; omega0
    · rw [ite_eq_right hs, d4_mod4 _ _ (Nat.mod_lt _ (by decide)), d4_div4 _ _ (Nat.mod_lt _ (by decide)),
        ite_eq_right hs]; omega0)
  aut := d4Aut
  laws := {
    aut_id := fun x => by
      exact towerMonogenic_ext Qi quarticPoly quarticPolyQi_isZero_false
        quarticPolyQi_deg_ge_one quarticPolyQi_irred (d4Aut ⟨0, by decide⟩) (AlgHom.id _)
        (fun c => by
          rw [qi_elem_decomp c]
          rw [(towerIncl Qi quarticTopExt).map_add, (towerIncl Qi quarticTopExt).map_mul,
            (towerIncl Qi quarticTopExt).map_scalar, (towerIncl Qi quarticTopExt).map_scalar,
            (d4Aut ⟨0, by decide⟩).map_add, (d4Aut ⟨0, by decide⟩).map_mul,
            (d4Aut ⟨0, by decide⟩).map_scalar, (d4Aut ⟨0, by decide⟩).map_scalar]
          change AlgElem.scalar (c.val ⟨0, by decide⟩) +
            AlgElem.scalar (c.val ⟨1, by decide⟩) * (d4Aut ⟨0, by decide⟩).toFun quarticI = _
          rw [d4Aut_i]; rfl)
        (by
          change (d4Aut ⟨0, by decide⟩).toFun quarticAlpha = quarticAlpha
          rw [d4Aut_alpha]; change quarticI ^ 0 * quarticAlpha = quarticAlpha; rw [pow_zero, one_mul]) x
    aut_mul := fun (g h : Fin 8) x => by
      exact towerMonogenic_ext Qi quarticPoly quarticPolyQi_isZero_false
        quarticPolyQi_deg_ge_one quarticPolyQi_irred
        (d4Aut ⟨((g.val % 4 + if g.val / 4 = 0 then h.val % 4 else 3 * (h.val % 4)) % 4) +
            4 * ((g.val / 4 + h.val / 4) % 2), by omega0⟩)
        ((d4Aut g).comp (d4Aut h))
        (fun c => by
          have hOnI : (d4Aut ⟨((g.val % 4 + if g.val / 4 = 0 then h.val % 4 else 3 * (h.val % 4)) % 4) +
              4 * ((g.val / 4 + h.val / 4) % 2), by omega0⟩).toFun quarticI =
              (d4Aut g).toFun ((d4Aut h).toFun quarticI) := by
            rw [d4Aut_i, d4Aut_i]
            have hDiv : (⟨((g.val % 4 + if g.val / 4 = 0 then h.val % 4 else 3 * (h.val % 4)) % 4) +
                4 * ((g.val / 4 + h.val / 4) % 2), by omega0⟩ : Fin 8).val / 4 =
                (g.val / 4 + h.val / 4) % 2 := d4_div4 _ _ (Nat.mod_lt _ (by decide))
            rw [hDiv]
            by_cases hs1 : g.val / 4 = 0 <;> by_cases hs2 : h.val / 4 = 0
            · rw [ite_eq_left hs2, d4Aut_i, ite_eq_left hs1, ite_eq_left (by omega0)]
            · rw [ite_eq_right hs2, (d4Aut g).map_neg, d4Aut_i, ite_eq_left hs1, ite_eq_right (by omega0)]
            · rw [ite_eq_left hs2, d4Aut_i, ite_eq_right hs1, ite_eq_right (by omega0)]
            · rw [ite_eq_right hs2, (d4Aut g).map_neg, d4Aut_i, ite_eq_right hs1, ite_eq_left (by omega0)]; ring1
          rw [qi_elem_decomp c]
          rw [(towerIncl Qi quarticTopExt).map_add, (towerIncl Qi quarticTopExt).map_mul,
            (towerIncl Qi quarticTopExt).map_scalar, (towerIncl Qi quarticTopExt).map_scalar]
          change (d4Aut _).toFun (AlgElem.scalar (c.val ⟨0, by decide⟩) +
              AlgElem.scalar (c.val ⟨1, by decide⟩) * quarticI) =
            (d4Aut g).toFun ((d4Aut h).toFun (AlgElem.scalar (c.val ⟨0, by decide⟩) +
              AlgElem.scalar (c.val ⟨1, by decide⟩) * quarticI))
          rw [(d4Aut _).map_add, (d4Aut _).map_mul, (d4Aut _).map_scalar, (d4Aut _).map_scalar,
            (d4Aut h).map_add, (d4Aut h).map_mul, (d4Aut h).map_scalar, (d4Aut h).map_scalar,
            (d4Aut g).map_add, (d4Aut g).map_mul, (d4Aut g).map_scalar, (d4Aut g).map_scalar, hOnI])
        (by
          change (d4Aut ⟨((g.val % 4 + if g.val / 4 = 0 then h.val % 4 else 3 * (h.val % 4)) % 4) +
              4 * ((g.val / 4 + h.val / 4) % 2), by omega0⟩).toFun quarticAlpha =
            (d4Aut g).toFun ((d4Aut h).toFun quarticAlpha)
          rw [d4Aut_alpha, d4Aut_alpha, (d4Aut g).map_mul, (d4Aut g).map_pow, d4Aut_i, d4Aut_alpha]
          have hNegI : -quarticI = quarticI ^ 3 := by
            calc -quarticI = -(quarticI) * 1 := by ring1
            _ = quarticI * quarticI ^ 2 := by rw [quarticI_sq]; ring1
            _ = quarticI ^ 3 := by ring1
          have hMod0 : (⟨((g.val % 4 + if g.val / 4 = 0 then h.val % 4 else 3 * (h.val % 4)) % 4) +
              4 * ((g.val / 4 + h.val / 4) % 2), by omega0⟩ : Fin 8).val % 4 =
              (g.val % 4 + if g.val / 4 = 0 then h.val % 4 else 3 * (h.val % 4)) % 4 :=
            d4_mod4 _ _ (Nat.mod_lt _ (by decide))
          rw [hMod0]
          by_cases hs1 : g.val / 4 = 0
          · rw [ite_eq_left hs1, ite_eq_left hs1]
            calc quarticI ^ ((g.val % 4 + h.val % 4) % 4) * quarticAlpha
                = quarticI ^ (g.val % 4 + h.val % 4) * quarticAlpha := by rw [← quarticI_pow_mod4]
            _ = quarticI ^ (h.val % 4) * (quarticI ^ (g.val % 4) * quarticAlpha) := by rw [pow_add]; ring1
          · rw [ite_eq_right hs1, ite_eq_right hs1, hNegI, ← pow_mul]
            calc quarticI ^ ((g.val % 4 + 3 * (h.val % 4)) % 4) * quarticAlpha
                = quarticI ^ (g.val % 4 + 3 * (h.val % 4)) * quarticAlpha := by rw [← quarticI_pow_mod4]
            _ = quarticI ^ (3 * (h.val % 4)) * (quarticI ^ (g.val % 4) * quarticAlpha) := by rw [pow_add]; ring1) x
    faithful := fun (g h : Fin 8) hEq => by
      have hOnI := hEq quarticI
      have hOnA := hEq quarticAlpha
      rw [d4Aut_i, d4Aut_i] at hOnI
      rw [d4Aut_alpha, d4Aut_alpha] at hOnA
      have hCZ := charZero_finFieldExt charZero_rational quarticField
      have hINeNegI : quarticI ≠ -quarticI := by
        intro hNeg
        have h2i : (2 : AlgElem quarticField.toFinAlgebra) * quarticI = 0 := by
          calc 2 * quarticI = quarticI - (-quarticI) := by ring1
          _ = 0 := by rw [← hNeg]; ring1
        have h2Nz : (2 : AlgElem quarticField.toFinAlgebra) ≠ 0 := hCZ 2 (by decide)
        have hi0 : quarticI = 0 := by
          calc quarticI = (2 : AlgElem quarticField.toFinAlgebra)⁻¹ * (2 * quarticI) := by
                rw [← mul_assoc, mul_comm _ (2 : AlgElem quarticField.toFinAlgebra),
                  ExplicitField.mul_inv_cancel _ h2Nz, one_mul]
          _ = 0 := by rw [h2i, mul_zero]
        have h10 := quarticI_sq; rw [hi0] at h10
        exact one_ne_zero_of_charZero hCZ (by
          calc (1 : AlgElem quarticField.toFinAlgebra) = -(-1) := by ring1
          _ = -(0 ^ 2) := by rw [← h10]
          _ = 0 := by ring1)
      have hS : g.val / 4 = h.val / 4 := by
        by_cases hs1 : g.val / 4 = 0 <;> by_cases hs2 : h.val / 4 = 0
        · omega0
        · rw [ite_eq_left hs1, ite_eq_right hs2] at hOnI; exact False.elim (hINeNegI hOnI)
        · rw [ite_eq_right hs1, ite_eq_left hs2] at hOnI; exact False.elim (hINeNegI hOnI.symm)
        · omega0
      have hAlphaNz : quarticAlpha ≠ 0 := by
        intro h0
        have h20 := quarticAlpha_pow4; rw [h0] at h20
        exact hCZ 2 (by decide) (by
          calc (2 : AlgElem quarticField.toFinAlgebra) = 0 ^ 4 := h20.symm
          _ = 0 := by ring1)
      have hPowEq : quarticI ^ (g.val % 4) = quarticI ^ (h.val % 4) := by
        calc quarticI ^ (g.val % 4) = (quarticI ^ (g.val % 4) * quarticAlpha) * quarticAlpha⁻¹ := by
              rw [mul_assoc, ExplicitField.mul_inv_cancel _ hAlphaNz, mul_one]
        _ = (quarticI ^ (h.val % 4) * quarticAlpha) * quarticAlpha⁻¹ := by rw [hOnA]
        _ = quarticI ^ (h.val % 4) := by rw [mul_assoc, ExplicitField.mul_inv_cancel _ hAlphaNz, mul_one]
      have hINe1 : quarticI ≠ 1 := by
        intro h1; have hSq := quarticI_sq; rw [h1] at hSq
        exact hCZ 2 (by decide) (by
          calc (2 : AlgElem quarticField.toFinAlgebra) = 1 ^ 2 - (-1) := by ring1
          _ = 0 := by rw [hSq]; ring1)
      have hINeM1 : quarticI ≠ -1 := by
        intro h1; have hSq := quarticI_sq; rw [h1] at hSq
        exact hCZ 2 (by decide) (by
          calc (2 : AlgElem quarticField.toFinAlgebra) = (-1) ^ 2 - (-1) := by ring1
          _ = 0 := by rw [hSq]; ring1)
      have h1NeM1 : (1 : AlgElem quarticField.toFinAlgebra) ≠ -1 := by
        intro h1; exact hCZ 2 (by decide) (by
          calc (2 : AlgElem quarticField.toFinAlgebra) = 1 + 1 := by ring1
          _ = (-1) + 1 := congrArg (· + 1) h1
          _ = 0 := by ring1)
      have hI3 : quarticI ^ 3 = -quarticI := by
        calc quarticI ^ 3 = quarticI * quarticI ^ 2 := by ring1
        _ = -quarticI := by rw [quarticI_sq]; ring1
      have hA : g.val % 4 = h.val % 4 := by
        generalize hg : g.val % 4 = a1 at hPowEq
        generalize hh : h.val % 4 = a2 at hPowEq
        have ha1 : a1 < 4 := hg ▸ Nat.mod_lt _ (by decide)
        have ha2 : a2 < 4 := hh ▸ Nat.mod_lt _ (by decide)
        match a1 with
        | 0 =>
            match a2 with
            | 0 => rfl
            | 1 => rw [pow_zero, pow_one] at hPowEq; exact False.elim (hINe1 hPowEq.symm)
            | 2 => rw [pow_zero, quarticI_sq] at hPowEq; exact False.elim (h1NeM1 hPowEq)
            | 3 => rw [pow_zero, hI3] at hPowEq; exact False.elim (hINeM1 (by calc quarticI = -(-quarticI) := by ring1
                _ = -1 := by rw [← hPowEq]))
            | _ + 4 => exact False.elim (by omega0)
        | 1 =>
            match a2 with
            | 0 => rw [pow_zero, pow_one] at hPowEq; exact False.elim (hINe1 hPowEq)
            | 1 => rfl
            | 2 => rw [pow_one, quarticI_sq] at hPowEq; exact False.elim (hINeM1 hPowEq)
            | 3 => rw [pow_one, hI3] at hPowEq; exact False.elim (hINeNegI hPowEq)
            | _ + 4 => exact False.elim (by omega0)
        | 2 =>
            match a2 with
            | 0 => rw [pow_zero, quarticI_sq] at hPowEq; exact False.elim (h1NeM1 hPowEq.symm)
            | 1 => rw [pow_one, quarticI_sq] at hPowEq; exact False.elim (hINeM1 hPowEq.symm)
            | 2 => rfl
            | 3 => rw [quarticI_sq, hI3] at hPowEq; exact False.elim (hINe1 (by calc quarticI = -(-quarticI) := by ring1
                _ = 1 := by rw [← hPowEq]; ring1))
            | _ + 4 => exact False.elim (by omega0)
        | 3 =>
            match a2 with
            | 0 => rw [pow_zero, hI3] at hPowEq; exact False.elim (hINeM1 (by calc quarticI = -(-quarticI) := by ring1
                _ = -1 := by rw [hPowEq]))
            | 1 => rw [pow_one, hI3] at hPowEq; exact False.elim (hINeNegI hPowEq.symm)
            | 2 => rw [quarticI_sq, hI3] at hPowEq; exact False.elim (hINe1 (by calc quarticI = -(-quarticI) := by ring1
                _ = 1 := by rw [hPowEq]; ring1))
            | 3 => rfl
            | _ + 4 => exact False.elim (by omega0)
        | _ + 4 => exact False.elim (by omega0)
      exact Fin.ext (by omega0)
  }

private theorem quarticAutoGroup_isGalois : quarticAutoGroup.IsGalois :=
  AutoGroup.isGalois_of_order_eq charZero_rational quarticAutoGroup (by
    have hD : quarticPolyQi.natDegree * polyI.natDegree = 8 := by
      have h1 := quarticPolyQi_natDegree
      have h2 : polyI.natDegree = 2 := by decide +kernel
      rw [h1, h2]
    exact hD.symm)

private theorem quarticAutoGroup_solvable :
    Action.Trivial (derivedAt quarticAutoGroup.regularAction 2) :=
  metabelian_derivedAt_two_trivial quarticAutoGroup.toFinGroup (fun g => g.val < 4)
    (by change 0 < 4; decide)
    (fun a b ha hb => by
      change ((a.val % 4 + if a.val / 4 = 0 then b.val % 4 else 3 * (b.val % 4)) % 4) +
        4 * ((a.val / 4 + b.val / 4) % 2) < 4
      have ha' : a.val < 4 := ha; have hb' : b.val < 4 := hb; omega0)
    (fun a ha => by
      change (if a.val / 4 = 0 then (4 - a.val % 4) % 4 else a.val % 4) + 4 * (a.val / 4) < 4
      have ha' : a.val < 4 := ha
      have hs : a.val / 4 = 0 := by omega0
      rw [ite_eq_left hs]; omega0)
    (fun g h => by
      have hDiv : ∀ x y : Fin quarticAutoGroup.order,
          (quarticAutoGroup.mul x y).val / 4 = (x.val / 4 + y.val / 4) % 2 := fun x y =>
        d4_div4 _ _ (Nat.mod_lt _ (by decide))
      have hDivInv : ∀ x : Fin quarticAutoGroup.order,
          (quarticAutoGroup.inv x).val / 4 = x.val / 4 := fun x => by
        change ((if x.val / 4 = 0 then (4 - x.val % 4) % 4 else x.val % 4) + 4 * (x.val / 4)) / 4 = x.val / 4
        by_cases hs : x.val / 4 = 0
        · rw [ite_eq_left hs, d4_div4 _ _ (Nat.mod_lt _ (by decide))]
        · rw [ite_eq_right hs, d4_div4 _ _ (Nat.mod_lt _ (by decide))]
      have hCommDiv : (quarticAutoGroup.mul (quarticAutoGroup.inv h)
          (quarticAutoGroup.mul (quarticAutoGroup.inv g) (quarticAutoGroup.mul h g))).val / 4 = 0 := by
        rw [hDiv, hDiv, hDiv, hDivInv, hDivInv]; omega0
      omega0)
    (fun a b ha hb => Fin.ext (by
      change ((a.val % 4 + if a.val / 4 = 0 then b.val % 4 else 3 * (b.val % 4)) % 4) +
        4 * ((a.val / 4 + b.val / 4) % 2) =
        ((b.val % 4 + if b.val / 4 = 0 then a.val % 4 else 3 * (a.val % 4)) % 4) +
        4 * ((b.val / 4 + a.val / 4) % 2)
      have ha' : a.val < 4 := ha
      have hb' : b.val < 4 := hb
      have hsa : a.val / 4 = 0 := by omega0
      have hsb : b.val / 4 = 0 := by omega0
      rw [ite_eq_left hsa, ite_eq_left hsb]; omega0))

/-- Benchmark 4 (`D_4`, order 8, derived length 2): `X^4 - 2` splits completely into its 4
distinct roots `α, iα, -α, -iα` inside the 100%-rational pure radical tower produced by
`solvable_galois_radical_tower`. -/
theorem benchmark_quartic_D4_splits :
    let roots : Fin 4 → AlgElem quarticField.toFinAlgebra := fun k => quarticI ^ k.val * quarticAlpha
    let res := solvable_galois_radical_tower charZero_rational quarticField quarticAutoGroup
      quarticAutoGroup_isGalois quarticAutoGroup_solvable
    let A := res.2.2.1
    let ι := res.2.2.2.2
    (∀ x : AlgElem A, evalPolyAlg quarticPoly x =
      AlgElem.scalar 1 * prodFin (fun i => x - ι.toFun (roots i))) ∧
    (∀ i : Fin 4, evalPolyAlg quarticPoly (ι.toFun (roots i)) = 0) ∧
    (∀ i j : Fin 4, ι.toFun (roots i) = ι.toFun (roots j) → roots i = roots j) := by
  let roots : Fin 4 → AlgElem quarticField.toFinAlgebra := fun k => quarticI ^ k.val * quarticAlpha
  have hSplit : ∀ x : AlgElem quarticField.toFinAlgebra,
      evalPolyAlg quarticPoly x = AlgElem.scalar 1 * prodFin (fun i => x - roots i) := by
    intro x
    rw [quarticPoly_evalAlg, AlgElem.scalar_one]
    change x ^ 4 - 2 = 1 * ((x - quarticI ^ 0 * quarticAlpha) *
      ((x - quarticI ^ 1 * quarticAlpha) *
        ((x - quarticI ^ 2 * quarticAlpha) * ((x - quarticI ^ 3 * quarticAlpha) * 1))))
    have hI2 : quarticI ^ 2 = -1 := quarticI_sq
    have hI3 : quarticI ^ 3 = -quarticI := by
      calc quarticI ^ 3 = quarticI * quarticI ^ 2 := by ring1
      _ = -quarticI := by rw [hI2]; ring1
    rw [pow_zero, pow_one, hI2, hI3]
    calc x ^ 4 - 2 = x ^ 4 - quarticAlpha ^ 4 := by rw [quarticAlpha_pow4]
    _ = 1 * ((x - 1 * quarticAlpha) * ((x - quarticI * quarticAlpha) *
          ((x - -1 * quarticAlpha) * ((x - -quarticI * quarticAlpha) * 1)))) +
        quarticAlpha ^ 2 * (quarticI ^ 2 + 1) * (x ^ 2 - quarticAlpha ^ 2) := by ring1
    _ = 1 * ((x - 1 * quarticAlpha) * ((x - quarticI * quarticAlpha) *
          ((x - -1 * quarticAlpha) * ((x - -quarticI * quarticAlpha) * 1)))) := by rw [hI2]; ring1
  exact solvable_galois_splits_in_radical_tower charZero_rational quarticField quarticAutoGroup
    quarticAutoGroup_isGalois quarticAutoGroup_solvable quarticPoly 1 roots hSplit

/-- Compiled denominator-free `RadicalFormula` for `X^4 - 2` (`D_4`) with universal branch soundness. -/
theorem benchmark_quartic_D4_formula_sound {V : Type u} (R : RingEval V) :
    let res := solvable_galois_to_radicalFormula.{u} quarticField quarticAutoGroup
      quarticAutoGroup_isGalois quarticAutoGroup_solvable quarticPoly quarticAlpha
      (by have h := quarticRoot_is_root 0; rw [pow_zero, one_mul] at h; exact h)
    ∀ u : Fin res.1 → V,
      res.2.1.tower.ValidIn R.toEvalStructure Fin.elim0 u →
      (∃ val : V, res.2.1.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
      (∀ val : V, res.2.1.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val →
        R.isZero (evalDensePolyRing R quarticPoly val)) :=
  fun u hValid =>
    (solvable_galois_to_radicalFormula.{u} quarticField quarticAutoGroup
      quarticAutoGroup_isGalois quarticAutoGroup_solvable quarticPoly quarticAlpha
      (by have h := quarticRoot_is_root 0; rw [pow_zero, one_mul] at h; exact h)).2.2 R u hValid

/-- Non-`ℚ` characteristic-zero base-field benchmark: `X^4 - 2` directly over `ℚ(i)` (`C_4`),
exercising `solvable_galois_splits_in_radical_tower` over `K = AlgElem Qi.toFinAlgebra`. -/
private def quarticQiAlpha : AlgElem quarticTopExt.toFinAlgebra :=
  monogenicGen (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
    quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred

private theorem quarticQiAlpha_pow4 :
    quarticQiAlpha ^ 4 = AlgElem.scalar (A := quarticTopExt.toFinAlgebra) (AlgElem.scalar 2) := by
  have h0 := evalPolyAlg_monogenicGen (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
    quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred
  change ((((((0 * quarticQiAlpha + AlgElem.scalar (AlgElem.scalar 1)) * quarticQiAlpha +
    AlgElem.scalar (AlgElem.scalar 0)) * quarticQiAlpha + AlgElem.scalar (AlgElem.scalar 0)) *
    quarticQiAlpha + AlgElem.scalar (AlgElem.scalar 0)) * quarticQiAlpha +
    AlgElem.scalar (AlgElem.scalar (-2)))) = 0 at h0
  rw [AlgElem.scalar_one, AlgElem.scalar_one, AlgElem.scalar_zero, AlgElem.scalar_zero,
    AlgElem.scalar_neg, AlgElem.scalar_neg] at h0
  calc quarticQiAlpha ^ 4
      = (((((0 * quarticQiAlpha + 1) * quarticQiAlpha + 0) * quarticQiAlpha + 0) *
          quarticQiAlpha + 0) * quarticQiAlpha + -AlgElem.scalar (AlgElem.scalar 2)) +
        AlgElem.scalar (AlgElem.scalar 2) := by ring1
  _ = AlgElem.scalar (AlgElem.scalar 2) := by rw [h0, zero_add]

private theorem quarticPolyQi_evalAlg (x : AlgElem quarticTopExt.toFinAlgebra) :
    evalPolyAlg quarticPolyQi x = x ^ 4 - AlgElem.scalar (AlgElem.scalar 2) := by
  change (((((0 * x + AlgElem.scalar (AlgElem.scalar 1)) * x + AlgElem.scalar (AlgElem.scalar 0)) *
    x + AlgElem.scalar (AlgElem.scalar 0)) * x + AlgElem.scalar (AlgElem.scalar 0)) * x +
    AlgElem.scalar (AlgElem.scalar (-2))) = x ^ 4 - AlgElem.scalar (AlgElem.scalar 2)
  rw [AlgElem.scalar_one, AlgElem.scalar_one, AlgElem.scalar_zero, AlgElem.scalar_zero,
    AlgElem.scalar_neg, AlgElem.scalar_neg]
  ring1

private def quarticQiAut (g : Fin 4) : AlgHom quarticTopExt.toFinAlgebra quarticTopExt.toFinAlgebra :=
  monogenicHom (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
    quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred
    (AlgElem.scalar (iGen ^ g.val) * quarticQiAlpha) (by
      rw [quarticPolyQi_evalAlg]
      have hi4 : iGen ^ 4 = 1 := by
        calc iGen ^ 4 = (iGen ^ 2) ^ 2 := by ring1
        _ = (-1) ^ 2 := by rw [iGen_sq_eq]
        _ = 1 := by ring1
      have hPow : (iGen ^ g.val) ^ 4 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hi4, one_pow]
      have hMulPow4 : ∀ u v : AlgElem quarticTopExt.toFinAlgebra, (u * v) ^ 4 = u ^ 4 * v ^ 4 :=
        fun _ _ => by ring1
      calc (AlgElem.scalar (iGen ^ g.val) * quarticQiAlpha) ^ 4 - AlgElem.scalar (AlgElem.scalar 2)
          = AlgElem.scalar (iGen ^ g.val) ^ 4 * quarticQiAlpha ^ 4 - AlgElem.scalar (AlgElem.scalar 2) := by
            rw [hMulPow4]
      _ = AlgElem.scalar ((iGen ^ g.val) ^ 4) * quarticQiAlpha ^ 4 - AlgElem.scalar (AlgElem.scalar 2) := by
            rw [← AlgElem.scalar_pow]
      _ = 0 := by rw [hPow, AlgElem.scalar_one, quarticQiAlpha_pow4]; ring1)

private theorem quarticQiAut_gen (g : Fin 4) :
    (quarticQiAut g).toFun quarticQiAlpha = AlgElem.scalar (iGen ^ g.val) * quarticQiAlpha :=
  monogenicHom_gen (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
    quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred _ _

private def quarticQiAutoGroup : AutoGroup quarticTopExt where
  order := 4
  order_pos := by decide
  id := ⟨0, by decide⟩
  mul a b := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  inv a := ⟨(4 - a.val % 4) % 4, Nat.mod_lt _ (by decide)⟩
  mul_assoc a b c := Fin.ext (by
    change ((a.val + b.val) % 4 + c.val) % 4 = (a.val + (b.val + c.val) % 4) % 4; omega0)
  id_mul a := Fin.ext (by change (0 + a.val) % 4 = a.val; omega0)
  mul_id a := Fin.ext (by change (a.val + 0) % 4 = a.val; omega0)
  mul_inv a := Fin.ext (by change (a.val + (4 - a.val % 4) % 4) % 4 = 0; omega0)
  inv_mul a := Fin.ext (by change ((4 - a.val % 4) % 4 + a.val) % 4 = 0; omega0)
  aut := quarticQiAut
  laws := {
    aut_id := monogenicHom_ext (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
      quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred
      (quarticQiAut ⟨0, by decide⟩) (AlgHom.id _) (by
        change (quarticQiAut ⟨0, by decide⟩).toFun quarticQiAlpha = quarticQiAlpha
        rw [quarticQiAut_gen, pow_zero, AlgElem.scalar_one, one_mul])
    aut_mul := fun (a b : Fin 4) => monogenicHom_ext (charZero_finFieldExt charZero_rational Qi) quarticPolyQi
      quarticPolyQi_isZero_false quarticPolyQi_deg_ge_one quarticPolyQi_irred
      (quarticQiAut ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩)
      ((quarticQiAut a).comp (quarticQiAut b)) (by
        change (quarticQiAut ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩).toFun quarticQiAlpha =
          (quarticQiAut a).toFun ((quarticQiAut b).toFun quarticQiAlpha)
        rw [quarticQiAut_gen, quarticQiAut_gen, (quarticQiAut a).map_mul,
          (quarticQiAut a).map_scalar, quarticQiAut_gen]
        have hMod : iGen ^ ((a.val + b.val) % 4) = iGen ^ a.val * iGen ^ b.val := by
          have hi4 : iGen ^ 4 = 1 := by
            calc iGen ^ 4 = (iGen ^ 2) ^ 2 := by ring1
            _ = (-1) ^ 2 := by rw [iGen_sq_eq]
            _ = 1 := by ring1
          have hDiv : a.val + b.val = 4 * ((a.val + b.val) / 4) + (a.val + b.val) % 4 := by omega0
          calc iGen ^ ((a.val + b.val) % 4)
              = (iGen ^ 4) ^ ((a.val + b.val) / 4) * iGen ^ ((a.val + b.val) % 4) := by
                rw [hi4, one_pow, one_mul]
          _ = iGen ^ (4 * ((a.val + b.val) / 4) + (a.val + b.val) % 4) := by
                rw [← pow_mul, ← pow_add]
          _ = iGen ^ (a.val + b.val) := by rw [← hDiv]
          _ = iGen ^ a.val * iGen ^ b.val := pow_add iGen a.val b.val
        rw [hMod, AlgElem.scalar_mul]; ring1)
    faithful := fun (g h : Fin 4) hEq => by
      have hGen := hEq quarticQiAlpha
      change (quarticQiAut g).toFun quarticQiAlpha = (quarticQiAut h).toFun quarticQiAlpha at hGen
      rw [quarticQiAut_gen, quarticQiAut_gen] at hGen
      have hAlphaNz : quarticQiAlpha ≠ 0 := by
        intro hZ
        have h2 := quarticQiAlpha_pow4
        rw [hZ] at h2
        have h0 : (AlgElem.scalar (A := quarticTopExt.toFinAlgebra) (AlgElem.scalar 2)) = 0 := by
          calc AlgElem.scalar (AlgElem.scalar 2) = (0 : AlgElem quarticTopExt.toFinAlgebra) ^ 4 := h2.symm
          _ = 0 := by ring1
        have h2Eq : (2 : AlgElem Qi.toFinAlgebra) = 0 := by
          have hS := quarticTopExt.scalar_injective (h0.trans (AlgElem.scalar_zero.symm))
          rwa [algElem_scalar_two] at hS
        exact charZero_finFieldExt charZero_rational Qi 2 (by decide) h2Eq
      have hSc : AlgElem.scalar (A := quarticTopExt.toFinAlgebra) (iGen ^ g.val) =
          AlgElem.scalar (iGen ^ h.val) := by
        calc AlgElem.scalar (iGen ^ g.val)
            = (AlgElem.scalar (iGen ^ g.val) * quarticQiAlpha) * quarticQiAlpha⁻¹ := by
              rw [mul_assoc, ExplicitField.mul_inv_cancel _ hAlphaNz, mul_one]
        _ = (AlgElem.scalar (iGen ^ h.val) * quarticQiAlpha) * quarticQiAlpha⁻¹ := by rw [hGen]
        _ = AlgElem.scalar (iGen ^ h.val) := by
              rw [mul_assoc, ExplicitField.mul_inv_cancel _ hAlphaNz, mul_one]
      have hiEq : iGen ^ g.val = iGen ^ h.val := quarticTopExt.scalar_injective hSc
      have h1NeM1 : (1 : AlgElem Qi.toFinAlgebra) ≠ -1 := by
        intro h1
        exact charZero_finFieldExt charZero_rational Qi 2 (by decide) (by
          calc (2 : AlgElem Qi.toFinAlgebra) = 1 + 1 := by ring1
          _ = 1 + (-1) := by rw [← h1]
          _ = 0 := by ring1)
      have hINe1 : iGen ≠ 1 := by
        intro h1
        have h2 : (-1 : AlgElem Qi.toFinAlgebra) = 1 := by
          calc (-1 : AlgElem Qi.toFinAlgebra) = iGen ^ 2 := iGen_sq_eq.symm
          _ = 1 ^ 2 := by rw [h1]
          _ = 1 := by ring1
        exact h1NeM1 h2.symm
      have hINeM1 : iGen ≠ -1 := by
        intro h1
        have h2 : (-1 : AlgElem Qi.toFinAlgebra) = 1 := by
          calc (-1 : AlgElem Qi.toFinAlgebra) = iGen ^ 2 := iGen_sq_eq.symm
          _ = (-1) ^ 2 := by rw [h1]
          _ = 1 := by ring1
        exact h1NeM1 h2.symm
      have hINeNegI : iGen ≠ -iGen := by
        intro h1
        have h2i : (2 : AlgElem Qi.toFinAlgebra) * iGen = 0 := by
          calc (2 : AlgElem Qi.toFinAlgebra) * iGen = iGen + iGen := by ring1
          _ = iGen + (-iGen) := by nth_rewrite 2 [h1]; rfl
          _ = 0 := by ring1
        have h2Nz : (2 : AlgElem Qi.toFinAlgebra) ≠ 0 := charZero_finFieldExt charZero_rational Qi 2 (by decide)
        have hi0 : iGen = 0 := by
          calc iGen = (2 : AlgElem Qi.toFinAlgebra)⁻¹ * (2 * iGen) := by
                rw [← mul_assoc, mul_comm _ (2 : AlgElem Qi.toFinAlgebra),
                  ExplicitField.mul_inv_cancel _ h2Nz, one_mul]
          _ = 0 := by rw [h2i, mul_zero]
        exact one_ne_zero_of_charZero (charZero_finFieldExt charZero_rational Qi) (by
          calc (1 : AlgElem Qi.toFinAlgebra) = -(iGen ^ 2) := by rw [iGen_sq_eq]; ring1
          _ = 0 := by rw [hi0]; ring1)
      have hi3 : iGen ^ 3 = -iGen := by
        calc iGen ^ 3 = iGen * iGen ^ 2 := by ring1
        _ = -iGen := by rw [iGen_sq_eq]; ring1
      rcases g with ⟨gv, hgv⟩; rcases h with ⟨hv, hhv⟩
      apply Fin.ext; dsimp only at hiEq ⊢
      match gv with
      | 0 =>
          match hv with
          | 0 => rfl
          | 1 => rw [pow_zero, pow_one] at hiEq; exact False.elim (hINe1 hiEq.symm)
          | 2 => rw [pow_zero, iGen_sq_eq] at hiEq; exact False.elim (h1NeM1 hiEq)
          | 3 => rw [pow_zero, hi3] at hiEq; exact False.elim (hINeM1 (by
              calc iGen = -(-iGen) := by ring1
              _ = -1 := by rw [← hiEq]))
          | _ + 4 => exact False.elim (by omega0)
      | 1 =>
          match hv with
          | 0 => rw [pow_one, pow_zero] at hiEq; exact False.elim (hINe1 hiEq)
          | 1 => rfl
          | 2 => rw [pow_one, iGen_sq_eq] at hiEq; exact False.elim (hINeM1 hiEq)
          | 3 => rw [pow_one, hi3] at hiEq; exact False.elim (hINeNegI hiEq)
          | _ + 4 => exact False.elim (by omega0)
      | 2 =>
          match hv with
          | 0 => rw [iGen_sq_eq, pow_zero] at hiEq; exact False.elim (h1NeM1 hiEq.symm)
          | 1 => rw [iGen_sq_eq, pow_one] at hiEq; exact False.elim (hINeM1 hiEq.symm)
          | 2 => rfl
          | 3 => rw [iGen_sq_eq, hi3] at hiEq; exact False.elim (hINe1 (by
              calc iGen = -(-iGen) := by ring1
              _ = -(-1) := by rw [← hiEq]
              _ = 1 := by ring1))
          | _ + 4 => exact False.elim (by omega0)
      | 3 =>
          match hv with
          | 0 => rw [hi3, pow_zero] at hiEq; exact False.elim (hINeM1 (by
              calc iGen = -(-iGen) := by ring1
              _ = -1 := by rw [hiEq]))
          | 1 => rw [hi3, pow_one] at hiEq; exact False.elim (hINeNegI hiEq.symm)
          | 2 => rw [hi3, iGen_sq_eq] at hiEq; exact False.elim (hINe1 (by
              calc iGen = -(-iGen) := by ring1
              _ = -(-1) := by rw [hiEq]
              _ = 1 := by ring1))
          | 3 => rfl
          | _ + 4 => exact False.elim (by omega0)
      | _ + 4 => exact False.elim (by omega0)
  }

private theorem quarticQiAutoGroup_isGalois : quarticQiAutoGroup.IsGalois :=
  (AutoGroup.isGalois_iff_order_eq (charZero_finFieldExt charZero_rational Qi) quarticQiAutoGroup).mpr (by
    change 4 = quarticPolyQi.natDegree
    exact quarticPolyQi_natDegree.symm)

private theorem quarticQiAutoGroup_solvable :
    Action.Trivial (derivedAt quarticQiAutoGroup.regularAction 1) :=
  FinGroup.abelian_derivedAt_one_trivial quarticQiAutoGroup.toFinGroup (fun a b => Fin.ext (by
    change (a.val + b.val) % 4 = (b.val + a.val) % 4; omega0))

/-- Non-`ℚ` base-field benchmark: `X^4 - 2 ∈ ℚ(i)[X]` splits completely into its 4 distinct roots
inside a `PureRadicalTower` directly over `ℚ(i)` via `solvable_galois_splits_in_radical_tower`. -/
theorem benchmark_quartic_over_Qi_splits :
    let roots : Fin 4 → AlgElem quarticTopExt.toFinAlgebra :=
      fun k => AlgElem.scalar (iGen ^ k.val) * quarticQiAlpha
    let res := solvable_galois_radical_tower (charZero_finFieldExt charZero_rational Qi) quarticTopExt
      quarticQiAutoGroup quarticQiAutoGroup_isGalois quarticQiAutoGroup_solvable
    let A := res.2.2.1
    let ι := res.2.2.2.2
    (∀ x : AlgElem A, evalPolyAlg quarticPolyQi x =
      AlgElem.scalar 1 * prodFin (fun i => x - ι.toFun (roots i))) ∧
    (∀ i : Fin 4, evalPolyAlg quarticPolyQi (ι.toFun (roots i)) = 0) ∧
    (∀ i j : Fin 4, ι.toFun (roots i) = ι.toFun (roots j) → roots i = roots j) := by
  let roots : Fin 4 → AlgElem quarticTopExt.toFinAlgebra :=
    fun k => AlgElem.scalar (iGen ^ k.val) * quarticQiAlpha
  have hSplit : ∀ x : AlgElem quarticTopExt.toFinAlgebra,
      evalPolyAlg quarticPolyQi x = AlgElem.scalar 1 * prodFin (fun i => x - roots i) := by
    intro x
    rw [quarticPolyQi_evalAlg, AlgElem.scalar_one]
    let iE : AlgElem quarticTopExt.toFinAlgebra := AlgElem.scalar iGen
    have hiE2 : iE ^ 2 = -1 := by
      dsimp only [iE]
      rw [← AlgElem.scalar_pow, iGen_sq_eq, AlgElem.scalar_neg, AlgElem.scalar_one]
    have hR0 : roots ⟨0, by decide⟩ = quarticQiAlpha := by
      change AlgElem.scalar (iGen ^ 0) * quarticQiAlpha = quarticQiAlpha
      rw [pow_zero, AlgElem.scalar_one, one_mul]
    have hR1 : roots ⟨1, by decide⟩ = iE * quarticQiAlpha := by
      change AlgElem.scalar (iGen ^ 1) * quarticQiAlpha = iE * quarticQiAlpha
      rw [pow_one]
    have hR2 : roots ⟨2, by decide⟩ = -quarticQiAlpha := by
      change AlgElem.scalar (iGen ^ 2) * quarticQiAlpha = -quarticQiAlpha
      rw [iGen_sq_eq, AlgElem.scalar_neg, AlgElem.scalar_one]; ring1
    have hR3 : roots ⟨3, by decide⟩ = -(iE * quarticQiAlpha) := by
      change AlgElem.scalar (iGen ^ 3) * quarticQiAlpha = -(iE * quarticQiAlpha)
      have h3 : iGen ^ 3 = -iGen := by
        calc iGen ^ 3 = iGen * iGen ^ 2 := by ring1
        _ = -iGen := by rw [iGen_sq_eq]; ring1
      rw [h3, AlgElem.scalar_neg]; ring1
    change x ^ 4 - AlgElem.scalar (AlgElem.scalar 2) =
      1 * ((x - roots ⟨0, by decide⟩) * ((x - roots ⟨1, by decide⟩) *
        ((x - roots ⟨2, by decide⟩) * ((x - roots ⟨3, by decide⟩) * 1))))
    rw [hR0, hR1, hR2, hR3]
    calc x ^ 4 - AlgElem.scalar (AlgElem.scalar 2)
        = x ^ 4 - quarticQiAlpha ^ 4 := by rw [quarticQiAlpha_pow4]
    _ = 1 * ((x - quarticQiAlpha) * ((x - iE * quarticQiAlpha) *
          ((x - -quarticQiAlpha) * ((x - -(iE * quarticQiAlpha)) * 1)))) +
        quarticQiAlpha ^ 2 * (iE ^ 2 + 1) * (x ^ 2 - quarticQiAlpha ^ 2) := by ring1
    _ = 1 * ((x - quarticQiAlpha) * ((x - iE * quarticQiAlpha) *
          ((x - -quarticQiAlpha) * ((x - -(iE * quarticQiAlpha)) * 1)))) := by rw [hiE2]; ring1
  exact solvable_galois_splits_in_radical_tower (charZero_finFieldExt charZero_rational Qi) quarticTopExt
    quarticQiAutoGroup quarticQiAutoGroup_isGalois quarticQiAutoGroup_solvable quarticPolyQi 1 roots hSplit

/-! ## Section 5: Benchmark 5 — `X^5 - 2` (`F_20 = C_5 ⋊ C_4`, order 20 — solvable quintic) -/

/-- The 5th cyclotomic polynomial `Φ_5(X) = X^4 + X^3 + X^2 + X + 1` over `ℚ`. -/
private def phi5Poly : DensePolynomial Rational := ⟨[1, 1, 1, 1, 1]⟩

private theorem phi5Poly_eval (x : Rational) :
    phi5Poly.eval x = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  change (((((0 * x + 1) * x + 1) * x + 1) * x + 1) * x + 1) = _; ring1

private theorem phi5Poly_irred : PolyIrreducible phi5Poly := by
  have h5 := polySumOnes_irred prime_five
  have hEq : ∀ x : Rational, phi5Poly.eval x = (polySumOnes 5).eval x := fun _ => rfl
  intro a b haNz hbNz hFac
  exact h5 a b haNz hbNz (fun x => (hEq x).symm.trans (hFac x))

/-- Explicit 5th cyclotomic field `ℚ(ζ_5) = ℚ[X]/(Φ_5(X))` of degree 4 over `ℚ`. -/
private abbrev K5Field : FinFieldExt Rational phi5Poly.natDegree :=
  monogenicFieldExt charZero_rational phi5Poly (by decide +kernel) (by decide +kernel) phi5Poly_irred

private def zeta5 : AlgElem K5Field.toFinAlgebra :=
  monogenicGen charZero_rational phi5Poly (by decide +kernel) (by decide +kernel) phi5Poly_irred

private theorem zeta5_sum : zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1 = 0 := by
  have h := evalPolyAlg_monogenicGen charZero_rational phi5Poly
    (by decide +kernel) (by decide +kernel) phi5Poly_irred
  change (((((0 * zeta5 + AlgElem.scalar 1) * zeta5 + AlgElem.scalar 1) * zeta5 +
    AlgElem.scalar 1) * zeta5 + AlgElem.scalar 1) * zeta5 + AlgElem.scalar 1) = 0 at h
  rw [AlgElem.scalar_one] at h
  calc zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1
      = (((((0 * zeta5 + 1) * zeta5 + 1) * zeta5 + 1) * zeta5 + 1) * zeta5 + 1) := by ring1
  _ = 0 := h

private theorem zeta5_pow5 : zeta5 ^ 5 = 1 := by
  calc zeta5 ^ 5 = (zeta5 - 1) * (zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1) + 1 := by ring1
  _ = 1 := by rw [zeta5_sum]; ring1

private theorem zeta5_pow_mod5 (k : Nat) : zeta5 ^ k = zeta5 ^ (k % 5) := by
  have hD := Purelib.Data.Nat.Division.mod_add_div k 5
  conv_lhs => rw [← hD, pow_add, pow_mul, zeta5_pow5, one_pow, mul_one]

private def pow2Mod5Nat : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => 3

private theorem zeta5_pow_root (b : Fin 4) : evalPolyAlg phi5Poly (zeta5 ^ pow2Mod5Nat b.val) = 0 := by
  have hEval : ∀ y : AlgElem K5Field.toFinAlgebra,
      evalPolyAlg phi5Poly y = y ^ 4 + y ^ 3 + y ^ 2 + y + 1 := fun y => by
    change (((((0 * y + AlgElem.scalar 1) * y + AlgElem.scalar 1) * y +
      AlgElem.scalar 1) * y + AlgElem.scalar 1) * y + AlgElem.scalar 1) = _
    rw [AlgElem.scalar_one]; ring1
  rw [hEval]
  rcases b with ⟨bv, hbv⟩
  match bv with
  | 0 =>
      change (zeta5 ^ 1) ^ 4 + (zeta5 ^ 1) ^ 3 + (zeta5 ^ 1) ^ 2 + zeta5 ^ 1 + 1 = 0
      rw [pow_one]; exact zeta5_sum
  | 1 =>
      change (zeta5 ^ 2) ^ 4 + (zeta5 ^ 2) ^ 3 + (zeta5 ^ 2) ^ 2 + zeta5 ^ 2 + 1 = 0
      calc (zeta5 ^ 2) ^ 4 + (zeta5 ^ 2) ^ 3 + (zeta5 ^ 2) ^ 2 + zeta5 ^ 2 + 1
          = (zeta5 ^ 5 - 1) * (zeta5 ^ 3 + zeta5) +
              (zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1) := by ring1
      _ = 0 := by rw [zeta5_pow5, zeta5_sum]; ring1
  | 2 =>
      change (zeta5 ^ 4) ^ 4 + (zeta5 ^ 4) ^ 3 + (zeta5 ^ 4) ^ 2 + zeta5 ^ 4 + 1 = 0
      calc (zeta5 ^ 4) ^ 4 + (zeta5 ^ 4) ^ 3 + (zeta5 ^ 4) ^ 2 + zeta5 ^ 4 + 1
          = (zeta5 ^ 5 - 1) * (zeta5 ^ 11 + zeta5 ^ 7 + zeta5 ^ 6 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5) +
              (zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1) := by ring1
      _ = 0 := by rw [zeta5_pow5, zeta5_sum]; ring1
  | 3 =>
      change (zeta5 ^ 3) ^ 4 + (zeta5 ^ 3) ^ 3 + (zeta5 ^ 3) ^ 2 + zeta5 ^ 3 + 1 = 0
      calc (zeta5 ^ 3) ^ 4 + (zeta5 ^ 3) ^ 3 + (zeta5 ^ 3) ^ 2 + zeta5 ^ 3 + 1
          = (zeta5 ^ 5 - 1) * (zeta5 ^ 7 + zeta5 ^ 4 + zeta5 ^ 2 + zeta5) +
              (zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1) := by ring1
      _ = 0 := by rw [zeta5_pow5, zeta5_sum]; ring1
  | _ + 4 => exact False.elim (by omega0)

private def k5Aut (b : Fin 4) : AlgHom K5Field.toFinAlgebra K5Field.toFinAlgebra :=
  monogenicHom charZero_rational phi5Poly (by decide +kernel) (by decide +kernel) phi5Poly_irred
    (zeta5 ^ pow2Mod5Nat b.val) (zeta5_pow_root b)

private theorem k5Aut_gen (b : Fin 4) : (k5Aut b).toFun zeta5 = zeta5 ^ pow2Mod5Nat b.val :=
  monogenicHom_gen charZero_rational phi5Poly (by decide +kernel) (by decide +kernel) phi5Poly_irred _ _

/-- Linear independence of `1, ζ_5, ζ_5^2, ζ_5^3` over `ℚ`. -/
private theorem zeta5_lin_indep (c0 c1 c2 c3 : Rational)
    (h : AlgElem.scalar c0 + AlgElem.scalar c1 * zeta5 +
      AlgElem.scalar c2 * zeta5 ^ 2 + AlgElem.scalar c3 * zeta5 ^ 3 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  let p : DensePolynomial Rational := ⟨[c3, c2, c1, c0]⟩
  have hpAt : evalPolyAlg p zeta5 = 0 := by
    change ((((0 * zeta5 + AlgElem.scalar c3) * zeta5 + AlgElem.scalar c2) * zeta5 +
      AlgElem.scalar c1) * zeta5 + AlgElem.scalar c0) = 0
    calc ((((0 * zeta5 + AlgElem.scalar c3) * zeta5 + AlgElem.scalar c2) * zeta5 +
            AlgElem.scalar c1) * zeta5 + AlgElem.scalar c0)
        = AlgElem.scalar c0 + AlgElem.scalar c1 * zeta5 +
            AlgElem.scalar c2 * zeta5 ^ 2 + AlgElem.scalar c3 * zeta5 ^ 3 := by ring1
    _ = 0 := h
  have hpZ : p.isZero = true := by
    cases hz : p.isZero with
    | true => rfl
    | false =>
        exfalso
        have hpDeg : p.natDegree ≤ 3 := by
          have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hz
          have hLe := DensePolynomial.degreeCount_le_coeffs_length p
          change p.degreeCount ≤ 4 at hLe; omega0
        let res := Purelib.Polynomial.Dense.GCD.extendedGCD p phi5Poly
        have hGcdNz : res.gcd.isZero = false := res.nonzero (Or.inl hz)
        have hQFNz : res.qFactor.isZero = false := by
          cases hq : res.qFactor.isZero with
          | false => rfl
          | true =>
              exfalso
              have h0 : ∀ x, phi5Poly.eval x = 0 := fun x => by
                rw [res.qIdentity x, DensePolynomial.eval_eq_zero_of_isZero hq x, mul_zero]
              have hZ := charZero_isZero_of_eval_zero charZero_rational h0
              have h5Nz : phi5Poly.isZero = false := by decide +kernel
              rw [hZ] at h5Nz; exact Bool.noConfusion h5Nz
        have hG0 : res.gcd.natDegree = 0 := by
          rcases phi5Poly_irred res.gcd res.qFactor hGcdNz hQFNz res.qIdentity with hG | hQ
          · exact hG
          · exfalso
            have hNorm := charZero_normalize_eq_of_eval_eq charZero_rational (fun x =>
              (res.qIdentity x).trans (DensePolynomial.eval_mul res.gcd res.qFactor x).symm)
            have hMDeg : phi5Poly.natDegree = res.gcd.natDegree + res.qFactor.natDegree := by
              rw [← DensePolynomial.natDegree_normalize phi5Poly, hNorm, DensePolynomial.natDegree_normalize]
              exact charZero_natDegree_mul hGcdNz hQFNz
            have h5D : phi5Poly.natDegree = 4 := by decide +kernel
            have hLe := res.degreeLeLeft hz
            omega0
        have hGConst : res.gcd = DensePolynomial.constant res.gcd.leadingCoeff :=
          res.normalized.symm.trans
            (DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hGcdNz hG0)
        have hIdAt : evalPolyAlg res.gcd zeta5 = evalPolyAlg (res.left * p + res.right * phi5Poly) zeta5 := by
          have hN := charZero_normalize_eq_of_eval_eq charZero_rational
            (p := res.gcd) (q := res.left * p + res.right * phi5Poly) (fun x => by
              rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
              exact res.identity x)
          rw [← evalPolyAlg_normalize res.gcd zeta5, hN, evalPolyAlg_normalize]
        have hPhi0 : evalPolyAlg phi5Poly zeta5 = 0 :=
          evalPolyAlg_monogenicGen charZero_rational phi5Poly (by decide +kernel) (by decide +kernel) phi5Poly_irred
        rw [hGConst, evalPolyAlg_constant, evalPolyAlg_add, evalPolyAlg_mul, evalPolyAlg_mul,
          hpAt, hPhi0, mul_zero, mul_zero, add_zero] at hIdAt
        have hLCNz : res.gcd.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hGcdNz
        rw [← AlgElem.scalar_zero] at hIdAt
        exact hLCNz (K5Field.scalar_injective hIdAt)
  have hEval0 : ∀ x : Rational, c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0 := fun x => by
    have h0 := DensePolynomial.eval_eq_zero_of_isZero hpZ x
    change ((((0 * x + c3) * x + c2) * x + c1) * x + c0) = 0 at h0
    calc c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = ((((0 * x + c3) * x + c2) * x + c1) * x + c0) := by ring1
    _ = 0 := h0
  have he0 := hEval0 0; have he1 := hEval0 1; have hem1 := hEval0 (-1); have he2 := hEval0 2
  have hc0 : c0 = 0 := by
    calc c0 = c3 * 0 ^ 3 + c2 * 0 ^ 2 + c1 * 0 + c0 := by ring1
    _ = 0 := he0
  have h2c2 : 2 * c2 = 0 := by
    calc 2 * c2 = (c3 * 1 ^ 3 + c2 * 1 ^ 2 + c1 * 1 + c0) +
          (c3 * (-1) ^ 3 + c2 * (-1) ^ 2 + c1 * (-1) + c0) - 2 * c0 := by ring1
    _ = 0 := by rw [he1, hem1, hc0]; ring1
  have h2Nz : (2 : Rational) ≠ 0 := charZero_rational 2 (by decide)
  have hc2 : c2 = 0 := by
    calc c2 = (2 : Rational)⁻¹ * (2 * c2) := by
          rw [← mul_assoc, mul_comm _ (2 : Rational), ExplicitField.mul_inv_cancel _ h2Nz, one_mul]
    _ = 0 := by rw [h2c2, mul_zero]
  have h6c3 : 6 * c3 = 0 := by
    calc 6 * c3 = (c3 * 2 ^ 3 + c2 * 2 ^ 2 + c1 * 2 + c0) -
          2 * (c3 * 1 ^ 3 + c2 * 1 ^ 2 + c1 * 1 + c0) - 2 * c2 + c0 := by ring1
    _ = 0 := by rw [he2, he1, hc2, hc0]; ring1
  have h6Nz : (6 : Rational) ≠ 0 := charZero_rational 6 (by decide)
  have hc3 : c3 = 0 := by
    calc c3 = (6 : Rational)⁻¹ * (6 * c3) := by
          rw [← mul_assoc, mul_comm _ (6 : Rational), ExplicitField.mul_inv_cancel _ h6Nz, one_mul]
    _ = 0 := by rw [h6c3, mul_zero]
  have hc1 : c1 = 0 := by
    calc c1 = (c3 * 1 ^ 3 + c2 * 1 ^ 2 + c1 * 1 + c0) - c3 - c2 - c0 := by ring1
    _ = 0 := by rw [he1, hc3, hc2, hc0]; ring1
  exact ⟨hc0, hc1, hc2, hc3⟩

private theorem zeta5_pow_inj {a b : Nat} (ha : a < 5) (hb : b < 5)
    (hEq : zeta5 ^ a = zeta5 ^ b) : a = b := by
  have h1Nz : (1 : Rational) ≠ 0 := one_ne_zero_of_charZero charZero_rational
  have h2Nz : (2 : Rational) ≠ 0 := charZero_rational 2 (by decide)
  have hPowSub : ∀ {k : Nat}, 1 ≤ k → k < 5 → zeta5 ^ k ≠ 1 := by
    intro k hk1 hk5 hkEq
    match k with
    | 0 => omega0
    | 1 =>
        have h0 : AlgElem.scalar (-1) + AlgElem.scalar 1 * zeta5 +
            AlgElem.scalar 0 * zeta5 ^ 2 + AlgElem.scalar 0 * zeta5 ^ 3 = 0 := by
          rw [AlgElem.scalar_neg, AlgElem.scalar_one, AlgElem.scalar_zero]
          rw [pow_one] at hkEq; rw [hkEq]; ring1
        exact h1Nz (zeta5_lin_indep (-1) 1 0 0 h0).2.1
    | 2 =>
        have h0 : AlgElem.scalar (-1) + AlgElem.scalar 0 * zeta5 +
            AlgElem.scalar 1 * zeta5 ^ 2 + AlgElem.scalar 0 * zeta5 ^ 3 = 0 := by
          rw [AlgElem.scalar_neg, AlgElem.scalar_one, AlgElem.scalar_zero, hkEq]; ring1
        exact h1Nz (zeta5_lin_indep (-1) 0 1 0 h0).2.2.1
    | 3 =>
        have h0 : AlgElem.scalar (-1) + AlgElem.scalar 0 * zeta5 +
            AlgElem.scalar 0 * zeta5 ^ 2 + AlgElem.scalar 1 * zeta5 ^ 3 = 0 := by
          rw [AlgElem.scalar_neg, AlgElem.scalar_one, AlgElem.scalar_zero, hkEq]; ring1
        exact h1Nz (zeta5_lin_indep (-1) 0 0 1 h0).2.2.2
    | 4 =>
        have h0 : AlgElem.scalar 2 + AlgElem.scalar 1 * zeta5 +
            AlgElem.scalar 1 * zeta5 ^ 2 + AlgElem.scalar 1 * zeta5 ^ 3 = 0 := by
          rw [algElem_scalar_two, AlgElem.scalar_one]
          calc 2 + 1 * zeta5 + 1 * zeta5 ^ 2 + 1 * zeta5 ^ 3
              = (zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1) - (zeta5 ^ 4 - 1) := by ring1
          _ = 0 := by rw [zeta5_sum, hkEq]; ring1
        exact h2Nz (zeta5_lin_indep 2 1 1 1 h0).1
    | _ + 5 => omega0
  by_cases hab : a = b
  · exact hab
  · exfalso
    have hDiff : zeta5 ^ ((a + 5 - b) % 5) = 1 := by
      have hMul : zeta5 ^ a * zeta5 ^ (5 - b) = zeta5 ^ b * zeta5 ^ (5 - b) := congrArg (· * _) hEq
      rw [← pow_add, ← pow_add] at hMul
      have hB5 : b + (5 - b) = 5 := by omega0
      rw [hB5, zeta5_pow5] at hMul
      have hA5 : a + (5 - b) = a + 5 - b := by omega0
      rw [hA5, zeta5_pow_mod5] at hMul
      exact hMul
    exact hPowSub (by omega0) (Nat.mod_lt _ (by decide)) hDiff

private theorem pow2Mod5Nat_add (b1 b2 : Nat) (h1 : b1 < 4) (h2 : b2 < 4) :
    pow2Mod5Nat ((b1 + b2) % 4) = (pow2Mod5Nat b1 * pow2Mod5Nat b2) % 5 := by
  match b1 with
  | 0 => match b2 with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega0
  | 1 => match b2 with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega0
  | 2 => match b2 with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega0
  | 3 => match b2 with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega0
  | _ + 4 => omega0

/-- Galois group `Gal(ℚ(ζ_5)/ℚ) ≅ C_4` generated by `ζ_5 ↦ ζ_5^2`. -/
private def G_K5 : AutoGroup K5Field where
  order := 4
  order_pos := by decide
  mul a b := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  id := ⟨0, by decide⟩
  inv a := ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  mul_assoc a b c := Fin.ext (by
    change (((a.val + b.val) % 4 + c.val) % 4) = ((a.val + (b.val + c.val) % 4) % 4); omega0)
  id_mul a := Fin.ext (by change (0 + a.val) % 4 = a.val; omega0)
  mul_id a := Fin.ext (by change (a.val + 0) % 4 = a.val; omega0)
  mul_inv a := Fin.ext (by change (a.val + (4 - a.val) % 4) % 4 = 0; omega0)
  inv_mul a := Fin.ext (by change ((4 - a.val) % 4 + a.val) % 4 = 0; omega0)
  aut := k5Aut
  laws := {
    aut_id := fun x =>
      monogenicHom_ext charZero_rational phi5Poly (by decide +kernel) (by decide +kernel) phi5Poly_irred
        (k5Aut ⟨0, by decide⟩) (AlgHom.id _)
        (by
          change (k5Aut ⟨0, by decide⟩).toFun zeta5 = zeta5
          rw [k5Aut_gen]; change zeta5 ^ 1 = zeta5; exact pow_one zeta5) x
    aut_mul := fun (a b : Fin 4) x =>
      monogenicHom_ext charZero_rational phi5Poly (by decide +kernel) (by decide +kernel) phi5Poly_irred
        (k5Aut ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩) ((k5Aut a).comp (k5Aut b))
        (by
          change (k5Aut ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩).toFun zeta5 =
            (k5Aut a).toFun ((k5Aut b).toFun zeta5)
          rw [k5Aut_gen, k5Aut_gen, (k5Aut a).map_pow, k5Aut_gen, ← pow_mul]
          conv_rhs => rw [zeta5_pow_mod5]
          have hExp : pow2Mod5Nat ((a.val + b.val) % 4) = (pow2Mod5Nat a.val * pow2Mod5Nat b.val) % 5 :=
            pow2Mod5Nat_add a.val b.val a.isLt b.isLt
          exact congrArg (zeta5 ^ ·) hExp) x
    faithful := fun (a b : Fin 4) hEq => by
      have hGen := hEq zeta5
      rw [k5Aut_gen, k5Aut_gen] at hGen
      have hLt : ∀ k : Fin 4, pow2Mod5Nat k.val < 5 := fun ⟨kv, _⟩ => by
        match kv with
        | 0 => change 1 < 5; omega0
        | 1 => change 2 < 5; omega0
        | 2 => change 4 < 5; omega0
        | _ + 3 => change 3 < 5; omega0
      have hP := zeta5_pow_inj (hLt a) (hLt b) hGen
      rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
      apply Fin.ext
      match av with
      | 0 => match bv with | 0 => rfl | 1 => cases hP | 2 => cases hP | 3 => cases hP | _ + 4 => omega0
      | 1 => match bv with | 0 => cases hP | 1 => rfl | 2 => cases hP | 3 => cases hP | _ + 4 => omega0
      | 2 => match bv with | 0 => cases hP | 1 => cases hP | 2 => rfl | 3 => cases hP | _ + 4 => omega0
      | 3 => match bv with | 0 => cases hP | 1 => cases hP | 2 => cases hP | 3 => rfl | _ + 4 => omega0
      | _ + 4 => omega0
  }

private theorem G_K5_isGalois : G_K5.IsGalois :=
  AutoGroup.isGalois_of_order_eq charZero_rational G_K5 rfl

/-- The solvable quintic `X^5 - 2` over `ℚ`. -/
private def quinticPoly : DensePolynomial Rational := ⟨[1, 0, 0, 0, 0, -2]⟩

private theorem quinticPoly_eval (x : Rational) : quinticPoly.eval x = x ^ 5 - 2 := by
  change ((((((0 * x + 1) * x + 0) * x + 0) * x + 0) * x + 0) * x + (-2)) = x ^ 5 - 2; ring1

private theorem quinticPoly_evalAlg {d : Nat} {A : FinAlgebra Rational d} (x : AlgElem A) :
    evalPolyAlg quinticPoly x = x ^ 5 - 2 := by
  change ((((((0 * x + AlgElem.scalar 1) * x + AlgElem.scalar 0) * x + AlgElem.scalar 0) * x +
    AlgElem.scalar 0) * x + AlgElem.scalar 0) * x + AlgElem.scalar (-2)) = x ^ 5 - 2
  rw [AlgElem.scalar_one, AlgElem.scalar_zero, AlgElem.scalar_neg, algElem_scalar_two]; ring1

private theorem quinticPoly_irred : PolyIrreducible quinticPoly := by
  let c : Fin 6 → Int := fun k => match k.val with | 5 => 1 | 0 => -2 | _ => 0
  have hEis := eisenstein_irred prime_two (n := 5) (by decide) c rfl
    (fun k hk => by
      rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => exact ⟨-1, rfl⟩
      | 1 => exact ⟨0, rfl⟩
      | 2 => exact ⟨0, rfl⟩
      | 3 => exact ⟨0, rfl⟩
      | 4 => exact ⟨0, rfl⟩
      | n + 5 => exact False.elim (by change n + 5 < 5 at hk; omega0))
    (fun ⟨q, hq⟩ => by change (-2 : Int) = 4 * q at hq; omega0)
  have hEq : ∀ x : Rational, quinticPoly.eval x =
      (polyOfAscCoeffs (fun k : Fin 6 => (c k : Rational))).eval x := fun x => by
    rw [quinticPoly_eval, eval_polyOfAscCoeffs,
      sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
    have hZ0 : sumFin (fun i : Fin 0 => ((c i.succ.succ.succ.succ.succ.succ : Int) : Rational) *
        x ^ i.succ.succ.succ.succ.succ.succ.val) = 0 := rfl
    rw [hZ0]
    have hm2 : ((c ⟨0, by decide⟩ : Int) : Rational) = -2 := by
      change -(((1 + 1 : Int) : Rational)) = -(1 + 1)
      rw [IntCast.add]; rfl
    have hc1 : ((c ⟨1, by decide⟩ : Int) : Rational) = 0 := IntCast.cast_zero
    have hc2 : ((c ⟨2, by decide⟩ : Int) : Rational) = 0 := IntCast.cast_zero
    have hc3 : ((c ⟨3, by decide⟩ : Int) : Rational) = 0 := IntCast.cast_zero
    have hc4 : ((c ⟨4, by decide⟩ : Int) : Rational) = 0 := IntCast.cast_zero
    have hc5 : ((c ⟨5, by decide⟩ : Int) : Rational) = 1 := rfl
    change x ^ 5 - 2 =
      ((c ⟨0, by decide⟩ : Int) : Rational) * x ^ 0 +
      (((c ⟨1, by decide⟩ : Int) : Rational) * x ^ 1 +
        (((c ⟨2, by decide⟩ : Int) : Rational) * x ^ 2 +
          (((c ⟨3, by decide⟩ : Int) : Rational) * x ^ 3 +
            (((c ⟨4, by decide⟩ : Int) : Rational) * x ^ 4 +
              (((c ⟨5, by decide⟩ : Int) : Rational) * x ^ 5 + 0)))))
    rw [hm2, hc1, hc2, hc3, hc4, hc5]; ring1
  intro a b haNz hbNz hFac
  exact hEis a b haNz hbNz (fun x => (hEq x).symm.trans (hFac x))

private abbrev quinticPolyK5 : DensePolynomial (AlgElem K5Field.toFinAlgebra) :=
  mapDensePoly (AlgElem.scalar (A := K5Field.toFinAlgebra)) quinticPoly

private theorem quinticPolyK5_isZero_false : quinticPolyK5.isZero = false := by
  refine DensePolynomial.isZero_false_of_eval_ne (x := (0 : AlgElem K5Field.toFinAlgebra)) ?_
  rw [← AlgElem.scalar_zero]
  change (mapDensePoly (AlgElem.scalar (A := K5Field.toFinAlgebra)) quinticPoly).eval (AlgElem.scalar 0) ≠
    AlgElem.scalar 0
  rw [eval_mapDensePoly_scalar, quinticPoly_eval]
  intro h0
  have hRat : (0 : Rational) ^ 5 - 2 = 0 := K5Field.scalar_injective h0
  have h20 : (2 : Rational) = 0 := by
    calc (2 : Rational) = -(0 ^ 5 - 2) := by ring1
    _ = 0 := by rw [hRat]; ring1
  exact charZero_rational 2 (by decide) h20

private theorem quinticPolyK5_natDegree : quinticPolyK5.natDegree = 5 := by
  have h1Nz : (AlgElem.scalar (A := K5Field.toFinAlgebra) 1) ≠ 0 := by
    rw [AlgElem.scalar_one]; exact one_ne_zero_of_charZero (charZero_finFieldExt charZero_rational K5Field)
  have hDrop : quinticPolyK5.normalize.coeffs =
      [AlgElem.scalar 1, AlgElem.scalar 0, AlgElem.scalar 0,
       AlgElem.scalar 0, AlgElem.scalar 0, AlgElem.scalar (-2)] := by
    change ([AlgElem.scalar (A := K5Field.toFinAlgebra) 1, AlgElem.scalar 0, AlgElem.scalar 0,
      AlgElem.scalar 0, AlgElem.scalar 0, AlgElem.scalar (-2)]).dropWhile (fun c => decide (c = 0)) = _
    change (match decide (AlgElem.scalar (A := K5Field.toFinAlgebra) 1 = 0) with | true => _ | false => _) = _
    rw [decide_eq_false h1Nz]
  change quinticPolyK5.normalize.coeffs.length - 1 = 5
  rw [hDrop]; rfl

private theorem quinticPolyK5_deg_ge_one : 1 ≤ quinticPolyK5.natDegree := by
  rw [quinticPolyK5_natDegree]; decide

/-- `X^5 - 2` remains irreducible over `ℚ(ζ_5)` because `gcd(4, 5) = 1` (pure Galois-norm descent!). -/
private theorem quinticPolyK5_irred : PolyIrreducible quinticPolyK5 := by
  intro a b haNz hbNz hFac
  have hSumDeg : a.natDegree + b.natDegree = 5 := by
    have hNorm := charZero_normalize_eq_of_eval_eq (charZero_finFieldExt charZero_rational K5Field) (fun x =>
      (hFac x).trans (DensePolynomial.eval_mul a b x).symm)
    rw [← quinticPolyK5_natDegree, ← DensePolynomial.natDegree_normalize quinticPolyK5,
      hNorm, DensePolynomial.natDegree_normalize]
    exact (charZero_natDegree_mul haNz hbNz).symm
  have hj0 : K5Field.one ⟨0, by decide⟩ = 1 := by
    unfold K5Field; rw [monogenicFieldExt_one, unitVec_apply, ite_eq_left rfl]
  obtain ⟨_, _, m, _, _, hDegMul, _, _⟩ :=
    galois_norm_descent K5Field ⟨0, by decide⟩ hj0 G_K5 G_K5_isGalois
      (by decide +kernel) (by decide +kernel) quinticPoly_irred haNz hFac
  change 4 * a.natDegree = m * 5 at hDegMul
  by_cases ha0 : a.natDegree = 0
  · exact Or.inl ha0
  · exact Or.inr (by omega0)

/-- Splitting field `ℚ(ζ_5, 2^{1/5})` of `X^5 - 2`, of degree `5 * 4 = 20` over `ℚ`. -/
private abbrev quinticTopExt : FinFieldExt (AlgElem K5Field.toFinAlgebra) quinticPolyK5.natDegree :=
  monogenicFieldExt (charZero_finFieldExt charZero_rational K5Field) quinticPolyK5
    quinticPolyK5_isZero_false quinticPolyK5_deg_ge_one quinticPolyK5_irred

private abbrev quinticField : FinFieldExt Rational (quinticPolyK5.natDegree * phi5Poly.natDegree) :=
  towerFieldExt K5Field quinticTopExt

private def quinticZeta : AlgElem quinticField.toFinAlgebra :=
  (towerIncl K5Field quinticTopExt).toFun zeta5

private def quinticAlpha : AlgElem quinticField.toFinAlgebra :=
  toTowerElem (monogenicGen (charZero_finFieldExt charZero_rational K5Field) quinticPolyK5
    quinticPolyK5_isZero_false quinticPolyK5_deg_ge_one quinticPolyK5_irred)

private theorem quinticZeta_sum :
    quinticZeta ^ 4 + quinticZeta ^ 3 + quinticZeta ^ 2 + quinticZeta + 1 = 0 := by
  unfold quinticZeta
  have h := congrArg (towerIncl K5Field quinticTopExt).toFun zeta5_sum
  rw [(towerIncl K5Field quinticTopExt).map_add, (towerIncl K5Field quinticTopExt).map_add,
    (towerIncl K5Field quinticTopExt).map_add, (towerIncl K5Field quinticTopExt).map_add,
    (towerIncl K5Field quinticTopExt).map_pow, (towerIncl K5Field quinticTopExt).map_pow,
    (towerIncl K5Field quinticTopExt).map_pow, (towerIncl K5Field quinticTopExt).map_one,
    (towerIncl K5Field quinticTopExt).map_zero] at h
  exact h

private theorem quinticZeta_pow5 : quinticZeta ^ 5 = 1 := by
  calc quinticZeta ^ 5
      = (quinticZeta - 1) * (quinticZeta ^ 4 + quinticZeta ^ 3 + quinticZeta ^ 2 + quinticZeta + 1) + 1 := by ring1
  _ = 1 := by rw [quinticZeta_sum]; ring1

private theorem quinticZeta_pow_mod5 (k : Nat) : quinticZeta ^ k = quinticZeta ^ (k % 5) := by
  have hD := Purelib.Data.Nat.Division.mod_add_div k 5
  conv_lhs => rw [← hD, pow_add, pow_mul, quinticZeta_pow5, one_pow, mul_one]

private theorem quinticAlpha_pow5 : quinticAlpha ^ 5 = 2 := by
  have h0 := evalPolyAlg_monogenicGen (charZero_finFieldExt charZero_rational K5Field) quinticPolyK5
    quinticPolyK5_isZero_false quinticPolyK5_deg_ge_one quinticPolyK5_irred
  let αE : AlgElem quinticTopExt.toFinAlgebra :=
    monogenicGen (charZero_finFieldExt charZero_rational K5Field) quinticPolyK5
      quinticPolyK5_isZero_false quinticPolyK5_deg_ge_one quinticPolyK5_irred
  have hEq : αE ^ 5 = AlgElem.scalar (A := quinticTopExt.toFinAlgebra) (AlgElem.scalar 2) := by
    change (((((((0 * αE + AlgElem.scalar (AlgElem.scalar 1)) * αE +
      AlgElem.scalar (AlgElem.scalar 0)) * αE + AlgElem.scalar (AlgElem.scalar 0)) * αE +
      AlgElem.scalar (AlgElem.scalar 0)) * αE + AlgElem.scalar (AlgElem.scalar 0)) * αE +
      AlgElem.scalar (AlgElem.scalar (-2)))) = 0 at h0
    rw [AlgElem.scalar_one, AlgElem.scalar_one, AlgElem.scalar_zero, AlgElem.scalar_zero,
      AlgElem.scalar_neg, AlgElem.scalar_neg] at h0
    calc αE ^ 5 = ((((((0 * αE + 1) * αE + 0) * αE + 0) * αE + 0) * αE + 0) * αE +
            -AlgElem.scalar (AlgElem.scalar 2)) + AlgElem.scalar (AlgElem.scalar 2) := by ring1
    _ = AlgElem.scalar (AlgElem.scalar 2) := by rw [h0, zero_add]
  have hT := congrArg toTowerElem hEq
  rw [toTower_pow, toTower_scalar, (towerIncl K5Field quinticTopExt).map_scalar, algElem_scalar_two] at hT
  exact hT

private theorem quinticRoot_is_root (k : Nat) :
    evalPolyAlg quinticPoly (quinticZeta ^ k * quinticAlpha) = 0 := by
  rw [quinticPoly_evalAlg]
  have hPow : (quinticZeta ^ k) ^ 5 = (quinticZeta ^ 5) ^ k := by
    rw [← pow_mul, ← pow_mul]
    exact congrArg (quinticZeta ^ ·) (Nat.mul_comm k 5)
  calc (quinticZeta ^ k * quinticAlpha) ^ 5 - 2
      = (quinticZeta ^ k) ^ 5 * quinticAlpha ^ 5 - 2 := by ring1
  _ = (quinticZeta ^ 5) ^ k * quinticAlpha ^ 5 - 2 := by rw [hPow]
  _ = 1 ^ k * 2 - 2 := by rw [quinticZeta_pow5, quinticAlpha_pow5]
  _ = 0 := by rw [one_pow]; ring1

private def f20Aut (g : Fin 20) : AlgHom quinticField.toFinAlgebra quinticField.toFinAlgebra :=
  towerMonogenicAut K5Field quinticPoly quinticPolyK5_isZero_false
    quinticPolyK5_deg_ge_one quinticPolyK5_irred
    (G_K5.aut ⟨g.val / 5, by change g.val / 5 < 4; omega0⟩)
    (quinticZeta ^ (g.val % 5) * quinticAlpha)
    (quinticRoot_is_root (g.val % 5))

private theorem f20Aut_incl (g : Fin 20) (c : AlgElem K5Field.toFinAlgebra) :
    (f20Aut g).toFun ((towerIncl K5Field quinticTopExt).toFun c) =
      (towerIncl K5Field quinticTopExt).toFun
        ((G_K5.aut ⟨g.val / 5, by change g.val / 5 < 4; omega0⟩).toFun c) :=
  towerMonogenicAut_incl K5Field quinticPoly quinticPolyK5_isZero_false
    quinticPolyK5_deg_ge_one quinticPolyK5_irred
    (G_K5.aut ⟨g.val / 5, by change g.val / 5 < 4; omega0⟩)
    (quinticZeta ^ (g.val % 5) * quinticAlpha)
    (quinticRoot_is_root (g.val % 5)) c

private theorem f20Aut_zeta (g : Fin 20) :
    (f20Aut g).toFun quinticZeta = quinticZeta ^ pow2Mod5Nat (g.val / 5) := by
  have h := f20Aut_incl g zeta5
  change (f20Aut g).toFun quinticZeta =
    (towerIncl K5Field quinticTopExt).toFun ((k5Aut ⟨g.val / 5, by omega0⟩).toFun zeta5) at h
  rw [h, k5Aut_gen, (towerIncl K5Field quinticTopExt).map_pow]; rfl

private theorem f20Aut_alpha (g : Fin 20) :
    (f20Aut g).toFun quinticAlpha = quinticZeta ^ (g.val % 5) * quinticAlpha :=
  towerMonogenicAut_gen K5Field quinticPoly quinticPolyK5_isZero_false
    quinticPolyK5_deg_ge_one quinticPolyK5_irred _ _ _

private theorem f20_mod5 (a b : Nat) (ha : a < 5) : (a + 5 * b) % 5 = a := by omega0
private theorem f20_div5 (a b : Nat) (ha : a < 5) : (a + 5 * b) / 5 = b := by omega0

private theorem towerIncl_injective {dF dE : Nat} (F : FinFieldExt Rational dF)
    (E : FinFieldExt (AlgElem F.toFinAlgebra) dE) {a b : AlgElem F.toFinAlgebra}
    (h : (towerIncl F E).toFun a = (towerIncl F E).toFun b) : a = b := by
  have h1 := congrArg fromTowerElem h
  change fromTowerElem (toTowerElem (AlgElem.scalar (A := E.toFinAlgebra) a)) =
    fromTowerElem (toTowerElem (AlgElem.scalar (A := E.toFinAlgebra) b)) at h1
  rw [fromTower_toTower, fromTower_toTower] at h1
  exact E.scalar_injective h1

/-- The Frobenius Galois group `F_20 = C_5 ⋊ C_4 = Gal(ℚ(ζ_5, 2^{1/5})/ℚ)` of order 20 and
derived length 2. -/
private def quinticAutoGroup : AutoGroup quinticField where
  order := 20
  order_pos := by decide
  mul g h :=
    let a1 := g.val % 5; let b1 := g.val / 5
    let a2 := h.val % 5; let b2 := h.val / 5
    ⟨(a1 + pow2Mod5Nat b1 * a2) % 5 + 5 * ((b1 + b2) % 4), by omega0⟩
  id := ⟨0, by decide⟩
  inv g :=
    let a := g.val % 5; let b := g.val / 5
    let bInv := (4 - b) % 4
    ⟨((5 - a) * pow2Mod5Nat bInv) % 5 + 5 * bInv, by omega0⟩
  mul_assoc g h k := Fin.ext (by
    change (((g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5 + 5 * ((g.val / 5 + h.val / 5) % 4)) % 5 +
      pow2Mod5Nat (((g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5 +
        5 * ((g.val / 5 + h.val / 5) % 4)) / 5) * (k.val % 5)) % 5 +
      5 * (((((g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5 +
        5 * ((g.val / 5 + h.val / 5) % 4)) / 5) + k.val / 5) % 4) =
      (g.val % 5 + pow2Mod5Nat (g.val / 5) *
        (((h.val % 5 + pow2Mod5Nat (h.val / 5) * (k.val % 5)) % 5 + 5 * ((h.val / 5 + k.val / 5) % 4)) % 5)) % 5 +
      5 * ((g.val / 5 + (((h.val % 5 + pow2Mod5Nat (h.val / 5) * (k.val % 5)) % 5 +
        5 * ((h.val / 5 + k.val / 5) % 4)) / 5)) % 4)
    rw [f20_mod5 _ _ (Nat.mod_lt _ (by decide)), f20_div5 _ _ (Nat.mod_lt _ (by decide)),
      f20_mod5 _ _ (Nat.mod_lt _ (by decide)), f20_div5 _ _ (Nat.mod_lt _ (by decide))]
    have h0 : pow2Mod5Nat 0 = 1 := rfl
    have h1 : pow2Mod5Nat 1 = 2 := rfl
    have h2 : pow2Mod5Nat 2 = 4 := rfl
    have h3 : pow2Mod5Nat 3 = 3 := rfl
    have hb1 : g.val / 5 < 4 := by omega0
    have hb2 : h.val / 5 < 4 := by omega0
    rw [pow2Mod5Nat_add (g.val / 5) (h.val / 5) hb1 hb2]
    generalize g.val / 5 = b1 at hb1 ⊢
    generalize h.val / 5 = b2 at hb2 ⊢
    match b1 with
    | 0 =>
        match b2 with
        | 0 => rw [h0]; omega0
        | 1 => rw [h0, h1]; omega0
        | 2 => rw [h0, h2]; omega0
        | 3 => rw [h0, h3]; omega0
        | _ + 4 => omega0
    | 1 =>
        match b2 with
        | 0 => rw [h1, h0]; omega0
        | 1 => rw [h1]; omega0
        | 2 => rw [h1, h2]; omega0
        | 3 => rw [h1, h3]; omega0
        | _ + 4 => omega0
    | 2 =>
        match b2 with
        | 0 => rw [h2, h0]; omega0
        | 1 => rw [h2, h1]; omega0
        | 2 => rw [h2]; omega0
        | 3 => rw [h2, h3]; omega0
        | _ + 4 => omega0
    | 3 =>
        match b2 with
        | 0 => rw [h3, h0]; omega0
        | 1 => rw [h3, h1]; omega0
        | 2 => rw [h3, h2]; omega0
        | 3 => rw [h3]; omega0
        | _ + 4 => omega0
    | _ + 4 => omega0)
  id_mul g := Fin.ext (by
    change (0 % 5 + pow2Mod5Nat (0 / 5) * (g.val % 5)) % 5 + 5 * ((0 / 5 + g.val / 5) % 4) = g.val
    change (0 + 1 * (g.val % 5)) % 5 + 5 * ((0 + g.val / 5) % 4) = g.val
    omega0)
  mul_id g := Fin.ext (by
    change (g.val % 5 + pow2Mod5Nat (g.val / 5) * (0 % 5)) % 5 + 5 * ((g.val / 5 + 0 / 5) % 4) = g.val
    rw [Nat.zero_mod, Nat.mul_zero]; omega0)
  mul_inv g := Fin.ext (by
    change (g.val % 5 + pow2Mod5Nat (g.val / 5) *
      ((((5 - g.val % 5) * pow2Mod5Nat ((4 - g.val / 5) % 4)) % 5 + 5 * ((4 - g.val / 5) % 4)) % 5)) % 5 +
      5 * ((g.val / 5 + ((((5 - g.val % 5) * pow2Mod5Nat ((4 - g.val / 5) % 4)) % 5 +
        5 * ((4 - g.val / 5) % 4)) / 5)) % 4) = 0
    rw [f20_mod5 _ _ (Nat.mod_lt _ (by decide)), f20_div5 _ _ (Nat.mod_lt _ (by decide))]
    have hb : g.val / 5 < 4 := by omega0
    generalize g.val / 5 = b at hb ⊢
    match b with
    | 0 => change (g.val % 5 + 1 * (((5 - g.val % 5) * 1) % 5)) % 5 + 5 * ((0 + 0) % 4) = 0; omega0
    | 1 => change (g.val % 5 + 2 * (((5 - g.val % 5) * 3) % 5)) % 5 + 5 * ((1 + 3) % 4) = 0; omega0
    | 2 => change (g.val % 5 + 4 * (((5 - g.val % 5) * 4) % 5)) % 5 + 5 * ((2 + 2) % 4) = 0; omega0
    | 3 => change (g.val % 5 + 3 * (((5 - g.val % 5) * 2) % 5)) % 5 + 5 * ((3 + 1) % 4) = 0; omega0
    | _ + 4 => omega0)
  inv_mul g := Fin.ext (by
    change ((((5 - g.val % 5) * pow2Mod5Nat ((4 - g.val / 5) % 4)) % 5 + 5 * ((4 - g.val / 5) % 4)) % 5 +
      pow2Mod5Nat ((((5 - g.val % 5) * pow2Mod5Nat ((4 - g.val / 5) % 4)) % 5 +
        5 * ((4 - g.val / 5) % 4)) / 5) * (g.val % 5)) % 5 +
      5 * ((((((5 - g.val % 5) * pow2Mod5Nat ((4 - g.val / 5) % 4)) % 5 +
        5 * ((4 - g.val / 5) % 4)) / 5) + g.val / 5) % 4) = 0
    rw [f20_mod5 _ _ (Nat.mod_lt _ (by decide)), f20_div5 _ _ (Nat.mod_lt _ (by decide))]
    have hb : g.val / 5 < 4 := by omega0
    generalize g.val / 5 = b at hb ⊢
    match b with
    | 0 => change (((5 - g.val % 5) * 1) % 5 + 1 * (g.val % 5)) % 5 + 5 * ((0 + 0) % 4) = 0; omega0
    | 1 => change (((5 - g.val % 5) * 3) % 5 + 3 * (g.val % 5)) % 5 + 5 * ((3 + 1) % 4) = 0; omega0
    | 2 => change (((5 - g.val % 5) * 4) % 5 + 4 * (g.val % 5)) % 5 + 5 * ((2 + 2) % 4) = 0; omega0
    | 3 => change (((5 - g.val % 5) * 2) % 5 + 2 * (g.val % 5)) % 5 + 5 * ((1 + 3) % 4) = 0; omega0
    | _ + 4 => omega0)
  aut := f20Aut
  laws := {
    aut_id := fun x =>
      towerMonogenic_ext K5Field quinticPoly quinticPolyK5_isZero_false
        quinticPolyK5_deg_ge_one quinticPolyK5_irred (f20Aut ⟨0, by decide⟩) (AlgHom.id _)
        (fun c => by
          rw [f20Aut_incl]
          have h0 : (⟨(0 : Nat) / 5, by decide⟩ : Fin G_K5.order) = G_K5.id := rfl
          rw [h0, G_K5.aut_id]; rfl)
        (by
          change (f20Aut ⟨0, by decide⟩).toFun quinticAlpha = quinticAlpha
          rw [f20Aut_alpha]; change quinticZeta ^ 0 * quinticAlpha = quinticAlpha; rw [pow_zero, one_mul]) x
    aut_mul := fun (g h : Fin 20) x =>
      towerMonogenic_ext K5Field quinticPoly quinticPolyK5_isZero_false
        quinticPolyK5_deg_ge_one quinticPolyK5_irred
        (f20Aut ⟨(g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5 + 5 * ((g.val / 5 + h.val / 5) % 4),
          by omega0⟩)
        ((f20Aut g).comp (f20Aut h))
        (fun c => by
          change (f20Aut _).toFun ((towerIncl K5Field quinticTopExt).toFun c) =
            (f20Aut g).toFun ((f20Aut h).toFun ((towerIncl K5Field quinticTopExt).toFun c))
          rw [f20Aut_incl, f20Aut_incl, f20Aut_incl]
          have hB : (⟨(((g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5 +
              5 * ((g.val / 5 + h.val / 5) % 4)) / 5), by change _ < 4; omega0⟩ : Fin G_K5.order) =
              G_K5.mul ⟨g.val / 5, by change g.val / 5 < 4; omega0⟩
                ⟨h.val / 5, by change h.val / 5 < 4; omega0⟩ := by
            apply Fin.ext
            change (((g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5 +
              5 * ((g.val / 5 + h.val / 5) % 4)) / 5) = (g.val / 5 + h.val / 5) % 4
            exact f20_div5 _ _ (Nat.mod_lt _ (by decide))
          rw [hB, G_K5.aut_mul])
        (by
          change (f20Aut ⟨(g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5 +
              5 * ((g.val / 5 + h.val / 5) % 4), by omega0⟩).toFun quinticAlpha =
            (f20Aut g).toFun ((f20Aut h).toFun quinticAlpha)
          rw [f20Aut_alpha, f20Aut_alpha, (f20Aut g).map_mul, (f20Aut g).map_pow, f20Aut_zeta, f20Aut_alpha, ← pow_mul]
          have hMod : (⟨(g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5 +
              5 * ((g.val / 5 + h.val / 5) % 4), by omega0⟩ : Fin 20).val % 5 =
              (g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5 :=
            f20_mod5 _ _ (Nat.mod_lt _ (by decide))
          rw [hMod]
          calc quinticZeta ^ ((g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) % 5) * quinticAlpha
              = quinticZeta ^ (g.val % 5 + pow2Mod5Nat (g.val / 5) * (h.val % 5)) * quinticAlpha := by
                rw [← quinticZeta_pow_mod5]
          _ = quinticZeta ^ (pow2Mod5Nat (g.val / 5) * (h.val % 5)) *
                (quinticZeta ^ (g.val % 5) * quinticAlpha) := by rw [pow_add]; ring1) x
    faithful := fun (g h : Fin 20) hEq => by
      have hOnZ := hEq quinticZeta
      have hOnA := hEq quinticAlpha
      rw [f20Aut_zeta, f20Aut_zeta] at hOnZ
      rw [f20Aut_alpha, f20Aut_alpha] at hOnA
      have hZInj : ∀ {u v : Nat}, u < 5 → v < 5 → quinticZeta ^ u = quinticZeta ^ v → u = v := by
        intro u v hu hv hP
        have hInc : (towerIncl K5Field quinticTopExt).toFun (zeta5 ^ u) =
            (towerIncl K5Field quinticTopExt).toFun (zeta5 ^ v) := by
          rw [(towerIncl K5Field quinticTopExt).map_pow, (towerIncl K5Field quinticTopExt).map_pow]; exact hP
        exact zeta5_pow_inj hu hv (towerIncl_injective K5Field quinticTopExt hInc)
      have hLtPow : ∀ b : Nat, pow2Mod5Nat b < 5 := fun b => by
        match b with
        | 0 => change 1 < 5; omega0
        | 1 => change 2 < 5; omega0
        | 2 => change 4 < 5; omega0
        | _ + 3 => change 3 < 5; omega0
      have hBPow := hZInj (hLtPow (g.val / 5)) (hLtPow (h.val / 5)) hOnZ
      have hB : g.val / 5 = h.val / 5 := by
        have hg : g.val / 5 < 4 := by omega0
        have hh : h.val / 5 < 4 := by omega0
        generalize g.val / 5 = b1 at hg hBPow ⊢
        generalize h.val / 5 = b2 at hh hBPow ⊢
        match b1 with
        | 0 => match b2 with | 0 => rfl | 1 => cases hBPow | 2 => cases hBPow | 3 => cases hBPow | _ + 4 => omega0
        | 1 => match b2 with | 0 => cases hBPow | 1 => rfl | 2 => cases hBPow | 3 => cases hBPow | _ + 4 => omega0
        | 2 => match b2 with | 0 => cases hBPow | 1 => cases hBPow | 2 => rfl | 3 => cases hBPow | _ + 4 => omega0
        | 3 => match b2 with | 0 => cases hBPow | 1 => cases hBPow | 2 => cases hBPow | 3 => rfl | _ + 4 => omega0
        | _ + 4 => omega0
      have hCZ := charZero_finFieldExt charZero_rational quinticField
      have hAlphaNz : quinticAlpha ≠ 0 := by
        intro h0
        have h20 := quinticAlpha_pow5; rw [h0] at h20
        exact hCZ 2 (by decide) (by
          calc (2 : AlgElem quinticField.toFinAlgebra) = 0 ^ 5 := h20.symm
          _ = 0 := by ring1)
      have hPowEq : quinticZeta ^ (g.val % 5) = quinticZeta ^ (h.val % 5) := by
        calc quinticZeta ^ (g.val % 5) = (quinticZeta ^ (g.val % 5) * quinticAlpha) * quinticAlpha⁻¹ := by
              rw [mul_assoc, ExplicitField.mul_inv_cancel _ hAlphaNz, mul_one]
        _ = (quinticZeta ^ (h.val % 5) * quinticAlpha) * quinticAlpha⁻¹ := by rw [hOnA]
        _ = quinticZeta ^ (h.val % 5) := by rw [mul_assoc, ExplicitField.mul_inv_cancel _ hAlphaNz, mul_one]
      have hA : g.val % 5 = h.val % 5 := hZInj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hPowEq
      exact Fin.ext (by omega0)
  }

private theorem quinticAutoGroup_isGalois : quinticAutoGroup.IsGalois :=
  AutoGroup.isGalois_of_order_eq charZero_rational quinticAutoGroup (by
    have hD : quinticPolyK5.natDegree * phi5Poly.natDegree = 20 := by
      have h1 := quinticPolyK5_natDegree
      have h2 : phi5Poly.natDegree = 4 := by decide +kernel
      rw [h1, h2]
    exact hD.symm)

private theorem quinticAutoGroup_solvable :
    Action.Trivial (derivedAt quinticAutoGroup.regularAction 2) :=
  metabelian_derivedAt_two_trivial quinticAutoGroup.toFinGroup (fun g => g.val < 5)
    (by change 0 < 5; decide)
    (fun a b ha hb => by
      change (a.val % 5 + pow2Mod5Nat (a.val / 5) * (b.val % 5)) % 5 + 5 * ((a.val / 5 + b.val / 5) % 4) < 5
      have ha' : a.val < 5 := ha; have hb' : b.val < 5 := hb; omega0)
    (fun a ha => by
      change ((5 - a.val % 5) * pow2Mod5Nat ((4 - a.val / 5) % 4)) % 5 + 5 * ((4 - a.val / 5) % 4) < 5
      have ha' : a.val < 5 := ha; omega0)
    (fun g h => by
      have hDiv : ∀ x y : Fin quinticAutoGroup.order,
          (quinticAutoGroup.mul x y).val / 5 = (x.val / 5 + y.val / 5) % 4 := fun x y =>
        f20_div5 _ _ (Nat.mod_lt _ (by decide))
      have hDivInv : ∀ x : Fin quinticAutoGroup.order,
          (quinticAutoGroup.inv x).val / 5 = (4 - x.val / 5) % 4 := fun x =>
        f20_div5 _ _ (Nat.mod_lt _ (by decide))
      have hCommDiv : (quinticAutoGroup.mul (quinticAutoGroup.inv h)
          (quinticAutoGroup.mul (quinticAutoGroup.inv g) (quinticAutoGroup.mul h g))).val / 5 = 0 := by
        have hg20 : g.val < 20 := g.isLt
        have hh20 : h.val < 20 := h.isLt
        rw [hDiv, hDiv, hDiv, hDivInv, hDivInv]; omega0
      omega0)
    (fun a b ha hb => Fin.ext (by
      change (a.val % 5 + pow2Mod5Nat (a.val / 5) * (b.val % 5)) % 5 + 5 * ((a.val / 5 + b.val / 5) % 4) =
        (b.val % 5 + pow2Mod5Nat (b.val / 5) * (a.val % 5)) % 5 + 5 * ((b.val / 5 + a.val / 5) % 4)
      have ha' : a.val < 5 := ha
      have hb' : b.val < 5 := hb
      have hsa : a.val / 5 = 0 := by omega0
      have hsb : b.val / 5 = 0 := by omega0
      rw [hsa, hsb]; change (a.val % 5 + 1 * (b.val % 5)) % 5 + 5 * ((0 + 0) % 4) =
        (b.val % 5 + 1 * (a.val % 5)) % 5 + 5 * ((0 + 0) % 4)
      omega0))

/-- Benchmark 5 (solvable quintic, `F_20 = C_5 ⋊ C_4`, order 20, derived length 2):
`X^5 - 2` splits completely into its 5 distinct roots `ζ_5^k · α` (`k = 0..4`) inside the
100%-rational pure radical tower produced by `solvable_galois_radical_tower`. -/
theorem benchmark_solvable_quintic_F20_splits :
    let roots : Fin 5 → AlgElem quinticField.toFinAlgebra := fun k => quinticZeta ^ k.val * quinticAlpha
    let res := solvable_galois_radical_tower charZero_rational quinticField quinticAutoGroup
      quinticAutoGroup_isGalois quinticAutoGroup_solvable
    let A := res.2.2.1
    let ι := res.2.2.2.2
    (∀ x : AlgElem A, evalPolyAlg quinticPoly x =
      AlgElem.scalar 1 * prodFin (fun i => x - ι.toFun (roots i))) ∧
    (∀ i : Fin 5, evalPolyAlg quinticPoly (ι.toFun (roots i)) = 0) ∧
    (∀ i j : Fin 5, ι.toFun (roots i) = ι.toFun (roots j) → roots i = roots j) := by
  let roots : Fin 5 → AlgElem quinticField.toFinAlgebra := fun k => quinticZeta ^ k.val * quinticAlpha
  have hSplit : ∀ x : AlgElem quinticField.toFinAlgebra,
      evalPolyAlg quinticPoly x = AlgElem.scalar 1 * prodFin (fun i => x - roots i) := by
    intro x
    rw [quinticPoly_evalAlg, AlgElem.scalar_one]
    let z := quinticZeta; let a := quinticAlpha
    have hzSum : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := quinticZeta_sum
    have hz5 : z ^ 5 = 1 := quinticZeta_pow5
    have ha5 : a ^ 5 = 2 := quinticAlpha_pow5
    change x ^ 5 - 2 = 1 * ((x - z ^ 0 * a) * ((x - z ^ 1 * a) *
      ((x - z ^ 2 * a) * ((x - z ^ 3 * a) * ((x - z ^ 4 * a) * 1)))))
    rw [pow_zero, pow_one]
    calc x ^ 5 - 2
        = x ^ 5 - a ^ 5 := by rw [ha5]
    _ = 1 * ((x - 1 * a) * ((x - z * a) * ((x - z ^ 2 * a) * ((x - z ^ 3 * a) * ((x - z ^ 4 * a) * 1))))) +
        (z ^ 4 + z ^ 3 + z ^ 2 + z + 1) * (a * x ^ 4 - 2 * a ^ 2 * x ^ 3 + 2 * a ^ 3 * x ^ 2 - a ^ 4 * x) +
        (z ^ 5 - 1) * (-a ^ 2 * (z ^ 2 + z + 2) * x ^ 3 + a ^ 3 * (z ^ 4 + z ^ 3 + 2 * z ^ 2 + 2 * z + 2) * x ^ 2 -
          a ^ 4 * (z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1) * x + a ^ 5 * (z ^ 5 + 1)) := by ring1
    _ = 1 * ((x - 1 * a) * ((x - z * a) * ((x - z ^ 2 * a) * ((x - z ^ 3 * a) * ((x - z ^ 4 * a) * 1))))) := by
        rw [hzSum, hz5]; ring1
  exact solvable_galois_splits_in_radical_tower charZero_rational quinticField quinticAutoGroup
    quinticAutoGroup_isGalois quinticAutoGroup_solvable quinticPoly 1 roots hSplit

/-- Compiled denominator-free `RadicalFormula` for the solvable quintic `X^5 - 2` (`F_20`)
with universal branch soundness across every `RingEval V`. -/
theorem benchmark_solvable_quintic_F20_formula_sound {V : Type u} (R : RingEval V) :
    let res := solvable_galois_to_radicalFormula.{u} quinticField quinticAutoGroup
      quinticAutoGroup_isGalois quinticAutoGroup_solvable quinticPoly quinticAlpha
      (by have h := quinticRoot_is_root 0; rw [pow_zero, one_mul] at h; exact h)
    ∀ u : Fin res.1 → V,
      res.2.1.tower.ValidIn R.toEvalStructure Fin.elim0 u →
      (∃ val : V, res.2.1.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
      (∀ val : V, res.2.1.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val →
        R.isZero (evalDensePolyRing R quinticPoly val)) :=
  fun u hValid =>
    (solvable_galois_to_radicalFormula.{u} quinticField quinticAutoGroup
      quinticAutoGroup_isGalois quinticAutoGroup_solvable quinticPoly quinticAlpha
      (by have h := quinticRoot_is_root 0; rw [pow_zero, one_mul] at h; exact h)).2.2 R u hValid

end TestPurelib.Algebra.Galois
