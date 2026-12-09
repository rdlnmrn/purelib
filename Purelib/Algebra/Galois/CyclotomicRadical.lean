module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.LagrangeResolvent
public import Purelib.Algebra.Galois.NormalBasis
public import Purelib.Algebra.Galois.SolvableSeries
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.Basic
import Purelib.Algebra.Ring.IntCast
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Vector.Basic
public import Purelib.NumberTheory.Cyclotomic.Basic
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Derived
import Purelib.Data.List.Append
import Purelib.Data.List.Fold
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Replicate
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Remainder
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.NumberTheory.Prime.Factor
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.Rational.Denominator
import Purelib.Polynomial.Dense.Rational.FiniteProduct
import Purelib.Polynomial.Dense.Rational.PowerMinusOne
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive rational cyclotomic radical towers

Provides the base-change/tensor glue isomorphism (`baseChangeTensorIso`) and
reusable prime-cyclic Kummer descent along any `PrimeCyclicChain`
(`extendTowerAlongChain`), the explicit finite field `ZModPrime` and
constructive primitive roots modulo primes, monogenic field extensions
`K[X]/(m)`, Eisenstein irreducibility of prime cyclotomic polynomials `Φ_p`,
and the recursive 100%-rational radical tower construction `cyclotomicRadicalTower`
and `cyclotomicTowerForPrimes`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_zero sumFin_succ sumFin_congr sumFin_add sumFin_sub sumFin_neg
   sumFin_mul_left sumFin_mul_right sumFin_swap sumFin_ite_eq sumFin_split)
open Purelib.Algebra.Ring
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Bool
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action DerivedMember derived derivedAt)
open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast
open Purelib.Data.Vector.Basic (vector_ext vectorOfFn vectorOfFn_apply)
open Purelib.NumberTheory.Cyclotomic.Basic
  (cyclotomic cyclotomic_stageSpec properCyclotomicProduct properCyclotomicFactor)
open Purelib.NumberTheory.Prime
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational

/-! ### Section 1: Base-change/tensor glue and Kummer descent along a `PrimeCyclicChain` -/

section BaseChangeTensor

variable {K : Type*} [ExplicitField K]

/-- Every element of `tensorAlg A B` expands as `∑_i (basisVec i) ⊗ (rowSlice x i)`. -/
theorem tensor_eq_sumFin {dA dB : Nat} {A : FinAlgebra K dA} {B : FinAlgebra K dB}
    (x : AlgElem (tensorAlg A B)) :
    x = sumFin fun i : Fin dA => tensorPure (AlgElem.basisVec (A := A) i) (⟨rowSlice x.val i⟩ : AlgElem B) := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx, AlgElem.sumFin_val]
  calc
    x.val (pairIdx (fstIdx idx) (sndIdx idx)) = rowSlice x.val (fstIdx idx) (sndIdx idx) :=
      (rowSlice_apply x.val (fstIdx idx) (sndIdx idx)).symm
    _ = sumFin (fun i : Fin dA => if i = fstIdx idx then rowSlice x.val (fstIdx idx) (sndIdx idx) else 0) :=
      (sumFin_ite_eq (fstIdx idx) (fun _ => rowSlice x.val (fstIdx idx) (sndIdx idx))).symm
    _ = sumFin (fun i : Fin dA =>
          (tensorPure (AlgElem.basisVec (A := A) i) (⟨rowSlice x.val i⟩ : AlgElem B)).val
            (pairIdx (fstIdx idx) (sndIdx idx))) := by
      apply sumFin_congr; intro i
      unfold tensorPure
      rw [tensorVec_pairIdx, AlgElem.basisVec_val, unitVec_apply]
      by_cases hi : i = fstIdx idx
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
      · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi), zero_mul]

/-- Pure tensor distributes over finite sums in the left slot. -/
theorem tensorPure_sumFin_left {dA dB m : Nat} {A : FinAlgebra K dA} {B : FinAlgebra K dB}
    (as : Fin m → AlgElem A) (b : AlgElem B) :
    tensorPure (sumFin as) b = sumFin (fun i => tensorPure (as i) b) := by
  induction m with
  | zero =>
      apply AlgElem.ext; intro idx
      rw [← pairIdx_fst_snd idx]
      change (tensorPure (0 : AlgElem A) b).val (pairIdx (fstIdx idx) (sndIdx idx)) =
        (0 : AlgElem (tensorAlg A B)).val (pairIdx (fstIdx idx) (sndIdx idx))
      unfold tensorPure
      rw [tensorVec_pairIdx]
      change (vecZero dA).get (fstIdx idx) * b.val (sndIdx idx) =
        (vecZero (dA * dB)).get (pairIdx (fstIdx idx) (sndIdx idx))
      rw [vecZero_apply, zero_mul, vecZero_apply]
  | succ m ih =>
      have hAddL : ∀ (a1 a2 : AlgElem A),
          tensorPure (a1 + a2) b = tensorPure a1 b + tensorPure a2 b := fun a1 a2 => by
        apply AlgElem.ext; intro idx
        rw [← pairIdx_fst_snd idx]
        unfold tensorPure
        change (tensorVec (vecAdd a1.val a2.val) b.val).get (pairIdx (fstIdx idx) (sndIdx idx)) =
          (vecAdd (tensorVec a1.val b.val) (tensorVec a2.val b.val)).get (pairIdx (fstIdx idx) (sndIdx idx))
        rw [vecAdd_apply, tensorVec_pairIdx, tensorVec_pairIdx, tensorVec_pairIdx, vecAdd_apply]
        ring1
      rw [sumFin_succ, hAddL, ih, sumFin_succ]

/-- Left tensor identity `baseAlg K ⊗_K Z ≃_K Z`. -/
def tensorBaseLeftIso {dZ : Nat} (Z : FinAlgebra K dZ) :
    AlgIso (tensorAlg (baseAlg K) Z) Z :=
  let lHom : AlgHom (baseAlg K) Z :=
    { toFun := fun c => AlgElem.scalar (c.val ⟨0, Nat.zero_lt_one⟩)
      map_one := by
        change AlgElem.scalar ((vectorOfFn fun _ : Fin 1 => (1 : K)) ⟨0, Nat.zero_lt_one⟩) = 1
        rw [vectorOfFn_apply, AlgElem.scalar_one]
      map_add := fun x y => by rw [AlgElem.add_val, vecAdd_apply, AlgElem.scalar_add]
      map_mul := fun x y => by
        change AlgElem.scalar ((vectorOfFn fun _ : Fin 1 =>
          x.val ⟨0, Nat.zero_lt_one⟩ * y.val ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩) = _
        rw [vectorOfFn_apply, AlgElem.scalar_mul]
      map_smul := fun s x => by
        rw [AlgElem.smul_val, vecSmul_apply, AlgElem.scalar_mul, AlgElem.scalar_mul_eq_smul] }
  { toHom := tensorLift lHom (AlgHom.id Z)
    invHom := tensorInr (baseAlg K) Z
    left_inv := fun x => by
      conv_rhs => rw [tensor_eq_sumFin x]
      rw [sumFin_succ]
      have hZ0 : sumFin (fun i : Fin 0 => tensorPure (AlgElem.basisVec (A := baseAlg K) i.succ)
          (⟨rowSlice x.val i.succ⟩ : AlgElem Z)) = 0 := rfl
      rw [hZ0, add_zero]
      have hFwd : (tensorLift lHom (AlgHom.id Z)).toFun x = ⟨rowSlice x.val ⟨0, Nat.zero_lt_one⟩⟩ := by
        conv_lhs => rw [tensor_eq_sumFin x, (tensorLift lHom (AlgHom.id Z)).map_sumFin, sumFin_succ]
        have hZ1 : sumFin (fun i : Fin 0 => (tensorLift lHom (AlgHom.id Z)).toFun
            (tensorPure (AlgElem.basisVec (A := baseAlg K) i.succ) ⟨rowSlice x.val i.succ⟩)) = 0 := rfl
        rw [hZ1, add_zero, tensorLift_pure]
        change AlgElem.scalar (unitVec (0 : Fin 1) (0 : Fin 1)) * ⟨rowSlice x.val 0⟩ = _
        rw [unitVec_apply, ite_eq_left rfl, AlgElem.scalar_one, one_mul]; rfl
      rw [hFwd]
      have h1Eq : (1 : AlgElem (baseAlg K)) = AlgElem.basisVec (0 : Fin 1) := by
        apply AlgElem.ext; intro i
        have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        subst hi
        change (vectorOfFn fun _ : Fin 1 => (1 : K)) 0 = unitVec (0 : Fin 1) 0
        rw [vectorOfFn_apply, unitVec_apply, ite_eq_left rfl]
      change tensorPure (1 : AlgElem (baseAlg K)) ⟨rowSlice x.val 0⟩ = _
      rw [h1Eq]
    right_inv := fun z => by
      change (tensorLift lHom (AlgHom.id Z)).toFun (tensorPure 1 z) = z
      rw [tensorLift_pure]
      change AlgElem.scalar ((vectorOfFn fun _ : Fin 1 => (1 : K)) ⟨0, Nat.zero_lt_one⟩) * z = z
      rw [vectorOfFn_apply, AlgElem.scalar_one, one_mul] }

/-- Left functorial map `f ⊗_K id_Z : A1 ⊗_K Z → A2 ⊗_K Z`. -/
def tensorMapLeft {d1 d2 dZ : Nat} {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    (f : AlgHom A1 A2) (Z : FinAlgebra K dZ) :
    AlgHom (tensorAlg A1 Z) (tensorAlg A2 Z) :=
  tensorLift ((tensorInl A2 Z).comp f) (tensorInr A2 Z)

theorem tensorMapLeft_pure {d1 d2 dZ : Nat} {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    (f : AlgHom A1 A2) (Z : FinAlgebra K dZ) (a : AlgElem A1) (z : AlgElem Z) :
    (tensorMapLeft f Z).toFun (tensorPure a z) = tensorPure (f.toFun a) z := by
  unfold tensorMapLeft
  rw [tensorLift_pure]
  change tensorPure (f.toFun a) 1 * tensorPure 1 z = tensorPure (f.toFun a) z
  rw [tensorPure_mul, mul_one, one_mul]

/-- Left isomorphism functoriality `A1 ≃ A2 → A1 ⊗_K Z ≃ A2 ⊗_K Z`. -/
def tensorIsoLeft {d1 d2 dZ : Nat} {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    (iso : AlgIso A1 A2) (Z : FinAlgebra K dZ) :
    AlgIso (tensorAlg A1 Z) (tensorAlg A2 Z) where
  toHom := tensorMapLeft iso.toHom Z
  invHom := tensorMapLeft iso.invHom Z
  left_inv x := by
    conv_lhs => rw [tensor_eq_sumFin x, (tensorMapLeft iso.toHom Z).map_sumFin,
      (tensorMapLeft iso.invHom Z).map_sumFin]
    conv_rhs => rw [tensor_eq_sumFin x]
    apply sumFin_congr; intro i
    rw [tensorMapLeft_pure, tensorMapLeft_pure, iso.left_inv]
  right_inv y := by
    conv_lhs => rw [tensor_eq_sumFin y, (tensorMapLeft iso.invHom Z).map_sumFin,
      (tensorMapLeft iso.toHom Z).map_sumFin]
    conv_rhs => rw [tensor_eq_sumFin y]
    apply sumFin_congr; intro i
    rw [tensorMapLeft_pure, tensorMapLeft_pure, iso.right_inv]

/-- Glue isomorphism `(restrictK E) ⊗_K Z ≃_K E ⊗_F B` given `e : F ⊗_K Z ≃_K B`. -/
def baseChangeTensorIso {dF p dZ dB : Nat} {F : FinFieldExt K dF}
    (E : FinAlgebra (AlgElem F.toFinAlgebra) p) (Z : FinAlgebra K dZ)
    {B : FinAlgebra K dB} (e : AlgIso (tensorAlg F.toFinAlgebra Z) B) :
    AlgIso (tensorAlg (restrictK E) Z)
      (baseChangeAlg E (e.toHom.comp (tensorInl F.toFinAlgebra Z))) := by
  let φ : AlgHom F.toFinAlgebra B := e.toHom.comp (tensorInl F.toFinAlgebra Z)
  let fwd : AlgHom (tensorAlg (restrictK E) Z) (baseChangeAlg E φ) :=
    tensorLift (baseChangeInl E φ) ((baseChangeInr E φ).comp (e.toHom.comp (tensorInr F.toFinAlgebra Z)))
  let liftF : AlgHom F.toFinAlgebra (restrictK E) := restrictKScalarHom E
  let liftFZ : AlgHom (tensorAlg F.toFinAlgebra Z) (tensorAlg (restrictK E) Z) := tensorMapLeft liftF Z
  let bwdFun : AlgElem (baseChangeAlg E φ) → AlgElem (tensorAlg (restrictK E) Z) :=
    fun w => sumFin fun i : Fin p =>
      (tensorInl (restrictK E) Z).toFun (restrictKPack (AlgElem.basisVec i)) *
        liftFZ.toFun (e.invHom.toFun ⟨rowSlice w.val i⟩)
  have hFwdPure : ∀ (x : AlgElem (restrictK E)) (z : AlgElem Z),
      fwd.toFun (tensorPure x z) =
        baseChangePure (φ := φ) (restrictKUnpack x) (e.toHom.toFun (tensorPure 1 z)) := by
    intro x z
    dsimp only [fwd]
    rw [tensorLift_pure, baseChangeInl_apply]
    have hR : ((baseChangeInr E φ).comp (e.toHom.comp (tensorInr F.toFinAlgebra Z))).toFun z =
        baseChangePure (φ := φ) 1 (e.toHom.toFun (tensorPure 1 z)) :=
      baseChangeInr_apply E φ _
    rw [hR, baseChangePure_mul, mul_one, one_mul]
  have hFwdLiftFZ : ∀ (u : AlgElem (tensorAlg F.toFinAlgebra Z)),
      fwd.toFun (liftFZ.toFun u) = (baseChangeInr E φ).toFun (e.toHom.toFun u) := by
    intro u
    conv_lhs => rw [tensor_eq_sumFin u, liftFZ.map_sumFin, fwd.map_sumFin]
    conv_rhs => rw [tensor_eq_sumFin u, e.toHom.map_sumFin, (baseChangeInr E φ).map_sumFin]
    apply sumFin_congr; intro j
    dsimp only [liftFZ]
    rw [tensorMapLeft_pure, hFwdPure]
    have hUnp : restrictKUnpack (liftF.toFun (AlgElem.basisVec j)) =
        AlgElem.smul (AlgElem.basisVec j) (1 : AlgElem E) := by
      dsimp only [liftF]
      rw [restrictKScalarHom_apply, restrictK_unpack_pack]
      rfl
    rw [hUnp, baseChangePure_smul_mid, baseChangeInr_apply]
    congr 1
    change e.toHom.toFun (tensorPure (AlgElem.basisVec j) 1) *
        e.toHom.toFun (tensorPure 1 ⟨rowSlice u.val j⟩) = _
    rw [← e.toHom.map_mul, tensorPure_mul, mul_one, one_mul]
  have hFwdBwd : ∀ w : AlgElem (baseChangeAlg E φ), fwd.toFun (bwdFun w) = w := by
    intro w
    dsimp only [bwdFun]
    rw [fwd.map_sumFin]
    conv_rhs => rw [baseChange_eq_sumFin w]
    apply sumFin_congr; intro i
    rw [fwd.map_mul, hFwdLiftFZ, e.right_inv, baseChangeInr_apply]
    have hL : fwd.toFun ((tensorInl (restrictK E) Z).toFun (restrictKPack (AlgElem.basisVec i))) =
        baseChangePure (φ := φ) (AlgElem.basisVec i) 1 := by
      change fwd.toFun (tensorPure (restrictKPack (AlgElem.basisVec i)) 1) = _
      rw [hFwdPure, restrictK_unpack_pack]
      have h1 : tensorPure (1 : AlgElem F.toFinAlgebra) (1 : AlgElem Z) = 1 :=
        (tensorInl F.toFinAlgebra Z).map_one
      rw [h1, e.toHom.map_one]
    rw [hL, baseChangePure_mul, mul_one, one_mul]
  have hBwdAdd : ∀ w1 w2, bwdFun (w1 + w2) = bwdFun w1 + bwdFun w2 := by
    intro w1 w2; dsimp only [bwdFun]; rw [← sumFin_add]; apply sumFin_congr; intro i
    have hSl : (⟨rowSlice (w1 + w2).val i⟩ : AlgElem B) = (⟨rowSlice w1.val i⟩ : AlgElem B) + ⟨rowSlice w2.val i⟩ := by
      apply AlgElem.ext; intro r
      rw [rowSlice_apply, AlgElem.add_val, vecAdd_apply, AlgElem.add_val, vecAdd_apply,
        rowSlice_apply, rowSlice_apply]
    rw [hSl, e.invHom.map_add, liftFZ.map_add]; ring1
  have hBwdSum : ∀ {m : Nat} (g : Fin m → AlgElem (baseChangeAlg E φ)),
      bwdFun (sumFin g) = sumFin (fun k => bwdFun (g k)) := by
    intro m
    induction m with
    | zero =>
        intro _
        dsimp only [bwdFun]
        calc
          sumFin (fun i : Fin p => (tensorInl (restrictK E) Z).toFun (restrictKPack (AlgElem.basisVec i)) *
              liftFZ.toFun (e.invHom.toFun ⟨rowSlice (0 : AlgElem (baseChangeAlg E φ)).val i⟩))
              = sumFin (fun _ : Fin p => (0 : AlgElem (tensorAlg (restrictK E) Z))) := by
                apply sumFin_congr; intro i
                have hSl : (⟨rowSlice (0 : AlgElem (baseChangeAlg E φ)).val i⟩ : AlgElem B) = 0 := by
                  apply AlgElem.ext; intro r; rw [rowSlice_apply]
                  change (vecZero (p * dB)).get (pairIdx i r) = (vecZero dB).get r
                  rw [vecZero_apply, vecZero_apply]
                rw [hSl, e.invHom.map_zero, liftFZ.map_zero, mul_zero]
          _ = 0 := sumFin_zero
    | succ m ih => intro g; rw [sumFin_succ, hBwdAdd, ih, sumFin_succ]
  have hBwdFwd : ∀ u : AlgElem (tensorAlg (restrictK E) Z), bwdFun (fwd.toFun u) = u := by
    intro u
    conv_lhs => rw [tensor_eq_sumFin u, fwd.map_sumFin, hBwdSum]
    conv_rhs => rw [tensor_eq_sumFin u]
    apply sumFin_congr; intro k
    rw [hFwdPure]
    dsimp only [bwdFun]
    let x := AlgElem.basisVec (A := restrictK E) k
    let z : AlgElem Z := ⟨rowSlice u.val k⟩
    calc
      sumFin (fun i : Fin p => (tensorInl (restrictK E) Z).toFun (restrictKPack (AlgElem.basisVec i)) *
          liftFZ.toFun (e.invHom.toFun ⟨rowSlice (baseChangePure (φ := φ) (restrictKUnpack x)
            (e.toHom.toFun (tensorPure 1 z))).val i⟩))
          = sumFin (fun i : Fin p =>
              tensorPure (restrictKPack (AlgElem.smul ((restrictKUnpack x).val i) (AlgElem.basisVec i))) z) := by
            apply sumFin_congr; intro i
            rw [baseChangePure_rowSlice]
            have hE : φ.toFun ((restrictKUnpack x).val i) * e.toHom.toFun (tensorPure 1 z) =
                e.toHom.toFun (tensorPure ((restrictKUnpack x).val i) z) := by
              change e.toHom.toFun (tensorPure ((restrictKUnpack x).val i) 1) *
                  e.toHom.toFun (tensorPure 1 z) = _
              rw [← e.toHom.map_mul, tensorPure_mul, mul_one, one_mul]
            rw [hE, e.left_inv]
            dsimp only [liftFZ]
            rw [tensorMapLeft_pure, restrictKScalarHom_apply]
            have hInl : (tensorInl (restrictK E) Z).toFun (restrictKPack (AlgElem.basisVec i)) =
                tensorPure (restrictKPack (AlgElem.basisVec i)) 1 := rfl
            rw [hInl, tensorPure_mul, one_mul, ← restrictKPack_mul]
            congr 2
            rw [mul_comm, AlgElem.scalar_mul_eq_smul]
      _ = tensorPure (restrictKPack (sumFin fun i : Fin p =>
            AlgElem.smul ((restrictKUnpack x).val i) (AlgElem.basisVec i))) z := by
            have hSumPack : ∀ {m : Nat} (g : Fin m → AlgElem E),
                restrictKPack (sumFin g) = sumFin (fun i => restrictKPack (g i)) := by
              intro m
              induction m with
              | zero =>
                  intro _; apply AlgElem.ext; intro idx
                  rw [← pairIdx_fst_snd idx]; dsimp only [restrictKPack]; rw [unflattenVec_pairIdx]
                  change ((0 : AlgElem E).val (fstIdx idx)).val (sndIdx idx) =
                    (0 : AlgElem (restrictK E)).val (pairIdx (fstIdx idx) (sndIdx idx))
                  rw [AlgElem.zero_val, vecZero_apply, AlgElem.zero_val, vecZero_apply,
                    AlgElem.zero_val, vecZero_apply]
              | succ m ih => intro g; rw [sumFin_succ, restrictKPack_add, ih, sumFin_succ]
            rw [hSumPack, tensorPure_sumFin_left]
      _ = tensorPure x z := by
            rw [← AlgElem.eq_sumFin_basisVec (restrictKUnpack x), restrictK_pack_unpack]
  have hFwdInj : ∀ {u1 u2}, fwd.toFun u1 = fwd.toFun u2 → u1 = u2 := fun {u1 u2} h => by
    have h1 := congrArg bwdFun h
    rw [hBwdFwd, hBwdFwd] at h1; exact h1
  let bwd : AlgHom (baseChangeAlg E φ) (tensorAlg (restrictK E) Z) :=
    { toFun := bwdFun
      map_one := hFwdInj (by rw [hFwdBwd, fwd.map_one])
      map_add := hBwdAdd
      map_mul := fun x y => hFwdInj (by rw [hFwdBwd, fwd.map_mul, hFwdBwd, hFwdBwd])
      map_smul := fun c x => hFwdInj (by rw [hFwdBwd, fwd.map_smul, hFwdBwd]) }
  exact { toHom := fwd, invHom := bwd, left_inv := hBwdFwd, right_inv := hFwdBwd }

theorem baseChangeTensorIso_inr {dF p dZ dB : Nat} {F : FinFieldExt K dF}
    (E : FinAlgebra (AlgElem F.toFinAlgebra) p) (Z : FinAlgebra K dZ)
    {B : FinAlgebra K dB} (e : AlgIso (tensorAlg F.toFinAlgebra Z) B) (z : AlgElem Z) :
    (baseChangeTensorIso E Z e).toHom.toFun ((tensorInr (restrictK E) Z).toFun z) =
      (baseChangeInr E (e.toHom.comp (tensorInl F.toFinAlgebra Z))).toFun
        (e.toHom.toFun ((tensorInr F.toFinAlgebra Z).toFun z)) := by
  change (tensorLift (baseChangeInl E _) _).toFun (tensorPure 1 z) = _
  rw [tensorLift_pure, (baseChangeInl E _).map_one, one_mul]
  rfl

section ChainDescent

variable [DecidableEq K]

/-- Pointwise equal subgroups of an `AutoGroup` have isomorphic fixed fields. -/
def fixedFieldEqIso {N : Nat} {L : FinFieldExt K N} (hK : CharZeroField K) (G : AutoGroup L)
    {H1 H2 : Subgroup G.toFinGroup} (hEq : ∀ g, H1.mem g = H2.mem g) :
    AlgIso (G.fixedField hK H1).toFinAlgebra (G.fixedField hK H2).toFinAlgebra := by
  have hSub12 : H1.Le H2 := fun g hg => (hEq g).symm.trans hg
  have hSub21 : H2.Le H1 := fun g hg => (hEq g).trans hg
  let mkHom : ∀ {A B : Subgroup G.toFinGroup}, B.Le A →
      AlgHom (G.fixedField hK A).toFinAlgebra (G.fixedField hK B).toFinAlgebra := fun {A B} hLe =>
    { toFun := fun x => G.fixedFieldLift hK B ((G.fixedFieldIncl hK A).toFun x)
      map_one := by
        apply (G.fixedFieldIncl hK B).injective
        rw [G.fixedFieldIncl_lift hK B _ (fun g _ => by
          rw [(G.fixedFieldIncl hK A).map_one]; exact (G.aut g).map_one),
          (G.fixedFieldIncl hK A).map_one, (G.fixedFieldIncl hK B).map_one]
      map_add := fun x y => by
        apply (G.fixedFieldIncl hK B).injective
        have hFix : ∀ z : AlgElem (G.fixedField hK A).toFinAlgebra,
            ∀ g, B.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK A).toFun z) =
              (G.fixedFieldIncl hK A).toFun z := fun z g hg =>
          G.fixedFieldIncl_fixed hK A z g (hLe g hg)
        rw [(G.fixedFieldIncl hK B).map_add, G.fixedFieldIncl_lift hK B _ (hFix (x + y)),
          G.fixedFieldIncl_lift hK B _ (hFix x), G.fixedFieldIncl_lift hK B _ (hFix y),
          (G.fixedFieldIncl hK A).map_add]
      map_mul := fun x y => by
        apply (G.fixedFieldIncl hK B).injective
        have hFix : ∀ z : AlgElem (G.fixedField hK A).toFinAlgebra,
            ∀ g, B.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK A).toFun z) =
              (G.fixedFieldIncl hK A).toFun z := fun z g hg =>
          G.fixedFieldIncl_fixed hK A z g (hLe g hg)
        rw [(G.fixedFieldIncl hK B).map_mul, G.fixedFieldIncl_lift hK B _ (hFix (x * y)),
          G.fixedFieldIncl_lift hK B _ (hFix x), G.fixedFieldIncl_lift hK B _ (hFix y),
          (G.fixedFieldIncl hK A).map_mul]
      map_smul := fun c x => by
        apply (G.fixedFieldIncl hK B).injective
        have hFix : ∀ z : AlgElem (G.fixedField hK A).toFinAlgebra,
            ∀ g, B.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK A).toFun z) =
              (G.fixedFieldIncl hK A).toFun z := fun z g hg =>
          G.fixedFieldIncl_fixed hK A z g (hLe g hg)
        rw [(G.fixedFieldIncl hK B).map_smul, G.fixedFieldIncl_lift hK B _ (hFix (AlgElem.smul c x)),
          G.fixedFieldIncl_lift hK B _ (hFix x), (G.fixedFieldIncl hK A).map_smul] }
  let fwd := mkHom hSub21
  let bwd := mkHom hSub12
  refine ⟨fwd, bwd, ?_, ?_⟩
  · intro x
    apply (G.fixedFieldIncl hK H1).injective
    have hFix1 : ∀ g, H2.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK H1).toFun x) =
        (G.fixedFieldIncl hK H1).toFun x := fun g hg => G.fixedFieldIncl_fixed hK H1 x g (hSub21 g hg)
    have hFix2 : ∀ g, H1.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK H2).toFun (fwd.toFun x)) =
        (G.fixedFieldIncl hK H2).toFun (fwd.toFun x) := fun g hg =>
      G.fixedFieldIncl_fixed hK H2 (fwd.toFun x) g (hSub12 g hg)
    change (G.fixedFieldIncl hK H1).toFun (G.fixedFieldLift hK H1 ((G.fixedFieldIncl hK H2).toFun (fwd.toFun x))) = _
    rw [G.fixedFieldIncl_lift hK H1 _ hFix2]
    exact G.fixedFieldIncl_lift hK H2 _ hFix1
  · intro y
    apply (G.fixedFieldIncl hK H2).injective
    have hFix1 : ∀ g, H1.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK H2).toFun y) =
        (G.fixedFieldIncl hK H2).toFun y := fun g hg => G.fixedFieldIncl_fixed hK H2 y g (hSub12 g hg)
    have hFix2 : ∀ g, H2.mem g = true → (G.aut g).toFun ((G.fixedFieldIncl hK H1).toFun (bwd.toFun y)) =
        (G.fixedFieldIncl hK H1).toFun (bwd.toFun y) := fun g hg =>
      G.fixedFieldIncl_fixed hK H1 (bwd.toFun y) g (hSub21 g hg)
    change (G.fixedFieldIncl hK H2).toFun (G.fixedFieldLift hK H2 ((G.fixedFieldIncl hK H1).toFun (bwd.toFun y))) = _
    rw [G.fixedFieldIncl_lift hK H2 _ hFix2]
    exact G.fixedFieldIncl_lift hK H1 _ hFix1

/-- Every prime in a `PrimeCyclicChain` is bounded by `G.order`. -/
theorem PrimeCyclicChain.primes_le_order {G : FinGroup} :
    {KSub HSub : Subgroup G} → (c : Subgroup.PrimeCyclicChain G KSub HSub) →
    ∀ p, p ∈ c.primes → p ≤ G.order
  | _, _, .refl _, _, h => False.elim (List.not_mem_nil h)
  | KSub, _, .cons (M := MSub) step rest, p, h => by
      cases h with
      | head =>
          have hCard := step.card_eq
          have hKPos : 1 ≤ KSub.card := KSub.card_pos
          have hMLe : MSub.card ≤ G.order := MSub.card_le
          have hP : step.p ≤ step.p * KSub.card := by
            calc step.p = step.p * 1 := (Nat.mul_one step.p).symm
            _ ≤ step.p * KSub.card := Nat.mul_le_mul_left step.p hKPos
          exact Nat.le_trans hP (hCard ▸ hMLe)
      | tail _ hTail => exact primes_le_order rest p hTail

/-- An automorphism group of order equal to the field dimension `N` is Galois (`L^G = K`). -/
theorem AutoGroup.isGalois_of_order_eq {N : Nat} {L : FinFieldExt K N} (hK : CharZeroField K)
    (G : AutoGroup L) (hOrd : G.order = N) : G.IsGalois := by
  have hProd := G.artin_card_mul_fixedDim hK (Subgroup.top G.toFinGroup)
  have hTopCard : (Subgroup.top G.toFinGroup).card = G.order := by
    have hAll : ∀ (n : Nat), countFin (fun _ : Fin n => true) = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          change (if true = true then 1 else 0) + countFin (fun _ : Fin n => true) = n + 1
          rw [ite_eq_left rfl, ih, Nat.add_comm]
    exact hAll G.order
  rw [hTopCard, hOrd] at hProd
  have hNPos : 0 < N := by rw [← hOrd]; exact G.order_pos
  have hDim1 : G.fixedDim (Subgroup.top G.toFinGroup) = 1 := by
    have hMul : N * G.fixedDim (Subgroup.top G.toFinGroup) = N * 1 := by
      rw [Nat.mul_one]; exact hProd
    exact Nat.eq_of_mul_eq_mul_left hNPos hMul
  intro x hFix
  let Ftop := G.fixedField hK (Subgroup.top G.toFinGroup)
  have hTopFix : ∀ g : Fin G.order, (Subgroup.top G.toFinGroup).mem g = true → (G.aut g).toFun x = x :=
    fun g _ => hFix g
  let y : AlgElem Ftop.toFinAlgebra := G.fixedFieldLift hK (Subgroup.top G.toFinGroup) x
  have hyIncl : (G.fixedFieldIncl hK (Subgroup.top G.toFinGroup)).toFun y = x :=
    G.fixedFieldIncl_lift hK (Subgroup.top G.toFinGroup) x hTopFix
  have hOneNz : (1 : AlgElem Ftop.toFinAlgebra) ≠ 0 := by
    intro h0
    have hL := congrArg (G.fixedFieldIncl hK (Subgroup.top G.toFinGroup)).toFun h0
    rw [(G.fixedFieldIncl hK (Subgroup.top G.toFinGroup)).map_one,
      (G.fixedFieldIncl hK (Subgroup.top G.toFinGroup)).map_zero] at hL
    have h10 : (1 : K) = 0 := L.scalar_injective (by rw [AlgElem.scalar_one, AlgElem.scalar_zero]; exact hL)
    exact one_ne_zero_of_charZero hK h10
  have h0Lt : 0 < G.fixedDim (Subgroup.top G.toFinGroup) := by rw [hDim1]; exact Nat.zero_lt_one
  have hOne0Nz : (1 : AlgElem Ftop.toFinAlgebra).val ⟨0, h0Lt⟩ ≠ 0 := by
    intro h0; apply hOneNz; apply AlgElem.ext; intro i
    have hi : i = ⟨0, h0Lt⟩ := by
      apply Fin.ext
      have hiLt : i.val < 1 := by rw [← hDim1]; exact i.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hiLt)
    rw [hi, h0]; exact (vecZero_apply _).symm
  let c : K := y.val ⟨0, h0Lt⟩ * ((1 : AlgElem Ftop.toFinAlgebra).val ⟨0, h0Lt⟩)⁻¹
  have hyEq : y = AlgElem.scalar c := by
    apply AlgElem.ext; intro i
    have hi : i = ⟨0, h0Lt⟩ := by
      apply Fin.ext
      have hiLt : i.val < 1 := by rw [← hDim1]; exact i.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hiLt)
    rw [hi]
    change y.val ⟨0, h0Lt⟩ = (AlgElem.smul c (1 : AlgElem Ftop.toFinAlgebra)).val ⟨0, h0Lt⟩
    rw [AlgElem.smul_val, vecSmul_apply]
    dsimp only [c]
    rw [mul_assoc, mul_comm _ ((1 : AlgElem Ftop.toFinAlgebra).val _),
      ExplicitField.mul_inv_cancel _ hOne0Nz, mul_one]
  refine ⟨c, ?_⟩
  rw [← hyIncl, hyEq, (G.fixedFieldIncl hK (Subgroup.top G.toFinGroup)).map_scalar]

/-- A Galois automorphism group (`L^G = K`) has order equal to the extension degree `N`. -/
theorem AutoGroup.order_eq_of_isGalois {N : Nat} {L : FinFieldExt K N} (hK : CharZeroField K)
    (G : AutoGroup L) (hGal : G.IsGalois) : G.order = N := by
  have hProd := G.artin_card_mul_fixedDim hK (Subgroup.top G.toFinGroup)
  have hTopCard : (Subgroup.top G.toFinGroup).card = G.order := by
    have hAll : ∀ (n : Nat), countFin (fun _ : Fin n => true) = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          change (if true = true then 1 else 0) + countFin (fun _ : Fin n => true) = n + 1
          rw [ite_eq_left rfl, ih, Nat.add_comm]
    exact hAll G.order
  rw [hTopCard] at hProd
  have hDimPos : 1 ≤ G.fixedDim (Subgroup.top G.toFinGroup) := by
    cases hd : G.fixedDim (Subgroup.top G.toFinGroup) with
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    | zero =>
        exfalso
        rw [hd, Nat.mul_zero] at hProd
        have hN0 : N = 0 := hProd.symm
        apply L.one_ne_zero
        apply vector_ext; intro i
        exact False.elim (Nat.not_lt_zero i.val (hN0 ▸ i.isLt))
  have hDimLe : G.fixedDim (Subgroup.top G.toFinGroup) ≤ 1 := by
    by_cases hLe : G.fixedDim (Subgroup.top G.toFinGroup) ≤ 1
    · exact hLe
    · exfalso
      have h2 : 2 ≤ G.fixedDim (Subgroup.top G.toFinGroup) := by omega0
      let iso := (G.fixedFieldTopIso hK hGal).symm
      let e0 : AlgElem (G.fixedField hK (Subgroup.top G.toFinGroup)).toFinAlgebra :=
        AlgElem.basisVec ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) h2⟩
      let e1 : AlgElem (G.fixedField hK (Subgroup.top G.toFinGroup)).toFinAlgebra :=
        AlgElem.basisVec ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) h2⟩
      let c0 : K := (iso.toHom.toFun e0).val ⟨0, Nat.zero_lt_one⟩
      let c1 : K := (iso.toHom.toFun e1).val ⟨0, Nat.zero_lt_one⟩
      have hIsoInj : ∀ x : AlgElem (G.fixedField hK (Subgroup.top G.toFinGroup)).toFinAlgebra,
          (iso.toHom.toFun x).val ⟨0, Nat.zero_lt_one⟩ = 0 → x = 0 := by
        intro x hx
        have hZ : iso.toHom.toFun x = 0 := by
          apply AlgElem.ext; intro i
          have hi : i = ⟨0, Nat.zero_lt_one⟩ :=
            Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
          rw [hi, hx]; exact (vecZero_apply _).symm
        calc x = iso.invHom.toFun (iso.toHom.toFun x) := (iso.left_inv x).symm
        _ = iso.invHom.toFun 0 := congrArg iso.invHom.toFun hZ
        _ = 0 := iso.invHom.map_zero
      let v := AlgElem.smul c1 e0 - AlgElem.smul c0 e1
      have hv0 : v = 0 := by
        apply hIsoInj
        rw [iso.toHom.map_sub, iso.toHom.map_smul, iso.toHom.map_smul,
          AlgElem.sub_val, vecSub_apply, AlgElem.smul_val, vecSmul_apply,
          AlgElem.smul_val, vecSmul_apply]
        change c1 * c0 - c0 * c1 = 0; ring1
      have hC1 : c1 = 0 := by
        have hAt0 := congrArg (fun x => x.val ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) h2⟩) hv0
        rw [AlgElem.sub_val, vecSub_apply, AlgElem.smul_val, vecSmul_apply,
          AlgElem.smul_val, vecSmul_apply, AlgElem.zero_val, vecZero_apply] at hAt0
        dsimp only [e0, e1] at hAt0
        rw [AlgElem.basisVec_val, unitVec_apply, ite_eq_left rfl,
          AlgElem.basisVec_val, unitVec_apply,
          ite_eq_right (by intro h; exact Nat.noConfusion (congrArg Fin.val h))] at hAt0
        calc c1 = c1 * 1 - c0 * 0 := by ring1
        _ = 0 := hAt0
      have he10 : e1 = 0 := hIsoInj e1 hC1
      have h10 := congrArg (fun x => x.val ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) h2⟩) he10
      dsimp only [e1] at h10
      rw [AlgElem.basisVec_val, unitVec_apply, ite_eq_left rfl, AlgElem.zero_val, vecZero_apply] at h10
      exact one_ne_zero_of_charZero hK h10
  have hDim1 : G.fixedDim (Subgroup.top G.toFinGroup) = 1 := Nat.le_antisymm hDimLe hDimPos
  rw [hDim1, Nat.mul_one] at hProd
  exact hProd

/-- Characterization of Galois extensions by group order: `G.IsGalois ↔ G.order = N`. -/
theorem AutoGroup.isGalois_iff_order_eq {N : Nat} {L : FinFieldExt K N} (hK : CharZeroField K)
    (G : AutoGroup L) : G.IsGalois ↔ G.order = N :=
  ⟨AutoGroup.order_eq_of_isGalois hK G, AutoGroup.isGalois_of_order_eq hK G⟩

/-- Reusable Kummer descent along any `PrimeCyclicChain G KSub HSub`:
given a radical tower `T0` over `K` containing `tensorAlg (fixedField HSub) Z` (via `iso0`)
and explicit `p`-th roots of unity in `Z` for every prime `p ∈ chain.primes`, extends `T0`
by one pure radical step per link of `chain` to obtain a radical tower containing
`tensorAlg (fixedField KSub) Z`. -/
def extendTowerAlongChain {N : Nat} {L : FinFieldExt K N} (hK : CharZeroField K) (G : AutoGroup L)
    {dZ : Nat} (Z : FinAlgebra K dZ) :
    {KSub HSub : Subgroup G.toFinGroup} →
    (chain : Subgroup.PrimeCyclicChain G.toFinGroup KSub HSub) →
    {h0 r0 : Nat} → {B0 : FinAlgebra K r0} →
    PureRadicalTower K h0 r0 B0 →
    AlgIso (tensorAlg (G.fixedField hK HSub).toFinAlgebra Z) B0 →
    ((p : Nat) → p ∈ chain.primes → { ζ : AlgElem Z // sumFin (fun j : Fin p => ζ ^ j.val) = 0 }) →
    Σ (h r : Nat) (B : FinAlgebra K r),
      PureRadicalTower K h r B ×
        AlgIso (tensorAlg (G.fixedField hK KSub).toFinAlgebra Z) B
  | _, _, .refl hEq, h0, r0, B0, T0, iso0, _ =>
      ⟨h0, r0, B0, T0, (tensorIsoLeft (fixedFieldEqIso hK G hEq) Z).trans iso0⟩
  | KSub, _, .cons (M := MSub) step rest, h0, r0, B0, T0, iso0, roots => by
      obtain ⟨hM, rM, BM, TM, isoM⟩ :=
        extendTowerAlongChain hK G Z rest T0 iso0 (fun q hq => roots q (List.mem_cons_of_mem step.p hq))
      obtain ⟨ext, ⟨isoE, _⟩⟩ := G.cyclicStepOfPrimeStep hK step
      let F := G.fixedField hK MSub
      have hF : CharZeroField (AlgElem F.toFinAlgebra) := charZero_finFieldExt hK F
      let nb := cyclicNormalBasis hF ext
      let φ : AlgHom F.toFinAlgebra BM := isoM.toHom.comp (tensorInl F.toFinAlgebra Z)
      let ζZ := roots step.p List.mem_cons_self
      let inZ : AlgHom Z BM := isoM.toHom.comp (tensorInr F.toFinAlgebra Z)
      let ζM : AlgElem BM := inZ.toFun ζZ.val
      have hZetaM : sumFin (fun j : Fin step.p => ζM ^ j.val) = 0 := by
        have h1 : sumFin (fun j : Fin step.p => ζM ^ j.val) =
            inZ.toFun (sumFin fun j : Fin step.p => ζZ.val ^ j.val) := by
          rw [inZ.map_sumFin]
          apply sumFin_congr; intro j; exact (inZ.map_pow ζZ.val j.val).symm
        rw [h1, ζZ.property, inZ.map_zero]
      obtain ⟨rad, ⟨isoKum, _⟩⟩ := kummerStepIso hK nb φ hZetaM
      let isoGlue : AlgIso (tensorAlg (restrictK ext.E.toFinAlgebra) Z)
          (baseChangeAlg ext.E.toFinAlgebra φ) :=
        baseChangeTensorIso ext.E.toFinAlgebra Z isoM
      let isoLeft : AlgIso (tensorAlg (G.fixedField hK KSub).toFinAlgebra Z)
          (tensorAlg (restrictK ext.E.toFinAlgebra) Z) :=
        tensorIsoLeft isoE.symm Z
      let isoFinal : AlgIso (tensorAlg (G.fixedField hK KSub).toFinAlgebra Z)
          (radicalStepAlg BM step.p (Nat.le_trans (Nat.le_succ 1) step.pPrime.two_le) rad) :=
        (isoLeft.trans isoGlue).trans isoKum
      let TFinal := PureRadicalTower.snoc TM step.p step.pPrime.two_le rad
      exact ⟨hM + 1, step.p * rM, _, TFinal, isoFinal⟩

/-- If the base tower `T0` satisfies `AllSteps P` and every prime in `chain.primes` satisfies `P`,
then the extended tower returned by `extendTowerAlongChain` also satisfies `AllSteps P`. -/
theorem extendTowerAlongChain_allSteps {N : Nat} {L : FinFieldExt K N} (hK : CharZeroField K)
    (G : AutoGroup L) {dZ : Nat} (Z : FinAlgebra K dZ) (P : Nat → Prop) :
    {KSub HSub : Subgroup G.toFinGroup} →
    (chain : Subgroup.PrimeCyclicChain G.toFinGroup KSub HSub) →
    {h0 r0 : Nat} → {B0 : FinAlgebra K r0} →
    (T0 : PureRadicalTower K h0 r0 B0) →
    (iso0 : AlgIso (tensorAlg (G.fixedField hK HSub).toFinAlgebra Z) B0) →
    (roots : (p : Nat) → p ∈ chain.primes → { ζ : AlgElem Z // sumFin (fun j : Fin p => ζ ^ j.val) = 0 }) →
    T0.AllSteps P → (∀ p ∈ chain.primes, P p) →
    (extendTowerAlongChain hK G Z chain T0 iso0 roots).2.2.2.1.AllSteps P
  | _, _, .refl _, _, _, _, _, _, _, hT0, _ => hT0
  | _, _, .cons step rest, _, _, _, T0, iso0, roots, hT0, hPrimes =>
      ⟨hPrimes step.p List.mem_cons_self,
        extendTowerAlongChain_allSteps hK G Z P rest T0 iso0
          (fun q hq => roots q (List.mem_cons_of_mem step.p hq)) hT0
          (fun q hq => hPrimes q (List.mem_cons_of_mem step.p hq))⟩

end ChainDescent

end BaseChangeTensor

/-! ### Section 2: Explicit prime finite field `ZModPrime` and constructive primitive roots -/

section ZModField

private theorem mod_add_left (p a b : Nat) : (a % p + b) % p = (a + b) % p := by
  have hD := Division.mod_add_div a p
  have hEq : a + b = p * (a / p) + (a % p + b) := by
    calc a + b = (a % p + p * (a / p)) + b := by rw [hD]
    _ = p * (a / p) + (a % p + b) := by ring1
  rw [hEq, Remainder.mul_add_mod]

private theorem mod_add_right (p a b : Nat) : (a + b % p) % p = (a + b) % p := by
  rw [Nat.add_comm a (b % p), mod_add_left, Nat.add_comm]

private theorem mod_mul_left (p a b : Nat) : (a % p * b) % p = (a * b) % p := by
  have hD := Division.mod_add_div a p
  have hEq : a * b = p * ((a / p) * b) + a % p * b := by
    calc a * b = (a % p + p * (a / p)) * b := by rw [hD]
    _ = p * ((a / p) * b) + a % p * b := by ring1
  rw [hEq, Remainder.mul_add_mod]

private theorem mod_mul_right (p a b : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_comm a (b % p), mod_mul_left, Nat.mul_comm]

private theorem mod_pow_base (p a : Nat) : (k : Nat) → ((a % p) ^ k) % p = (a ^ k) % p
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ, pow_succ, ← mod_mul_left, mod_pow_base p a k, mod_mul_left, mod_mul_right]

private theorem nodup_ofFn_of_inj {α : Type*} :
    {m : Nat} → (f : Fin m → α) → (∀ i j, f i = f j → i = j) → (List.ofFn f).Nodup
  | 0, _, _ => List.nodup_nil
  | _ + 1, f, hInj => by
      rw [OfFn.Basic.ofFn_succ]
      refine List.Pairwise.cons (fun y hy hEq => ?_)
        (nodup_ofFn_of_inj (fun i => f i.succ) (fun i j h =>
          Fin.ext (Nat.succ.inj (congrArg Fin.val (hInj i.succ j.succ h)))))
      obtain ⟨j, hj⟩ := OfFn.Basic.mem_ofFn.mp hy
      have h0 : f 0 = f j.succ := hEq.trans hj.symm
      exact Nat.noConfusion (congrArg Fin.val (hInj 0 j.succ h0))

private theorem int_natAbs_neg (a : Int) : (-a).natAbs = a.natAbs := by
  cases a with
  | ofNat m =>
      cases m with
      | zero => rfl
      | succ _ => rfl
  | negSucc _ => rfl

private theorem int_natAbs_mul (a b : Int) : (a * b).natAbs = a.natAbs * b.natAbs := by
  have hOf : ∀ m n : Nat, (Int.ofNat m * Int.ofNat n).natAbs = m * n := fun _ _ => rfl
  have hNS : ∀ k : Nat, Int.negSucc k = -(Int.ofNat (k + 1)) := fun _ => rfl
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => exact hOf m n
      | negSucc n =>
          have hEq : Int.ofNat m * Int.negSucc n = -(Int.ofNat m * Int.ofNat (n + 1)) := by
            rw [hNS]; ring1
          rw [hEq, int_natAbs_neg]; exact hOf m (n + 1)
  | negSucc m =>
      cases b with
      | ofNat n =>
          have hEq : Int.negSucc m * Int.ofNat n = -(Int.ofNat (m + 1) * Int.ofNat n) := by
            rw [hNS]; ring1
          rw [hEq, int_natAbs_neg]; exact hOf (m + 1) n
      | negSucc n =>
          have hEq : Int.negSucc m * Int.negSucc n = Int.ofNat (m + 1) * Int.ofNat (n + 1) := by
            rw [hNS, hNS]; ring1
          rw [hEq]; exact hOf (m + 1) (n + 1)

private theorem nat_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact hb
  · rw [ite_eq_right h]; exact ha

set_option genInjectivity false in
/-- Elements of the prime finite field `ℤ/pℤ`, represented as `Fin p`. -/
structure ZModPrime (p : Nat) where
  /-- Canonical residue in `Fin p`. -/
  val : Fin p
deriving DecidableEq

/-- Explicit field instance on `ZModPrime p` for any prime `p`. -/
@[instance_reducible] def zModPrimeField {p : Nat} (hp : NumberTheory.Prime p) :
    ExplicitField (ZModPrime p) :=
  let zeroZ : ZModPrime p := ⟨⟨0, hp.pos⟩⟩
  let oneZ : ZModPrime p := ⟨⟨1, hp.one_lt⟩⟩
  let addZ (a b : ZModPrime p) : ZModPrime p := ⟨⟨(a.val.val + b.val.val) % p, Nat.mod_lt _ hp.pos⟩⟩
  let negZ (a : ZModPrime p) : ZModPrime p := ⟨⟨(p - a.val.val) % p, Nat.mod_lt _ hp.pos⟩⟩
  let mulZ (a b : ZModPrime p) : ZModPrime p := ⟨⟨(a.val.val * b.val.val) % p, Nat.mod_lt _ hp.pos⟩⟩
  let invZ (a : ZModPrime p) : ZModPrime p :=
    if h : a.val.val = 0 then zeroZ
    else ⟨(primeModInv hp a.val.val (Nat.pos_of_ne_zero h) a.val.isLt).val⟩
  let subZ (a b : ZModPrime p) : ZModPrime p := addZ a (negZ b)
  let divZ (a b : ZModPrime p) : ZModPrime p := mulZ a (invZ b)
  letI : Zero (ZModPrime p) := ⟨zeroZ⟩
  letI : One (ZModPrime p) := ⟨oneZ⟩
  letI : Add (ZModPrime p) := ⟨addZ⟩
  letI : Neg (ZModPrime p) := ⟨negZ⟩
  letI : Mul (ZModPrime p) := ⟨mulZ⟩
  have hAddComm : ∀ a b, addZ a b = addZ b a := fun a b => by
    cases a; cases b; apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [addZ]; rw [Nat.add_comm]
  have hAddAssoc : ∀ a b c, addZ (addZ a b) c = addZ a (addZ b c) := fun a b c => by
    apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [addZ]
    rw [mod_add_left, mod_add_right, Nat.add_assoc]
  have hZeroAdd : ∀ a, addZ zeroZ a = a := fun a => by
    apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [addZ, zeroZ]
    rw [Nat.zero_add, Remainder.mod_eq_of_lt a.val.isLt]
  have hAddZero : ∀ a, addZ a zeroZ = a := fun a => (hAddComm a zeroZ).trans (hZeroAdd a)
  have hNegAdd : ∀ a, addZ (negZ a) a = zeroZ := fun a => by
    apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [addZ, negZ, zeroZ]
    rw [mod_add_left, Nat.sub_add_cancel (Nat.le_of_lt a.val.isLt), Nat.mod_self]
  have hMulComm : ∀ a b, mulZ a b = mulZ b a := fun a b => by
    apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [mulZ]; rw [Nat.mul_comm]
  have hMulAssoc : ∀ a b c, mulZ (mulZ a b) c = mulZ a (mulZ b c) := fun a b c => by
    apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [mulZ]
    rw [mod_mul_left, mod_mul_right, Nat.mul_assoc]
  have hOneMul : ∀ a, mulZ oneZ a = a := fun a => by
    apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [mulZ, oneZ]
    rw [Nat.one_mul, Remainder.mod_eq_of_lt a.val.isLt]
  have hZeroMul : ∀ a, mulZ zeroZ a = zeroZ := fun a => by
    apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [mulZ, zeroZ]
    rw [Nat.zero_mul, Nat.zero_mod]
  have hMulZero : ∀ a, mulZ a zeroZ = zeroZ := fun a => (hMulComm a zeroZ).trans (hZeroMul a)
  have hLeftDistrib : ∀ a b c, mulZ a (addZ b c) = addZ (mulZ a b) (mulZ a c) := fun a b c => by
    apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [mulZ, addZ]
    rw [mod_mul_right, mod_add_left, mod_add_right, Nat.mul_add]
  have hRightDistrib : ∀ a b c, mulZ (addZ a b) c = addZ (mulZ a c) (mulZ b c) := fun a b c => by
    rw [hMulComm, hLeftDistrib, hMulComm c a, hMulComm c b]
  have hMulInv : ∀ a, a ≠ zeroZ → mulZ a (invZ a) = oneZ := fun a ha => by
    have ha0 : a.val.val ≠ 0 := fun h0 => ha (congrArg ZModPrime.mk (Fin.ext h0))
    apply congrArg ZModPrime.mk; apply Fin.ext
    dsimp only [mulZ, invZ, oneZ]; rw [dite_eq_right ha0]
    exact (primeModInv hp a.val.val (Nat.pos_of_ne_zero ha0) a.val.isLt).property
  have hMulNeZero : ∀ {a b}, a ≠ zeroZ → b ≠ zeroZ → mulZ a b ≠ zeroZ := fun {a b} ha hb h0 => by
    have ha0 : a.val.val ≠ 0 := fun h => ha (congrArg ZModPrime.mk (Fin.ext h))
    have hb0 : b.val.val ≠ 0 := fun h => hb (congrArg ZModPrime.mk (Fin.ext h))
    have hMod0 : (a.val.val * b.val.val) % p = 0 := congrArg (fun z : ZModPrime p => z.val.val) h0
    have hDvd : p ∣ a.val.val * b.val.val := Divisibility.of_mod_eq_zero hMod0
    have hNotA : ¬p ∣ a.val.val := fun hD => by
      have hLe := Divisibility.le_of_dvd (Nat.pos_of_ne_zero ha0) hD
      exact Nat.not_lt_of_le hLe a.val.isLt
    have hDvdB : p ∣ b.val.val := Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp hNotA hDvd
    have hLeB := Divisibility.le_of_dvd (Nat.pos_of_ne_zero hb0) hDvdB
    exact Nat.not_lt_of_le hLeB b.val.isLt
  have hOneNeZero : oneZ ≠ zeroZ := fun h =>
    Nat.noConfusion (congrArg (fun z : ZModPrime p => z.val.val) h)
  have hInvNeZero : ∀ {a}, a ≠ zeroZ → invZ a ≠ zeroZ := fun {a} ha h0 => by
    have h1 := hMulInv a ha
    rw [h0, hMulZero] at h1
    exact hOneNeZero h1.symm
  have hNegZero : negZ zeroZ = zeroZ := by
    apply congrArg ZModPrime.mk; apply Fin.ext; dsimp only [negZ, zeroZ]; rw [Nat.sub_zero, Nat.mod_self]
  have hMulNegLeft : ∀ a b, mulZ (negZ a) b = negZ (mulZ a b) := fun a b => by
    have hSum : addZ (mulZ (negZ a) b) (mulZ a b) = zeroZ := by
      rw [← hRightDistrib, hNegAdd, hZeroMul]
    have hEq := congrArg (addZ · (negZ (mulZ a b))) hSum
    rw [hAddAssoc, hAddComm (mulZ a b), hNegAdd, hAddZero, hZeroAdd] at hEq
    exact hEq
  have hInvNeg : ∀ a, invZ (negZ a) = negZ (invZ a) := fun a => by
    by_cases ha : a = zeroZ
    · subst ha; rw [hNegZero]
      have hInv0 : invZ zeroZ = zeroZ := by dsimp only [invZ]; rw [dite_eq_left rfl]
      rw [hInv0, hNegZero]
    · have hNegNe : negZ a ≠ zeroZ := fun h0 => by
        have hEq := congrArg (addZ · a) h0
        rw [hNegAdd, hZeroAdd] at hEq
        exact ha hEq.symm
      have hProd : mulZ (negZ a) (negZ (invZ a)) = oneZ := by
        rw [hMulNegLeft, hMulComm, hMulNegLeft, hMulComm, hMulInv a ha]
        have hNegNeg : negZ (negZ oneZ) = oneZ := by
          have h1 := congrArg (addZ (negZ (negZ oneZ))) (hNegAdd oneZ)
          rw [hAddZero, ← hAddAssoc, hNegAdd, hZeroAdd] at h1
          exact h1.symm
        exact hNegNeg
      have hProd2 : mulZ (negZ a) (invZ (negZ a)) = oneZ := hMulInv (negZ a) hNegNe
      have hEq := congrArg (mulZ (invZ (negZ a))) (hProd2.trans hProd.symm)
      rw [← hMulAssoc, ← hMulAssoc, hMulComm (invZ (negZ a)), hMulInv (negZ a) hNegNe,
        hOneMul, hOneMul] at hEq
      exact hEq
  let cr : CommRing (ZModPrime p) :=
    Purelib.Algebra.Ring.commRingOfAxioms hAddAssoc hZeroAdd hNegAdd hMulAssoc hMulComm hOneMul
      hLeftDistrib subZ (fun _ _ => rfl)
  { toCommRing := cr
    inv := invZ
    div := divZ
    div_eq_mul_inv := fun _ _ => rfl
    mul_inv_cancel := hMulInv
    mul_ne_zero := hMulNeZero
    inv_ne_zero := hInvNeZero
    inv_neg := hInvNeg }

private theorem zModPrime_zero_val {p : Nat} (hp : NumberTheory.Prime p) :
    let _ := zModPrimeField hp; (0 : ZModPrime p).val.val = 0 := by rfl

private theorem zModPrime_one_val {p : Nat} (hp : NumberTheory.Prime p) :
    let _ := zModPrimeField hp; (1 : ZModPrime p).val.val = 1 := by rfl

private theorem zModPrime_mul_val {p : Nat} (hp : NumberTheory.Prime p) (a b : ZModPrime p) :
    let _ := zModPrimeField hp; (a * b).val.val = (a.val.val * b.val.val) % p := by rfl

private theorem zModPrime_pow_val {p : Nat} (hp : NumberTheory.Prime p) (a : ZModPrime p) (k : Nat) :
    let _ := zModPrimeField hp; (a ^ k).val.val = (a.val.val ^ k) % p := by
  let _ : ExplicitField (ZModPrime p) := zModPrimeField hp
  dsimp only
  induction k with
  | zero => rw [pow_zero, pow_zero, zModPrime_one_val hp, Remainder.mod_eq_of_lt hp.one_lt]
  | succ k ih =>
      rw [pow_succ, zModPrime_mul_val hp, ih, mod_mul_left, pow_succ]

/-- Multiplicative order of `a ∈ {1, ..., p - 1}` modulo prime `p`. -/
def modOrder {p : Nat} (hp : NumberTheory.Prime p) (a : Nat) (ha1 : 1 ≤ a) (ha2 : a < p) :
    { r : Nat // 1 ≤ r ∧ r < p ∧ (a ^ r) % p = 1 ∧
      ∀ k : Nat, 1 ≤ k → k < r → (a ^ k) % p ≠ 1 } := by
  have hpPos := hp.pos
  have haMod : ∀ k : Nat, (a ^ k) % p ≠ 0 := by
    intro k h0
    induction k with
    | zero => rw [pow_zero, Remainder.mod_eq_of_lt hp.one_lt] at h0; exact Nat.noConfusion h0
    | succ k ih =>
        have hDvd : p ∣ a ^ k * a := Divisibility.of_mod_eq_zero (by rw [← pow_succ]; exact h0)
        have hNotA : ¬p ∣ a := fun hD => Nat.not_lt_of_le (Divisibility.le_of_dvd ha1 hD) ha2
        have hDvdK : p ∣ a ^ k := Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp hNotA
          (by rw [Nat.mul_comm]; exact hDvd)
        exact ih (Divisibility.mod_eq_zero_of_dvd hDvdK)
  have hEx : ∃ k : Fin (p - 1), (a ^ (k.val + 1)) % p = 1 := by
    let p1 := p - 1
    have hpEq : p1 + 1 = p := by have := hp.two_le; omega0
    let f : Fin (p1 + 1) → Fin p1 := fun i =>
      ⟨(a ^ i.val) % p - 1, by
        have hLt := Nat.mod_lt (a ^ i.val) hpPos
        have hNe := haMod i.val
        omega0⟩
    obtain ⟨i, j, hij, hEq⟩ := fin_pigeonhole f
    have hModEq : (a ^ i.val) % p = (a ^ j.val) % p := by
      have hv := congrArg Fin.val hEq
      dsimp only [f] at hv
      have h1 := haMod i.val
      have h2 := haMod j.val
      omega0
    have hDiff : ∀ u v : Nat, u < v → v < p → (a ^ u) % p = (a ^ v) % p →
        (a ^ (v - u)) % p = 1 := by
      intro u v huv hvLt hUV
      have hSub : u + (v - u) = v := Nat.add_sub_of_le (Nat.le_of_lt huv)
      have hPow : a ^ v = a ^ u * a ^ (v - u) := by rw [← pow_add, hSub]
      have hInv := primeModInv hp ((a ^ u) % p) (Nat.pos_of_ne_zero (haMod u)) (Nat.mod_lt _ hpPos)
      have h1 : ((a ^ u) % p * hInv.val.val) % p = 1 := hInv.property
      have h2 : ((a ^ v) % p * hInv.val.val) % p = (a ^ (v - u)) % p := by
        rw [mod_mul_left, hPow, Nat.mul_assoc, Nat.mul_comm (a ^ (v - u)), ← Nat.mul_assoc,
          ← mod_mul_left, ← mod_mul_left p (a ^ u), h1, Nat.one_mul]
      rw [← hUV] at h2
      exact h2.symm.trans h1
    refine ⟨⟨j.val - i.val - 1, by have := j.isLt; omega0⟩, ?_⟩
    have hE : j.val - i.val - 1 + 1 = j.val - i.val := by omega0
    rw [hE]; exact hDiff i.val j.val hij (by have := j.isLt; omega0) hModEq
  let rec go : (k : Nat) → (∀ j : Nat, 1 ≤ j → j < k → (a ^ j) % p ≠ 1) →
      (fuel : Nat) → k + fuel = p →
      { r : Nat // 1 ≤ r ∧ r < p ∧ (a ^ r) % p = 1 ∧
        ∀ j : Nat, 1 ≤ j → j < r → (a ^ j) % p ≠ 1 }
    | k, hMin, 0, hEq =>
        False.elim (by
          obtain ⟨m, hm⟩ := hEx
          have hKp : k = p := (Nat.add_zero k).symm.trans hEq
          have hLt : m.val + 1 < k := by
            rw [hKp]
            exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ m.isLt) (Nat.le_of_eq (Nat.sub_add_cancel hp.pos))
          exact hMin (m.val + 1) (Nat.succ_le_succ (Nat.zero_le _)) hLt hm)
    | k, hMin, fuel + 1, hEq =>
        if hk : 1 ≤ k then
          if h1 : (a ^ k) % p = 1 then
            ⟨k, hk,
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ fuel)) (Nat.le_of_eq hEq),
              h1, hMin⟩
          else
            go (k + 1) (fun j hj1 hjLt => by
              by_cases hjEq : j = k
              · rw [hjEq]; exact h1
              · exact hMin j hj1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hjLt) hjEq))
              fuel (by rw [Nat.add_assoc, Nat.add_comm 1 fuel]; exact hEq)
        else
          go (k + 1) (fun j hj1 hjLt =>
            False.elim (by
              have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hk))
              rw [hk0] at hjLt
              exact Nat.not_lt_of_le hj1 hjLt))
            fuel (by rw [Nat.add_assoc, Nat.add_comm 1 fuel]; exact hEq)
  exact go 1 (fun _ hj1 hjLt => False.elim (Nat.not_lt_of_le hj1 hjLt)) (p - 1)
    (by rw [Nat.add_comm, Nat.sub_add_cancel hp.pos])

/-- The multiplicative order of `a` divides every `n` with `a^n ≡ 1 (mod p)`. -/
theorem modOrder_dvd_of_pow_eq_one {p a r n : Nat} (hp : NumberTheory.Prime p)
    (hr1 : 1 ≤ r) (hrPow : (a ^ r) % p = 1)
    (hrMin : ∀ k : Nat, 1 ≤ k → k < r → (a ^ k) % p ≠ 1)
    (hnPow : (a ^ n) % p = 1) : r ∣ n := by
  have hD := Division.mod_add_div n r
  have hQ : (a ^ (r * (n / r))) % p = 1 := by
    rw [pow_mul, ← mod_pow_base, hrPow, one_pow, Remainder.mod_eq_of_lt hp.one_lt]
  have hRem1 : (a ^ (n % r)) % p = 1 := by
    have hEq : (a ^ n) % p = (a ^ (n % r)) % p := by
      conv_lhs => rw [← hD, pow_add, ← mod_mul_right, hQ, Nat.mul_one]
    exact hEq.symm.trans hnPow
  by_cases hRem0 : n % r = 0
  · exact Divisibility.of_mod_eq_zero hRem0
  · exfalso
    exact hrMin (n % r) (Nat.pos_of_ne_zero hRem0) (Nat.mod_lt n hr1) hRem1

private theorem mul_pow_nat (a b : Nat) : (n : Nat) → (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by rw [pow_succ, pow_succ, pow_succ, mul_pow_nat a b n]; ring1

private theorem coprime_of_gcd_eq_one (r s : Nat) (hG : (GCD.Extended.compute r s).gcd = 1) :
    ∀ {d : Nat}, d ∣ r → d ∣ s → d = 1 := by
  intro d hdr hds
  have hSpec := GCD.Extended.compute_spec r s
  obtain ⟨qr, hqr⟩ := hdr
  obtain ⟨qs, hqs⟩ := hds
  have hBez : (1 : Int) = (GCD.Extended.compute r s).left * (r : Int) +
      (GCD.Extended.compute r s).right * (s : Int) := by
    have h := hSpec.1; rw [hG] at h; exact h
  have hDvd1 : (d : Int) ∣ (1 : Int) := by
    refine ⟨(GCD.Extended.compute r s).left * (qr : Int) +
        (GCD.Extended.compute r s).right * (qs : Int), ?_⟩
    rw [hBez, hqr, hqs, Int.natCast_mul, Int.natCast_mul]; ring1
  obtain ⟨c, hc⟩ := hDvd1
  have hAbs := congrArg Int.natAbs hc
  rw [int_natAbs_mul, Int.natAbs_natCast] at hAbs
  cases d with
  | zero => rw [Nat.zero_mul] at hAbs; exact Nat.noConfusion hAbs
  | succ d' =>
      cases d' with
      | zero => rfl
      | succ d'' =>
          cases hAbsC : c.natAbs with
          | zero => rw [hAbsC, Nat.mul_zero] at hAbs; exact Nat.noConfusion hAbs
          | succ c' =>
              rw [hAbsC] at hAbs
              have hGe : 2 ≤ (d'' + 2) * (c' + 1) := by
                rw [Nat.mul_succ]
                exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
                  (Nat.le_add_left (d'' + 2) _)
              have h1 : 1 = (d'' + 2) * (c' + 1) := hAbs
              omega0

/-- Strip all factors of prime `q` from a positive natural `n`. -/
private def stripPrime {q : Nat} (hq : NumberTheory.Prime q) :
    (n : Nat) → 1 ≤ n → { km : Nat × Nat // n = q ^ km.1 * km.2 ∧ 1 ≤ km.2 ∧ ¬q ∣ km.2 } :=
  strongRecType (fun n rec hn =>
    if hDiv : n % q = 0 then
      let m := n / q
      have hDvd : q ∣ n := Divisibility.of_mod_eq_zero hDiv
      have hMul : m * q = n := Division.div_mul_cancel hDvd
      have hmPos : 1 ≤ m := by
        cases hm : m with
        | zero => rw [hm, Nat.zero_mul] at hMul; omega0
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hmLt : m < n := Division.div_lt_self hn hq.one_lt
      let sub := rec m hmLt hmPos
      ⟨(sub.val.1 + 1, sub.val.2), by
        refine ⟨?_, sub.property.2.1, sub.property.2.2⟩
        calc n = m * q := hMul.symm
        _ = (q ^ sub.val.1 * sub.val.2) * q := congrArg (· * q) sub.property.1
        _ = q ^ (sub.val.1 + 1) * sub.val.2 := by rw [pow_succ]; ring1⟩
    else
      ⟨(0, n), ⟨by rw [pow_zero, Nat.one_mul], hn, fun hD => hDiv (Divisibility.mod_eq_zero_of_dvd hD)⟩⟩)

/-- Split positive `r, s` into `r = r1 * r2`, `s = s1 * s2` with `gcd(r1, s1) = 1` and `r, s ∣ r1*s1`. -/
private def splitToCoprimeLcm :
    (r : Nat) → 1 ≤ r → (s : Nat) → 1 ≤ s →
    { t : (Nat × Nat) × (Nat × Nat) //
      r = t.1.1 * t.1.2 ∧ s = t.2.1 * t.2.2 ∧ 1 ≤ t.1.1 ∧ 1 ≤ t.2.1 ∧
      (GCD.Extended.compute t.1.1 t.2.1).gcd = 1 ∧
      r ∣ t.1.1 * t.2.1 ∧ s ∣ t.1.1 * t.2.1 } :=
  strongRecType (fun r rec hr s hs =>
    let g := (GCD.Extended.compute r s).gcd
    have hSpec := GCD.Extended.compute_spec r s
    if hg1 : g = 1 then
      ⟨((r, 1), (s, 1)),
        ⟨(Nat.mul_one r).symm, (Nat.mul_one s).symm, hr, hs, hg1, ⟨s, rfl⟩, ⟨r, Nat.mul_comm r s⟩⟩⟩
    else
      have hgPos : 1 ≤ g := by
        cases hgv : g with
        | zero =>
            obtain ⟨c, hc⟩ := hSpec.2.1
            have hc0 : r = 0 * c := hgv ▸ hc
            rw [Nat.zero_mul] at hc0; omega0
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hg2 : 2 ≤ g := by omega0
      let pf := Factor.compute g hg2
      let q := pf.factor
      have hq : NumberTheory.Prime q := pf.factorPrime
      have hqR : q ∣ r := Divisibility.trans pf.factorDivides hSpec.2.1
      have hqS : q ∣ s := Divisibility.trans pf.factorDivides hSpec.2.2
      let sr := stripPrime hq r hr
      let ss := stripPrime hq s hs
      let k1 := sr.val.1; let m1 := sr.val.2
      let k2 := ss.val.1; let m2 := ss.val.2
      have hSrEq : r = q ^ k1 * m1 := sr.property.1
      have hm1Pos : 1 ≤ m1 := sr.property.2.1
      have hNotQM1 : ¬q ∣ m1 := sr.property.2.2
      have hSsEq : s = q ^ k2 * m2 := ss.property.1
      have hm2Pos : 1 ≤ m2 := ss.property.2.1
      have hNotQM2 : ¬q ∣ m2 := ss.property.2.2
      have hQPowPos : ∀ k : Nat, 1 ≤ q ^ k := by
        intro k
        induction k with
        | zero => exact Nat.le_refl 1
        | succ k ih => rw [pow_succ]; exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hq.pos)
      have hPowGt : 1 < q ^ k1 := by
        cases hk : k1 with
        | zero =>
            exfalso
            have hEq := hSrEq; rw [hk, pow_zero, Nat.one_mul] at hEq
            exact hNotQM1 (hEq ▸ hqR)
        | succ k' =>
            rw [pow_succ]
            calc 1 < q := hq.one_lt
            _ = 1 * q := (Nat.one_mul q).symm
            _ ≤ q ^ k' * q := Nat.mul_le_mul_right q (hQPowPos k')
      have hr2Lt : m1 < r := by
        have h1 : 1 * m1 < q ^ k1 * m1 := Nat.mul_lt_mul_of_pos_right hPowGt hm1Pos
        rw [Nat.one_mul, ← hSrEq] at h1; exact h1
      let sub := rec m1 hr2Lt hm1Pos m2 hm2Pos
      let r1 := sub.val.1.1; let r2 := sub.val.1.2
      let s1 := sub.val.2.1; let s2 := sub.val.2.2
      have hSubR : m1 = r1 * r2 := sub.property.1
      have hSubS : m2 = s1 * s2 := sub.property.2.1
      have hr1Pos : 1 ≤ r1 := sub.property.2.2.1
      have hs1Pos : 1 ≤ s1 := sub.property.2.2.2.1
      have hSubG : (GCD.Extended.compute r1 s1).gcd = 1 := sub.property.2.2.2.2.1
      have hSubDvdR : m1 ∣ r1 * s1 := sub.property.2.2.2.2.2.1
      have hSubDvdS : m2 ∣ r1 * s1 := sub.property.2.2.2.2.2.2
      have hNotQR1 : ¬q ∣ r1 := fun hD => hNotQM1 (Divisibility.trans hD ⟨r2, hSubR⟩)
      have hNotQS1 : ¬q ∣ s1 := fun hD => hNotQM2 (Divisibility.trans hD ⟨s2, hSubS⟩)
      have hPowCoprime : ∀ {x y : Nat} (k : Nat),
          (GCD.Extended.compute x y).gcd = 1 → ¬q ∣ y →
          (GCD.Extended.compute (q ^ k * x) y).gcd = 1 := by
        intro x y k hxy hqy
        let d := (GCD.Extended.compute (q ^ k * x) y).gcd
        have hdSpec := GCD.Extended.compute_spec (q ^ k * x) y
        by_cases hd1 : d = 1
        · exact hd1
        · exfalso
          have hYPos : 1 ≤ y := by
            cases y with
            | zero => exact False.elim (hqy ⟨0, rfl⟩)
            | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
          have hdPos : 1 ≤ d := by
            cases hdv : d with
            | zero =>
                obtain ⟨c, hc⟩ := hdSpec.2.2
                have hc0 : y = 0 * c := hdv ▸ hc
                rw [Nat.zero_mul] at hc0; omega0
            | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
          have hd2 : 2 ≤ d := by omega0
          let pfd := Factor.compute d hd2
          have hpdX : pfd.factor ∣ q ^ k * x := Divisibility.trans pfd.factorDivides hdSpec.2.1
          have hpdY : pfd.factor ∣ y := Divisibility.trans pfd.factorDivides hdSpec.2.2
          have hpdNotQ : ¬pfd.factor ∣ q := fun hD => by
            rcases hq.eq_one_or_self_of_dvd pfd.factor hD with h1 | hEq
            · have := pfd.factorPrime.two_le; omega0
            · exact hqy (hEq ▸ hpdY)
          have hpdNotQPow : ∀ m : Nat, ¬pfd.factor ∣ q ^ m := by
            intro m
            induction m with
            | zero => rw [pow_zero]; exact pfd.factorPrime.not_dvd_one
            | succ m ih =>
                intro hD; rw [pow_succ] at hD
                exact ih (Factor.prime_dvd_right_of_dvd_mul_of_not_dvd pfd.factorPrime hpdNotQ
                  (by rw [Nat.mul_comm]; exact hD))
          have hpdX' : pfd.factor ∣ x :=
            Factor.prime_dvd_right_of_dvd_mul_of_not_dvd pfd.factorPrime (hpdNotQPow k) hpdX
          have h1 := coprime_of_gcd_eq_one x y hxy hpdX' hpdY
          have := pfd.factorPrime.two_le; omega0
      have hPowDvdPow : ∀ {a b : Nat}, a ≤ b → q ^ a ∣ q ^ b := fun {a b} hab =>
        ⟨q ^ (b - a), by rw [← pow_add, Nat.add_sub_of_le hab]⟩
      if hLe : k2 ≤ k1 then
        ⟨((q ^ k1 * r1, r2), (s1, q ^ k2 * s2)), by
          refine ⟨?_, ?_, ?_, hs1Pos, hPowCoprime k1 hSubG hNotQS1, ?_, ?_⟩
          · rw [hSrEq, hSubR, Nat.mul_assoc]
          · rw [hSsEq, hSubS]; ring1
          · exact Nat.le_trans (hQPowPos k1) (Nat.le_mul_of_pos_right _ hr1Pos)
          · obtain ⟨cr, hcr⟩ := hSubDvdR
            refine ⟨cr, ?_⟩
            dsimp only
            calc q ^ k1 * r1 * s1 = q ^ k1 * (r1 * s1) := by ring1
            _ = q ^ k1 * (m1 * cr) := by rw [hcr]
            _ = (q ^ k1 * m1) * cr := by ring1
            _ = r * cr := by rw [← hSrEq]
          · obtain ⟨cs, hcs⟩ := hSubDvdS
            obtain ⟨cq, hcq⟩ := hPowDvdPow hLe
            refine ⟨cq * cs, ?_⟩
            dsimp only
            calc q ^ k1 * r1 * s1
                = (q ^ k2 * cq) * (r1 * s1) := by rw [← hcq]; ring1
            _ = (q ^ k2 * cq) * (m2 * cs) := by rw [hcs]
            _ = (q ^ k2 * m2) * (cq * cs) := by ring1
            _ = s * (cq * cs) := by rw [← hSsEq]⟩
      else
        have hLe' : k1 ≤ k2 := Nat.le_of_not_ge hLe
        have hGComm : (GCD.Extended.compute s1 r1).gcd = 1 := by
          have hdS := GCD.Extended.compute_spec s1 r1
          exact coprime_of_gcd_eq_one r1 s1 hSubG hdS.2.2 hdS.2.1
        have hGCop2 : (GCD.Extended.compute r1 (q ^ k2 * s1)).gcd = 1 := by
          have h1 := hPowCoprime k2 hGComm hNotQR1
          have hdS := GCD.Extended.compute_spec r1 (q ^ k2 * s1)
          exact coprime_of_gcd_eq_one (q ^ k2 * s1) r1 h1 hdS.2.2 hdS.2.1
        ⟨((r1, q ^ k1 * r2), (q ^ k2 * s1, s2)), by
          refine ⟨?_, ?_, hr1Pos, ?_, hGCop2, ?_, ?_⟩
          · rw [hSrEq, hSubR]; ring1
          · rw [hSsEq, hSubS, Nat.mul_assoc]
          · exact Nat.le_trans (hQPowPos k2) (Nat.le_mul_of_pos_right _ hs1Pos)
          · obtain ⟨cr, hcr⟩ := hSubDvdR
            obtain ⟨cq, hcq⟩ := hPowDvdPow hLe'
            refine ⟨cq * cr, ?_⟩
            dsimp only
            calc r1 * (q ^ k2 * s1)
                = (q ^ k1 * cq) * (r1 * s1) := by rw [← hcq]; ring1
            _ = (q ^ k1 * cq) * (m1 * cr) := by rw [hcr]
            _ = (q ^ k1 * m1) * (cq * cr) := by ring1
            _ = r * (cq * cr) := by rw [← hSrEq]
          · obtain ⟨cs, hcs⟩ := hSubDvdS
            refine ⟨cs, ?_⟩
            dsimp only
            calc r1 * (q ^ k2 * s1) = q ^ k2 * (r1 * s1) := by ring1
            _ = q ^ k2 * (m2 * cs) := by rw [hcs]
            _ = (q ^ k2 * m2) * cs := by ring1
            _ = s * cs := by rw [← hSsEq]⟩)

set_option genInjectivity false in
private structure ModResidue (p : Nat) where
  val : Nat
  pos : 1 ≤ val
  lt : val < p

/-- Combine two residues modulo `p` into one whose order is divisible by both orders. -/
private def combineModOrders {p : Nat} (hp : NumberTheory.Prime p)
    (a b : ModResidue p) :
    { c : ModResidue p //
      (modOrder hp a.val a.pos a.lt).val ∣ (modOrder hp c.val c.pos c.lt).val ∧
      (modOrder hp b.val b.pos b.lt).val ∣ (modOrder hp c.val c.pos c.lt).val } := by
  let oa := modOrder hp a.val a.pos a.lt
  let ob := modOrder hp b.val b.pos b.lt
  let sp := splitToCoprimeLcm oa.val oa.property.1 ob.val ob.property.1
  let r1 := sp.val.1.1; let r2 := sp.val.1.2
  let s1 := sp.val.2.1; let s2 := sp.val.2.2
  let a' := (a.val ^ r2) % p
  let b' := (b.val ^ s2) % p
  let c := (a' * b') % p
  have hPowNe0 : ∀ {x : Nat} (hx1 : 1 ≤ x) (hx2 : x < p) (k : Nat), (x ^ k) % p ≠ 0 := by
    intro x hx1 hx2 k
    induction k with
    | zero => rw [pow_zero, Remainder.mod_eq_of_lt hp.one_lt]; exact Nat.succ_ne_zero 0
    | succ k ih =>
        intro h0
        have hDvd : p ∣ x ^ k * x := Divisibility.of_mod_eq_zero (by rw [← pow_succ]; exact h0)
        have hNotX : ¬p ∣ x := fun hD => Nat.not_lt_of_le (Divisibility.le_of_dvd hx1 hD) hx2
        exact ih (Divisibility.mod_eq_zero_of_dvd
          (Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp hNotX
            (by rw [Nat.mul_comm]; exact hDvd)))
  have ha'1 : 1 ≤ a' := Nat.pos_of_ne_zero (hPowNe0 a.pos a.lt r2)
  have ha'2 : a' < p := Nat.mod_lt _ hp.pos
  have hb'1 : 1 ≤ b' := Nat.pos_of_ne_zero (hPowNe0 b.pos b.lt s2)
  have hb'2 : b' < p := Nat.mod_lt _ hp.pos
  have hc1 : 1 ≤ c := by
    apply Nat.pos_of_ne_zero; intro h0
    have hDvd : p ∣ a' * b' := Divisibility.of_mod_eq_zero h0
    have hNotA : ¬p ∣ a' := fun hD => Nat.not_lt_of_le (Divisibility.le_of_dvd ha'1 hD) ha'2
    have hDvdB : p ∣ b' := Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp hNotA hDvd
    exact Nat.not_lt_of_le (Divisibility.le_of_dvd hb'1 hDvdB) hb'2
  have hc2 : c < p := Nat.mod_lt _ hp.pos
  have hOrdA' : ∀ k : Nat, (a' ^ k) % p = 1 → r1 ∣ k := fun k hk => by
    have hPow : (a.val ^ (r2 * k)) % p = 1 := by
      rw [pow_mul, ← mod_pow_base]; exact hk
    have hDvd : oa.val ∣ r2 * k := modOrder_dvd_of_pow_eq_one hp oa.property.1 oa.property.2.2.1
      oa.property.2.2.2 hPow
    rw [sp.property.1] at hDvd
    obtain ⟨q, hq⟩ := hDvd
    have hr2Pos : 0 < r2 := by
      cases hrv : r2 with
      | zero =>
          have h := sp.property.1; change oa.val = r1 * r2 at h
          rw [hrv, Nat.mul_zero] at h; have := oa.property.1; omega0
      | succ _ => exact Nat.zero_lt_succ _
    have hEq : r2 * k = r2 * (r1 * q) := by rw [hq]; ring1
    exact ⟨q, Nat.eq_of_mul_eq_mul_left hr2Pos hEq⟩
  have hOrdB' : ∀ k : Nat, (b' ^ k) % p = 1 → s1 ∣ k := fun k hk => by
    have hPow : (b.val ^ (s2 * k)) % p = 1 := by
      rw [pow_mul, ← mod_pow_base]; exact hk
    have hDvd : ob.val ∣ s2 * k := modOrder_dvd_of_pow_eq_one hp ob.property.1 ob.property.2.2.1
      ob.property.2.2.2 hPow
    rw [sp.property.2.1] at hDvd
    obtain ⟨q, hq⟩ := hDvd
    have hs2Pos : 0 < s2 := by
      cases hsv : s2 with
      | zero =>
          have h := sp.property.2.1; change ob.val = s1 * s2 at h
          rw [hsv, Nat.mul_zero] at h; have := ob.property.1; omega0
      | succ _ => exact Nat.zero_lt_succ _
    have hEq : s2 * k = s2 * (s1 * q) := by rw [hq]; ring1
    exact ⟨q, Nat.eq_of_mul_eq_mul_left hs2Pos hEq⟩
  have hA'Pow : (a' ^ r1) % p = 1 := by
    rw [mod_pow_base, ← pow_mul, Nat.mul_comm r2 r1, ← sp.property.1]; exact oa.property.2.2.1
  have hB'Pow : (b' ^ s1) % p = 1 := by
    rw [mod_pow_base, ← pow_mul, Nat.mul_comm s2 s1, ← sp.property.2.1]; exact ob.property.2.2.1
  let oc := modOrder hp c hc1 hc2
  have hR1Dvd : r1 ∣ oc.val := by
    have hPow1 : (a' ^ (oc.val * s1)) % p = 1 := by
      have hC : (c ^ (oc.val * s1)) % p = 1 := by
        rw [pow_mul, ← mod_pow_base, oc.property.2.2.1, one_pow, Remainder.mod_eq_of_lt hp.one_lt]
      have hB : (b' ^ (oc.val * s1)) % p = 1 := by
        rw [Nat.mul_comm, pow_mul, ← mod_pow_base, hB'Pow, one_pow, Remainder.mod_eq_of_lt hp.one_lt]
      rw [mod_pow_base, mul_pow_nat, ← mod_mul_right, hB, Nat.mul_one] at hC
      exact hC
    have hDvd := hOrdA' (oc.val * s1) hPow1
    have hG := sp.property.2.2.2.2.1
    have hSpec := GCD.Extended.compute_spec r1 s1
    obtain ⟨q, hq⟩ := hDvd
    have hBez : (1 : Int) = (GCD.Extended.compute r1 s1).left * (r1 : Int) +
        (GCD.Extended.compute r1 s1).right * (s1 : Int) := by
      have h := hSpec.1; rw [hG] at h; exact h
    have hDivInt : (r1 : Int) ∣ (oc.val : Int) := by
      refine ⟨(GCD.Extended.compute r1 s1).left * (oc.val : Int) +
          (GCD.Extended.compute r1 s1).right * (q : Int), ?_⟩
      have hCast : (oc.val : Int) * (s1 : Int) = (r1 : Int) * (q : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul, hq]
      calc
        (oc.val : Int) = (oc.val : Int) * 1 := (mul_one _).symm
        _ = (oc.val : Int) * ((GCD.Extended.compute r1 s1).left * (r1 : Int) +
            (GCD.Extended.compute r1 s1).right * (s1 : Int)) := by rw [← hBez]
        _ = (r1 : Int) * ((GCD.Extended.compute r1 s1).left * (oc.val : Int)) +
            (GCD.Extended.compute r1 s1).right * ((oc.val : Int) * (s1 : Int)) := by ring1
        _ = (r1 : Int) * ((GCD.Extended.compute r1 s1).left * (oc.val : Int)) +
            (GCD.Extended.compute r1 s1).right * ((r1 : Int) * (q : Int)) := by rw [hCast]
        _ = (r1 : Int) * ((GCD.Extended.compute r1 s1).left * (oc.val : Int) +
            (GCD.Extended.compute r1 s1).right * (q : Int)) := by ring1
    obtain ⟨m, hm⟩ := hDivInt
    have hAbs := congrArg Int.natAbs hm
    rw [Int.natAbs_natCast, int_natAbs_mul, Int.natAbs_natCast] at hAbs
    exact ⟨m.natAbs, hAbs⟩
  have hS1Dvd : s1 ∣ oc.val := by
    have hPow1 : (b' ^ (oc.val * r1)) % p = 1 := by
      have hC : (c ^ (oc.val * r1)) % p = 1 := by
        rw [pow_mul, ← mod_pow_base, oc.property.2.2.1, one_pow, Remainder.mod_eq_of_lt hp.one_lt]
      have hA : (a' ^ (oc.val * r1)) % p = 1 := by
        rw [Nat.mul_comm, pow_mul, ← mod_pow_base, hA'Pow, one_pow, Remainder.mod_eq_of_lt hp.one_lt]
      rw [mod_pow_base, mul_pow_nat, ← mod_mul_left, hA, Nat.one_mul] at hC
      exact hC
    have hDvd := hOrdB' (oc.val * r1) hPow1
    have hG := sp.property.2.2.2.2.1
    have hSpec := GCD.Extended.compute_spec r1 s1
    obtain ⟨q, hq⟩ := hDvd
    have hBez : (1 : Int) = (GCD.Extended.compute r1 s1).left * (r1 : Int) +
        (GCD.Extended.compute r1 s1).right * (s1 : Int) := by
      have h := hSpec.1; rw [hG] at h; exact h
    have hDivInt : (s1 : Int) ∣ (oc.val : Int) := by
      refine ⟨(GCD.Extended.compute r1 s1).left * (q : Int) +
          (GCD.Extended.compute r1 s1).right * (oc.val : Int), ?_⟩
      have hCast : (oc.val : Int) * (r1 : Int) = (s1 : Int) * (q : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul, hq]
      calc
        (oc.val : Int) = (oc.val : Int) * 1 := (mul_one _).symm
        _ = (oc.val : Int) * ((GCD.Extended.compute r1 s1).left * (r1 : Int) +
            (GCD.Extended.compute r1 s1).right * (s1 : Int)) := by rw [← hBez]
        _ = (GCD.Extended.compute r1 s1).left * ((oc.val : Int) * (r1 : Int)) +
            (s1 : Int) * ((GCD.Extended.compute r1 s1).right * (oc.val : Int)) := by ring1
        _ = (GCD.Extended.compute r1 s1).left * ((s1 : Int) * (q : Int)) +
            (s1 : Int) * ((GCD.Extended.compute r1 s1).right * (oc.val : Int)) := by rw [hCast]
        _ = (s1 : Int) * ((GCD.Extended.compute r1 s1).left * (q : Int) +
            (GCD.Extended.compute r1 s1).right * (oc.val : Int)) := by ring1
    obtain ⟨m, hm⟩ := hDivInt
    have hAbs := congrArg Int.natAbs hm
    rw [Int.natAbs_natCast, int_natAbs_mul, Int.natAbs_natCast] at hAbs
    exact ⟨m.natAbs, hAbs⟩
  have hProdDvd : r1 * s1 ∣ oc.val := by
    obtain ⟨q1, hq1⟩ := hR1Dvd
    have hG := sp.property.2.2.2.2.1
    have hSpec := GCD.Extended.compute_spec r1 s1
    have hBez : (1 : Int) = (GCD.Extended.compute r1 s1).left * (r1 : Int) +
        (GCD.Extended.compute r1 s1).right * (s1 : Int) := by
      have h := hSpec.1; rw [hG] at h; exact h
    obtain ⟨q2, hq2⟩ := hS1Dvd
    have hDivInt : (s1 : Int) ∣ (q1 : Int) := by
      refine ⟨(GCD.Extended.compute r1 s1).left * (q2 : Int) +
          (GCD.Extended.compute r1 s1).right * (q1 : Int), ?_⟩
      have hCast : (q1 : Int) * (r1 : Int) = (s1 : Int) * (q2 : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul, Nat.mul_comm q1 r1, ← hq1, hq2]
      calc
        (q1 : Int) = (q1 : Int) * 1 := (mul_one _).symm
        _ = (q1 : Int) * ((GCD.Extended.compute r1 s1).left * (r1 : Int) +
            (GCD.Extended.compute r1 s1).right * (s1 : Int)) := by rw [← hBez]
        _ = (GCD.Extended.compute r1 s1).left * ((q1 : Int) * (r1 : Int)) +
            (s1 : Int) * ((GCD.Extended.compute r1 s1).right * (q1 : Int)) := by ring1
        _ = (GCD.Extended.compute r1 s1).left * ((s1 : Int) * (q2 : Int)) +
            (s1 : Int) * ((GCD.Extended.compute r1 s1).right * (q1 : Int)) := by rw [hCast]
        _ = (s1 : Int) * ((GCD.Extended.compute r1 s1).left * (q2 : Int) +
            (GCD.Extended.compute r1 s1).right * (q1 : Int)) := by ring1
    obtain ⟨m, hm⟩ := hDivInt
    have hAbs := congrArg Int.natAbs hm
    rw [Int.natAbs_natCast, int_natAbs_mul, Int.natAbs_natCast] at hAbs
    refine ⟨m.natAbs, ?_⟩
    rw [hq1, hAbs, Nat.mul_assoc]
  exact ⟨⟨c, hc1, hc2⟩, ⟨Divisibility.trans sp.property.2.2.2.2.2.1 hProdDvd,
    Divisibility.trans sp.property.2.2.2.2.2.2 hProdDvd⟩⟩

private def foldModOrders {p : Nat} (hp : NumberTheory.Prime p) :
    (m : Nat) → m < p →
    { g : ModResidue p //
      ∀ a : Nat, 1 ≤ a → a ≤ m → (a ^ (modOrder hp g.val g.pos g.lt).val) % p = 1 }
  | 0, _ => ⟨⟨1, Nat.le_refl 1, hp.one_lt⟩, fun _ ha1 ha0 => by omega0⟩
  | m + 1, hmLt => by
      obtain ⟨g0, hPrev⟩ := foldModOrders hp m (Nat.lt_of_succ_lt hmLt)
      let resM : ModResidue p := ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), hmLt⟩
      obtain ⟨c, hDvdPrev, hDvdM⟩ := combineModOrders hp g0 resM
      refine ⟨c, fun a ha1 haLe => ?_⟩
      by_cases haEq : a = m + 1
      · subst haEq
        obtain ⟨q, hq⟩ := hDvdM
        rw [hq, pow_mul, ← mod_pow_base, (modOrder hp resM.val resM.pos resM.lt).property.2.2.1,
          one_pow, Remainder.mod_eq_of_lt hp.one_lt]
      · have haLeM : a ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne haLe haEq)
        obtain ⟨q, hq⟩ := hDvdPrev
        rw [hq, pow_mul, ← mod_pow_base, hPrev a ha1 haLeM,
          one_pow, Remainder.mod_eq_of_lt hp.one_lt]

/-- Constructive primitive root modulo any prime `p`: returns `g ∈ {1, ..., p - 1}`
of exact multiplicative order `p - 1` modulo `p`. -/
def primitiveRootModPrime {p : Nat} (hp : NumberTheory.Prime p) :
    { g : Nat // 1 ≤ g ∧ g < p ∧ (g ^ (p - 1)) % p = 1 ∧
      ∀ k : Nat, 1 ≤ k → k < p - 1 → (g ^ k) % p ≠ 1 } := by
  obtain ⟨gRes, hAll⟩ := foldModOrders hp (p - 1) (by have := hp.two_le; omega0)
  let g := gRes.val
  have hg1 : 1 ≤ g := gRes.pos
  have hg2 : g < p := gRes.lt
  let ord := modOrder hp g hg1 hg2
  let e := ord.val
  have he1 : 1 ≤ e := ord.property.1
  have heLt : e < p := ord.property.2.1
  have heGe : p - 1 ≤ e := by
    let _ : ExplicitField (ZModPrime p) := zModPrimeField hp
    let poly : DensePolynomial (ZModPrime p) := polyXPowSubOne e
    have hPolyNz : poly.isZero = false :=
      DensePolynomial.isZero_false_of_eval_ne (x := (0 : ZModPrime p)) (by
        rw [eval_polyXPowSubOne]
        have h0Pow : (0 : ZModPrime p) ^ e = 0 := by
          cases he : e with
          | zero => omega0
          | succ e' => rw [pow_succ, mul_zero]
        rw [h0Pow, zero_sub]
        intro hNeg
        have h1 : (1 : ZModPrime p) = 0 := by
          calc (1 : ZModPrime p) = -(-(1 : ZModPrime p)) := by ring1
          _ = -(0 : ZModPrime p) := by rw [hNeg]
          _ = 0 := by ring1
        have hv := congrArg (fun z : ZModPrime p => z.val.val) h1
        rw [zModPrime_one_val hp, zModPrime_zero_val hp] at hv
        exact Nat.noConfusion hv)
    let fPt : Fin (p - 1) → ZModPrime p := fun i => ⟨⟨i.val + 1, by omega0⟩⟩
    let pts : List (ZModPrime p) := List.ofFn fPt
    have hNodup : pts.Nodup := nodup_ofFn_of_inj fPt (fun i j h => by
      have hv := congrArg (fun z : ZModPrime p => z.val.val) h
      exact Fin.ext (by change i.val + 1 = j.val + 1 at hv; omega0))
    have hZeros : ∀ x ∈ pts, poly.eval x = 0 := by
      intro x hx
      obtain ⟨i, hi⟩ := OfFn.Basic.mem_ofFn.mp hx
      subst hi
      rw [eval_polyXPowSubOne]
      have hPow1 : fPt i ^ e = 1 := by
        have hv : (fPt i ^ e).val.val = (1 : ZModPrime p).val.val := by
          rw [zModPrime_pow_val hp, zModPrime_one_val hp]
          exact hAll (i.val + 1) (Nat.succ_le_succ (Nat.zero_le _)) (by have := i.isLt; omega0)
        cases hL : (fPt i ^ e) with
        | mk vl =>
            cases hR : (1 : ZModPrime p) with
            | mk vr =>
                rw [hL, hR] at hv
                exact congrArg ZModPrime.mk (Fin.ext hv)
      rw [hPow1, sub_self]
    have hBound := Polynomial.Dense.RootBound.Extensionality.nodup_zeros_length_lt_degreeCount
      poly hPolyNz pts hNodup hZeros
    rw [OfFn.Basic.length_ofFn] at hBound
    have hDegLe : poly.degreeCount ≤ e + 1 := by
      have hS := DensePolynomial.normalize_shift e (DensePolynomial.constant (1 : ZModPrime p))
      have hSub := DensePolynomial.degreeCount_sub_le_of_normalized
        (q := DensePolynomial.constant (1 : ZModPrime p)) hS
      have hShLe := DensePolynomial.degreeCount_shift_le e (DensePolynomial.constant (1 : ZModPrime p))
      have hCLe := DensePolynomial.degreeCount_constant_le_one (1 : ZModPrime p)
      have hSh1 : (DensePolynomial.shift e (DensePolynomial.constant (1 : ZModPrime p))).degreeCount ≤ e + 1 := by
        omega0
      have hMax : max (DensePolynomial.shift e (DensePolynomial.constant (1 : ZModPrime p))).degreeCount
          (DensePolynomial.constant (1 : ZModPrime p)).degreeCount ≤ e + 1 :=
        nat_max_le hSh1 (Nat.le_trans hCLe (Nat.le_add_left 1 e))
      exact Nat.le_trans hSub hMax
    omega0
  have heEq : e = p - 1 := by omega0
  have hPowP1 : (g ^ (p - 1)) % p = 1 := by rw [← heEq]; exact ord.property.2.2.1
  have hMinP1 : ∀ k : Nat, 1 ≤ k → k < p - 1 → (g ^ k) % p ≠ 1 := fun k hk1 hkLt =>
    ord.property.2.2.2 k hk1 (by omega0)
  exact ⟨g, hg1, hg2, hPowP1, hMinP1⟩

end ZModField

/-! ### Section 3: Polynomial evaluation in `K`-algebras and monogenic field extensions `K[X]/(m)` -/

section Monogenic

variable {K : Type*} [ExplicitField K] [DecidableEq K]

/-- Evaluate a descending coefficient list over `K` at an element `a` of a `K`-algebra `A`. -/
@[expose] def evalPolyAlgCoeffs {d : Nat} {A : FinAlgebra K d} (cs : List K) (a : AlgElem A) : AlgElem A :=
  cs.foldl (fun acc c => acc * a + AlgElem.scalar c) 0

/-- Evaluate `f : DensePolynomial K` at an element `a : AlgElem A` of any `K`-algebra `A`. -/
@[expose] def evalPolyAlg {d : Nat} {A : FinAlgebra K d} (f : DensePolynomial K) (a : AlgElem A) : AlgElem A :=
  evalPolyAlgCoeffs f.coeffs a

omit [DecidableEq K] in
private theorem evalPolyAlg_foldl_add {d : Nat} {A : FinAlgebra K d} (a : AlgElem A) :
    ∀ (cs : List K) (acc1 acc2 : AlgElem A),
      cs.foldl (fun acc c => acc * a + AlgElem.scalar c) (acc1 + acc2) =
        cs.foldl (fun acc c => acc * a + AlgElem.scalar c) acc1 + acc2 * a ^ cs.length
  | [], acc1, acc2 => by
      change acc1 + acc2 = acc1 + acc2 * a ^ 0
      rw [pow_zero, mul_one]
  | c :: rest, acc1, acc2 => by
      change rest.foldl _ ((acc1 + acc2) * a + AlgElem.scalar c) =
        rest.foldl _ (acc1 * a + AlgElem.scalar c) + acc2 * a ^ (rest.length + 1)
      have hStep : (acc1 + acc2) * a + AlgElem.scalar c = (acc1 * a + AlgElem.scalar c) + acc2 * a := by ring1
      rw [hStep, evalPolyAlg_foldl_add a rest, pow_succ]; ring1

omit [DecidableEq K] in
theorem evalPolyAlgCoeffs_cons {d : Nat} {A : FinAlgebra K d} (c : K) (cs : List K) (a : AlgElem A) :
    evalPolyAlgCoeffs (c :: cs) a = AlgElem.scalar c * a ^ cs.length + evalPolyAlgCoeffs cs a := by
  unfold evalPolyAlgCoeffs
  change cs.foldl _ (0 * a + AlgElem.scalar c) = AlgElem.scalar c * a ^ cs.length + cs.foldl _ 0
  rw [zero_mul, zero_add]
  have h := evalPolyAlg_foldl_add a cs 0 (AlgElem.scalar c)
  rw [zero_add] at h
  rw [h, add_comm]

theorem evalPolyAlgCoeffs_dropWhile_zero {d : Nat} {A : FinAlgebra K d} (cs : List K) (a : AlgElem A) :
    evalPolyAlgCoeffs (cs.dropWhile (fun c => decide (c = 0))) a = evalPolyAlgCoeffs cs a := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      by_cases hc : c = 0
      · subst hc
        have hDrop : ((0 : K) :: rest).dropWhile (fun x => decide (x = 0)) =
            rest.dropWhile (fun x => decide (x = 0)) := by
          change (match decide ((0 : K) = 0) with | true => rest.dropWhile _ | false => (0 : K) :: rest) = _
          rw [decide_eq_true rfl]
        rw [hDrop, ih, evalPolyAlgCoeffs_cons, AlgElem.scalar_zero, zero_mul, zero_add]
      · have hDrop : (c :: rest).dropWhile (fun x => decide (x = 0)) = c :: rest := by
          change (match decide (c = 0) with | true => rest.dropWhile _ | false => c :: rest) = _
          rw [decide_eq_false hc]
        rw [hDrop]

theorem evalPolyAlg_normalize {d : Nat} {A : FinAlgebra K d} (f : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg f.normalize a = evalPolyAlg f a :=
  evalPolyAlgCoeffs_dropWhile_zero f.coeffs a

omit [DecidableEq K] in
theorem evalPolyAlg_zero {d : Nat} {A : FinAlgebra K d} (a : AlgElem A) :
    evalPolyAlg (0 : DensePolynomial K) a = 0 := rfl

omit [DecidableEq K] in
theorem evalPolyAlg_constant {d : Nat} {A : FinAlgebra K d} (c : K) (a : AlgElem A) :
    evalPolyAlg (DensePolynomial.constant c) a = AlgElem.scalar c := by
  unfold evalPolyAlg DensePolynomial.constant
  rw [evalPolyAlgCoeffs_cons, List.length_nil, pow_zero, mul_one]
  change AlgElem.scalar c + 0 = AlgElem.scalar c
  exact add_zero _

theorem evalPolyAlg_eq_zero_of_isZero {d : Nat} {A : FinAlgebra K d} {f : DensePolynomial K}
    (hf : f.isZero = true) (a : AlgElem A) : evalPolyAlg f a = 0 := by
  rw [← evalPolyAlg_normalize, DensePolynomial.normalize_eq_zero_of_isZero hf]; rfl

omit [DecidableEq K] in
theorem evalPolyAlg_hom {d1 d2 : Nat} {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    (φ : AlgHom A1 A2) (f : DensePolynomial K) (a : AlgElem A1) :
    φ.toFun (evalPolyAlg f a) = evalPolyAlg f (φ.toFun a) := by
  unfold evalPolyAlg
  induction f.coeffs with
  | nil => exact φ.map_zero
  | cons c rest ih =>
      rw [evalPolyAlgCoeffs_cons, evalPolyAlgCoeffs_cons, φ.map_add, φ.map_mul,
        φ.map_scalar, φ.map_pow, ih]

omit [DecidableEq K] in
private theorem evalPolyAlgCoeffs_replicate_zero_append {d : Nat} {A : FinAlgebra K d}
    (n : Nat) (cs : List K) (a : AlgElem A) :
    evalPolyAlgCoeffs (List.replicate n 0 ++ cs) a = evalPolyAlgCoeffs cs a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, evalPolyAlgCoeffs_cons,
        AlgElem.scalar_zero, zero_mul, zero_add, ih]

omit [DecidableEq K] in
private theorem foldl_evalPolyAlg_zipWith_add {d : Nat} {A : FinAlgebra K d} (a : AlgElem A) :
    ∀ (xs ys : List K) (acc1 acc2 : AlgElem A), xs.length = ys.length →
      (List.zipWith (· + ·) xs ys).foldl (fun acc c => acc * a + AlgElem.scalar c) (acc1 + acc2) =
        xs.foldl (fun acc c => acc * a + AlgElem.scalar c) acc1 +
        ys.foldl (fun acc c => acc * a + AlgElem.scalar c) acc2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | x :: xs, y :: ys, acc1, acc2, h => by
      have hTail : xs.length = ys.length := Nat.succ.inj h
      change (List.zipWith (· + ·) xs ys).foldl _ ((acc1 + acc2) * a + AlgElem.scalar (x + y)) =
        xs.foldl _ (acc1 * a + AlgElem.scalar x) + ys.foldl _ (acc2 * a + AlgElem.scalar y)
      have hStep : (acc1 + acc2) * a + AlgElem.scalar (x + y) =
          (acc1 * a + AlgElem.scalar x) + (acc2 * a + AlgElem.scalar y) := by
        rw [AlgElem.scalar_add]; ring1
      rw [hStep]
      exact foldl_evalPolyAlg_zipWith_add a xs ys _ _ hTail

theorem evalPolyAlg_add {d : Nat} {A : FinAlgebra K d} (f g : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (f + g) a = evalPolyAlg f a + evalPolyAlg g a := by
  change evalPolyAlg (DensePolynomial.add f g) a = _
  unfold DensePolynomial.add
  rw [evalPolyAlg_normalize]
  let n := max f.coeffs.length g.coeffs.length
  let ps := DensePolynomial.padLeft (n - f.coeffs.length) f.coeffs
  let qs := DensePolynomial.padLeft (n - g.coeffs.length) g.coeffs
  have hLen : ps.length = qs.length := by
    dsimp only [ps, qs, DensePolynomial.padLeft]
    rw [Append.length_append, Append.length_append, Replicate.length_replicate,
      Replicate.length_replicate, Nat.add_comm (n - f.coeffs.length),
      Subtraction.add_sub_of_le (Order.le_max_left _ _),
      Nat.add_comm (n - g.coeffs.length),
      Subtraction.add_sub_of_le (Order.le_max_right _ _)]
  have hZip := foldl_evalPolyAlg_zipWith_add a ps qs 0 0 hLen
  rw [add_zero] at hZip
  change evalPolyAlgCoeffs (List.zipWith (· + ·) ps qs) a = _
  exact hZip.trans (congrArg₂ (· + ·)
    (evalPolyAlgCoeffs_replicate_zero_append _ _ a)
    (evalPolyAlgCoeffs_replicate_zero_append _ _ a))

omit [DecidableEq K] in
private theorem foldl_evalPolyAlg_map_scale {d : Nat} {A : FinAlgebra K d} (c : K) (a : AlgElem A) :
    ∀ (cs : List K) (acc : AlgElem A),
      (cs.map (c * ·)).foldl (fun acc b => acc * a + AlgElem.scalar b) (AlgElem.smul c acc) =
        AlgElem.smul c (cs.foldl (fun acc b => acc * a + AlgElem.scalar b) acc)
  | [], _ => rfl
  | x :: xs, acc => by
      change (xs.map (c * ·)).foldl _ (AlgElem.smul c acc * a + AlgElem.scalar (c * x)) =
        AlgElem.smul c (xs.foldl _ (acc * a + AlgElem.scalar x))
      have hStep : AlgElem.smul c acc * a + AlgElem.scalar (c * x) =
          AlgElem.smul c (acc * a + AlgElem.scalar x) := by
        rw [AlgElem.smul_add, AlgElem.smul_mul_left, ← AlgElem.scalar_mul_eq_smul c (AlgElem.scalar x),
          ← AlgElem.scalar_mul]
      rw [hStep]
      exact foldl_evalPolyAlg_map_scale c a xs _

theorem evalPolyAlg_scale {d : Nat} {A : FinAlgebra K d} (c : K) (f : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (DensePolynomial.scale c f) a = AlgElem.smul c (evalPolyAlg f a) := by
  unfold DensePolynomial.scale
  rw [evalPolyAlg_normalize]
  have h := foldl_evalPolyAlg_map_scale c a f.coeffs 0
  rw [AlgElem.smul_zero] at h
  exact h

theorem evalPolyAlg_neg {d : Nat} {A : FinAlgebra K d} (f : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (-f) a = -(evalPolyAlg f a) := by
  have hNeg : -f = DensePolynomial.scale (-1 : K) f := by
    apply DensePolynomial.ext
    rw [DensePolynomial.neg_coeffs]
    change f.normalize.coeffs.map (-·) = (DensePolynomial.scale (-1 : K) f).coeffs
    rw [← DensePolynomial.scale_normalize (-1 : K) f]
    unfold DensePolynomial.scale
    have hMap : ∀ cs : List K, cs.map ((-1 : K) * ·) = cs.map (-·) := by
      intro cs
      induction cs with
      | nil => rfl
      | cons x xs ih => rw [List.map_cons, List.map_cons, ih]; exact congrArg (· :: _) (by ring1)
    rw [hMap]
    have hNegEq : (-f).coeffs = f.normalize.coeffs.map (-·) := DensePolynomial.neg_coeffs f
    have hEq := congrArg DensePolynomial.coeffs (DensePolynomial.normalize_neg f)
    rw [hNegEq] at hEq
    have hSub : (⟨f.normalize.coeffs.map (-·)⟩ : DensePolynomial K) = -f := DensePolynomial.ext hNegEq.symm
    rw [hSub]; exact hEq.symm
  rw [hNeg, evalPolyAlg_scale]
  apply AlgElem.ext; intro i
  rw [AlgElem.smul_val, vecSmul_apply, AlgElem.neg_val, vecNeg_apply]; ring1

theorem evalPolyAlg_sub {d : Nat} {A : FinAlgebra K d} (f g : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (f - g) a = evalPolyAlg f a - evalPolyAlg g a := by
  change evalPolyAlg (f + (-g)) a = _
  rw [evalPolyAlg_add, evalPolyAlg_neg]; ring1

theorem evalPolyAlg_shift {d : Nat} {A : FinAlgebra K d} (n : Nat) (f : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (DensePolynomial.shift n f) a = evalPolyAlg f a * a ^ n := by
  unfold DensePolynomial.shift
  cases hZ : f.isZero with
  | true =>
      rw [ite_eq_left rfl, evalPolyAlg_zero, evalPolyAlg_eq_zero_of_isZero hZ, zero_mul]
  | false =>
      rw [ite_eq_right (fun h => Bool.noConfusion h)]
      change evalPolyAlgCoeffs (f.normalize.coeffs ++ List.replicate n 0) a = _
      unfold evalPolyAlgCoeffs
      rw [Fold.foldl_append]
      have hRep : ∀ (k : Nat) (acc : AlgElem A),
          (List.replicate k 0).foldl (fun acc c => acc * a + AlgElem.scalar c) acc = acc * a ^ k := by
        intro k
        induction k with
        | zero => intro acc; change acc = acc * a ^ 0; rw [pow_zero, mul_one]
        | succ k ih =>
            intro acc
            rw [List.replicate_succ]
            change (List.replicate k 0).foldl _ (acc * a + AlgElem.scalar 0) = acc * a ^ (k + 1)
            rw [AlgElem.scalar_zero, add_zero, ih, pow_succ]; ring1
      rw [hRep n _]
      exact congrArg (· * a ^ n) (evalPolyAlg_normalize f a)

theorem evalPolyAlg_mul {d : Nat} {A : FinAlgebra K d} (f g : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (f * g) a = evalPolyAlg f a * evalPolyAlg g a := by
  change evalPolyAlg (DensePolynomial.mulPolynomial f g) a = _
  unfold DensePolynomial.mulPolynomial
  have hGo : ∀ (cs : List K) (acc : DensePolynomial K),
      evalPolyAlg (cs.foldl (fun acc c => DensePolynomial.shift 1 acc + DensePolynomial.scale c g) acc) a =
        cs.foldl (fun acc c => acc * a + AlgElem.scalar c * evalPolyAlg g a) (evalPolyAlg acc a) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro acc
        change evalPolyAlg (rest.foldl _ (DensePolynomial.shift 1 acc + DensePolynomial.scale c g)) a =
          rest.foldl _ (evalPolyAlg acc a * a + AlgElem.scalar c * evalPolyAlg g a)
        rw [ih, evalPolyAlg_add, evalPolyAlg_shift, evalPolyAlg_scale, pow_one,
          AlgElem.scalar_mul_eq_smul]
  have hPull : ∀ (cs : List K) (acc : AlgElem A),
      cs.foldl (fun acc c => acc * a + AlgElem.scalar c * evalPolyAlg g a) (acc * evalPolyAlg g a) =
        cs.foldl (fun acc c => acc * a + AlgElem.scalar c) acc * evalPolyAlg g a := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro acc
        change rest.foldl _ ((acc * evalPolyAlg g a) * a + AlgElem.scalar c * evalPolyAlg g a) =
          rest.foldl _ (acc * a + AlgElem.scalar c) * evalPolyAlg g a
        have hStep : (acc * evalPolyAlg g a) * a + AlgElem.scalar c * evalPolyAlg g a =
            (acc * a + AlgElem.scalar c) * evalPolyAlg g a := by ring1
        rw [hStep]; exact ih _
  rw [hGo f.coeffs 0, evalPolyAlg_zero]
  have h0 := hPull f.coeffs 0
  rw [zero_mul] at h0
  exact h0

omit [DecidableEq K] in
theorem evalPolyAlg_polyOfAscCoeffs {d n : Nat} {A : FinAlgebra K d}
    (cs : Fin n → K) (a : AlgElem A) :
    evalPolyAlg (polyOfAscCoeffs cs) a = sumFin (fun i : Fin n => AlgElem.scalar (cs i) * a ^ i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold polyOfAscCoeffs evalPolyAlg
      have hOfFn : List.ofFn (fun i : Fin (n + 1) => cs ⟨n + 1 - 1 - i.val, by omega0⟩) =
          cs ⟨n, Nat.lt_succ_self n⟩ ::
            List.ofFn (fun i : Fin n => cs ⟨n - 1 - i.val, by have := i.isLt; omega0⟩) := by
        rw [OfFn.Basic.ofFn_succ]
        congr 1
        apply OfFn.Basic.ofFn_congr; intro i
        apply congrArg cs; apply Fin.ext
        change n + 1 - 1 - (i.val + 1) = n - 1 - i.val; omega0
      rw [hOfFn, evalPolyAlgCoeffs_cons, OfFn.Basic.length_ofFn]
      have hTail : evalPolyAlgCoeffs
          (List.ofFn (fun i : Fin n => cs ⟨n - 1 - i.val, by have := i.isLt; omega0⟩)) a =
          sumFin (fun i : Fin n => AlgElem.scalar (cs i.castSucc) * a ^ i.val) :=
        ih (fun i : Fin n => cs i.castSucc)
      rw [hTail, sumFin_split (left := n) (right := 1), sumFin_succ]
      have hZ0 : sumFin (fun i : Fin 0 => AlgElem.scalar (cs (Fin.natAdd n i.succ)) *
          a ^ (Fin.natAdd n i.succ).val) = 0 := rfl
      rw [hZ0, add_zero]
      have hLast : Fin.natAdd n (0 : Fin 1) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.add_zero n)
      rw [hLast, add_comm]; rfl

omit [DecidableEq K] in
theorem eval_polyOfAscCoeffs {n : Nat} (cs : Fin n → K) (x : K) :
    (polyOfAscCoeffs cs).eval x = sumFin (fun i : Fin n => cs i * x ^ i.val) := by
  have h := evalPolyAlg_polyOfAscCoeffs (A := baseAlg K) cs (AlgElem.scalar x)
  have hEval : ∀ (f : DensePolynomial K),
      evalPolyAlg (A := baseAlg K) f (AlgElem.scalar x) = AlgElem.scalar (f.eval x) := by
    intro f
    unfold evalPolyAlg DensePolynomial.eval
    induction f.coeffs with
    | nil => exact (AlgElem.scalar_zero (A := baseAlg K)).symm
    | cons c rest ih =>
        rw [evalPolyAlgCoeffs_cons, DensePolynomial.evalCoeffs_cons_expansion, ih,
          AlgElem.scalar_add, AlgElem.scalar_mul, AlgElem.scalar_pow]
  rw [hEval] at h
  have hSumSc : ∀ {m : Nat} (g : Fin m → K),
      sumFin (fun i => AlgElem.scalar (A := baseAlg K) (g i)) = AlgElem.scalar (sumFin g) := by
    intro m
    induction m with
    | zero => intro _; exact (AlgElem.scalar_zero (A := baseAlg K)).symm
    | succ m ih => intro g; rw [sumFin_succ, ih, sumFin_succ, AlgElem.scalar_add]
  have hR : sumFin (fun i : Fin n => AlgElem.scalar (A := baseAlg K) (cs i) * (AlgElem.scalar x) ^ i.val) =
      AlgElem.scalar (sumFin fun i : Fin n => cs i * x ^ i.val) := by
    rw [← hSumSc]
    apply sumFin_congr; intro i
    rw [← AlgElem.scalar_pow, AlgElem.scalar_mul]
  rw [hR] at h
  have hSc : ∀ k : K, (AlgElem.scalar (A := baseAlg K) k).val ⟨0, Nat.zero_lt_one⟩ = k := fun k => by
    change (vecSmul k (baseAlg K).one).get ⟨0, Nat.zero_lt_one⟩ = k
    rw [vecSmul_apply]
    change k * (vectorOfFn fun _ : Fin 1 => (1 : K)) ⟨0, Nat.zero_lt_one⟩ = k
    rw [vectorOfFn_apply, mul_one]
  have hVal := congrArg (fun v : AlgElem (baseAlg K) => v.val ⟨0, Nat.zero_lt_one⟩) h
  rw [hSc, hSc] at hVal
  exact hVal

/-- Read the ascending degree-`k` coefficient of a normalized dense polynomial. -/
@[expose] def coeffAsc (f : DensePolynomial K) (k : Nat) : K :=
  let cs := f.normalize.coeffs
  if h : k < cs.length then cs.get ⟨cs.length - 1 - k, by omega0⟩ else 0

/-- Extract a `Vec K d` of ascending coefficients of `f` (truncating above degree `d - 1`). -/
@[expose] def vecOfPoly (d : Nat) (f : DensePolynomial K) : Vec K d :=
  vectorOfFn fun i : Fin d => coeffAsc f i.val

/-- Convert `v : Vec K d` to the dense polynomial `∑_{i < d} v_i X^i`. -/
@[expose] def polyOfVec {d : Nat} (v : Vec K d) : DensePolynomial K :=
  polyOfAscCoeffs (fun i : Fin d => v.get i)

theorem eval_polyOfVec_vecOfPoly (d : Nat) (f : DensePolynomial K)
    (hDeg : f.degreeCount ≤ d) (x : K) :
    (polyOfVec (vecOfPoly d f)).eval x = f.eval x := by
  unfold polyOfVec
  rw [eval_polyOfAscCoeffs]
  let cs := f.normalize.coeffs
  have hLen : cs.length ≤ d := hDeg
  have hEvalCs : ∀ (ls : List K),
      DensePolynomial.evalCoeffs x ls =
        sumFin (fun i : Fin ls.length => ls.get ⟨ls.length - 1 - i.val, by omega0⟩ * x ^ i.val) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons c rest ih =>
        rw [DensePolynomial.evalCoeffs_cons_expansion, ih,
          sumFin_split (left := rest.length) (right := 1), sumFin_succ]
        have hZ0 : sumFin (fun i : Fin 0 =>
            (c :: rest).get ⟨(c :: rest).length - 1 - (Fin.natAdd rest.length i.succ).val,
              Fin.elim0 i⟩ *
              x ^ (Fin.natAdd rest.length i.succ).val) = 0 := rfl
        rw [hZ0, add_zero]
        conv_rhs => rw [add_comm]
        congr 1
        · have hIdx : (⟨(c :: rest).length - 1 - (Fin.natAdd rest.length (0 : Fin 1)).val,
              by change rest.length + 1 - 1 - (rest.length + 0) < rest.length + 1; omega0⟩ : Fin (c :: rest).length) =
              ⟨0, Nat.zero_lt_succ _⟩ := by
            apply Fin.ext; change rest.length + 1 - 1 - (rest.length + 0) = 0; omega0
          have hExp : (Fin.natAdd rest.length (0 : Fin 1)).val = rest.length := Nat.add_zero _
          rw [hIdx, hExp]; rfl
        · apply sumFin_congr; intro i
          have hIdx : (⟨(c :: rest).length - 1 - (Fin.castAdd 1 i).val,
              by have := i.isLt; change rest.length + 1 - 1 - i.val < rest.length + 1; omega0⟩ :
                Fin (c :: rest).length) =
              (⟨rest.length - 1 - i.val, by have := i.isLt; omega0⟩ : Fin rest.length).succ := by
            apply Fin.ext; change rest.length + 1 - 1 - i.val = (rest.length - 1 - i.val) + 1
            have := i.isLt; omega0
          rw [hIdx]; rfl
  rw [← DensePolynomial.eval_normalize f x]
  change _ = DensePolynomial.evalCoeffs x cs
  rw [hEvalCs cs]
  have hSplit : d = cs.length + (d - cs.length) := (Nat.add_sub_of_le hLen).symm
  let g : Fin d → K := fun i => (vecOfPoly d f).get i * x ^ i.val
  have hCast : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → K),
      sumFin f1 = sumFin (fun i : Fin n2 => f1 ⟨i.val, by omega0⟩) := by
    intro n1 n2 h f1; subst h; rfl
  change sumFin g = _
  rw [hCast d (cs.length + (d - cs.length)) hSplit g, sumFin_split]
  have hRight0 : sumFin (fun i : Fin (d - cs.length) =>
      g ⟨(Fin.natAdd cs.length i).val, by have := (Fin.natAdd cs.length i).isLt; omega0⟩) = 0 := by
    calc
      _ = sumFin (fun _ : Fin (d - cs.length) => (0 : K)) := by
            apply sumFin_congr; intro i
            dsimp only [g, vecOfPoly, coeffAsc]
            rw [vectorOfFn_apply]
            have hNotLt : ¬(Fin.natAdd cs.length i).val < cs.length := by
              change ¬cs.length + i.val < cs.length; omega0
            rw [dite_eq_right hNotLt, zero_mul]
      _ = 0 := sumFin_zero
  rw [hRight0, add_zero]
  apply sumFin_congr; intro i
  dsimp only [g, vecOfPoly, coeffAsc]
  rw [vectorOfFn_apply]
  have hLt : (Fin.castAdd (d - cs.length) i).val < cs.length := i.isLt
  rw [dite_eq_left hLt]
  rfl

/-- Irreducibility predicate for a nonzero polynomial `m` over `K`. -/
@[expose] def PolyIrreducible (m : DensePolynomial K) : Prop :=
  ∀ a b : DensePolynomial K, a.isZero = false → b.isZero = false →
    (∀ x : K, m.eval x = a.eval x * b.eval x) → a.natDegree = 0 ∨ b.natDegree = 0

/-- Construct the explicit monogenic field extension `K[X]/(m)` as a `FinFieldExt K m.natDegree`
for any irreducible polynomial `m` over a characteristic-zero explicit field `K`. -/
def monogenicFieldExt (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    FinFieldExt K m.natDegree := by
  let d := m.natDegree
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : ∀ p : DensePolynomial K, (DensePolynomial.divMod p m).remainder.degreeCount ≤ d := fun p => by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt p m hNz
    rw [hMCount] at hLt
    exact Nat.le_of_lt_succ hLt
  let red (p : DensePolynomial K) : Vec K d := vecOfPoly d (DensePolynomial.divMod p m).remainder
  have hRed_congr : ∀ p q : DensePolynomial K,
      (∃ u : DensePolynomial K, ∀ x : K, p.eval x - q.eval x = u.eval x * m.eval x) →
      red p = red q := by
    intro p q ⟨u, hu⟩
    let rp := (DensePolynomial.divMod p m).remainder
    let rq := (DensePolynomial.divMod q m).remainder
    let qp := (DensePolynomial.divMod p m).quotient
    let qq := (DensePolynomial.divMod q m).quotient
    have hDiffEval : ∀ x : K, (rp - rq).eval x = ((u - qp + qq) * m).eval x := fun x => by
      have hp := DensePolynomial.divMod_eval_equation p m x
      have hq := DensePolynomial.divMod_eval_equation q m x
      have hSub := hu x
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_add,
        DensePolynomial.eval_sub]
      calc rp.eval x - rq.eval x
          = (p.eval x - q.eval x) - m.eval x * qp.eval x + m.eval x * qq.eval x := by
            rw [← hp, ← hq]; ring1
      _ = u.eval x * m.eval x - m.eval x * qp.eval x + m.eval x * qq.eval x := by rw [hSub]
      _ = (u.eval x - qp.eval x + qq.eval x) * m.eval x := by ring1
    have hEqNorm : rp.normalize = rq.normalize := by
      by_cases hZero : (rp - rq).isZero = true
      · apply charZero_normalized_eq_of_eval_eq hK (DensePolynomial.normalize_normalize rp)
          (DensePolynomial.normalize_normalize rq)
        intro x
        have h0 := DensePolynomial.eval_eq_zero_of_isZero hZero x
        rw [DensePolynomial.eval_sub] at h0
        rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
        calc rp.eval x = (rp.eval x - rq.eval x) + rq.eval x := by ring1
        _ = 0 + rq.eval x := by rw [h0]
        _ = rq.eval x := zero_add _
      · exfalso
        have hNzDiff : (rp - rq).isZero = false := by
          cases h : (rp - rq).isZero with
          | false => rfl
          | true => exact False.elim (hZero h)
        have hNormEq := charZero_normalize_eq_of_eval_eq hK hDiffEval
        have hProdNz : (u - qp + qq).isZero = false := by
          cases h : (u - qp + qq).isZero with
          | false => rfl
          | true =>
              exfalso
              have h0 : ∀ x : K, (rp - rq).eval x = 0 := fun x => by
                rw [hDiffEval x, DensePolynomial.eval_mul,
                  DensePolynomial.eval_eq_zero_of_isZero h x, zero_mul]
              have hZ := charZero_isZero_of_eval_zero hK h0
              rw [hZ] at hNzDiff; exact Bool.noConfusion hNzDiff
        have hDegDiff : (rp - rq).natDegree = (u - qp + qq).natDegree + m.natDegree := by
          have h1 : (rp - rq).natDegree = (rp - rq).normalize.natDegree :=
            (DensePolynomial.natDegree_normalize _).symm
          rw [h1, hNormEq, DensePolynomial.natDegree_normalize]
          exact charZero_natDegree_mul hProdNz hNz
        have hDegLe : (rp - rq).degreeCount ≤ d := by
          have hRpNorm : rp.normalize = rp := DensePolynomial.divMod_remainder_normalize p m
          have hSub := DensePolynomial.degreeCount_sub_le_of_normalized (q := rq) hRpNorm
          have hRp := hRemDeg p
          have hRq := hRemDeg q
          have hMax : max rp.degreeCount rq.degreeCount ≤ d := nat_max_le hRp hRq
          exact Nat.le_trans hSub hMax
        have hDiffCount := DensePolynomial.natDegree_add_one_eq_degreeCount hNzDiff
        omega0
    have hRpNorm : rp.normalize = rp := DensePolynomial.divMod_remainder_normalize p m
    have hRqNorm : rq.normalize = rq := DensePolynomial.divMod_remainder_normalize q m
    have hRpRq : rp = rq := hRpNorm.symm.trans (hEqNorm.trans hRqNorm)
    change vecOfPoly d rp = vecOfPoly d rq; rw [hRpRq]
  have hRed_polyOfVec : ∀ v : Vec K d, red (polyOfVec v) = v := by
    intro v
    have hDegV : (polyOfVec v).degreeCount ≤ d := by
      unfold polyOfVec polyOfAscCoeffs
      have hLen : (List.ofFn fun i : Fin d => v.get ⟨d - 1 - i.val, by omega0⟩).length = d :=
        OfFn.Basic.length_ofFn
      exact Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length _) (Nat.le_of_eq hLen)
    have hRemEq : (DensePolynomial.divMod (polyOfVec v) m).remainder.normalize = (polyOfVec v).normalize := by
      have h1 : ∀ x : K, ((DensePolynomial.divMod (polyOfVec v) m).remainder).eval x = (polyOfVec v).eval x := by
        by_cases hZ : (polyOfVec v).isZero = true
        · intro x
          have hEq := DensePolynomial.divMod_eval_equation (polyOfVec v) m x
          have hQ0 : (DensePolynomial.divMod (polyOfVec v) m).quotient.isZero = true := by
            by_cases hQF : (DensePolynomial.divMod (polyOfVec v) m).quotient.isZero = true
            · exact hQF
            · exfalso
              have hQFalse : (DensePolynomial.divMod (polyOfVec v) m).quotient.isZero = false := by
                cases h : (DensePolynomial.divMod (polyOfVec v) m).quotient.isZero with
                | false => rfl
                | true => exact False.elim (hQF h)
              have hEqR : ∀ y, ((DensePolynomial.divMod (polyOfVec v) m).remainder).eval y =
                  (-(DensePolynomial.divMod (polyOfVec v) m).quotient * m).eval y := fun y => by
                have hE := DensePolynomial.divMod_eval_equation (polyOfVec v) m y
                rw [DensePolynomial.eval_eq_zero_of_isZero hZ y] at hE
                rw [DensePolynomial.eval_mul, DensePolynomial.eval_neg]
                calc (DensePolynomial.divMod (polyOfVec v) m).remainder.eval y
                    = ((DensePolynomial.divMod (polyOfVec v) m).remainder.eval y +
                        m.eval y * (DensePolynomial.divMod (polyOfVec v) m).quotient.eval y) -
                        m.eval y * (DensePolynomial.divMod (polyOfVec v) m).quotient.eval y := by ring1
                _ = 0 - m.eval y * (DensePolynomial.divMod (polyOfVec v) m).quotient.eval y := by rw [hE]
                _ = -((DensePolynomial.divMod (polyOfVec v) m).quotient.eval y) * m.eval y := by ring1
              have hNormE := charZero_normalize_eq_of_eval_eq hK hEqR
              have hNegNz : (-(DensePolynomial.divMod (polyOfVec v) m).quotient).isZero = false := by
                cases h : (-(DensePolynomial.divMod (polyOfVec v) m).quotient).isZero with
                | false => rfl
                | true =>
                    exfalso
                    have h0Q : ∀ y, (DensePolynomial.divMod (polyOfVec v) m).quotient.eval y = 0 := fun y => by
                      have h1 := DensePolynomial.eval_eq_zero_of_isZero h y
                      rw [DensePolynomial.eval_neg] at h1
                      calc _ = -(-((DensePolynomial.divMod (polyOfVec v) m).quotient.eval y)) := by ring1
                      _ = -0 := by rw [h1]
                      _ = 0 := by ring1
                    have hZQ := charZero_isZero_of_eval_zero hK h0Q
                    rw [hZQ] at hQFalse; exact Bool.noConfusion hQFalse
              have hDegR := hRemDeg (polyOfVec v)
              have hRemNz : (DensePolynomial.divMod (polyOfVec v) m).remainder.isZero = false := by
                cases h : (DensePolynomial.divMod (polyOfVec v) m).remainder.isZero with
                | false => rfl
                | true =>
                    exfalso
                    have h0M : ∀ y, ((-(DensePolynomial.divMod (polyOfVec v) m).quotient) * m).eval y = 0 :=
                      fun y => (hEqR y).symm.trans (DensePolynomial.eval_eq_zero_of_isZero h y)
                    have hProdNz := charZero_poly_mul_eq_zero hK hNegNz hNz
                    rw [charZero_isZero_of_eval_zero hK h0M] at hProdNz
                    exact Bool.noConfusion hProdNz
              have hR1 : (DensePolynomial.divMod (polyOfVec v) m).remainder.natDegree =
                  (-(DensePolynomial.divMod (polyOfVec v) m).quotient).natDegree + m.natDegree := by
                rw [← DensePolynomial.natDegree_normalize, hNormE, DensePolynomial.natDegree_normalize]
                exact charZero_natDegree_mul hNegNz hNz
              have hRC := DensePolynomial.natDegree_add_one_eq_degreeCount hRemNz
              omega0
          rw [DensePolynomial.eval_eq_zero_of_isZero hQ0 x, mul_zero, add_zero] at hEq
          exact hEq
        · have hVFalse : (polyOfVec v).isZero = false := by
            cases h : (polyOfVec v).isZero with
            | false => rfl
            | true => exact False.elim (hZ h)
          have hDegLt : (polyOfVec v).natDegree < m.natDegree := by
            have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hVFalse; omega0
          have hDiv := DensePolynomial.divMod_of_natDegree_lt hDegLt
          intro x
          rw [hDiv.2, DensePolynomial.eval_normalize]
      exact charZero_normalize_eq_of_eval_eq hK h1
    have hEvalEq : ∀ x : K, (polyOfVec (red (polyOfVec v))).eval x = (polyOfVec v).eval x := fun x => by
      rw [eval_polyOfVec_vecOfPoly d _ (hRemDeg _), ← DensePolynomial.eval_normalize, hRemEq,
        DensePolynomial.eval_normalize]
    have hZeroDiff : ∀ x : K, (polyOfVec (vecSub (red (polyOfVec v)) v)).eval x = 0 := fun x => by
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      have h1 : sumFin (fun i : Fin d => (vecSub (red (polyOfVec v)) v).get i * x ^ i.val) =
          (polyOfVec (red (polyOfVec v))).eval x - (polyOfVec v).eval x := by
        unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_sub]
        apply sumFin_congr; intro i; rw [vecSub_apply]; ring1
      change sumFin (fun i : Fin d => (vecSub (red (polyOfVec v)) v).get i * x ^ i.val) = 0
      rw [h1, hEvalEq x, sub_self]
    have hDiffZ := charZero_isZero_of_eval_zero hK hZeroDiff
    apply vector_ext; intro i
    have hZeroCoord : (vecSub (red (polyOfVec v)) v).get i = 0 := by
      have hAll0 : ∀ (n : Nat) (cs : Fin n → K), (polyOfAscCoeffs cs).isZero = true → ∀ j : Fin n, cs j = 0 := by
        intro n
        induction n with
        | zero => intro _ _ j; exact Fin.elim0 j
        | succ n ih =>
            intro cs hZ j
            have hOfFn : (polyOfAscCoeffs cs).coeffs =
                cs ⟨n, Nat.lt_succ_self n⟩ ::
                  (polyOfAscCoeffs (fun k : Fin n => cs k.castSucc)).coeffs := by
              change List.ofFn (fun i : Fin (n + 1) => cs ⟨n + 1 - 1 - i.val, by omega0⟩) =
                cs ⟨n, Nat.lt_succ_self n⟩ ::
                  List.ofFn (fun k : Fin n => cs (⟨n - 1 - k.val, by omega0⟩ : Fin n).castSucc)
              rw [OfFn.Basic.ofFn_succ]
              congr 1
              apply OfFn.Basic.ofFn_congr; intro k
              apply congrArg cs; apply Fin.ext; change n + 1 - 1 - (k.val + 1) = n - 1 - k.val; omega0
            have hNorm0 := DensePolynomial.normalize_eq_zero_of_isZero hZ
            have hHead0 : cs ⟨n, Nat.lt_succ_self n⟩ = 0 := by
              by_cases hc0 : cs ⟨n, Nat.lt_succ_self n⟩ = 0
              · exact hc0
              · exfalso
                have hDrop : ((polyOfAscCoeffs cs).coeffs).dropWhile (fun c => decide (c = 0)) =
                    (polyOfAscCoeffs cs).coeffs := by
                  rw [hOfFn]
                  change (match decide (cs ⟨n, Nat.lt_succ_self n⟩ = 0) with
                    | true => _ | false => cs ⟨n, Nat.lt_succ_self n⟩ :: _) = _
                  rw [decide_eq_false hc0]
                have hC0 : (polyOfAscCoeffs cs).normalize.coeffs = [] := congrArg DensePolynomial.coeffs hNorm0
                change ((polyOfAscCoeffs cs).coeffs).dropWhile (fun c => decide (c = 0)) = [] at hC0
                rw [hDrop, hOfFn] at hC0
                cases hC0
            have hTailZ : (polyOfAscCoeffs (fun k : Fin n => cs k.castSucc)).isZero = true := by
              apply charZero_isZero_of_eval_zero hK; intro x
              have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ x
              unfold DensePolynomial.eval at h0
              rw [hOfFn, DensePolynomial.evalCoeffs_cons_expansion, hHead0, zero_mul, zero_add] at h0
              exact h0
            by_cases hj : j.val = n
            · have hJEq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
              rw [hJEq]; exact hHead0
            · have hjLt : j.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj
              have hJEq : j = (⟨j.val, hjLt⟩ : Fin n).castSucc := Fin.ext rfl
              rw [hJEq]; exact ih _ hTailZ ⟨j.val, hjLt⟩
      exact hAll0 d _ hDiffZ i
    rw [vecSub_apply] at hZeroCoord
    calc (red (polyOfVec v)).get i = ((red (polyOfVec v)).get i - v.get i) + v.get i := by ring1
    _ = 0 + v.get i := by rw [hZeroCoord]
    _ = v.get i := zero_add _
  have hRed_eval : ∀ p : DensePolynomial K,
      ∃ u : DensePolynomial K, ∀ x : K, (polyOfVec (red p)).eval x - p.eval x = u.eval x * m.eval x := fun p => by
    refine ⟨-(DensePolynomial.divMod p m).quotient, fun x => ?_⟩
    rw [eval_polyOfVec_vecOfPoly d _ (hRemDeg p) x, DensePolynomial.eval_neg]
    have hEq := DensePolynomial.divMod_eval_equation p m x
    calc (DensePolynomial.divMod p m).remainder.eval x - p.eval x
        = (DensePolynomial.divMod p m).remainder.eval x -
            ((DensePolynomial.divMod p m).remainder.eval x +
              m.eval x * (DensePolynomial.divMod p m).quotient.eval x) := by rw [hEq]
    _ = -((DensePolynomial.divMod p m).quotient.eval x) * m.eval x := by ring1
  let oneVec : Vec K d := unitVec ⟨0, hDeg⟩
  have hPolyOne : ∀ x : K, (polyOfVec oneVec).eval x = 1 := fun x => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    calc
      sumFin (fun i : Fin d => (unitVec ⟨0, hDeg⟩).get i * x ^ i.val)
          = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then (1 : K) else 0) := by
            apply sumFin_congr; intro i
            rw [unitVec_apply]
            by_cases hi : i = ⟨0, hDeg⟩
            · subst hi; rw [ite_eq_left rfl]; change (1 : K) * x ^ 0 = 1; rw [pow_zero, mul_one]
            · rw [ite_eq_right hi, zero_mul]
      _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
  have hPolyAdd : ∀ u v : Vec K d, ∀ x : K,
      (polyOfVec (vecAdd u v)).eval x = (polyOfVec u).eval x + (polyOfVec v).eval x := fun u v x => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
    apply sumFin_congr; intro i; rw [vecAdd_apply]; ring1
  have hPolySmul : ∀ (c : K) (u : Vec K d) (x : K),
      (polyOfVec (vecSmul c u)).eval x = c * (polyOfVec u).eval x := fun c u x => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_mul_left]
    apply sumFin_congr; intro i; rw [vecSmul_apply]; ring1
  let mulVec (u v : Vec K d) : Vec K d := red (polyOfVec u * polyOfVec v)
  let alg : FinAlgebra K d :=
    { one := oneVec
      mul := mulVec
      mul_comm := fun u v => hRed_congr _ _ ⟨0, fun x => by
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_zero, zero_mul]; ring1⟩
      mul_assoc := fun u v w => by
        obtain ⟨q1, hq1⟩ := hRed_eval (polyOfVec u * polyOfVec v)
        obtain ⟨q2, hq2⟩ := hRed_eval (polyOfVec v * polyOfVec w)
        apply hRed_congr
        refine ⟨q1 * polyOfVec w - polyOfVec u * q2, fun x => ?_⟩
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
          DensePolynomial.eval_mul, DensePolynomial.eval_mul]
        have h1 := hq1 x; rw [DensePolynomial.eval_mul] at h1
        have h2 := hq2 x; rw [DensePolynomial.eval_mul] at h2
        have hp1 : (polyOfVec (mulVec u v)).eval x =
            (polyOfVec u).eval x * (polyOfVec v).eval x + q1.eval x * m.eval x := by
          calc _ = ((polyOfVec (mulVec u v)).eval x - (polyOfVec u).eval x * (polyOfVec v).eval x) +
              (polyOfVec u).eval x * (polyOfVec v).eval x := by ring1
          _ = _ := by rw [h1]; ring1
        have hp2 : (polyOfVec (mulVec v w)).eval x =
            (polyOfVec v).eval x * (polyOfVec w).eval x + q2.eval x * m.eval x := by
          calc _ = ((polyOfVec (mulVec v w)).eval x - (polyOfVec v).eval x * (polyOfVec w).eval x) +
              (polyOfVec v).eval x * (polyOfVec w).eval x := by ring1
          _ = _ := by rw [h2]; ring1
        rw [hp1, hp2]; ring1
      one_mul := fun u => by
        have hEq := hRed_congr (polyOfVec oneVec * polyOfVec u) (polyOfVec u) ⟨0, fun x => by
          rw [DensePolynomial.eval_mul, hPolyOne x, one_mul, DensePolynomial.eval_zero, zero_mul, sub_self]⟩
        exact hEq.trans (hRed_polyOfVec u)
      mul_add_left := fun u v w => by
        have h1 := hRed_congr (polyOfVec u * polyOfVec (vecAdd v w))
          (polyOfVec (mulVec u v) + polyOfVec (mulVec u w)) (by
            obtain ⟨q1, hq1⟩ := hRed_eval (polyOfVec u * polyOfVec v)
            obtain ⟨q2, hq2⟩ := hRed_eval (polyOfVec u * polyOfVec w)
            refine ⟨-(q1 + q2), fun x => ?_⟩
            rw [DensePolynomial.eval_mul, hPolyAdd v w x, DensePolynomial.eval_add,
              DensePolynomial.eval_neg, DensePolynomial.eval_add]
            have e1 := hq1 x; rw [DensePolynomial.eval_mul] at e1
            have e2 := hq2 x; rw [DensePolynomial.eval_mul] at e2
            calc (polyOfVec u).eval x * ((polyOfVec v).eval x + (polyOfVec w).eval x) -
                ((polyOfVec (mulVec u v)).eval x + (polyOfVec (mulVec u w)).eval x)
                = -((polyOfVec (mulVec u v)).eval x - (polyOfVec u).eval x * (polyOfVec v).eval x) -
                  ((polyOfVec (mulVec u w)).eval x - (polyOfVec u).eval x * (polyOfVec w).eval x) := by ring1
            _ = -(q1.eval x * m.eval x) - (q2.eval x * m.eval x) := by rw [e1, e2]
            _ = -(q1.eval x + q2.eval x) * m.eval x := by ring1)
        have h2 := hRed_congr (polyOfVec (mulVec u v) + polyOfVec (mulVec u w))
          (polyOfVec (vecAdd (mulVec u v) (mulVec u w))) ⟨0, fun x => by
            rw [DensePolynomial.eval_add, hPolyAdd, DensePolynomial.eval_zero, zero_mul, sub_self]⟩
        exact h1.trans (h2.trans (hRed_polyOfVec _))
      mul_smul_left := fun c u v => by
        obtain ⟨q1, hq1⟩ := hRed_eval (polyOfVec u * polyOfVec v)
        have h1 := hRed_congr (polyOfVec (vecSmul c u) * polyOfVec v)
          (polyOfVec (vecSmul c (mulVec u v))) ⟨-DensePolynomial.scale c q1, fun x => by
            rw [DensePolynomial.eval_mul, hPolySmul c u x, hPolySmul c (mulVec u v) x,
              DensePolynomial.eval_neg, DensePolynomial.eval_scale]
            have e1 := hq1 x; rw [DensePolynomial.eval_mul] at e1
            calc c * (polyOfVec u).eval x * (polyOfVec v).eval x - c * (polyOfVec (mulVec u v)).eval x
                = -(c * ((polyOfVec (mulVec u v)).eval x - (polyOfVec u).eval x * (polyOfVec v).eval x)) := by ring1
            _ = -(c * (q1.eval x * m.eval x)) := by rw [e1]
            _ = -(c * q1.eval x) * m.eval x := by ring1⟩
        exact h1.trans (hRed_polyOfVec _) }
  letI : DecidableEq (Vec K d) := vecDecidableEq
  let invFn (v : Vec K d) : Vec K d :=
    if _ : v = vecZero d then vecZero d
    else
      let res := GCD.extendedGCD (polyOfVec v) m
      let u := res.gcd.leadingCoeff
      red (DensePolynomial.scale u⁻¹ res.left)
  have hInvSpec : ∀ v : Vec K d, v ≠ vecZero d → alg.mul v (invFn v) = alg.one := by
    intro v hNe
    have hPolyNz : (polyOfVec v).isZero = false := by
      cases h : (polyOfVec v).isZero with
      | false => rfl
      | true =>
          exfalso; apply hNe
          have h0 := hRed_congr (polyOfVec v) (0 : DensePolynomial K) ⟨(0 : DensePolynomial K), fun t => by
            rw [DensePolynomial.eval_eq_zero_of_isZero h t, DensePolynomial.eval_zero, zero_mul, sub_self]⟩
          have hR0 : red (0 : DensePolynomial K) = vecZero d := by
            have hZero : (polyOfVec (vecZero (K := K) d)).isZero = true := by
              apply charZero_isZero_of_eval_zero hK; intro t
              unfold polyOfVec; rw [eval_polyOfAscCoeffs]
              calc sumFin (fun i : Fin d => (vecZero d).get i * t ^ i.val)
                  = sumFin (fun _ : Fin d => (0 : K)) :=
                    sumFin_congr fun i => by rw [vecZero_apply, zero_mul]
                _ = 0 := sumFin_zero
            have hC := hRed_congr (0 : DensePolynomial K) (polyOfVec (vecZero (K := K) d))
              ⟨(0 : DensePolynomial K), fun t => by
              rw [DensePolynomial.eval_zero, DensePolynomial.eval_eq_zero_of_isZero hZero t, zero_mul, sub_self]⟩
            exact hC.trans (hRed_polyOfVec (vecZero d))
          exact (hRed_polyOfVec v).symm.trans (h0.trans hR0)
    let res := GCD.extendedGCD (polyOfVec v) m
    have hGcdNz : res.gcd.isZero = false := res.nonzero (Or.inr hNz)
    have hQFacNz : res.qFactor.isZero = false := by
      cases h : res.qFactor.isZero with
      | false => rfl
      | true =>
          exfalso
          have hM0 : ∀ t : K, m.eval t = 0 := fun t => by
            rw [res.qIdentity t, DensePolynomial.eval_eq_zero_of_isZero h t, mul_zero]
          have hMZ := charZero_isZero_of_eval_zero hK hM0
          rw [hMZ] at hNz; exact Bool.noConfusion hNz
    have hGcdDeg0 : res.gcd.natDegree = 0 := by
      rcases hIrred res.gcd res.qFactor hGcdNz hQFacNz res.qIdentity with hG0 | hQ0
      · exact hG0
      · exfalso
        have hMDeg : m.natDegree = res.gcd.natDegree + res.qFactor.natDegree := by
          have hNorm := charZero_normalize_eq_of_eval_eq hK (fun t =>
            (res.qIdentity t).trans (DensePolynomial.eval_mul res.gcd res.qFactor t).symm)
          rw [← DensePolynomial.natDegree_normalize m, hNorm, DensePolynomial.natDegree_normalize]
          exact charZero_natDegree_mul hGcdNz hQFacNz
        rw [hQ0, Nat.add_zero] at hMDeg
        have hLe := res.degreeLeLeft hPolyNz
        have hXDeg : (polyOfVec v).natDegree < d := by
          have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hPolyNz
          have hLen : (polyOfVec v).degreeCount ≤ d :=
            Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length _)
              (Nat.le_of_eq OfFn.Basic.length_ofFn)
          omega0
        omega0
    let u := res.gcd.leadingCoeff
    have huNz : u ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hGcdNz
    have hGcdConst : res.gcd = DensePolynomial.constant u :=
      res.normalized.symm.trans (DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hGcdNz hGcdDeg0)
    have hInvEq : invFn v = red (DensePolynomial.scale u⁻¹ res.left) := by
      dsimp only [invFn]; rw [dite_eq_right hNe]
    rw [hInvEq]
    obtain ⟨q1, hq1⟩ := hRed_eval (DensePolynomial.scale u⁻¹ res.left)
    have hCong := hRed_congr (polyOfVec v * polyOfVec (red (DensePolynomial.scale u⁻¹ res.left)))
      (polyOfVec oneVec) ⟨polyOfVec v * q1 - DensePolynomial.scale u⁻¹ res.right, fun t => by
        rw [DensePolynomial.eval_mul, hPolyOne t, DensePolynomial.eval_sub, DensePolynomial.eval_mul,
          DensePolynomial.eval_scale]
        have hR := res.identity t
        rw [hGcdConst, DensePolynomial.eval_constant] at hR
        have h1 : (1 : K) = u⁻¹ * (res.left.eval t * (polyOfVec v).eval t +
            res.right.eval t * m.eval t) := by
          rw [← hR, mul_comm u⁻¹, ExplicitField.mul_inv_cancel u huNz]
        have hQ := hq1 t; rw [DensePolynomial.eval_scale] at hQ
        have hPolyRed : (polyOfVec (red (DensePolynomial.scale u⁻¹ res.left))).eval t =
            u⁻¹ * res.left.eval t + q1.eval t * m.eval t := by
          calc _ = ((polyOfVec (red (DensePolynomial.scale u⁻¹ res.left))).eval t - u⁻¹ * res.left.eval t) +
              u⁻¹ * res.left.eval t := by ring1
          _ = _ := by rw [hQ]; ring1
        rw [hPolyRed]
        calc (polyOfVec v).eval t * (u⁻¹ * res.left.eval t + q1.eval t * m.eval t) - 1
            = (polyOfVec v).eval t * (u⁻¹ * res.left.eval t + q1.eval t * m.eval t) -
              u⁻¹ * (res.left.eval t * (polyOfVec v).eval t + res.right.eval t * m.eval t) := by rw [← h1]
        _ = ((polyOfVec v).eval t * q1.eval t - u⁻¹ * res.right.eval t) * m.eval t := by ring1⟩
    exact hCong.trans (hRed_polyOfVec oneVec)
  have hOneNz : alg.one ≠ vecZero d := fun h0 => by
    have h := congrArg (fun v : Vec K d => v.get ⟨0, hDeg⟩) h0
    change (unitVec ⟨0, hDeg⟩).get ⟨0, hDeg⟩ = (vecZero d).get ⟨0, hDeg⟩ at h
    rw [unitVec_apply, ite_eq_left rfl, vecZero_apply] at h
    exact one_ne_zero_of_charZero hK h
  exact
    { toFinAlgebra := alg
      one_ne_zero := hOneNz
      inv := invFn
      inv_zero := by dsimp only [invFn]; rw [dite_eq_left rfl]
      mul_inv_cancel := hInvSpec }

/-- Unit vector of the monogenic field extension `K[X]/(m)`. -/
theorem monogenicFieldExt_one (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    (monogenicFieldExt hK m hNz hDeg hIrred).one = unitVec ⟨0, hDeg⟩ := by rfl

/-- Multiplication in the monogenic field extension `K[X]/(m)` reduces products modulo `m`. -/
theorem monogenicFieldExt_mul (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (u v : Vec K m.natDegree) :
    (monogenicFieldExt hK m hNz hDeg hIrred).mul u v =
      vecOfPoly m.natDegree (DensePolynomial.divMod (polyOfVec u * polyOfVec v) m).remainder := by rfl

/-- Canonical quotient projection `K[X] → K[X]/(m)` sending `p ↦ p mod m`. -/
def monogenicProj (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (p : DensePolynomial K) : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra :=
  ⟨vecOfPoly m.natDegree (DensePolynomial.divMod p m).remainder⟩

/-- Canonical generator `X mod m` of the monogenic field extension `K[X]/(m)`. -/
def monogenicGen (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra :=
  monogenicProj hK m hNz hDeg hIrred (DensePolynomial.shift 1 (DensePolynomial.constant 1))

/-- Universal homomorphism `K[X]/(m) → A` sending `X mod m ↦ y` for any root `y` of `m` in `A`. -/
def monogenicHom (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {dA : Nat} {A : FinAlgebra K dA} (y : AlgElem A) (hy : evalPolyAlg m y = 0) :
    AlgHom (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra A := by
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : ∀ p : DensePolynomial K, (DensePolynomial.divMod p m).remainder.degreeCount ≤ d := fun p => by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt p m hNz
    rw [hMCount] at hLt
    exact Nat.le_of_lt_succ hLt
  have hEvalEqOfEval : ∀ p q : DensePolynomial K, (∀ x : K, p.eval x = q.eval x) →
      evalPolyAlg p y = evalPolyAlg q y := fun p q hEq => by
    rw [← evalPolyAlg_normalize p y, ← evalPolyAlg_normalize q y, charZero_normalize_eq_of_eval_eq hK hEq]
  have hEvalRem : ∀ p : DensePolynomial K,
      evalPolyAlg (polyOfVec (vecOfPoly d (DensePolynomial.divMod p m).remainder)) y = evalPolyAlg p y := fun p => by
    have h1 : evalPolyAlg (polyOfVec (vecOfPoly d (DensePolynomial.divMod p m).remainder)) y =
        evalPolyAlg (DensePolynomial.divMod p m).remainder y :=
      hEvalEqOfEval _ _ (eval_polyOfVec_vecOfPoly d _ (hRemDeg p))
    rw [h1]
    have h2 := hEvalEqOfEval ((DensePolynomial.divMod p m).remainder +
        m * (DensePolynomial.divMod p m).quotient) p (fun x => by
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
      exact DensePolynomial.divMod_eval_equation p m x)
    rw [evalPolyAlg_add, evalPolyAlg_mul, hy, zero_mul, add_zero] at h2
    exact h2
  exact
    { toFun := fun x => evalPolyAlg (polyOfVec x.val) y
      map_one := by
        have h1 : ∀ x : K, (polyOfVec (1 : AlgElem E.toFinAlgebra).val).eval x =
            (DensePolynomial.constant 1).eval x := fun x => by
          rw [DensePolynomial.eval_constant]
          change (polyOfVec E.one).eval x = 1
          rw [monogenicFieldExt_one]
          unfold polyOfVec; rw [eval_polyOfAscCoeffs]
          calc sumFin (fun i : Fin d => (unitVec ⟨0, hDeg⟩).get i * x ^ i.val)
              = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then (1 : K) else 0) := by
                apply sumFin_congr; intro i; rw [unitVec_apply]
                by_cases hi : i = ⟨0, hDeg⟩
                · subst hi; rw [ite_eq_left rfl]; change (1 : K) * x ^ 0 = 1; rw [pow_zero, mul_one]
                · rw [ite_eq_right hi, zero_mul]
            _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
        exact (hEvalEqOfEval _ _ h1).trans (by rw [evalPolyAlg_constant, AlgElem.scalar_one])
      map_add := fun u v => by
        have h1 : ∀ x : K, (polyOfVec (u + v).val).eval x = (polyOfVec u.val + polyOfVec v.val).eval x := fun x => by
          rw [DensePolynomial.eval_add]
          unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
          apply sumFin_congr; intro i; rw [AlgElem.add_val, vecAdd_apply]; ring1
        exact (hEvalEqOfEval _ _ h1).trans (evalPolyAlg_add _ _ y)
      map_mul := fun u v => by
        rw [AlgElem.mul_val, monogenicFieldExt_mul, hEvalRem, evalPolyAlg_mul]
      map_smul := fun c u => by
        have h1 : ∀ x : K, (polyOfVec (AlgElem.smul c u).val).eval x =
            (DensePolynomial.scale c (polyOfVec u.val)).eval x := fun x => by
          rw [DensePolynomial.eval_scale]
          unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_mul_left]
          apply sumFin_congr; intro i; rw [AlgElem.smul_val, vecSmul_apply]; ring1
        exact (hEvalEqOfEval _ _ h1).trans (evalPolyAlg_scale c _ y) }

theorem monogenicHom_proj (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {dA : Nat} {A : FinAlgebra K dA} (y : AlgElem A) (hy : evalPolyAlg m y = 0)
    (p : DensePolynomial K) :
    (monogenicHom hK m hNz hDeg hIrred y hy).toFun (monogenicProj hK m hNz hDeg hIrred p) =
      evalPolyAlg p y := by
  let d := m.natDegree
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : (DensePolynomial.divMod p m).remainder.degreeCount ≤ d := by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt p m hNz
    rw [hMCount] at hLt
    exact Nat.le_of_lt_succ hLt
  have hEvalEqOfEval : ∀ f g : DensePolynomial K, (∀ x : K, f.eval x = g.eval x) →
      evalPolyAlg f y = evalPolyAlg g y := fun f g hEq => by
    rw [← evalPolyAlg_normalize f y, ← evalPolyAlg_normalize g y, charZero_normalize_eq_of_eval_eq hK hEq]
  change evalPolyAlg (polyOfVec (vecOfPoly d (DensePolynomial.divMod p m).remainder)) y = evalPolyAlg p y
  rw [hEvalEqOfEval _ _ (eval_polyOfVec_vecOfPoly d _ hRemDeg)]
  have h2 := hEvalEqOfEval ((DensePolynomial.divMod p m).remainder +
      m * (DensePolynomial.divMod p m).quotient) p (fun x => by
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
    exact DensePolynomial.divMod_eval_equation p m x)
  rw [evalPolyAlg_add, evalPolyAlg_mul, hy, zero_mul, add_zero] at h2
  exact h2

theorem monogenicHom_gen (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {dA : Nat} {A : FinAlgebra K dA} (y : AlgElem A) (hy : evalPolyAlg m y = 0) :
    (monogenicHom hK m hNz hDeg hIrred y hy).toFun (monogenicGen hK m hNz hDeg hIrred) = y := by
  unfold monogenicGen
  rw [monogenicHom_proj, evalPolyAlg_shift, evalPolyAlg_constant, AlgElem.scalar_one, one_mul, pow_one]

/-- Evaluating any polynomial `p` at `monogenicGen` yields `monogenicProj p`. -/
theorem evalPolyAlg_monogenicGen_eq_proj (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (p : DensePolynomial K) :
    evalPolyAlg p (monogenicGen hK m hNz hDeg hIrred) = monogenicProj hK m hNz hDeg hIrred p := by
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : ∀ q : DensePolynomial K, (DensePolynomial.divMod q m).remainder.degreeCount ≤ d := fun q => by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt q m hNz
    rw [hMCount] at hLt
    exact Nat.le_of_lt_succ hLt
  have hRemEq : ∀ a b : DensePolynomial K,
      (∃ u : DensePolynomial K, ∀ t : K, a.eval t - b.eval t = u.eval t * m.eval t) →
      monogenicProj hK m hNz hDeg hIrred a = monogenicProj hK m hNz hDeg hIrred b := by
    intro a b ⟨u, hu⟩
    apply AlgElem.ext_val
    let ra := (DensePolynomial.divMod a m).remainder
    let rb := (DensePolynomial.divMod b m).remainder
    have hDiff : ∀ t : K, (ra - rb).eval t =
        ((u - (DensePolynomial.divMod a m).quotient + (DensePolynomial.divMod b m).quotient) * m).eval t := fun t => by
      have ha := DensePolynomial.divMod_eval_equation a m t
      have hb := DensePolynomial.divMod_eval_equation b m t
      have hSub := hu t
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_sub]
      calc ra.eval t - rb.eval t
          = (a.eval t - b.eval t) - m.eval t * (DensePolynomial.divMod a m).quotient.eval t +
              m.eval t * (DensePolynomial.divMod b m).quotient.eval t := by rw [← ha, ← hb]; ring1
      _ = _ := by rw [hSub]; ring1
    by_cases hZ : (ra - rb).isZero = true
    · have hEqN : ra = rb :=
        charZero_normalized_eq_of_eval_eq hK (DensePolynomial.divMod_remainder_normalize a m)
          (DensePolynomial.divMod_remainder_normalize b m) (fun t => by
            have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ t
            rw [DensePolynomial.eval_sub] at h0
            calc ra.eval t = (ra.eval t - rb.eval t) + rb.eval t := by ring1
            _ = rb.eval t := by rw [h0, zero_add])
      change vecOfPoly d ra = vecOfPoly d rb; rw [hEqN]
    · exfalso
      have hNzD : (ra - rb).isZero = false := by cases h : (ra - rb).isZero <;> [rfl; exact False.elim (hZ h)]
      have hNormE := charZero_normalize_eq_of_eval_eq hK hDiff
      have hQNz : (u - (DensePolynomial.divMod a m).quotient +
          (DensePolynomial.divMod b m).quotient).isZero = false := by
        cases h : (u - (DensePolynomial.divMod a m).quotient +
            (DensePolynomial.divMod b m).quotient).isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 : ∀ t, (ra - rb).eval t = 0 := fun t => by
              rw [hDiff t, DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero h t, zero_mul]
            have hZ0 := charZero_isZero_of_eval_zero hK h0
            rw [hZ0] at hNzD; exact Bool.noConfusion hNzD
      have hDegD : (ra - rb).natDegree =
          (u - (DensePolynomial.divMod a m).quotient + (DensePolynomial.divMod b m).quotient).natDegree +
            m.natDegree := by
        rw [← DensePolynomial.natDegree_normalize (ra - rb), hNormE, DensePolynomial.natDegree_normalize]
        exact charZero_natDegree_mul hQNz hNz
      have hSub := DensePolynomial.degreeCount_sub_le_of_normalized (q := rb)
        (DensePolynomial.divMod_remainder_normalize a m)
      have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hNzD
      have hRa := hRemDeg a; have hRb := hRemDeg b
      have hMax : max ra.degreeCount rb.degreeCount ≤ d := nat_max_le hRa hRb
      have hLeD : (ra - rb).degreeCount ≤ d := Nat.le_trans hSub hMax
      omega0
  have hProjPolyVec : ∀ v : Vec K d, monogenicProj hK m hNz hDeg hIrred (polyOfVec v) = ⟨v⟩ := by
    intro v
    have hMul1 : (1 : AlgElem E.toFinAlgebra) * ⟨v⟩ = ⟨v⟩ := one_mul _
    rw [← hMul1]
    have hMulEq : (1 : AlgElem E.toFinAlgebra) * ⟨v⟩ =
        monogenicProj hK m hNz hDeg hIrred (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec v) := by
      apply AlgElem.ext_val; rw [AlgElem.mul_val, monogenicFieldExt_mul]; rfl
    rw [hMulEq]
    apply hRemEq
    refine ⟨0, fun t => ?_⟩
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_zero, zero_mul]
    have h1 : (polyOfVec (1 : AlgElem E.toFinAlgebra).val).eval t = 1 := by
      change (polyOfVec E.one).eval t = 1
      rw [monogenicFieldExt_one]
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      calc sumFin (fun i : Fin d => (unitVec ⟨0, hDeg⟩).get i * t ^ i.val)
          = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then (1 : K) else 0) := by
            apply sumFin_congr; intro i; rw [unitVec_apply]
            by_cases hi : i = ⟨0, hDeg⟩
            · subst hi; rw [ite_eq_left rfl]; change (1 : K) * t ^ 0 = 1; rw [pow_zero, mul_one]
            · rw [ite_eq_right hi, zero_mul]
        _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
    rw [h1, one_mul, sub_self]
  have hProjAdd : ∀ f g : DensePolynomial K,
      monogenicProj hK m hNz hDeg hIrred (f + g) =
        monogenicProj hK m hNz hDeg hIrred f + monogenicProj hK m hNz hDeg hIrred g := fun f g => by
    have hSum : monogenicProj hK m hNz hDeg hIrred f + monogenicProj hK m hNz hDeg hIrred g =
        monogenicProj hK m hNz hDeg hIrred (polyOfVec (vecAdd (monogenicProj hK m hNz hDeg hIrred f).val
          (monogenicProj hK m hNz hDeg hIrred g).val)) :=
      (hProjPolyVec _).symm
    rw [hSum]
    apply hRemEq
    refine ⟨(DensePolynomial.divMod f m).quotient + (DensePolynomial.divMod g m).quotient, fun t => ?_⟩
    rw [DensePolynomial.eval_add, DensePolynomial.eval_add]
    have hVecAdd : (polyOfVec (vecAdd (monogenicProj hK m hNz hDeg hIrred f).val
        (monogenicProj hK m hNz hDeg hIrred g).val)).eval t =
        (DensePolynomial.divMod f m).remainder.eval t + (DensePolynomial.divMod g m).remainder.eval t := by
      have h1 : (polyOfVec (vecAdd (monogenicProj hK m hNz hDeg hIrred f).val
          (monogenicProj hK m hNz hDeg hIrred g).val)).eval t =
          (polyOfVec (monogenicProj hK m hNz hDeg hIrred f).val).eval t +
          (polyOfVec (monogenicProj hK m hNz hDeg hIrred g).val).eval t := by
        unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
        apply sumFin_congr; intro i; rw [vecAdd_apply]; ring1
      rw [h1]
      unfold monogenicProj
      rw [eval_polyOfVec_vecOfPoly d _ (hRemDeg f), eval_polyOfVec_vecOfPoly d _ (hRemDeg g)]
    rw [hVecAdd]
    have hf := DensePolynomial.divMod_eval_equation f m t
    have hg := DensePolynomial.divMod_eval_equation g m t
    rw [← hf, ← hg]; ring1
  have hProjMul : ∀ f g : DensePolynomial K,
      monogenicProj hK m hNz hDeg hIrred (f * g) =
        monogenicProj hK m hNz hDeg hIrred f * monogenicProj hK m hNz hDeg hIrred g := fun f g => by
    have hRhs : monogenicProj hK m hNz hDeg hIrred f * monogenicProj hK m hNz hDeg hIrred g =
        monogenicProj hK m hNz hDeg hIrred (polyOfVec (monogenicProj hK m hNz hDeg hIrred f).val *
          polyOfVec (monogenicProj hK m hNz hDeg hIrred g).val) := by
      apply AlgElem.ext_val; rw [AlgElem.mul_val, monogenicFieldExt_mul]; rfl
    rw [hRhs]
    apply hRemEq
    refine ⟨(DensePolynomial.divMod f m).quotient * g +
      (DensePolynomial.divMod f m).remainder * (DensePolynomial.divMod g m).quotient, fun t => ?_⟩
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_add,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    unfold monogenicProj
    rw [eval_polyOfVec_vecOfPoly d _ (hRemDeg f), eval_polyOfVec_vecOfPoly d _ (hRemDeg g)]
    have hf := DensePolynomial.divMod_eval_equation f m t
    have hg := DensePolynomial.divMod_eval_equation g m t
    rw [← hf, ← hg]; ring1
  have hProjConst : ∀ c : K, monogenicProj hK m hNz hDeg hIrred (DensePolynomial.constant c) =
      AlgElem.scalar c := fun c => by
    have hSc : (AlgElem.scalar c : AlgElem E.toFinAlgebra) = ⟨vecSmul c (unitVec ⟨0, hDeg⟩)⟩ := by
      apply AlgElem.ext_val; change vecSmul c E.one = _; rw [monogenicFieldExt_one]
    rw [hSc, ← hProjPolyVec]
    apply hRemEq
    refine ⟨0, fun t => ?_⟩
    rw [DensePolynomial.eval_constant, DensePolynomial.eval_zero, zero_mul]
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    have h1 : sumFin (fun i : Fin d => (vecSmul c (unitVec ⟨0, hDeg⟩)).get i * t ^ i.val) = c := by
      calc sumFin (fun i : Fin d => (vecSmul c (unitVec ⟨0, hDeg⟩)).get i * t ^ i.val)
          = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then c else 0) := by
            apply sumFin_congr; intro i; rw [vecSmul_apply, unitVec_apply]
            by_cases hi : i = ⟨0, hDeg⟩
            · subst hi; rw [ite_eq_left rfl]; change c * 1 * t ^ 0 = c; rw [pow_zero, mul_one, mul_one]
            · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, zero_mul]
        _ = c := sumFin_ite_eq ⟨0, hDeg⟩ _
    rw [h1, sub_self]
  have hProjZero : monogenicProj hK m hNz hDeg hIrred 0 = 0 := by
    have hC0 := hProjConst 0
    rw [AlgElem.scalar_zero] at hC0
    have hEq := hRemEq 0 (DensePolynomial.constant 0) ⟨0, fun t => by
      rw [DensePolynomial.eval_zero, DensePolynomial.eval_constant, zero_mul, sub_self]⟩
    exact hEq.trans hC0
  have hPow : ∀ k : Nat, (monogenicGen hK m hNz hDeg hIrred) ^ k =
      monogenicProj hK m hNz hDeg hIrred (DensePolynomial.shift k (DensePolynomial.constant 1)) := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero]
        have hEq := hRemEq (DensePolynomial.constant 1)
          (DensePolynomial.shift 0 (DensePolynomial.constant 1)) ⟨0, fun t => by
            rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, DensePolynomial.eval_zero,
              pow_zero, mul_one, zero_mul, sub_self]⟩
        rw [← hEq, hProjConst, AlgElem.scalar_one]
    | succ k ihk =>
        rw [pow_succ, ihk]
        unfold monogenicGen
        rw [← hProjMul]
        apply hRemEq
        refine ⟨0, fun t => ?_⟩
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_shift, DensePolynomial.eval_shift,
          DensePolynomial.eval_shift, DensePolynomial.eval_constant, DensePolynomial.eval_zero,
          pow_one, pow_succ, zero_mul]; ring1
  have hGo : ∀ (cs : List K),
      evalPolyAlgCoeffs cs (monogenicGen hK m hNz hDeg hIrred) =
        monogenicProj hK m hNz hDeg hIrred ⟨cs⟩ := by
    intro cs
    induction cs with
    | nil => exact hProjZero.symm
    | cons c rest ih =>
        rw [evalPolyAlgCoeffs_cons, ih, hPow rest.length, ← hProjConst c, ← hProjMul, ← hProjAdd]
        apply hRemEq
        refine ⟨0, fun t => ?_⟩
        rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_constant,
          DensePolynomial.eval_shift, DensePolynomial.eval_constant, DensePolynomial.eval_zero, zero_mul]
        change c * (1 * t ^ rest.length) + DensePolynomial.evalCoeffs t rest -
          DensePolynomial.evalCoeffs t (c :: rest) = 0
        rw [DensePolynomial.evalCoeffs_cons_expansion]; ring1
  exact hGo p.coeffs

/-- Every element of `K[X]/(m)` equals `evalPolyAlg (polyOfVec x.val) monogenicGen`. -/
theorem monogenic_eq_evalPolyAlg (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (x : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) :
    evalPolyAlg (polyOfVec x.val) (monogenicGen hK m hNz hDeg hIrred) = x := by
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  rw [evalPolyAlg_monogenicGen_eq_proj]
  have hMul1 : (1 : AlgElem E.toFinAlgebra) * x = x := one_mul x
  conv_rhs => rw [← hMul1]
  have hEq : ∀ t : K,
      (polyOfVec x.val).eval t =
        (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val).eval t :=
    fun t => by
      rw [DensePolynomial.eval_mul]
      have h1 : (polyOfVec (1 : AlgElem E.toFinAlgebra).val).eval t = 1 := by
        change (polyOfVec E.one).eval t = 1
        rw [monogenicFieldExt_one]
        unfold polyOfVec; rw [eval_polyOfAscCoeffs]
        calc sumFin (fun i : Fin d => (unitVec ⟨0, hDeg⟩).get i * t ^ i.val)
            = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then (1 : K) else 0) := by
              apply sumFin_congr; intro i; rw [unitVec_apply]
              by_cases hi : i = ⟨0, hDeg⟩
              · subst hi; rw [ite_eq_left rfl]; change (1 : K) * t ^ 0 = 1; rw [pow_zero, mul_one]
              · rw [ite_eq_right hi, zero_mul]
          _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
      rw [h1, one_mul]
  have hRem : (DensePolynomial.divMod (polyOfVec x.val) m).remainder =
      (DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).remainder := by
    have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
    let ra := (DensePolynomial.divMod (polyOfVec x.val) m).remainder
    let rb := (DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).remainder
    have hDiff : ∀ t : K, (ra - rb).eval t =
        (((DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient -
          (DensePolynomial.divMod (polyOfVec x.val) m).quotient) * m).eval t := fun t => by
      have ha := DensePolynomial.divMod_eval_equation (polyOfVec x.val) m t
      have hb := DensePolynomial.divMod_eval_equation (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m t
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_sub]
      have hp := hEq t
      let qa := (DensePolynomial.divMod (polyOfVec x.val) m).quotient
      let qb := (DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient
      have hb' : rb.eval t + m.eval t * qb.eval t = (polyOfVec x.val).eval t := hb.trans hp.symm
      calc ra.eval t - rb.eval t
          = ((ra.eval t + m.eval t * qa.eval t) - m.eval t * qa.eval t) -
            ((rb.eval t + m.eval t * qb.eval t) - m.eval t * qb.eval t) := by
            ring1
      _ = ((polyOfVec x.val).eval t - m.eval t * qa.eval t) -
            ((polyOfVec x.val).eval t - m.eval t * qb.eval t) := by
            rw [ha, hb']
      _ = _ := by ring1
    by_cases hZ : (ra - rb).isZero = true
    · exact charZero_normalized_eq_of_eval_eq hK (DensePolynomial.divMod_remainder_normalize _ m)
        (DensePolynomial.divMod_remainder_normalize _ m) (fun t => by
          have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ t
          rw [DensePolynomial.eval_sub] at h0
          calc ra.eval t = (ra.eval t - rb.eval t) + rb.eval t := by ring1
          _ = rb.eval t := by rw [h0, zero_add])
    · exfalso
      have hNzD : (ra - rb).isZero = false := by cases h : (ra - rb).isZero <;> [rfl; exact False.elim (hZ h)]
      have hNE := charZero_normalize_eq_of_eval_eq hK hDiff
      have hQNz : ((DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient -
          (DensePolynomial.divMod (polyOfVec x.val) m).quotient).isZero = false := by
        cases h : ((DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient -
            (DensePolynomial.divMod (polyOfVec x.val) m).quotient).isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 : ∀ t, (ra - rb).eval t = 0 := fun t => by
              rw [hDiff t, DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero h t, zero_mul]
            have hZ0 := charZero_isZero_of_eval_zero hK h0
            rw [hZ0] at hNzD; exact Bool.noConfusion hNzD
      have hDegD : (ra - rb).natDegree =
          ((DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient -
            (DensePolynomial.divMod (polyOfVec x.val) m).quotient).natDegree + m.natDegree := by
        rw [← DensePolynomial.natDegree_normalize (ra - rb), hNE, DensePolynomial.natDegree_normalize]
        exact charZero_natDegree_mul hQNz hNz
      have hSub := DensePolynomial.degreeCount_sub_le_of_normalized (q := rb)
        (DensePolynomial.divMod_remainder_normalize (polyOfVec x.val) m)
      have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hNzD
      have hRa : ra.degreeCount ≤ d := by
        have hLt := DensePolynomial.divMod_remainder_degreeCount_lt (polyOfVec x.val) m hNz
        rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
      have hRb : rb.degreeCount ≤ d := by
        have hLt := DensePolynomial.divMod_remainder_degreeCount_lt
          (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m hNz
        rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
      have hMax : max ra.degreeCount rb.degreeCount ≤ d := nat_max_le hRa hRb
      have hLeD : (ra - rb).degreeCount ≤ d := Nat.le_trans hSub hMax
      omega0
  apply AlgElem.ext_val
  rw [AlgElem.mul_val, monogenicFieldExt_mul]
  change vecOfPoly d (DensePolynomial.divMod (polyOfVec x.val) m).remainder =
    vecOfPoly d (DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).remainder
  rw [hRem]

/-- Two `AlgHom`s out of a monogenic field extension `K[X]/(m)` agree everywhere once they
agree on the canonical generator `monogenicGen`. -/
theorem monogenicHom_ext (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {dA : Nat} {A : FinAlgebra K dA}
    (f g : AlgHom (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra A)
    (hGen : f.toFun (monogenicGen hK m hNz hDeg hIrred) = g.toFun (monogenicGen hK m hNz hDeg hIrred)) :
    ∀ x, f.toFun x = g.toFun x := by
  intro x
  rw [← monogenic_eq_evalPolyAlg hK m hNz hDeg hIrred x, evalPolyAlg_hom f, evalPolyAlg_hom g, hGen]

/-- The canonical generator `monogenicGen` is a root of `m`. -/
theorem evalPolyAlg_monogenicGen (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    evalPolyAlg m (monogenicGen hK m hNz hDeg hIrred) = 0 := by
  rw [evalPolyAlg_monogenicGen_eq_proj]
  have hRemM : (DensePolynomial.divMod m m).remainder = 0 := by
    let r := (DensePolynomial.divMod m m).remainder
    let q := (DensePolynomial.divMod m m).quotient
    have hEq : ∀ t : K, r.eval t = ((DensePolynomial.constant 1 - q) * m).eval t := fun t => by
      have he := DensePolynomial.divMod_eval_equation m m t
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_sub, DensePolynomial.eval_constant]
      calc r.eval t = (r.eval t + m.eval t * q.eval t) - m.eval t * q.eval t := by ring1
      _ = m.eval t - m.eval t * q.eval t := by rw [he]
      _ = (1 - q.eval t) * m.eval t := by ring1
    by_cases hZ : r.isZero = true
    · exact (DensePolynomial.divMod_remainder_normalize m m).symm.trans (DensePolynomial.normalize_eq_zero_of_isZero hZ)
    · exfalso
      have hNzR : r.isZero = false := by cases h : r.isZero <;> [rfl; exact False.elim (hZ h)]
      have hNormE := charZero_normalize_eq_of_eval_eq hK hEq
      have hQNz : (DensePolynomial.constant 1 - q).isZero = false := by
        cases h : (DensePolynomial.constant 1 - q).isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 : ∀ t, r.eval t = 0 := fun t => by
              rw [hEq t, DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero h t, zero_mul]
            have hZ0 := charZero_isZero_of_eval_zero hK h0
            rw [hZ0] at hNzR; exact Bool.noConfusion hNzR
      have hDegR : r.natDegree = (DensePolynomial.constant 1 - q).natDegree + m.natDegree := by
        rw [← DensePolynomial.natDegree_normalize r, hNormE, DensePolynomial.natDegree_normalize]
        exact charZero_natDegree_mul hQNz hNz
      have hLt : r.degreeCount < m.degreeCount := DensePolynomial.divMod_remainder_degreeCount_lt m m hNz
      have hC1 := DensePolynomial.natDegree_add_one_eq_degreeCount hNzR
      have hC2 := DensePolynomial.natDegree_add_one_eq_degreeCount hNz
      omega0
  have hCoeff0 : ∀ k : Nat, coeffAsc (0 : DensePolynomial K) k = 0 := fun k => by
    unfold coeffAsc
    have hNotLt : ¬k < (0 : DensePolynomial K).normalize.coeffs.length := Nat.not_lt_zero k
    exact dite_eq_right hNotLt
  apply AlgElem.ext; intro i
  unfold monogenicProj vecOfPoly
  rw [hRemM, vectorOfFn_apply, hCoeff0, AlgElem.zero_val, vecZero_apply]

end Monogenic

/-! ### Section 4: Prime cyclotomic polynomial `Φ_p = 1 + X + ... + X^{p-1}` and Eisenstein irreducibility -/

section CyclotomicIrred

/-- Constructive binomial coefficient `C(n, k)` via Pascal's recurrence. -/
@[expose] def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

private theorem natChoose_zero_right (n : Nat) : natChoose n 0 = 1 := by
  cases n <;> rfl

private theorem natChoose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → natChoose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      change natChoose n k + natChoose n (k + 1) = 0
      rw [natChoose_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h),
        natChoose_eq_zero_of_lt (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self _))]

private theorem natChoose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
      change natChoose n n + natChoose n (n + 1) = 1
      rw [natChoose_self n, natChoose_eq_zero_of_lt (Nat.lt_succ_self n)]

private theorem natChoose_one : ∀ n : Nat, natChoose n 1 = n
  | 0 => rfl
  | n + 1 => by
      change natChoose n 0 + natChoose n 1 = n + 1
      rw [natChoose_zero_right, natChoose_one n, Nat.add_comm]

private theorem natChoose_mul_succ : ∀ (n k : Nat),
    (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
      change (k + 2) * (natChoose 0 (k + 1) + natChoose 0 (k + 2)) = 1 * natChoose 0 (k + 1)
      rfl
  | n + 1, 0 => by
      rw [natChoose_zero_right, natChoose_one, Nat.one_mul, Nat.mul_one]
  | n + 1, k + 1 => by
      have h1 := natChoose_mul_succ n k
      have h2 := natChoose_mul_succ n (k + 1)
      change (k + 2) * (natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 2)) =
        (n + 2) * (natChoose n k + natChoose n (k + 1))
      calc
        (k + 2) * (natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 2))
            = (k + 1) * natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 1) +
                (k + 2) * natChoose (n + 1) (k + 2) := by ring1
        _ = (n + 1) * natChoose n k + natChoose (n + 1) (k + 1) +
              (n + 1) * natChoose n (k + 1) := by rw [h1, h2]
        _ = (n + 1) * natChoose n k + (natChoose n k + natChoose n (k + 1)) +
              (n + 1) * natChoose n (k + 1) := rfl
        _ = (n + 2) * (natChoose n k + natChoose n (k + 1)) := by ring1

private theorem prime_dvd_natChoose {p : Nat} (hp : NumberTheory.Prime p) {k : Nat}
    (hk1 : 1 ≤ k) (hk2 : k < p) : p ∣ natChoose p k := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hk1)
  | succ k' =>
      have hpEq : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
      have hMul : (k' + 1) * natChoose p (k' + 1) = p * natChoose (p - 1) k' := by
        have h := natChoose_mul_succ (p - 1) k'
        rw [hpEq] at h; exact h
      have hDvd : p ∣ (k' + 1) * natChoose p (k' + 1) := ⟨natChoose (p - 1) k', hMul⟩
      have hNotDvd : ¬p ∣ (k' + 1) := fun hD =>
        Nat.not_lt_of_le (Divisibility.le_of_dvd (Nat.succ_pos k') hD) hk2
      exact Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp hNotDvd hDvd

private theorem binomial_add_one {R : Type*} [CommRing R] (x : R) :
    ∀ n : Nat, (x + 1) ^ n = sumFin (fun i : Fin (n + 1) => (natChoose n i.val : R) * x ^ i.val)
  | 0 => by
      rw [pow_zero, sumFin_succ]
      have hZ : sumFin (fun i : Fin 0 => (natChoose 0 i.succ.val : R) * x ^ i.succ.val) = 0 := rfl
      rw [hZ, add_zero]
      have h0 : (0 : Fin 1).val = 0 := rfl
      rw [h0, natChoose_zero_right, Nat.cast_one, pow_zero, mul_one]
  | n + 1 => by
      rw [pow_succ, binomial_add_one x n]
      have hDist : (sumFin fun i : Fin (n + 1) => (natChoose n i.val : R) * x ^ i.val) * (x + 1) =
          sumFin (fun i : Fin (n + 1) => (natChoose n i.val : R) * x ^ (i.val + 1)) +
          sumFin (fun i : Fin (n + 1) => (natChoose n i.val : R) * x ^ i.val) := by
        rw [mul_add, mul_one, ← sumFin_mul_right]
        congr 1
        apply sumFin_congr; intro i; rw [pow_succ]; ring1
      rw [hDist]
      have hS1 : sumFin (fun i : Fin (n + 1) => (natChoose n i.val : R) * x ^ (i.val + 1)) =
          sumFin (fun i : Fin n => (natChoose n i.val : R) * x ^ (i.val + 1)) +
          (natChoose n n : R) * x ^ (n + 1) := by
        rw [sumFin_split (left := n) (right := 1), sumFin_succ]
        have hZ : sumFin (fun i : Fin 0 => (natChoose n (Fin.natAdd n i.succ).val : R) *
            x ^ ((Fin.natAdd n i.succ).val + 1)) = 0 := rfl
        rw [hZ, add_zero]
        have hLast : (Fin.natAdd n (0 : Fin 1)).val = n := Nat.add_zero n
        rw [hLast]
        rfl
      have hS2 : sumFin (fun i : Fin (n + 1) => (natChoose n i.val : R) * x ^ i.val) =
          (natChoose n 0 : R) * x ^ 0 +
          sumFin (fun i : Fin n => (natChoose n (i.val + 1) : R) * x ^ (i.val + 1)) := by
        rw [sumFin_succ]; rfl
      have hRhs : sumFin (fun i : Fin (n + 2) => (natChoose (n + 1) i.val : R) * x ^ i.val) =
          (natChoose (n + 1) 0 : R) * x ^ 0 +
          sumFin (fun i : Fin n => (natChoose (n + 1) (i.val + 1) : R) * x ^ (i.val + 1)) +
          (natChoose (n + 1) (n + 1) : R) * x ^ (n + 1) := by
        rw [sumFin_succ]
        have hMid : sumFin (fun i : Fin (n + 1) => (natChoose (n + 1) i.succ.val : R) * x ^ i.succ.val) =
            sumFin (fun i : Fin n => (natChoose (n + 1) (i.val + 1) : R) * x ^ (i.val + 1)) +
            (natChoose (n + 1) (n + 1) : R) * x ^ (n + 1) := by
          rw [sumFin_split (left := n) (right := 1), sumFin_succ]
          have hZ : sumFin (fun i : Fin 0 => (natChoose (n + 1) (Fin.natAdd n i.succ).succ.val : R) *
              x ^ (Fin.natAdd n i.succ).succ.val) = 0 := rfl
          rw [hZ, add_zero]
          have hLast : (Fin.natAdd n (0 : Fin 1)).succ.val = n + 1 := by
            change (n + 0) + 1 = n + 1; omega0
          rw [hLast]
          rfl
        have hZeroVal : (0 : Fin (n + 2)).val = 0 := rfl
        rw [hMid, hZeroVal, add_assoc]
      rw [hS1, hS2, hRhs, natChoose_zero_right, natChoose_zero_right, natChoose_self, natChoose_self]
      have hCombine : sumFin (fun i : Fin n => (natChoose (n + 1) (i.val + 1) : R) * x ^ (i.val + 1)) =
          sumFin (fun i : Fin n => (natChoose n i.val : R) * x ^ (i.val + 1)) +
          sumFin (fun i : Fin n => (natChoose n (i.val + 1) : R) * x ^ (i.val + 1)) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro i
        change ((natChoose n i.val + natChoose n (i.val + 1) : Nat) : R) * x ^ (i.val + 1) = _
        rw [NatCast.add]; ring1
      rw [hCombine]; ring1

/-- The polynomial `1 + X + X^2 + ... + X^{p-1}` over `Rational`. -/
@[expose] def polySumOnes (p : Nat) : DensePolynomial Rational :=
  ⟨List.replicate p (1 : Rational)⟩

theorem evalPolyAlg_polySumOnes {d : Nat} {A : FinAlgebra Rational d} (p : Nat) (a : AlgElem A) :
    evalPolyAlg (polySumOnes p) a = sumFin (fun i : Fin p => a ^ i.val) := by
  induction p with
  | zero => rfl
  | succ p ih =>
      unfold polySumOnes evalPolyAlg at *
      rw [List.replicate_succ, evalPolyAlgCoeffs_cons, Replicate.length_replicate,
        AlgElem.scalar_one, one_mul, ih, sumFin_split (left := p) (right := 1), sumFin_succ]
      have hZ : sumFin (fun i : Fin 0 => a ^ (Fin.natAdd p i.succ).val) = 0 := rfl
      rw [hZ, add_zero]
      have hLast : (Fin.natAdd p (0 : Fin 1)).val = p := Nat.add_zero p
      rw [hLast, add_comm]
      rfl

theorem eval_polySumOnes (p : Nat) (x : Rational) :
    (polySumOnes p).eval x = sumFin (fun i : Fin p => x ^ i.val) := by
  induction p with
  | zero => rfl
  | succ p ih =>
      unfold polySumOnes DensePolynomial.eval at *
      rw [List.replicate_succ, DensePolynomial.evalCoeffs_cons_expansion, Replicate.length_replicate,
        one_mul, ih, sumFin_split (left := p) (right := 1), sumFin_succ]
      have hZ : sumFin (fun i : Fin 0 => x ^ (Fin.natAdd p i.succ).val) = 0 := rfl
      rw [hZ, add_zero]
      have hLast : (Fin.natAdd p (0 : Fin 1)).val = p := Nat.add_zero p
      rw [hLast, add_comm]
      rfl

private theorem eval_polySumOnes_mul_sub_one (p : Nat) (x : Rational) :
    (x - 1) * (polySumOnes p).eval x = x ^ p - 1 := by
  rw [eval_polySumOnes]
  induction p with
  | zero =>
      change (x - 1) * 0 = x ^ 0 - 1
      rw [pow_zero]; ring1
  | succ p ih =>
      rw [sumFin_split (left := p) (right := 1), sumFin_succ]
      have hZ : sumFin (fun i : Fin 0 => x ^ (Fin.natAdd p i.succ).val) = 0 := rfl
      rw [hZ, add_zero]
      have hLast : (Fin.natAdd p (0 : Fin 1)).val = p := Nat.add_zero p
      rw [hLast, mul_add]
      have hPrev : (x - 1) * sumFin (fun i : Fin p => x ^ (Fin.castAdd 1 i).val) = x ^ p - 1 := ih
      rw [hPrev, pow_succ]; ring1

theorem polySumOnes_normalize {p : Nat} (hp : 0 < p) :
    (polySumOnes p).normalize = polySumOnes p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p' =>
      apply DensePolynomial.ext
      change ((1 : Rational) :: List.replicate p' 1).dropWhile (fun c => decide (c = 0)) =
        (1 : Rational) :: List.replicate p' 1
      have h10 : (1 : Rational) ≠ 0 := one_ne_zero_of_charZero charZero_rational
      change (match decide ((1 : Rational) = 0) with
        | true => (List.replicate p' (1 : Rational)).dropWhile (fun c => decide (c = 0))
        | false => (1 : Rational) :: List.replicate p' 1) = _
      rw [decide_eq_false h10]

theorem polySumOnes_isZero_false {p : Nat} (hp : 0 < p) :
    (polySumOnes p).isZero = false := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p' =>
      unfold DensePolynomial.isZero
      rw [polySumOnes_normalize hp]
      rfl

theorem polySumOnes_natDegree {p : Nat} (hp : 0 < p) :
    (polySumOnes p).natDegree = p - 1 := by
  have hNz := polySumOnes_isZero_false hp
  have hCount : (polySumOnes p).degreeCount = p := by
    unfold DensePolynomial.degreeCount
    rw [polySumOnes_normalize hp]
    exact Replicate.length_replicate p (1 : Rational)
  have hEq := DensePolynomial.natDegree_add_one_eq_degreeCount hNz
  rw [hCount] at hEq
  omega0

/-- For every prime `p`, the `p`-th cyclotomic polynomial equals `1 + X + ... + X^{p-1}`. -/
theorem cyclotomic_prime_eq_polySumOnes {p : Nat} (hp : NumberTheory.Prime p) :
    cyclotomic p = polySumOnes p := by
  have hStage := cyclotomic_stageSpec p hp.pos
  have hProper : ∀ x : Rational, (properCyclotomicProduct p).eval x = x - 1 := by
    intro x
    unfold properCyclotomicProduct
    rw [FiniteProduct.productFin_succ, DensePolynomial.eval_mul]
    have hLast : properCyclotomicFactor p (Fin.last p) = cyclotomic 1 := by
      unfold properCyclotomicFactor
      have hCond : 2 ≤ (Fin.last p).val ∧ (Fin.last p).val ∣ p := ⟨hp.two_le, ⟨1, (Nat.mul_one p).symm⟩⟩
      rw [dite_eq_left hCond]
      have hDiv : p / p = 1 := Division.div_self hp.pos
      change cyclotomic (p / p) = cyclotomic 1
      rw [hDiv]
    have hRest : ∀ (k : Nat) (hk : k ≤ p),
        (FiniteProduct.productFin k
          (fun i : Fin k => properCyclotomicFactor p
            ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_of_le hk)⟩)).eval x = 1 := by
      intro k
      induction k with
      | zero =>
          intro _
          rw [FiniteProduct.productFin_zero, DensePolynomial.eval_constant]
      | succ k ih =>
          intro hk
          rw [FiniteProduct.productFin_succ, DensePolynomial.eval_mul]
          have h1 := ih (Nat.le_of_succ_le hk)
          have hCur : properCyclotomicFactor p
              ⟨(Fin.last k).val, Nat.lt_trans (Fin.last k).isLt (Nat.lt_succ_of_le hk)⟩ =
              DensePolynomial.constant 1 := by
            unfold properCyclotomicFactor
            have hNot : ¬(2 ≤ k ∧ k ∣ p) := fun ⟨hk2, hkDvd⟩ => by
              rcases hp.eq_one_or_self_of_dvd k hkDvd with hK1 | hKP
              · omega0
              · omega0
            exact dite_eq_right hNot
          have hPrefix : (FiniteProduct.productFin k
              (fun i : Fin k => properCyclotomicFactor p
                ⟨i.castSucc.val, Nat.lt_trans i.castSucc.isLt (Nat.lt_succ_of_le hk)⟩)).eval x = 1 := h1
          rw [hPrefix, hCur, DensePolynomial.eval_constant, one_mul]
    have hRestP := hRest p (Nat.le_refl p)
    have hCastEq : (FiniteProduct.productFin p
          (fun i : Fin p => properCyclotomicFactor p i.castSucc)) =
        FiniteProduct.productFin p
          (fun i : Fin p => properCyclotomicFactor p
            ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self p)⟩) := rfl
    rw [hCastEq, hRestP, one_mul, hLast,
      NumberTheory.Cyclotomic.Basic.ExerciseEightThirteen.IntegerPolynomial.cyclotomic_one_eq_powerMinusOne_one,
      PowerMinusOne.eval_powerMinusOne, pow_one]
  have hDiffProd : ∀ x : Rational,
      (PowerMinusOne.powerMinusOne 1 * (cyclotomic p - polySumOnes p)).eval x = 0 := fun x => by
    rw [DensePolynomial.eval_mul, PowerMinusOne.eval_powerMinusOne,
      pow_one, DensePolynomial.eval_sub, mul_sub]
    have hFac := hStage.factorization x
    rw [DensePolynomial.eval_mul, hProper x, PowerMinusOne.eval_powerMinusOne] at hFac
    rw [← hFac, eval_polySumOnes_mul_sub_one, sub_self]
  have hZProd := charZero_isZero_of_eval_zero charZero_rational hDiffProd
  have hLinNz : (PowerMinusOne.powerMinusOne 1).isZero = false :=
    DensePolynomial.isZero_false_of_eval_ne (x := 0) (by
      rw [PowerMinusOne.eval_powerMinusOne, pow_one, zero_sub]
      intro h0
      have h1 : (1 : Rational) = 0 := by
        calc (1 : Rational) = -(-1 : Rational) := by ring1
        _ = -0 := by rw [h0]
        _ = 0 := by ring1
      exact one_ne_zero_of_charZero charZero_rational h1)
  have hDiffZ : (cyclotomic p - polySumOnes p).isZero = true := by
    cases h : (cyclotomic p - polySumOnes p).isZero with
    | true => rfl
    | false =>
        have hNz := charZero_poly_mul_eq_zero charZero_rational hLinNz h
        rw [hZProd] at hNz; exact Bool.noConfusion hNz
  exact charZero_normalized_eq_of_eval_eq charZero_rational hStage.normalized (polySumOnes_normalize hp.pos)
    (fun x => by
      have h0 := DensePolynomial.eval_eq_zero_of_isZero hDiffZ x
      rw [DensePolynomial.eval_sub] at h0
      calc (cyclotomic p).eval x = ((cyclotomic p).eval x - (polySumOnes p).eval x) + (polySumOnes p).eval x := by ring1
      _ = (polySumOnes p).eval x := by rw [h0, zero_add])

/-- The shifted cyclotomic polynomial `Φ_p(X + 1) = ∑_{i < p} C(p, i + 1) X^i`. -/
private def eisensteinPoly (p : Nat) : DensePolynomial Rational :=
  polyOfAscCoeffs fun i : Fin p => (natChoose p (i.val + 1) : Rational)

private theorem subst_polySumOnes_eq_eisenstein (p : Nat) :
    ∀ x : Rational, (Substitution.Affine.subst (polySumOnes p) 1 1).eval x =
      (eisensteinPoly p).eval x := by
  have hXMul : ∀ x : Rational,
      (DensePolynomial.shift 1 (DensePolynomial.constant (1 : Rational)) *
        (Substitution.Affine.subst (polySumOnes p) 1 1 -
          eisensteinPoly p)).eval x = 0 := fun x => by
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_shift, DensePolynomial.eval_constant,
      one_mul, pow_one, DensePolynomial.eval_sub,
      Substitution.Affine.subst_eval, one_mul, add_comm 1 x]
    have hL : x * (polySumOnes p).eval (x + 1) = (x + 1) ^ p - 1 := by
      have h := eval_polySumOnes_mul_sub_one p (x + 1)
      have hEq : (x + 1) - 1 = x := by ring1
      rw [hEq] at h; exact h
    have hR : x * (eisensteinPoly p).eval x = (x + 1) ^ p - 1 := by
      unfold eisensteinPoly
      rw [eval_polyOfAscCoeffs, binomial_add_one x p, sumFin_succ]
      have hZeroVal : (0 : Fin (p + 1)).val = 0 := rfl
      rw [hZeroVal, natChoose_zero_right, Nat.cast_one, pow_zero, mul_one, ← sumFin_mul_left]
      have hSum : sumFin (fun i : Fin p => x * ((natChoose p (i.val + 1) : Rational) * x ^ i.val)) =
          sumFin (fun i : Fin p => (natChoose p i.succ.val : Rational) * x ^ i.succ.val) := by
        apply sumFin_congr; intro i
        change x * ((natChoose p (i.val + 1) : Rational) * x ^ i.val) =
          (natChoose p (i.val + 1) : Rational) * x ^ (i.val + 1)
        rw [pow_succ]; ring1
      rw [hSum]; ring1
    rw [mul_sub, hL, hR, sub_self]
  have hZProd := charZero_isZero_of_eval_zero charZero_rational hXMul
  have hXNz : (DensePolynomial.shift 1 (DensePolynomial.constant (1 : Rational))).isZero = false :=
    DensePolynomial.isZero_false_of_eval_ne (x := 1) (by
      rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, pow_one, mul_one]
      exact one_ne_zero_of_charZero charZero_rational)
  have hDiffZ : (Substitution.Affine.subst (polySumOnes p) 1 1 -
      eisensteinPoly p).isZero = true := by
    cases h : (Substitution.Affine.subst (polySumOnes p) 1 1 -
        eisensteinPoly p).isZero with
    | true => rfl
    | false =>
        have hNz := charZero_poly_mul_eq_zero charZero_rational hXNz h
        rw [hZProd] at hNz; exact Bool.noConfusion hNz
  intro x
  have h0 := DensePolynomial.eval_eq_zero_of_isZero hDiffZ x
  rw [DensePolynomial.eval_sub] at h0
  calc _ = ((Substitution.Affine.subst (polySumOnes p) 1 1).eval x -
      (eisensteinPoly p).eval x) + (eisensteinPoly p).eval x := by ring1
  _ = (eisensteinPoly p).eval x := by rw [h0, zero_add]

/-- Prime divisibility in `Int` mirrors prime divisibility on `natAbs`. -/
private theorem int_prime_dvd_iff_natAbs {p : Nat} (z : Int) :
    ((p : Int) ∣ z → p ∣ z.natAbs) ∧ (p ∣ z.natAbs → (p : Int) ∣ z) := by
  constructor
  · intro ⟨q, hq⟩
    have hAbs := congrArg Int.natAbs hq
    rw [int_natAbs_mul, Int.natAbs_natCast] at hAbs
    exact ⟨q.natAbs, hAbs⟩
  · intro ⟨q, hq⟩
    cases z with
    | ofNat m =>
        exact ⟨Int.ofNat q, by change Int.ofNat m = Int.ofNat p * Int.ofNat q; exact congrArg Int.ofNat hq⟩
    | negSucc m =>
        refine ⟨-(Int.ofNat q), ?_⟩
        have h1 : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
        have hM : m + 1 = p * q := hq
        rw [h1, hM]
        change -((p * q : Nat) : Int) = (p : Int) * -(q : Int)
        rw [Int.natCast_mul]; ring1

private theorem int_prime_dvd_mul {p : Nat} (hp : NumberTheory.Prime p) {a b : Int}
    (ha : ¬(p : Int) ∣ a) (hb : ¬(p : Int) ∣ b) : ¬(p : Int) ∣ a * b := by
  intro hDvd
  have hNat := (int_prime_dvd_iff_natAbs (a * b)).1 hDvd
  rw [int_natAbs_mul] at hNat
  have haNat : ¬p ∣ a.natAbs := fun h => ha ((int_prime_dvd_iff_natAbs a).2 h)
  have hbNat : ¬p ∣ b.natAbs := fun h => hb ((int_prime_dvd_iff_natAbs b).2 h)
  exact hbNat (Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp haNat hNat)

private theorem int_dvd_sumFin {d : Int} {m : Nat} (f : Fin m → Int)
    (hf : ∀ i : Fin m, d ∣ f i) : d ∣ sumFin f := by
  induction m with
  | zero => exact ⟨0, by rw [mul_zero]; rfl⟩
  | succ m ih =>
      rw [sumFin_succ]
      obtain ⟨q0, hq0⟩ := hf 0
      obtain ⟨qRest, hqRest⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
      exact ⟨q0 + qRest, by rw [hq0, hqRest]; ring1⟩

private def sumNatFin : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, h => h 0 + sumNatFin (fun i => h i.succ)

private theorem sumNatFin_mul_left {m : Nat} (c : Nat) (h : Fin m → Nat) :
    sumNatFin (fun i => c * h i) = c * sumNatFin h := by
  induction m with
  | zero => exact (Nat.mul_zero c).symm
  | succ m ih =>
      unfold sumNatFin
      rw [ih (fun i => h i.succ), Nat.mul_add]

private theorem sumNatFin_congr {m : Nat} {u v : Fin m → Nat} (huv : ∀ i, u i = v i) :
    sumNatFin u = sumNatFin v := by
  induction m with
  | zero => rfl
  | succ m ih =>
      unfold sumNatFin
      rw [huv 0, ih (fun i => huv i.succ)]

private theorem sumNatFin_le {m : Nat} (h : Fin m → Nat) (i : Fin m) : h i ≤ sumNatFin h := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      unfold sumNatFin
      cases i using Fin.cases with
      | zero => exact Nat.le_add_right _ _
      | succ j => exact Nat.le_trans (ih (fun k => h k.succ) j) (Nat.le_add_left _ _)

/-- Strip all factors of prime `p` from a finite nonzero array of integers `f : Fin n → Int`. -/
private def stripPrimeIntArray {p : Nat} (hp : NumberTheory.Prime p) {n : Nat}
    (f : Fin n → Int) (hNz : ∃ i : Fin n, f i ≠ 0) :
    { kg : Nat × (Fin n → Int) //
      (∀ i : Fin n, f i = ((p ^ kg.1 : Nat) : Int) * kg.2 i) ∧
      ∃ i : Fin n, ¬(p : Int) ∣ kg.2 i } := by
  let decDiv : ∀ z : Int, Decidable ((p : Int) ∣ z) := fun z =>
    if h : z.natAbs % p = 0 then
      isTrue ((int_prime_dvd_iff_natAbs z).2 (Divisibility.of_mod_eq_zero h))
    else
      isFalse (fun hD => h (Divisibility.mod_eq_zero_of_dvd ((int_prime_dvd_iff_natAbs z).1 hD)))
  let allDiv (g : Fin n → Int) : Bool :=
    (List.ofFn g).all fun z => @decide ((p : Int) ∣ z) (decDiv z)
  have hAllDiv_spec : ∀ g : Fin n → Int,
      (allDiv g = true → ∀ i : Fin n, (p : Int) ∣ g i) ∧
      (allDiv g = false → ∃ i : Fin n, ¬(p : Int) ∣ g i) := by
    intro g
    have hListAll : ∀ (ls : List Int),
        (ls.all (fun z => @decide ((p : Int) ∣ z) (decDiv z)) = true → ∀ z ∈ ls, (p : Int) ∣ z) ∧
        (ls.all (fun z => @decide ((p : Int) ∣ z) (decDiv z)) = false → ∃ z ∈ ls, ¬(p : Int) ∣ z) := by
      intro ls
      induction ls with
      | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun h => Bool.noConfusion h⟩
      | cons x xs ih =>
          constructor
          · intro hAll z hz
            change (@decide ((p : Int) ∣ x) (decDiv x) && xs.all _) = true at hAll
            cases hd : @decide ((p : Int) ∣ x) (decDiv x) with
            | false => rw [hd] at hAll; exact Bool.noConfusion hAll
            | true =>
                rw [hd, Bool.true_and] at hAll
                cases hz with
                | head => exact of_decide_eq_true hd
                | tail _ hT => exact ih.1 hAll z hT
          · intro hAll
            change (@decide ((p : Int) ∣ x) (decDiv x) && xs.all _) = false at hAll
            cases hd : @decide ((p : Int) ∣ x) (decDiv x) with
            | false => exact ⟨x, List.mem_cons_self, of_decide_eq_false hd⟩
            | true =>
                rw [hd, Bool.true_and] at hAll
                obtain ⟨z, hz, hNot⟩ := ih.2 hAll
                exact ⟨z, List.mem_cons_of_mem x hz, hNot⟩
    constructor
    · intro hT i
      exact (hListAll (List.ofFn g)).1 hT (g i) (OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro hF
      obtain ⟨z, hz, hNot⟩ := (hListAll (List.ofFn g)).2 hF
      obtain ⟨i, hi⟩ := OfFn.Basic.mem_ofFn.mp hz
      exact ⟨i, hi ▸ hNot⟩
  let divByP (z : Int) : Int :=
    match z with
    | Int.ofNat m => Int.ofNat (m / p)
    | Int.negSucc m => -(Int.ofNat ((m + 1) / p))
  have hDivSpec : ∀ z : Int, (p : Int) ∣ z → (p : Int) * divByP z = z := fun z hD => by
    have hNat := (int_prime_dvd_iff_natAbs z).1 hD
    cases z with
    | ofNat m =>
        have hM : m / p * p = m := Division.div_mul_cancel hNat
        change (p : Int) * ((m / p : Nat) : Int) = (m : Int)
        rw [← Int.natCast_mul, Nat.mul_comm, hM]
    | negSucc m =>
        have hM : (m + 1) / p * p = m + 1 := Division.div_mul_cancel hNat
        change (p : Int) * -(((m + 1) / p : Nat) : Int) = Int.negSucc m
        have hNS : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
        rw [hNS]
        have hEq : (p : Int) * (((m + 1) / p : Nat) : Int) = ((m + 1 : Nat) : Int) := by
          rw [← Int.natCast_mul, Nat.mul_comm, hM]
        calc (p : Int) * -(((m + 1) / p : Nat) : Int)
            = -((p : Int) * (((m + 1) / p : Nat) : Int)) := by ring1
        _ = -((m + 1 : Nat) : Int) := by rw [hEq]
  let totalAbs (g : Fin n → Int) : Nat := sumNatFin fun i : Fin n => (g i).natAbs
  let go : (bound : Nat) → (g : Fin n → Int) → totalAbs g ≤ bound → (∃ i : Fin n, g i ≠ 0) →
      { kg : Nat × (Fin n → Int) //
        (∀ i : Fin n, g i = ((p ^ kg.1 : Nat) : Int) * kg.2 i) ∧
        ∃ i : Fin n, ¬(p : Int) ∣ kg.2 i } :=
    strongRecType (fun bound rec g hBound hGnz =>
      if hAll : allDiv g = true then
        let g' : Fin n → Int := fun i => divByP (g i)
        have hEqG : ∀ i : Fin n, g i = (p : Int) * g' i := fun i =>
          (hDivSpec (g i) ((hAllDiv_spec g).1 hAll i)).symm
        have hAbsG : ∀ i : Fin n, (g i).natAbs = p * (g' i).natAbs := fun i => by
          rw [hEqG i, int_natAbs_mul, Int.natAbs_natCast]
        have hTotEq : totalAbs g = p * totalAbs g' := by
          unfold totalAbs
          rw [← sumNatFin_mul_left]
          exact sumNatFin_congr hAbsG
        have hTotPos : 0 < totalAbs g := by
          obtain ⟨i0, hi0⟩ := hGnz
          have hPos0 : 0 < (g i0).natAbs := by
            cases h0 : (g i0).natAbs with
            | zero =>
                exfalso; apply hi0
                cases hg0 : g i0 with
                | ofNat m => rw [hg0] at h0; exact congrArg Int.ofNat h0
                | negSucc m => rw [hg0] at h0; exact Nat.noConfusion h0
            | succ _ => exact Nat.zero_lt_succ _
          exact Nat.lt_of_lt_of_le hPos0 (sumNatFin_le (fun i => (g i).natAbs) i0)
        have hTotG'Pos : 0 < totalAbs g' := by
          cases h0 : totalAbs g' with
          | zero =>
              exfalso
              rw [h0, Nat.mul_zero] at hTotEq
              rw [hTotEq] at hTotPos
              exact Nat.not_lt_zero _ hTotPos
          | succ _ => exact Nat.zero_lt_succ _
        have hLt : totalAbs g' < bound := by
          have h1 : 1 * totalAbs g' < p * totalAbs g' := Nat.mul_lt_mul_of_pos_right hp.one_lt hTotG'Pos
          rw [Nat.one_mul, ← hTotEq] at h1
          exact Nat.lt_of_lt_of_le h1 hBound
        have hG'Nz : ∃ i : Fin n, g' i ≠ 0 := by
          obtain ⟨i0, hi0⟩ := hGnz
          refine ⟨i0, fun h0 => hi0 ?_⟩
          rw [hEqG i0, h0, mul_zero]
        let sub := rec (totalAbs g') hLt g' (Nat.le_refl _) hG'Nz
        ⟨(sub.val.1 + 1, sub.val.2), by
          refine ⟨fun i => ?_, sub.property.2⟩
          rw [hEqG i, sub.property.1 i, pow_succ, Int.natCast_mul]
          ring1⟩
      else
        have hF : allDiv g = false := by
          cases h : allDiv g with
          | false => rfl
          | true => exact False.elim (hAll h)
        ⟨(0, g), ⟨fun i => by rw [pow_zero, Nat.cast_one, one_mul], (hAllDiv_spec g).2 hF⟩⟩)
  exact go (totalAbs f) f (Nat.le_refl _) hNz

/-- Smallest index `k < n` where `¬(p : Int) ∣ f k`. -/
private theorem exists_min_not_dvd {p n : Nat} (f : Fin n → Int)
    (hEx : ∃ i : Fin n, ¬(p : Int) ∣ f i) :
    ∃ k : Fin n, ¬(p : Int) ∣ f k ∧ ∀ j : Fin n, j.val < k.val → (p : Int) ∣ f j := by
  induction n with
  | zero => obtain ⟨i, _⟩ := hEx; exact Fin.elim0 i
  | succ n ih =>
      by_cases h0Mod : (f 0).natAbs % p = 0
      · have h0 : (p : Int) ∣ f 0 := (int_prime_dvd_iff_natAbs (f 0)).2 (Divisibility.of_mod_eq_zero h0Mod)
        have hTail : ∃ i : Fin n, ¬(p : Int) ∣ f i.succ := by
          obtain ⟨i, hi⟩ := hEx
          cases i using Fin.cases with
          | zero => exact False.elim (hi h0)
          | succ j => exact ⟨j, hi⟩
        obtain ⟨k, hkNot, hkMin⟩ := ih (fun j => f j.succ) hTail
        refine ⟨k.succ, hkNot, fun j hjLt => ?_⟩
        cases j using Fin.cases with
        | zero => exact h0
        | succ j' => exact hkMin j' (Nat.lt_of_succ_lt_succ hjLt)
      · have h0Not : ¬(p : Int) ∣ f 0 := fun hD =>
          h0Mod (Divisibility.mod_eq_zero_of_dvd ((int_prime_dvd_iff_natAbs (f 0)).1 hD))
        exact ⟨0, h0Not, fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩

/-- Cauchy convolution of two integer coefficient arrays. -/
private def cauchyInt {r s : Nat} (P : Fin (r + 1) → Int) (Q : Fin (s + 1) → Int) (k : Nat) : Int :=
  sumFin fun i : Fin (r + 1) =>
    if h : i.val ≤ k ∧ k - i.val < s + 1 then P i * Q ⟨k - i.val, h.2⟩ else 0

/-- Gauss-Eisenstein key lemma: at the sum `kP + kQ` of minimal non-`p`-divisible indices,
the Cauchy product `cauchyInt P Q (kP + kQ)` is not divisible by `p`. -/
private theorem cauchyInt_not_dvd_at_min {p r s : Nat} (hp : NumberTheory.Prime p)
    (P : Fin (r + 1) → Int) (Q : Fin (s + 1) → Int)
    (kP : Fin (r + 1)) (hkP : ¬(p : Int) ∣ P kP) (hMinP : ∀ i : Fin (r + 1), i.val < kP.val → (p : Int) ∣ P i)
    (kQ : Fin (s + 1)) (hkQ : ¬(p : Int) ∣ Q kQ) (hMinQ : ∀ j : Fin (s + 1), j.val < kQ.val → (p : Int) ∣ Q j) :
    ¬(p : Int) ∣ cauchyInt P Q (kP.val + kQ.val) := by
  let term : Fin (r + 1) → Int := fun i =>
    if h : i.val ≤ kP.val + kQ.val ∧ kP.val + kQ.val - i.val < s + 1 then
      P i * Q ⟨kP.val + kQ.val - i.val, h.2⟩
    else 0
  have hMain : term kP = P kP * Q kQ := by
    have hCond : kP.val ≤ kP.val + kQ.val ∧ kP.val + kQ.val - kP.val < s + 1 :=
      ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact kQ.isLt⟩
    dsimp only [term]
    rw [dite_eq_left hCond]
    have hFin : (⟨kP.val + kQ.val - kP.val, hCond.2⟩ : Fin (s + 1)) = kQ :=
      Fin.ext (Nat.add_sub_cancel_left kP.val kQ.val)
    rw [hFin]
  have hRestDvd : (p : Int) ∣ sumFin (fun i : Fin (r + 1) => if i = kP then 0 else term i) := by
    apply int_dvd_sumFin; intro i
    by_cases hi : i = kP
    · rw [ite_eq_left hi]; exact ⟨0, (mul_zero _).symm⟩
    · rw [ite_eq_right hi]
      dsimp only [term]
      by_cases hCond : i.val ≤ kP.val + kQ.val ∧ kP.val + kQ.val - i.val < s + 1
      · rw [dite_eq_left hCond]
        by_cases hLt : i.val < kP.val
        · obtain ⟨q, hq⟩ := hMinP i hLt
          exact ⟨q * Q ⟨kP.val + kQ.val - i.val, hCond.2⟩, by rw [hq]; ring1⟩
        · have hGt : kP.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hLt)
            (fun h => hi (Fin.ext h.symm))
          have hSubLt : kP.val + kQ.val - i.val < kQ.val := by omega0
          obtain ⟨q, hq⟩ := hMinQ ⟨kP.val + kQ.val - i.val, hCond.2⟩ hSubLt
          exact ⟨P i * q, by rw [hq]; ring1⟩
      · rw [dite_eq_right hCond]; exact ⟨0, (mul_zero _).symm⟩
  have hDecomp : cauchyInt P Q (kP.val + kQ.val) =
      term kP + sumFin (fun i : Fin (r + 1) => if i = kP then 0 else term i) := by
    change sumFin term = _
    have hEq : sumFin term = sumFin (fun i : Fin (r + 1) => if i = kP then term i else 0) +
        sumFin (fun i : Fin (r + 1) => if i = kP then 0 else term i) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro i
      by_cases hi : i = kP
      · rw [ite_eq_left hi, ite_eq_left hi, add_zero]
      · rw [ite_eq_right hi, ite_eq_right hi, zero_add]
    rw [hEq, sumFin_ite_eq kP term]
  intro hDvd
  rw [hDecomp, hMain] at hDvd
  obtain ⟨q1, hq1⟩ := hDvd
  obtain ⟨q2, hq2⟩ := hRestDvd
  have hMainDvd : (p : Int) ∣ P kP * Q kQ := ⟨q1 - q2, by
    calc P kP * Q kQ = (P kP * Q kQ + sumFin (fun i : Fin (r + 1) => if i = kP then 0 else term i)) -
        sumFin (fun i : Fin (r + 1) => if i = kP then 0 else term i) := by ring1
    _ = (p : Int) * q1 - (p : Int) * q2 := by rw [← hq1, hq2]
    _ = (p : Int) * (q1 - q2) := by ring1⟩
  exact int_prime_dvd_mul hp hkP hkQ hMainDvd

private theorem cauchyInt_eval {r s : Nat} (P : Fin (r + 1) → Int) (Q : Fin (s + 1) → Int) (x : Rational) :
    (sumFin fun k : Fin (r + s + 1) => (cauchyInt P Q k.val : Rational) * x ^ k.val) =
      (sumFin fun i : Fin (r + 1) => (P i : Rational) * x ^ i.val) *
      (sumFin fun j : Fin (s + 1) => (Q j : Rational) * x ^ j.val) := by
  have hCastSum : ∀ {m : Nat} (g : Fin m → Int),
      ((sumFin g : Int) : Rational) = sumFin (fun i => (g i : Rational)) := by
    intro m
    induction m with
    | zero => intro _; exact Ring.IntCast.cast_zero
    | succ m ih =>
        intro g; rw [sumFin_succ, sumFin_succ, intCast_add_direct, ih]
  calc
    sumFin (fun k : Fin (r + s + 1) => (cauchyInt P Q k.val : Rational) * x ^ k.val)
        = sumFin (fun k : Fin (r + s + 1) => sumFin (fun i : Fin (r + 1) =>
            (if h : i.val ≤ k.val ∧ k.val - i.val < s + 1 then
              (P i : Rational) * (Q ⟨k.val - i.val, h.2⟩ : Rational) * x ^ k.val
            else 0))) := by
          apply sumFin_congr; intro k
          unfold cauchyInt
          rw [hCastSum, ← sumFin_mul_right]
          apply sumFin_congr; intro i
          by_cases h : i.val ≤ k.val ∧ k.val - i.val < s + 1
          · rw [dite_eq_left h, dite_eq_left h, intCast_mul_direct]
          · rw [dite_eq_right h, dite_eq_right h, Ring.IntCast.cast_zero, zero_mul]
    _ = sumFin (fun i : Fin (r + 1) => sumFin (fun k : Fin (r + s + 1) =>
            if h : i.val ≤ k.val ∧ k.val - i.val < s + 1 then
              (P i : Rational) * (Q ⟨k.val - i.val, h.2⟩ : Rational) * x ^ k.val
            else 0)) := sumFin_swap _
    _ = sumFin (fun i : Fin (r + 1) => (P i : Rational) * x ^ i.val *
            sumFin (fun j : Fin (s + 1) => (Q j : Rational) * x ^ j.val)) := by
          apply sumFin_congr; intro i
          rw [← sumFin_mul_left]
          have hSplit1 : r + s + 1 = i.val + (s + 1 + (r - i.val)) := by have := i.isLt; omega0
          have hCast : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → Rational),
              sumFin f1 = sumFin (fun k : Fin n2 => f1 ⟨k.val, h.symm ▸ k.isLt⟩) := by
            intro n1 n2 h f1; subst h; rfl
          let g : Fin (r + s + 1) → Rational := fun k =>
            if h : i.val ≤ k.val ∧ k.val - i.val < s + 1 then
              (P i : Rational) * (Q ⟨k.val - i.val, h.2⟩ : Rational) * x ^ k.val
            else 0
          change sumFin g = _
          rw [hCast (r + s + 1) (i.val + (s + 1 + (r - i.val))) hSplit1 g, sumFin_split, sumFin_split]
          have hLeft0 : sumFin (fun k : Fin i.val =>
              g ⟨(Fin.castAdd (s + 1 + (r - i.val)) k).val,
                by have := (Fin.castAdd (s + 1 + (r - i.val)) k).isLt; omega0⟩) = 0 := by
            calc _ = sumFin (fun _ : Fin i.val => (0 : Rational)) := by
                    apply sumFin_congr; intro k; dsimp only [g]
                    have hNot2 : ¬(i.val ≤ (Fin.castAdd (s + 1 + (r - i.val)) k).val ∧
                        (Fin.castAdd (s + 1 + (r - i.val)) k).val - i.val < s + 1) :=
                      fun ⟨hLe, _⟩ => Nat.not_lt_of_le hLe k.isLt
                    exact dite_eq_right hNot2
              _ = 0 := sumFin_zero
          have hRight0 : sumFin (fun k : Fin (r - i.val) =>
              g ⟨(Fin.natAdd i.val (Fin.natAdd (s + 1) k)).val, by
                have := (Fin.natAdd i.val (Fin.natAdd (s + 1) k)).isLt; omega0⟩) = 0 := by
            calc _ = sumFin (fun _ : Fin (r - i.val) => (0 : Rational)) := by
                    apply sumFin_congr; intro k; dsimp only [g]
                    have hNot : ¬(i.val ≤ (Fin.natAdd i.val (Fin.natAdd (s + 1) k)).val ∧
                        (Fin.natAdd i.val (Fin.natAdd (s + 1) k)).val - i.val < s + 1) := by
                      intro ⟨_, hLt⟩
                      change i.val + (s + 1 + k.val) - i.val < s + 1 at hLt
                      rw [Nat.add_sub_cancel_left] at hLt
                      exact Nat.not_lt_of_le (Nat.le_add_right (s + 1) k.val) hLt
                    exact dite_eq_right hNot
              _ = 0 := sumFin_zero
          rw [hLeft0, hRight0, zero_add, add_zero]
          apply sumFin_congr; intro j
          dsimp only [g]
          have hCond : i.val ≤ (Fin.natAdd i.val (Fin.castAdd (r - i.val) j)).val ∧
              (Fin.natAdd i.val (Fin.castAdd (r - i.val) j)).val - i.val < s + 1 := by
            change i.val ≤ i.val + j.val ∧ i.val + j.val - i.val < s + 1
            rw [Nat.add_sub_cancel_left]
            exact ⟨Nat.le_add_right _ _, j.isLt⟩
          rw [dite_eq_left hCond]
          have hJ : (⟨(Fin.natAdd i.val (Fin.castAdd (r - i.val) j)).val - i.val, hCond.2⟩ : Fin (s + 1)) = j :=
            Fin.ext (Nat.add_sub_cancel_left i.val j.val)
          have hExp : (Fin.natAdd i.val (Fin.castAdd (r - i.val) j)).val = i.val + j.val := rfl
          rw [hJ, hExp, pow_add]; ring1
    _ = _ := sumFin_mul_right _ _

private theorem int_eq_of_mul_eq_mul_left {c a b : Int} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have hDiff : c * (a - b) = 0 := by rw [mul_sub, h, sub_self]
  have hAbs : c.natAbs * (a - b).natAbs = 0 := by
    have h0 := congrArg Int.natAbs hDiff
    rw [int_natAbs_mul] at h0
    exact h0
  have hcPos : 0 < c.natAbs := by
    cases h0 : c.natAbs with
    | zero =>
        exfalso; apply hc
        cases hc0 : c with
        | ofNat m => rw [hc0] at h0; exact congrArg Int.ofNat h0
        | negSucc _ => rw [hc0] at h0; exact Nat.noConfusion h0
    | succ _ => exact Nat.zero_lt_succ _
  have hab0 : (a - b).natAbs = 0 :=
    Nat.eq_of_mul_eq_mul_left hcPos (hAbs.trans (Nat.mul_zero c.natAbs).symm)
  have hSub0 : a - b = 0 := by
    cases hs : a - b with
    | ofNat m => rw [hs] at hab0; exact congrArg Int.ofNat hab0
    | negSucc _ => rw [hs] at hab0; exact Nat.noConfusion hab0
  calc a = (a - b) + b := by ring1
  _ = b := by rw [hSub0, zero_add]

private theorem fin_exists_ne_zero : ∀ {n : Nat} (f : Fin n → Int),
    (¬∀ i : Fin n, f i = 0) → ∃ i : Fin n, f i ≠ 0
  | 0, _, h => False.elim (h fun i => Fin.elim0 i)
  | _ + 1, f, h =>
      if h0 : f 0 = 0 then
        let ⟨j, hj⟩ := fin_exists_ne_zero (fun j => f j.succ) (fun hTail =>
          h fun i => Fin.cases h0 hTail i)
        ⟨j.succ, hj⟩
      else ⟨0, h0⟩

/-- Eisenstein irreducibility criterion over `ℚ`: a monic degree-`n` integer polynomial
`∑_{k=0}^n c_k X^k` (`c_n = 1`) whose lower coefficients `c_k` (`k < n`) are divisible by a
prime `p` and whose constant term `c_0` is not divisible by `p^2` is irreducible over `ℚ`. -/
theorem eisenstein_irred {p n : Nat} (hp : NumberTheory.Prime p) (hn : 1 ≤ n)
    (c : Fin (n + 1) → Int)
    (hTop : c ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hLow : ∀ k : Fin (n + 1), k.val < n → (p : Int) ∣ c k)
    (hConst : ¬ ((p : Int) * (p : Int) ∣ c ⟨0, Nat.zero_lt_succ n⟩)) :
    PolyIrreducible (polyOfAscCoeffs (fun k : Fin (n + 1) => (c k : Rational))) := by
  let f : DensePolynomial Rational := polyOfAscCoeffs (fun k : Fin (n + 1) => (c k : Rational))
  have hfDeg : f.natDegree = n := by
    have hHeadNz : (c ⟨n, Nat.lt_succ_self n⟩ : Rational) ≠ 0 := by
      rw [hTop]; exact one_ne_zero_of_charZero charZero_rational
    have hOfFn : f.coeffs =
        (c ⟨n, Nat.lt_succ_self n⟩ : Rational) ::
          List.ofFn (fun k : Fin n => (c ⟨n - 1 - k.val, by omega0⟩ : Rational)) := by
      change List.ofFn (fun i : Fin (n + 1) => (c ⟨n + 1 - 1 - i.val, by omega0⟩ : Rational)) = _
      rw [OfFn.Basic.ofFn_succ]
      congr 1
      apply OfFn.Basic.ofFn_congr; intro k
      congr 1; apply congrArg c; apply Fin.ext; change n + 1 - 1 - (k.val + 1) = n - 1 - k.val; omega0
    have hDrop : f.coeffs.dropWhile (fun q => decide (q = 0)) = f.coeffs := by
      rw [hOfFn]
      change (match decide ((c ⟨n, Nat.lt_succ_self n⟩ : Rational) = 0) with
        | true => _ | false => (c ⟨n, Nat.lt_succ_self n⟩ : Rational) :: _) = _
      rw [decide_eq_false hHeadNz]
    have hNorm : f.normalize = f := congrArg DensePolynomial.mk hDrop
    have hLen : f.coeffs.length = n + 1 := by
      unfold f polyOfAscCoeffs; exact OfFn.Basic.length_ofFn
    have hNz : f.isZero = false := by
      unfold DensePolynomial.isZero; rw [hNorm, hOfFn]; rfl
    have hDC : f.degreeCount = n + 1 := by
      unfold DensePolynomial.degreeCount; rw [hNorm]; exact hLen
    have hEq := DensePolynomial.natDegree_add_one_eq_degreeCount hNz
    rw [hDC] at hEq; omega0
  intro a b haNz hbNz hFac
  have hSumDeg : a.natDegree + b.natDegree = n := by
    have hNormEq := charZero_normalize_eq_of_eval_eq charZero_rational (fun x =>
      (hFac x).trans (DensePolynomial.eval_mul a b x).symm)
    rw [← hfDeg, ← DensePolynomial.natDegree_normalize f, hNormEq,
      DensePolynomial.natDegree_normalize]
    exact (charZero_natDegree_mul haNz hbNz).symm
  by_cases ha0 : a.natDegree = 0
  · exact Or.inl ha0
  · by_cases hb0 : b.natDegree = 0
    · exact Or.inr hb0
    · exfalso
      let r := a.natDegree
      let s := b.natDegree
      have hrPos : 1 ≤ r := Nat.pos_of_ne_zero ha0
      have hsPos : 1 ≤ s := Nat.pos_of_ne_zero hb0
      let ca := Denominator.clear a.normalize.coeffs
      let cb := Denominator.clear b.normalize.coeffs
      have hCaLen : ca.coefficients.length = r + 1 := by
        rw [Denominator.clear_length]
        exact (DensePolynomial.natDegree_add_one_eq_degreeCount haNz).symm
      have hCbLen : cb.coefficients.length = s + 1 := by
        rw [Denominator.clear_length]
        exact (DensePolynomial.natDegree_add_one_eq_degreeCount hbNz).symm
      let arrA : Fin (r + 1) → Int := fun i =>
        ca.coefficients.get ⟨r - i.val, by rw [hCaLen]; omega0⟩
      let arrB : Fin (s + 1) → Int := fun j =>
        cb.coefficients.get ⟨s - j.val, by rw [hCbLen]; omega0⟩
      have hEvalIntArr : ∀ {m : Nat} (ls : List Int) (hLen : ls.length = m + 1) (x : Rational),
          Integer.Homogeneous.evalIntegers x ls =
            sumFin (fun i : Fin (m + 1) =>
              (ls.get ⟨m - i.val, by rw [hLen]; omega0⟩ : Rational) * x ^ i.val) := by
        intro m
        induction m with
        | zero =>
            intro ls hLen x
            cases ls with
            | nil => exact Nat.noConfusion hLen
            | cons c0 rest =>
                cases rest with
                | cons _ _ => exact Nat.noConfusion (Nat.succ.inj hLen)
                | nil =>
                    rw [Integer.Homogeneous.evalIntegers_cons,
                      Integer.Homogeneous.evalIntegers_nil, add_zero, sumFin_succ]
                    change (c0 : Rational) * x ^ 0 = (c0 : Rational) * x ^ 0 + 0
                    exact (add_zero _).symm
        | succ m ih =>
            intro ls hLen x
            cases ls with
            | nil => exact Nat.noConfusion hLen
            | cons c0 rest =>
                have hRestLen : rest.length = m + 1 := Nat.succ.inj hLen
                rw [Integer.Homogeneous.evalIntegers_cons, hRestLen, ih rest hRestLen x]
                conv_rhs =>
                  rw [sumFin_split (left := m + 1) (right := 1)]
                  rhs
                  rw [sumFin_succ]
                have hZ : sumFin (fun i : Fin 0 =>
                    ((c0 :: rest).get ⟨m + 1 - (Fin.natAdd (m + 1) i.succ).val, Fin.elim0 i⟩ : Rational) *
                      x ^ (Fin.natAdd (m + 1) i.succ).val) = 0 := rfl
                rw [hZ, add_zero]
                conv_rhs => rw [add_comm]
                congr 1
                · have hIdx : (⟨m + 1 - (Fin.natAdd (m + 1) (0 : Fin 1)).val,
                      by rw [hLen]; change m + 1 - (m + 1 + 0) < m + 2; omega0⟩ : Fin (c0 :: rest).length) =
                      ⟨0, Nat.zero_lt_succ _⟩ :=
                    Fin.ext (by change m + 1 - (m + 1 + 0) = 0; omega0)
                  have hExp : (Fin.natAdd (m + 1) (0 : Fin 1)).val = m + 1 := Nat.add_zero _
                  rw [hIdx, hExp]; rfl
                · apply sumFin_congr; intro i
                  have hIdx : (⟨m + 1 - (Fin.castAdd 1 i).val,
                      by rw [hLen]; have := i.isLt; change m + 1 - i.val < m + 2; omega0⟩ : Fin (c0 :: rest).length) =
                      (⟨m - i.val, by rw [hRestLen]; have := i.isLt; omega0⟩ : Fin rest.length).succ :=
                    Fin.ext (by have := i.isLt; change m + 1 - i.val = (m - i.val) + 1; omega0)
                  rw [hIdx]; rfl
      have hArrANz : ∃ i : Fin (r + 1), arrA i ≠ 0 := by
        apply fin_exists_ne_zero; intro hAll0
        have hA0 : ∀ x : Rational, a.eval x = 0 := fun x => by
          have h1 := Denominator.eval_clear x a.normalize.coeffs
          rw [hEvalIntArr ca.coefficients hCaLen x] at h1
          have hS0 : sumFin (fun i : Fin (r + 1) => (arrA i : Rational) * x ^ i.val) = 0 := by
            calc _ = sumFin (fun _ : Fin (r + 1) => (0 : Rational)) :=
                    sumFin_congr fun i => by rw [hAll0 i, Ring.IntCast.cast_zero, zero_mul]
              _ = 0 := sumFin_zero
          change _ = (ca.denominator : Rational) * a.normalize.eval x at h1
          rw [DensePolynomial.eval_normalize] at h1
          have hMul0 : (ca.denominator : Rational) * a.eval x = 0 := h1.symm.trans hS0
          have hDenNz : (ca.denominator : Rational) ≠ 0 :=
            charZero_rational ca.denominator ca.denominatorPositive
          calc a.eval x = (ca.denominator : Rational)⁻¹ * ((ca.denominator : Rational) * a.eval x) := by
                rw [← mul_assoc, mul_comm _ (ca.denominator : Rational),
                  ExplicitField.mul_inv_cancel _ hDenNz, one_mul]
          _ = 0 := by rw [hMul0, mul_zero]
        have hZ := charZero_isZero_of_eval_zero charZero_rational hA0
        rw [hZ] at haNz; exact Bool.noConfusion haNz
      have hArrBNz : ∃ j : Fin (s + 1), arrB j ≠ 0 := by
        apply fin_exists_ne_zero; intro hAll0
        have hB0 : ∀ x : Rational, b.eval x = 0 := fun x => by
          have h1 := Denominator.eval_clear x b.normalize.coeffs
          rw [hEvalIntArr cb.coefficients hCbLen x] at h1
          have hS0 : sumFin (fun j : Fin (s + 1) => (arrB j : Rational) * x ^ j.val) = 0 := by
            calc _ = sumFin (fun _ : Fin (s + 1) => (0 : Rational)) :=
                    sumFin_congr fun j => by rw [hAll0 j, Ring.IntCast.cast_zero, zero_mul]
              _ = 0 := sumFin_zero
          change _ = (cb.denominator : Rational) * b.normalize.eval x at h1
          rw [DensePolynomial.eval_normalize] at h1
          have hMul0 : (cb.denominator : Rational) * b.eval x = 0 := h1.symm.trans hS0
          have hDenNz : (cb.denominator : Rational) ≠ 0 :=
            charZero_rational cb.denominator cb.denominatorPositive
          calc b.eval x = (cb.denominator : Rational)⁻¹ * ((cb.denominator : Rational) * b.eval x) := by
                rw [← mul_assoc, mul_comm _ (cb.denominator : Rational),
                  ExplicitField.mul_inv_cancel _ hDenNz, one_mul]
          _ = 0 := by rw [hMul0, mul_zero]
        have hZ := charZero_isZero_of_eval_zero charZero_rational hB0
        rw [hZ] at hbNz; exact Bool.noConfusion hbNz
      let stA := stripPrimeIntArray hp arrA hArrANz
      let stB := stripPrimeIntArray hp arrB hArrBNz
      let ka := stA.val.1; let P := stA.val.2
      let kb := stB.val.1; let Q := stB.val.2
      let D := ca.denominator * cb.denominator
      have hDPos : 1 ≤ D := Nat.mul_pos ca.denominatorPositive cb.denominatorPositive
      let stD := stripPrime hp D hDPos
      let kD := stD.val.1; let m := stD.val.2
      have hDEq : D = p ^ kD * m := stD.property.1
      have hmNotDvd : ¬p ∣ m := stD.property.2.2
      have hRS : r + s + 1 = n + 1 := congrArg (· + 1) hSumDeg
      let cRS : Fin (r + s + 1) → Int := fun k => c ⟨k.val, hRS ▸ k.isLt⟩
      have hEvalEq : ∀ x : Rational,
          (sumFin fun k : Fin (r + s + 1) =>
            ((((D : Int) * cRS k -
              ((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val : Int) : Rational)) * x ^ k.val) = 0 := fun x => by
        have hLHS : (sumFin fun k : Fin (r + s + 1) =>
            (((D : Int) * cRS k : Int) : Rational) * x ^ k.val) =
            (D : Rational) * f.eval x := by
          dsimp only [f]
          rw [eval_polyOfAscCoeffs, ← sumFin_mul_left]
          have hCast : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → Rational),
              sumFin f1 = sumFin (fun k : Fin n2 => f1 ⟨k.val, h.symm ▸ k.isLt⟩) := by
            intro n1 n2 h f1; subst h; rfl
          rw [hCast (r + s + 1) (n + 1) hRS _]
          apply sumFin_congr; intro k
          dsimp only [cRS]; rw [intCast_mul_direct, Int.cast_natCast]; ring1
        have hRHS : (sumFin fun k : Fin (r + s + 1) =>
            ((((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val : Int) : Rational) * x ^ k.val) =
            (D : Rational) * f.eval x := by
          have h1 : (sumFin fun k : Fin (r + s + 1) =>
              ((((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val : Int) : Rational) * x ^ k.val) =
              ((p ^ (ka + kb) : Nat) : Rational) *
                (sumFin fun k : Fin (r + s + 1) => (cauchyInt P Q k.val : Rational) * x ^ k.val) := by
            rw [← sumFin_mul_left]
            apply sumFin_congr; intro k
            rw [intCast_mul_direct, Int.cast_natCast]; ring1
          rw [h1, cauchyInt_eval]
          have hPullA : sumFin (fun i : Fin (r + 1) => (arrA i : Rational) * x ^ i.val) =
              ((p ^ ka : Nat) : Rational) * sumFin (fun i : Fin (r + 1) => (P i : Rational) * x ^ i.val) := by
            rw [← sumFin_mul_left]
            apply sumFin_congr; intro i
            rw [stA.property.1 i, intCast_mul_direct, Int.cast_natCast]; ring1
          have hPullB : sumFin (fun j : Fin (s + 1) => (arrB j : Rational) * x ^ j.val) =
              ((p ^ kb : Nat) : Rational) * sumFin (fun j : Fin (s + 1) => (Q j : Rational) * x ^ j.val) := by
            rw [← sumFin_mul_left]
            apply sumFin_congr; intro j
            rw [stB.property.1 j, intCast_mul_direct, Int.cast_natCast]; ring1
          have hEA : sumFin (fun i : Fin (r + 1) => (arrA i : Rational) * x ^ i.val) =
              (ca.denominator : Rational) * a.eval x := by
            rw [← hEvalIntArr ca.coefficients hCaLen x,
              Denominator.eval_clear x a.normalize.coeffs]
            exact congrArg ((ca.denominator : Rational) * ·) (DensePolynomial.eval_normalize a x)
          have hEB : sumFin (fun j : Fin (s + 1) => (arrB j : Rational) * x ^ j.val) =
              (cb.denominator : Rational) * b.eval x := by
            rw [← hEvalIntArr cb.coefficients hCbLen x,
              Denominator.eval_clear x b.normalize.coeffs]
            exact congrArg ((cb.denominator : Rational) * ·) (DensePolynomial.eval_normalize b x)
          calc
            ((p ^ (ka + kb) : Nat) : Rational) *
                ((sumFin fun i : Fin (r + 1) => (P i : Rational) * x ^ i.val) *
                 (sumFin fun j : Fin (s + 1) => (Q j : Rational) * x ^ j.val))
                = (((p ^ ka : Nat) : Rational) * sumFin (fun i : Fin (r + 1) => (P i : Rational) * x ^ i.val)) *
                  (((p ^ kb : Nat) : Rational) * sumFin (fun j : Fin (s + 1) => (Q j : Rational) * x ^ j.val)) := by
                  rw [pow_add, natCast_mul_direct]; ring1
            _ = ((ca.denominator : Rational) * a.eval x) * ((cb.denominator : Rational) * b.eval x) := by
                  rw [← hPullA, ← hPullB, hEA, hEB]
            _ = (D : Rational) * f.eval x := by
                  rw [hFac x]; dsimp only [D]; rw [natCast_mul_direct]; ring1
        have hSub : (sumFin fun k : Fin (r + s + 1) =>
            ((((D : Int) * cRS k -
              ((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val : Int) : Rational)) * x ^ k.val) =
            (sumFin fun k : Fin (r + s + 1) =>
              (((D : Int) * cRS k : Int) : Rational) * x ^ k.val) -
            (sumFin fun k : Fin (r + s + 1) =>
              ((((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val : Int) : Rational) * x ^ k.val) := by
          rw [← sumFin_sub]
          apply sumFin_congr; intro k
          rw [Ring.IntCast.sub]; ring1
        rw [hSub, hLHS, hRHS, sub_self]
      have hCoeffEq : ∀ k : Fin (r + s + 1),
          (D : Int) * cRS k = ((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val := by
        let diffC : Fin (r + s + 1) → Rational := fun k =>
          (((D : Int) * cRS k -
            ((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val : Int) : Rational)
        have hDiffPolyZ : (polyOfAscCoeffs diffC).isZero = true := by
          apply charZero_isZero_of_eval_zero charZero_rational; intro x
          rw [eval_polyOfAscCoeffs]; exact hEvalEq x
        have hAllZero : ∀ {len : Nat} (cs : Fin len → Rational),
            (polyOfAscCoeffs cs).isZero = true → ∀ j : Fin len, cs j = 0 := by
          intro len
          induction len with
          | zero => intro _ _ j; exact Fin.elim0 j
          | succ len ih =>
              intro cs hZ j
              have hOfFn : (polyOfAscCoeffs cs).coeffs =
                  cs ⟨len, Nat.lt_succ_self len⟩ ::
                    (polyOfAscCoeffs (fun k : Fin len => cs k.castSucc)).coeffs := by
                change List.ofFn (fun i : Fin (len + 1) => cs ⟨len + 1 - 1 - i.val, by omega0⟩) =
                  cs ⟨len, Nat.lt_succ_self len⟩ ::
                    List.ofFn (fun k : Fin len => cs (⟨len - 1 - k.val, by omega0⟩ : Fin len).castSucc)
                rw [OfFn.Basic.ofFn_succ]; congr 1
                apply OfFn.Basic.ofFn_congr; intro k
                apply congrArg cs; apply Fin.ext; change len + 1 - 1 - (k.val + 1) = len - 1 - k.val; omega0
              have hHead0 : cs ⟨len, Nat.lt_succ_self len⟩ = 0 := by
                by_cases hc0 : cs ⟨len, Nat.lt_succ_self len⟩ = 0
                · exact hc0
                · exfalso
                  have hDrop : ((polyOfAscCoeffs cs).coeffs).dropWhile (fun q => decide (q = 0)) =
                      (polyOfAscCoeffs cs).coeffs := by
                    rw [hOfFn]
                    change (match decide (cs ⟨len, Nat.lt_succ_self len⟩ = 0) with
                      | true => _ | false => cs ⟨len, Nat.lt_succ_self len⟩ :: _) = _
                    rw [decide_eq_false hc0]
                  have hC0 : (polyOfAscCoeffs cs).normalize.coeffs = [] :=
                    congrArg DensePolynomial.coeffs (DensePolynomial.normalize_eq_zero_of_isZero hZ)
                  change ((polyOfAscCoeffs cs).coeffs).dropWhile (fun q => decide (q = 0)) = [] at hC0
                  rw [hDrop, hOfFn] at hC0; cases hC0
              have hTailZ : (polyOfAscCoeffs (fun k : Fin len => cs k.castSucc)).isZero = true := by
                apply charZero_isZero_of_eval_zero charZero_rational; intro x
                have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ x
                unfold DensePolynomial.eval at h0
                rw [hOfFn, DensePolynomial.evalCoeffs_cons_expansion, hHead0, zero_mul, zero_add] at h0
                exact h0
              by_cases hj : j.val = len
              · rw [show j = ⟨len, Nat.lt_succ_self len⟩ from Fin.ext hj]; exact hHead0
              · have hjLt : j.val < len := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj
                rw [show j = (⟨j.val, hjLt⟩ : Fin len).castSucc from Fin.ext rfl]
                exact ih _ hTailZ ⟨j.val, hjLt⟩
        intro k
        have h0 : (((D : Int) * cRS k -
            ((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val : Int) : Rational) = 0 := hAllZero diffC hDiffPolyZ k
        have h0Int : ((D : Int) * cRS k) -
            ((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val = 0 :=
          Order.intCast_injective_direct (h0.trans Ring.IntCast.cast_zero.symm)
        calc (D : Int) * cRS k
            = (((D : Int) * cRS k) -
                ((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val) +
              ((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val := by ring1
        _ = ((p ^ (ka + kb) : Nat) : Int) * cauchyInt P Q k.val := by rw [h0Int, zero_add]
      obtain ⟨kP, hkPNot, hkPMin⟩ := exists_min_not_dvd P stA.property.2
      obtain ⟨kQ, hkQNot, hkQMin⟩ := exists_min_not_dvd Q stB.property.2
      have hNotDvdMin := cauchyInt_not_dvd_at_min hp P Q kP hkPNot hkPMin kQ hkQNot hkQMin
      have hPowPos : ∀ t : Nat, 0 < p ^ t := by
        intro t
        induction t with
        | zero => exact Nat.zero_lt_one
        | succ t ih => rw [pow_succ]; exact Nat.mul_pos ih hp.pos
      have hPowNe0 : ∀ t : Nat, ((p ^ t : Nat) : Int) ≠ 0 := fun t h => by
        have hPos := hPowPos t
        have h0 : p ^ t = 0 := Int.ofNat.inj h
        rw [h0] at hPos; exact Nat.not_lt_zero _ hPos
      have hkEq : kD = ka + kb := by
        by_cases hLt : kD < ka + kb
        · exfalso
          have hTopEq := hCoeffEq ⟨r + s, Nat.lt_succ_self (r + s)⟩
          have hCTop : cRS ⟨r + s, Nat.lt_succ_self (r + s)⟩ = 1 := by
            dsimp only [cRS]
            have hIdx : (⟨r + s, hRS ▸ Nat.lt_succ_self (r + s)⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
              Fin.ext hSumDeg
            rw [hIdx]; exact hTop
          rw [hCTop, mul_one, hDEq, Int.natCast_mul] at hTopEq
          have hSplit : ka + kb = kD + 1 + (ka + kb - (kD + 1)) := (Nat.add_sub_of_le hLt).symm
          have hPowSplit : ((p ^ (ka + kb) : Nat) : Int) =
              ((p ^ kD : Nat) : Int) * ((p : Int) * ((p ^ (ka + kb - (kD + 1)) : Nat) : Int)) := by
            conv_lhs => rw [hSplit, pow_add, pow_succ]
            rw [Int.natCast_mul, Int.natCast_mul]; ring1
          rw [hPowSplit, mul_assoc, mul_assoc] at hTopEq
          have hCancel : (m : Int) = (p : Int) * (((p ^ (ka + kb - (kD + 1)) : Nat) : Int) * cauchyInt P Q (r + s)) :=
            int_eq_of_mul_eq_mul_left (hPowNe0 kD) hTopEq
          have hDvdM : p ∣ m := by
            have h := (int_prime_dvd_iff_natAbs (m : Int)).1 ⟨_, hCancel⟩
            rw [Int.natAbs_natCast] at h; exact h
          exact hmNotDvd hDvdM
        · by_cases hGt : ka + kb < kD
          · exfalso
            have hKLe : kP.val + kQ.val < r + s + 1 :=
              Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_of_lt_succ kP.isLt) (Nat.le_of_lt_succ kQ.isLt))
            have hAt := hCoeffEq ⟨kP.val + kQ.val, hKLe⟩
            have hSplit : kD = (ka + kb) + 1 + (kD - (ka + kb + 1)) := (Nat.add_sub_of_le hGt).symm
            have hPowSplit : (D : Int) =
                ((p ^ (ka + kb) : Nat) : Int) *
                  ((p : Int) * (((p ^ (kD - (ka + kb + 1)) : Nat) : Int) * (m : Int))) := by
              rw [hDEq]
              conv_lhs => rw [hSplit, pow_add, pow_succ]
              rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; ring1
            rw [hPowSplit, mul_assoc] at hAt
            have hCancel := int_eq_of_mul_eq_mul_left (hPowNe0 (ka + kb)) hAt
            exact hNotDvdMin ⟨(((p ^ (kD - (ka + kb + 1)) : Nat) : Int) * (m : Int)) *
              cRS ⟨kP.val + kQ.val, hKLe⟩, by rw [← hCancel]; ring1⟩
          · exact Nat.le_antisymm (Nat.le_of_not_gt hGt) (Nat.le_of_not_gt hLt)
      have hCancelAll : ∀ k : Fin (r + s + 1),
          (m : Int) * cRS k = cauchyInt P Q k.val := fun k => by
        have h := hCoeffEq k
        rw [hDEq, hkEq, Int.natCast_mul, mul_assoc] at h
        exact int_eq_of_mul_eq_mul_left (hPowNe0 (ka + kb)) h
      have hSumGe : r + s ≤ kP.val + kQ.val := by
        by_cases hLt : kP.val + kQ.val < r + s
        · exfalso
          have hAt := hCancelAll ⟨kP.val + kQ.val, Nat.lt_trans hLt (Nat.lt_succ_self _)⟩
          have hDvdC : (p : Int) ∣ cRS ⟨kP.val + kQ.val, Nat.lt_trans hLt (Nat.lt_succ_self _)⟩ :=
            hLow _ (hSumDeg ▸ hLt)
          obtain ⟨qc, hqc⟩ := hDvdC
          have hDvdInt : (p : Int) ∣ cauchyInt P Q (kP.val + kQ.val) := by
            refine ⟨(m : Int) * qc, ?_⟩
            rw [← hAt, hqc]; ring1
          exact hNotDvdMin hDvdInt
        · exact Nat.le_of_not_gt hLt
      have hkPPos : 0 < kP.val := by
        have hkQLe : kQ.val ≤ s := Nat.le_of_lt_succ kQ.isLt
        cases h0 : kP.val with
        | zero =>
            exfalso
            rw [h0, Nat.zero_add] at hSumGe
            have h1 : 1 + s ≤ s := Nat.le_trans (Nat.add_le_add_right hrPos s) (Nat.le_trans hSumGe hkQLe)
            exact Nat.not_lt_of_le h1 (Nat.lt_add_of_pos_left Nat.zero_lt_one)
        | succ _ => exact Nat.zero_lt_succ _
      have hkQPos : 0 < kQ.val := by
        have hkPLe : kP.val ≤ r := Nat.le_of_lt_succ kP.isLt
        cases h0 : kQ.val with
        | zero =>
            exfalso
            rw [h0, Nat.add_zero] at hSumGe
            have h1 : r + 1 ≤ r := Nat.le_trans (Nat.add_le_add_left hsPos r) (Nat.le_trans hSumGe hkPLe)
            exact Nat.not_lt_of_le h1 (Nat.lt_succ_self r)
        | succ _ => exact Nat.zero_lt_succ _
      have hDvdP0 : (p : Int) ∣ P 0 := hkPMin 0 hkPPos
      have hDvdQ0 : (p : Int) ∣ Q 0 := hkQMin 0 hkQPos
      have hAt0 := hCancelAll ⟨0, Nat.zero_lt_succ _⟩
      have hC0 : cauchyInt P Q 0 = P 0 * Q 0 := by
        unfold cauchyInt
        rw [sumFin_succ]
        have hCond0 : (0 : Fin (r + 1)).val ≤ 0 ∧ 0 - (0 : Fin (r + 1)).val < s + 1 :=
          ⟨Nat.le_refl 0, Nat.zero_lt_succ s⟩
        rw [dite_eq_left hCond0]
        have hTail0 : sumFin (fun i : Fin r =>
            if h : i.succ.val ≤ 0 ∧ 0 - i.succ.val < s + 1 then P i.succ * Q ⟨0 - i.succ.val, h.2⟩ else 0) = 0 := by
          calc _ = sumFin (fun _ : Fin r => (0 : Int)) := by
                  apply sumFin_congr; intro i
                  exact dite_eq_right (fun ⟨hLe, _⟩ => Nat.not_lt_zero i.val hLe)
            _ = 0 := sumFin_zero
        rw [hTail0, add_zero]; rfl
      rw [hC0] at hAt0
      obtain ⟨qP, hqP⟩ := hDvdP0
      obtain ⟨qQ, hqQ⟩ := hDvdQ0
      rw [hqP, hqQ] at hAt0
      have hPNotDvdM : ¬ ((p : Int) ∣ (m : Int)) := fun h => by
        have hNat := (int_prime_dvd_iff_natAbs (m : Int)).1 h
        rw [Int.natAbs_natCast] at hNat; exact hmNotDvd hNat
      have hDvd1 : (p : Int) ∣ (m : Int) * cRS ⟨0, Nat.zero_lt_succ _⟩ :=
        ⟨(p : Int) * (qP * qQ), by rw [hAt0]; ring1⟩
      have hIntDvdDec : ∀ z : Int, ((p : Int) ∣ z) ∨ ¬ ((p : Int) ∣ z) := fun z =>
        if hMod : z.natAbs % p = 0 then
          Or.inl ((int_prime_dvd_iff_natAbs z).2 (Divisibility.of_mod_eq_zero hMod))
        else
          Or.inr fun hD => by
            obtain ⟨q, hq⟩ := (int_prime_dvd_iff_natAbs z).1 hD
            rw [hq, Nat.mul_mod_right] at hMod; exact hMod rfl
      have hC0Dvd1 : (p : Int) ∣ cRS ⟨0, Nat.zero_lt_succ _⟩ :=
        match hIntDvdDec (cRS ⟨0, Nat.zero_lt_succ _⟩) with
        | Or.inl hD => hD
        | Or.inr hNotD => False.elim (int_prime_dvd_mul hp hPNotDvdM hNotD hDvd1)
      obtain ⟨u0, hu0⟩ := hC0Dvd1
      rw [hu0] at hAt0
      have hPNe0 : (p : Int) ≠ 0 := fun h => Nat.not_lt_zero _ (Int.ofNat.inj h ▸ hp.pos)
      have hCancel1 : (m : Int) * u0 = (p : Int) * (qP * qQ) :=
        int_eq_of_mul_eq_mul_left hPNe0 (by calc
          (p : Int) * ((m : Int) * u0) = (m : Int) * ((p : Int) * u0) := by ring1
          _ = (p : Int) * qP * ((p : Int) * qQ) := hAt0
          _ = (p : Int) * ((p : Int) * (qP * qQ)) := by ring1)
      have hU0Dvd : (p : Int) ∣ u0 :=
        match hIntDvdDec u0 with
        | Or.inl hD => hD
        | Or.inr hNotD => False.elim (int_prime_dvd_mul hp hPNotDvdM hNotD ⟨qP * qQ, hCancel1⟩)
      obtain ⟨v0, hv0⟩ := hU0Dvd
      have hC0Eq : cRS ⟨0, Nat.zero_lt_succ _⟩ = c ⟨0, Nat.zero_lt_succ n⟩ := rfl
      exact hConst ⟨v0, by rw [← hC0Eq, hu0, hv0]; ring1⟩

/-- Every prime cyclotomic polynomial `Φ_p = 1 + X + ... + X^{p-1}` is irreducible over `ℚ`
(Eisenstein criterion after the `X ↦ X + 1` shift, via Gauss's lemma on integer arrays). -/
theorem polySumOnes_irred {p : Nat} (hp : NumberTheory.Prime p) :
    PolyIrreducible (polySumOnes p) := by
  intro a b haNz hbNz hFac
  let a' := Substitution.Affine.subst a 1 1
  let b' := Substitution.Affine.subst b 1 1
  have h1Nz : (1 : Rational) ≠ 0 := one_ne_zero_of_charZero charZero_rational
  have ha'Nz : a'.isZero = false := by
    rw [Substitution.Affine.subst_isZero a 1 1 h1Nz]; exact haNz
  have hb'Nz : b'.isZero = false := by
    rw [Substitution.Affine.subst_isZero b 1 1 h1Nz]; exact hbNz
  have ha'Deg : a'.natDegree = a.natDegree := by
    have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount ha'Nz
    have h2 := DensePolynomial.natDegree_add_one_eq_degreeCount haNz
    rw [Substitution.Affine.subst_degreeCount a 1 1 h1Nz] at h1
    omega0
  have hb'Deg : b'.natDegree = b.natDegree := by
    have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hb'Nz
    have h2 := DensePolynomial.natDegree_add_one_eq_degreeCount hbNz
    rw [Substitution.Affine.subst_degreeCount b 1 1 h1Nz] at h1
    omega0
  have hp2 : 2 ≤ p := hp.two_le
  have hDegPos : 1 ≤ p - 1 := by omega0
  have hEisEq : ∀ x : Rational,
      (polyOfAscCoeffs (fun k : Fin ((p - 1) + 1) =>
        ((natChoose p (k.val + 1) : Int) : Rational))).eval x = (eisensteinPoly p).eval x := fun x => by
    unfold eisensteinPoly
    rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs]
    have hEqP : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
    have hCast : ∀ (n1 n2 : Nat) (h : n1 = n2) (g : Fin n1 → Rational),
        sumFin g = sumFin (fun k : Fin n2 => g ⟨k.val, h.symm ▸ k.isLt⟩) := by
      intro n1 n2 h g; subst h; rfl
    rw [hCast ((p - 1) + 1) p hEqP _]
    apply sumFin_congr; intro k; rw [Int.cast_natCast]
  have hIrredEis := eisenstein_irred hp hDegPos
    (fun k : Fin ((p - 1) + 1) => (natChoose p (k.val + 1) : Int))
    (by
      have hIdx : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
      change (natChoose p ((p - 1) + 1) : Int) = 1
      rw [hIdx, natChoose_self]; rfl)
    (fun k hk => by
      have hLt : k.val + 1 < p := by omega0
      obtain ⟨q, hq⟩ := prime_dvd_natChoose hp (Nat.succ_pos k.val) hLt
      exact ⟨(q : Int), by rw [hq, Int.natCast_mul]⟩)
    (by
      intro ⟨q, hq⟩
      change (natChoose p 1 : Int) = (p : Int) * (p : Int) * q at hq
      rw [natChoose_one] at hq
      have hPNe0 : (p : Int) ≠ 0 := fun h => Nat.not_lt_zero _ (Int.ofNat.inj h ▸ hp.pos)
      have h1 : (1 : Int) = (p : Int) * q :=
        int_eq_of_mul_eq_mul_left hPNe0 (by calc
          (p : Int) * 1 = (p : Int) := mul_one _
          _ = (p : Int) * (p : Int) * q := hq
          _ = (p : Int) * ((p : Int) * q) := by ring1)
      have hDvd1 : p ∣ 1 := (int_prime_dvd_iff_natAbs (1 : Int)).1 ⟨q, h1⟩
      obtain ⟨k, hk⟩ := hDvd1
      cases k with
      | zero => rw [Nat.mul_zero] at hk; exact Nat.noConfusion hk
      | succ k' =>
          have : 1 = p * k' + p := by rw [hk, Nat.mul_succ]
          omega0)
  have hFac' : ∀ x : Rational,
      (polyOfAscCoeffs (fun k : Fin ((p - 1) + 1) =>
        ((natChoose p (k.val + 1) : Int) : Rational))).eval x = a'.eval x * b'.eval x := fun x => by
    rw [hEisEq x, ← subst_polySumOnes_eq_eisenstein p x,
      Substitution.Affine.subst_eval, Substitution.Affine.subst_eval, Substitution.Affine.subst_eval]
    exact hFac (1 + 1 * x)
  rcases hIrredEis a' b' ha'Nz hb'Nz hFac' with ha'0 | hb'0
  · exact Or.inl (ha'Deg.symm.trans ha'0)
  · exact Or.inr (hb'Deg.symm.trans hb'0)

end CyclotomicIrred

/-! ### Section 5: Constructive rational cyclotomic radical towers -/

section CyclotomicTower

/-- Every abelian finite group has trivial first derived action (`derivedAt G.regularAction 1`). -/
theorem FinGroup.abelian_derivedAt_one_trivial (G : FinGroup)
    (hComm : ∀ a b : Fin G.order, G.mul a b = G.mul b a) :
    Action.Trivial (derivedAt G.regularAction 1) := by
  intro b hb
  induction hb with
  | identity => intro x; rfl
  | @commutator left right hL hR =>
      obtain ⟨g, hg⟩ := hL
      obtain ⟨h, hh⟩ := hR
      intro x
      change right.reverse.forward (left.reverse.forward (right.forward (left.forward x))) = x
      have hFwdG : ∀ y, left.forward y = G.mul g y := fun y => hg y
      have hFwdH : ∀ y, right.forward y = G.mul h y := fun y => hh y
      have hInj : ∀ (e : Bijection G.order G.order) {a c}, e.forward a = e.forward c → a = c :=
        fun e {_ _} hEq => by
          have h1 := congrArg e.backward hEq
          rw [e.backward_forward, e.backward_forward] at h1; exact h1
      have hRevG : ∀ y, left.reverse.forward y = G.mul (G.inv g) y := fun y => by
        apply hInj left
        change left.forward (left.backward y) = left.forward (G.mul (G.inv g) y)
        rw [left.forward_backward, hFwdG, ← G.mul_assoc, G.mul_inv, G.id_mul]
      have hRevH : ∀ y, right.reverse.forward y = G.mul (G.inv h) y := fun y => by
        apply hInj right
        change right.forward (right.backward y) = right.forward (G.mul (G.inv h) y)
        rw [right.forward_backward, hFwdH, ← G.mul_assoc, G.mul_inv, G.id_mul]
      rw [hRevH, hRevG, hFwdH, hFwdG]
      calc G.mul (G.inv h) (G.mul (G.inv g) (G.mul h (G.mul g x)))
          = G.mul (G.inv h) (G.mul (G.inv g) (G.mul g (G.mul h x))) := by
            rw [← G.mul_assoc h g x, hComm h g, G.mul_assoc g h x]
      _ = G.mul (G.inv h) (G.mul h x) := by rw [← G.mul_assoc (G.inv g) g, G.inv_mul, G.id_mul]
      _ = x := by rw [← G.mul_assoc, G.inv_mul, G.id_mul]
  | @reverse value _ ih =>
      intro x
      change value.backward x = x
      have h1 := congrArg value.backward (ih x)
      rw [value.backward_forward] at h1
      exact h1.symm
  | @comp left right _ _ ihL ihR =>
      intro x
      change right.forward (left.forward x) = x
      rw [ihL x, ihR x]
  | @same left right _ hSame ih =>
      intro x
      rw [← hSame x, ih x]

/-- The explicit prime cyclotomic field `ℚ[X]/(Φ_p)` as a `FinFieldExt Rational (polySumOnes p).natDegree`. -/
def cyclotomicField (p : Nat) (hp : NumberTheory.Prime p) :
    FinFieldExt Rational (polySumOnes p).natDegree :=
  monogenicFieldExt charZero_rational (polySumOnes p) (polySumOnes_isZero_false hp.pos)
    (by rw [polySumOnes_natDegree hp.pos]; have := hp.two_le; omega0) (polySumOnes_irred hp)

/-- Canonical primitive `p`-th root of unity `ζ_p = X mod Φ_p` inside `cyclotomicField p hp`. -/
def cyclotomicGen (p : Nat) (hp : NumberTheory.Prime p) :
    AlgElem (cyclotomicField p hp).toFinAlgebra :=
  monogenicGen charZero_rational (polySumOnes p) (polySumOnes_isZero_false hp.pos)
    (by rw [polySumOnes_natDegree hp.pos]; have := hp.two_le; omega0) (polySumOnes_irred hp)

theorem sumFin_cyclotomicGen (p : Nat) (hp : NumberTheory.Prime p) :
    sumFin (fun j : Fin p => (cyclotomicGen p hp) ^ j.val) = 0 := by
  rw [← evalPolyAlg_polySumOnes]
  exact evalPolyAlg_monogenicGen charZero_rational (polySumOnes p) (polySumOnes_isZero_false hp.pos)
    (by rw [polySumOnes_natDegree hp.pos]; have := hp.two_le; omega0) (polySumOnes_irred hp)

theorem cyclotomicGen_pow_p (p : Nat) (hp : NumberTheory.Prime p) :
    (cyclotomicGen p hp) ^ p = 1 :=
  pow_eq_one_of_cyclotomic_sum hp.pos (sumFin_cyclotomicGen p hp)

private theorem cyclotomicGen_pow_mod (p : Nat) (hp : NumberTheory.Prime p) (k : Nat) :
    (cyclotomicGen p hp) ^ k = (cyclotomicGen p hp) ^ (k % p) := by
  have hD := Division.mod_add_div k p
  conv_lhs => rw [← hD, pow_add, pow_mul, cyclotomicGen_pow_p p hp, one_pow, mul_one]

private theorem evalPolyAlg_cyclotomicGen_pow {p a : Nat} (hp : NumberTheory.Prime p)
    (ha1 : 1 ≤ a) (ha2 : a < p) :
    evalPolyAlg (polySumOnes p) ((cyclotomicGen p hp) ^ a) = 0 := by
  rw [evalPolyAlg_polySumOnes]
  let invA := (primeModInv hp a ha1 ha2).val.val
  have hInv : (a * invA) % p = 1 := (primeModInv hp a ha1 ha2).property
  let bij : Bijection p p :=
    { forward := fun j => ⟨(a * j.val) % p, Nat.mod_lt _ hp.pos⟩
      backward := fun j => ⟨(invA * j.val) % p, Nat.mod_lt _ hp.pos⟩
      backward_forward := fun j => by
        apply Fin.ext
        change (invA * ((a * j.val) % p)) % p = j.val
        rw [mod_mul_right, ← Nat.mul_assoc, Nat.mul_comm invA a, ← mod_mul_left, hInv,
          Nat.one_mul, Remainder.mod_eq_of_lt j.isLt]
      forward_backward := fun j => by
        apply Fin.ext
        change (a * ((invA * j.val) % p)) % p = j.val
        rw [mod_mul_right, ← Nat.mul_assoc, ← mod_mul_left, hInv,
          Nat.one_mul, Remainder.mod_eq_of_lt j.isLt] }
  calc
    sumFin (fun j : Fin p => ((cyclotomicGen p hp) ^ a) ^ j.val)
        = sumFin (fun j : Fin p => (cyclotomicGen p hp) ^ (bij.forward j).val) := by
          apply sumFin_congr; intro j
          rw [← pow_mul, cyclotomicGen_pow_mod p hp (a * j.val)]
    _ = sumFin (fun j : Fin p => (cyclotomicGen p hp) ^ j.val) :=
          sumFin_bijection bij (fun j : Fin p => (cyclotomicGen p hp) ^ j.val)
    _ = 0 := sumFin_cyclotomicGen p hp

/-- The explicit Galois group `Gal(ℚ(ζ_p)/ℚ) ≅ (ℤ/pℤ)^× ≅ C_{p-1}` of `cyclotomicField p hp`. -/
def cyclotomicAutoGroup (p : Nat) (hp : NumberTheory.Prime p) :
    AutoGroup (cyclotomicField p hp) := by
  let prim := primitiveRootModPrime hp
  let g := prim.val
  have hg1 : 1 ≤ g := prim.property.1
  have hg2 : g < p := prim.property.2.1
  have hgPow : (g ^ (p - 1)) % p = 1 := prim.property.2.2.1
  have hgMin : ∀ k : Nat, 1 ≤ k → k < p - 1 → (g ^ k) % p ≠ 1 := prim.property.2.2.2
  have hp1Pos : 0 < p - 1 := by have := hp.two_le; omega0
  have hGPowNz : ∀ k : Nat, 1 ≤ (g ^ k) % p := by
    intro k
    apply Nat.pos_of_ne_zero
    induction k with
    | zero => rw [pow_zero, Remainder.mod_eq_of_lt hp.one_lt]; exact Nat.succ_ne_zero 0
    | succ k ih =>
        intro h0
        have hDvd : p ∣ g ^ k * g := Divisibility.of_mod_eq_zero (by rw [← pow_succ]; exact h0)
        have hNotG : ¬p ∣ g := fun hD => Nat.not_lt_of_le (Divisibility.le_of_dvd hg1 hD) hg2
        exact ih (Divisibility.mod_eq_zero_of_dvd
          (Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hp hNotG (by rw [Nat.mul_comm]; exact hDvd)))
  have hGPowMod : ∀ k : Nat, (g ^ k) % p = (g ^ (k % (p - 1))) % p := fun k => by
    have hD := Division.mod_add_div k (p - 1)
    conv_lhs => rw [← hD, pow_add, pow_mul, ← mod_mul_right, ← mod_pow_base, hgPow, one_pow,
      Remainder.mod_eq_of_lt hp.one_lt, Nat.mul_one]
  let autK (k : Fin (p - 1)) : AlgHom (cyclotomicField p hp).toFinAlgebra (cyclotomicField p hp).toFinAlgebra :=
    monogenicHom charZero_rational (polySumOnes p) (polySumOnes_isZero_false hp.pos)
      (by rw [polySumOnes_natDegree hp.pos]; have := hp.two_le; omega0) (polySumOnes_irred hp)
      ((cyclotomicGen p hp) ^ ((g ^ k.val) % p))
      (evalPolyAlg_cyclotomicGen_pow hp (hGPowNz k.val) (Nat.mod_lt _ hp.pos))
  have hAutGen : ∀ k : Fin (p - 1), (autK k).toFun (cyclotomicGen p hp) =
      (cyclotomicGen p hp) ^ ((g ^ k.val) % p) := fun k =>
    monogenicHom_gen charZero_rational (polySumOnes p) (polySumOnes_isZero_false hp.pos)
      (by rw [polySumOnes_natDegree hp.pos]; have := hp.two_le; omega0) (polySumOnes_irred hp) _ _
  have hHomEq : ∀ (φ ψ : AlgHom (cyclotomicField p hp).toFinAlgebra (cyclotomicField p hp).toFinAlgebra),
      φ.toFun (cyclotomicGen p hp) = ψ.toFun (cyclotomicGen p hp) → ∀ x, φ.toFun x = ψ.toFun x := by
    intro φ ψ hEq x
    have hX : evalPolyAlg (polyOfVec x.val) (cyclotomicGen p hp) = x :=
      monogenic_eq_evalPolyAlg charZero_rational (polySumOnes p) (polySumOnes_isZero_false hp.pos)
        (by rw [polySumOnes_natDegree hp.pos]; have := hp.two_le; omega0) (polySumOnes_irred hp) x
    rw [← hX, evalPolyAlg_hom, evalPolyAlg_hom, hEq]
  let mulC (a b : Fin (p - 1)) : Fin (p - 1) := ⟨(a.val + b.val) % (p - 1), Nat.mod_lt _ hp1Pos⟩
  let idC : Fin (p - 1) := ⟨0, hp1Pos⟩
  let invC (a : Fin (p - 1)) : Fin (p - 1) := ⟨(p - 1 - a.val) % (p - 1), Nat.mod_lt _ hp1Pos⟩
  have hGenPowInj : ∀ {u v : Nat}, 1 ≤ u → u < p → 1 ≤ v → v < p →
      (cyclotomicGen p hp) ^ u = (cyclotomicGen p hp) ^ v → u = v := by
    intro u v hu1 hu2 hv1 hv2 hEq
    have hDegEq : (polySumOnes p).natDegree = p - 1 := polySumOnes_natDegree hp.pos
    have hCoordSmall : ∀ (a : Nat) (ha : a < p - 1),
        ((cyclotomicGen p hp) ^ a).val = unitVec ⟨a, by rw [hDegEq]; exact ha⟩ := fun a ha => by
      have hPow : (cyclotomicGen p hp) ^ a =
          monogenicProj charZero_rational (polySumOnes p) (polySumOnes_isZero_false hp.pos)
            (by rw [hDegEq]; exact hp1Pos) (polySumOnes_irred hp)
            (DensePolynomial.shift a (DensePolynomial.constant (1 : Rational))) := by
        unfold cyclotomicGen
        rw [← evalPolyAlg_monogenicGen_eq_proj, evalPolyAlg_shift, evalPolyAlg_constant,
          AlgElem.scalar_one, one_mul]
        rfl
      rw [hPow]
      have hShiftDeg : (DensePolynomial.shift a (DensePolynomial.constant (1 : Rational))).natDegree <
          (polySumOnes p).natDegree := by
        rw [hDegEq]
        have hS1 : (DensePolynomial.shift a (DensePolynomial.constant (1 : Rational))).degreeCount ≤ a + 1 := by
          have h1 := DensePolynomial.degreeCount_shift_le a (DensePolynomial.constant (1 : Rational))
          have h2 := DensePolynomial.degreeCount_constant_le_one (1 : Rational)
          omega0
        have hSNz : (DensePolynomial.shift a (DensePolynomial.constant (1 : Rational))).isZero = false :=
          DensePolynomial.isZero_false_of_eval_ne (x := 1) (by
            rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_pow, mul_one]
            exact one_ne_zero_of_charZero charZero_rational)
        have hSC := DensePolynomial.natDegree_add_one_eq_degreeCount hSNz
        omega0
      have hRem := (DensePolynomial.divMod_of_natDegree_lt hShiftDeg).2
      apply vector_ext; intro i
      unfold monogenicProj vecOfPoly
      rw [hRem, vectorOfFn_apply, unitVec_apply]
      have hNormS := DensePolynomial.normalize_shift a (DensePolynomial.constant (1 : Rational))
      have hCoeffs : (DensePolynomial.shift a (DensePolynomial.constant (1 : Rational))).normalize.coeffs =
          (1 : Rational) :: List.replicate a 0 := by
        rw [hNormS]
        unfold DensePolynomial.shift
        have hC1Nz : (DensePolynomial.constant (1 : Rational)).isZero = false :=
          DensePolynomial.isZero_false_of_eval_ne (x := 0) (by
            rw [DensePolynomial.eval_constant]
            exact one_ne_zero_of_charZero charZero_rational)
        rw [ite_eq_right (fun h => by rw [h] at hC1Nz; exact Bool.noConfusion hC1Nz)]
        have hNorm1 : (DensePolynomial.constant (1 : Rational)).normalize.coeffs = [1] := by
          change ([1] : List Rational).dropWhile (fun c => decide (c = 0)) = [1]
          change (match decide ((1 : Rational) = 0) with
            | true => ([] : List Rational).dropWhile (fun c => decide (c = 0))
            | false => [1]) = [1]
          rw [decide_eq_false (one_ne_zero_of_charZero charZero_rational)]
        rw [hNorm1]; rfl
      rw [hNormS]
      unfold coeffAsc
      have hGetRep : ∀ (n : Nat) (k : Fin n), (List.replicate n (0 : Rational)).get
          ⟨k.val, by rw [Replicate.length_replicate]; exact k.isLt⟩ = 0 := by
        intro n
        induction n with
        | zero => intro k; exact Fin.elim0 k
        | succ n ihn =>
            intro k
            cases k using Fin.cases with
            | zero => rfl
            | succ k' => exact ihn k'
      have hFromList : ∀ (ls : List Rational), ls = (1 : Rational) :: List.replicate a 0 →
          (if h : i.val < ls.length then ls.get ⟨ls.length - 1 - i.val, by omega0⟩ else 0) =
            if i = ⟨a, by rw [hDegEq]; exact ha⟩ then 1 else 0 := by
        intro ls hLs
        subst hLs
        have hLen : ((1 : Rational) :: List.replicate a 0).length = a + 1 := by
          change (List.replicate a (0 : Rational)).length + 1 = a + 1
          rw [Replicate.length_replicate]
        by_cases hi : i.val = a
        · have hiLt : i.val < ((1 : Rational) :: List.replicate a 0).length := by
            rw [hLen, hi]; exact Nat.lt_succ_self a
          rw [dite_eq_left hiLt, ite_eq_left (Fin.ext hi)]
          have hIdx0 : (⟨((1 : Rational) :: List.replicate a 0).length - 1 - i.val, by omega0⟩ :
              Fin ((1 : Rational) :: List.replicate a 0).length) = ⟨0, Nat.zero_lt_succ _⟩ :=
            Fin.ext (by change ((1 : Rational) :: List.replicate a 0).length - 1 - i.val = 0; rw [hLen, hi]; omega0)
          rw [hIdx0]; rfl
        · rw [ite_eq_right (fun h => hi (congrArg Fin.val h))]
          by_cases hiLt : i.val < ((1 : Rational) :: List.replicate a 0).length
          · rw [dite_eq_left hiLt]
            have hiLtA : i.val < a := by rw [hLen] at hiLt; omega0
            have hSubEq : ((1 : Rational) :: List.replicate a 0).length - 1 - i.val = (a - 1 - i.val) + 1 := by
              rw [hLen]; omega0
            have hIdxS : (⟨((1 : Rational) :: List.replicate a 0).length - 1 - i.val, by omega0⟩ :
                Fin ((1 : Rational) :: List.replicate a 0).length) =
                (⟨a - 1 - i.val, by rw [Replicate.length_replicate]; omega0⟩ :
                  Fin (List.replicate a (0 : Rational)).length).succ :=
              Fin.ext hSubEq
            rw [hIdxS]
            exact hGetRep a ⟨a - 1 - i.val, by omega0⟩
          · exact dite_eq_right hiLt
      exact hFromList _ hCoeffs
    have hCoordTop : ((cyclotomicGen p hp) ^ (p - 1)).val = vectorOfFn (fun _ => (-1 : Rational)) := by
      have hSum := sumFin_cyclotomicGen p hp
      have hpEq : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
      have hCast : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → AlgElem (cyclotomicField p hp).toFinAlgebra),
          sumFin f1 = sumFin (fun i : Fin n2 => f1 ⟨i.val, by omega0⟩) := by
        intro n1 n2 h f1; subst h; rfl
      rw [hCast p ((p - 1) + 1) hpEq.symm _, sumFin_split (left := p - 1) (right := 1), sumFin_succ] at hSum
      have hZ : sumFin (fun i : Fin 0 => (cyclotomicGen p hp) ^ (Fin.natAdd (p - 1) i.succ).val) = 0 := rfl
      rw [hZ, add_zero] at hSum
      have hLast : (Fin.natAdd (p - 1) (0 : Fin 1)).val = p - 1 := Nat.add_zero _
      rw [hLast] at hSum
      have hSumEq : (sumFin fun i : Fin (p - 1) => (cyclotomicGen p hp) ^ i.val) +
          (cyclotomicGen p hp) ^ (p - 1) = 0 := hSum
      have hNeg : (cyclotomicGen p hp) ^ (p - 1) =
          -(sumFin fun i : Fin (p - 1) => (cyclotomicGen p hp) ^ i.val) := by
        calc (cyclotomicGen p hp) ^ (p - 1)
            = ((sumFin fun i : Fin (p - 1) => (cyclotomicGen p hp) ^ i.val) + (cyclotomicGen p hp) ^ (p - 1)) -
                (sumFin fun i : Fin (p - 1) => (cyclotomicGen p hp) ^ i.val) := by ring1
        _ = 0 - _ := by rw [hSumEq]
        _ = _ := by ring1
      apply vector_ext; intro i
      rw [hNeg, AlgElem.neg_val, vecNeg_apply, AlgElem.sumFin_val, vectorOfFn_apply]
      have hSumI : sumFin (fun j : Fin (p - 1) => ((cyclotomicGen p hp) ^ j.val).val i) = 1 := by
        have hI : i.val < p - 1 := by rw [← hDegEq]; exact i.isLt
        calc sumFin (fun j : Fin (p - 1) => ((cyclotomicGen p hp) ^ j.val).val i)
            = sumFin (fun j : Fin (p - 1) => if j = ⟨i.val, hI⟩ then (1 : Rational) else 0) := by
              apply sumFin_congr; intro j
              rw [hCoordSmall j.val j.isLt, unitVec_apply]
              by_cases hj : j.val = i.val
              · rw [ite_eq_left (Fin.ext hj.symm), ite_eq_left (Fin.ext hj)]
              · rw [ite_eq_right (fun h => hj (congrArg Fin.val h).symm),
                  ite_eq_right (fun h => hj (congrArg Fin.val h))]
          _ = 1 := sumFin_ite_eq ⟨i.val, hI⟩ _
      rw [hSumI]
    have h1NeNeg1 : (1 : Rational) ≠ -1 := fun h => by
      have h2 : ((2 : Nat) : Rational) = 0 := by
        calc ((2 : Nat) : Rational) = (1 : Rational) + 1 := by rw [Nat.cast_succ, Nat.cast_one]
        _ = 1 + (-1 : Rational) := by conv_lhs => rhs; rw [h]
        _ = 0 := by ring1
      exact charZero_rational 2 (by omega0) h2
    by_cases huTop : u = p - 1
    · by_cases hvTop : v = p - 1
      · exact huTop.trans hvTop.symm
      · exfalso
        have hvLt : v < p - 1 := by omega0
        have hV := congrArg (fun z : AlgElem (cyclotomicField p hp).toFinAlgebra =>
          z.val ⟨v, by rw [hDegEq]; exact hvLt⟩) hEq
        rw [huTop, hCoordTop, hCoordSmall v hvLt, vectorOfFn_apply, unitVec_apply, ite_eq_left rfl] at hV
        exact h1NeNeg1 hV.symm
    · by_cases hvTop : v = p - 1
      · exfalso
        have huLt : u < p - 1 := by omega0
        have hU := congrArg (fun z : AlgElem (cyclotomicField p hp).toFinAlgebra =>
          z.val ⟨u, by rw [hDegEq]; exact huLt⟩) hEq
        rw [hvTop, hCoordTop, hCoordSmall u huLt, vectorOfFn_apply, unitVec_apply, ite_eq_left rfl] at hU
        exact h1NeNeg1 hU
      · have huLt : u < p - 1 := by omega0
        have hvLt : v < p - 1 := by omega0
        have hU := congrArg (fun z : AlgElem (cyclotomicField p hp).toFinAlgebra =>
          z.val ⟨u, by rw [hDegEq]; exact huLt⟩) hEq
        rw [hCoordSmall u huLt, hCoordSmall v hvLt, unitVec_apply, unitVec_apply, ite_eq_left rfl] at hU
        by_cases huv : u = v
        · exact huv
        · rw [ite_eq_right (fun h => huv (congrArg Fin.val h))] at hU
          exact False.elim (one_ne_zero_of_charZero charZero_rational hU)
  exact
    { order := p - 1
      order_pos := hp1Pos
      mul := mulC
      id := idC
      inv := invC
      mul_assoc := fun a b c => by
        apply Fin.ext; dsimp only [mulC]; rw [mod_add_left, mod_add_right, Nat.add_assoc]
      id_mul := fun a => by
        apply Fin.ext; dsimp only [mulC, idC]; rw [Nat.zero_add, Remainder.mod_eq_of_lt a.isLt]
      mul_id := fun a => by
        apply Fin.ext; dsimp only [mulC, idC]; rw [Nat.add_zero, Remainder.mod_eq_of_lt a.isLt]
      inv_mul := fun a => by
        apply Fin.ext; dsimp only [mulC, invC, idC]
        rw [mod_add_left, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
      mul_inv := fun a => by
        apply Fin.ext; dsimp only [mulC, invC, idC]
        rw [mod_add_right, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
      aut := autK
      laws :=
        { aut_id := fun x => hHomEq (autK idC) (AlgHom.id _) (by
            rw [hAutGen idC]
            change (cyclotomicGen p hp) ^ (g ^ 0 % p) = cyclotomicGen p hp
            rw [pow_zero, Remainder.mod_eq_of_lt hp.one_lt, pow_one]) x
          aut_mul := fun a b x => hHomEq (autK (mulC a b)) ((autK a).comp (autK b)) (by
            change (autK (mulC a b)).toFun (cyclotomicGen p hp) = (autK a).toFun ((autK b).toFun (cyclotomicGen p hp))
            rw [hAutGen b, (autK a).map_pow, hAutGen a, hAutGen (mulC a b), ← pow_mul]
            conv_rhs => rw [cyclotomicGen_pow_mod p hp]
            rw [mod_mul_left, mod_mul_right, ← pow_add, hGPowMod (a.val + b.val)]) x
          faithful := fun a b hEq => by
            have hGen : (cyclotomicGen p hp) ^ ((g ^ a.val) % p) = (cyclotomicGen p hp) ^ ((g ^ b.val) % p) := by
              rw [← hAutGen a, ← hAutGen b]; exact hEq (cyclotomicGen p hp)
            have hModEq : (g ^ a.val) % p = (g ^ b.val) % p :=
              hGenPowInj (hGPowNz a.val) (Nat.mod_lt _ hp.pos) (hGPowNz b.val) (Nat.mod_lt _ hp.pos) hGen
            have hDiff : ∀ u v : Nat, u < v → v < p - 1 → (g ^ u) % p = (g ^ v) % p → False := by
              intro u v huv hvLt hUV
              have hSub : u + (v - u) = v := Nat.add_sub_of_le (Nat.le_of_lt huv)
              have hPow : g ^ v = g ^ u * g ^ (v - u) := by rw [← pow_add, hSub]
              have hInv := primeModInv hp ((g ^ u) % p) (hGPowNz u) (Nat.mod_lt _ hp.pos)
              have h1 : ((g ^ u) % p * hInv.val.val) % p = 1 := hInv.property
              have h2 : ((g ^ v) % p * hInv.val.val) % p = (g ^ (v - u)) % p := by
                rw [mod_mul_left, hPow, Nat.mul_assoc, Nat.mul_comm (g ^ (v - u)), ← Nat.mul_assoc,
                  ← mod_mul_left, ← mod_mul_left p (g ^ u), h1, Nat.one_mul]
              rw [← hUV] at h2
              exact hgMin (v - u) (by omega0) (by omega0) (h2.symm.trans h1)
            by_cases hLt : a.val < b.val
            · exact False.elim (hDiff a.val b.val hLt b.isLt hModEq)
            · by_cases hGt : b.val < a.val
              · exact False.elim (hDiff b.val a.val hGt a.isLt hModEq.symm)
              · exact Fin.ext (by omega0) } }

theorem cyclotomicAutoGroup_solvable (p : Nat) (hp : NumberTheory.Prime p) :
    Action.Trivial (derivedAt (cyclotomicAutoGroup p hp).toFinGroup.regularAction 1) := by
  apply FinGroup.abelian_derivedAt_one_trivial
  intro a b
  apply Fin.ext
  change (a.val + b.val) % (p - 1) = (b.val + a.val) % (p - 1)
  rw [Nat.add_comm]

theorem cyclotomicAutoGroup_isGalois (p : Nat) (hp : NumberTheory.Prime p) :
    (cyclotomicAutoGroup p hp).IsGalois :=
  AutoGroup.isGalois_of_order_eq charZero_rational (cyclotomicAutoGroup p hp)
    (polySumOnes_natDegree hp.pos).symm

/-- Constructive 100%-rational radical tower containing a primitive `p`-th root of unity `ζ_p`
satisfying `1 + ζ_p + ... + ζ_p^{p-1} = 0` (equivalently `evalPolyAlg (cyclotomic p) ζ_p = 0`),
built by strong recursion on prime `p` via Gauss's cyclotomic descent. -/
def cyclotomicRadicalTower : (p : Nat) → NumberTheory.Prime p →
    Σ (h r : Nat) (A : FinAlgebra Rational r),
      PureRadicalTower Rational h r A × { ζ : AlgElem A // sumFin (fun j : Fin p => ζ ^ j.val) = 0 } :=
  strongRecType (fun p rec hp =>
    if hp2 : p = 2 then
      ⟨0, 1, baseAlg Rational, PureRadicalTower.nil, ⟨-(1 : AlgElem (baseAlg Rational)), by
        subst hp2
        rw [sumFin_succ, sumFin_succ]
        have hZ : sumFin (fun i : Fin 0 => (-(1 : AlgElem (baseAlg Rational))) ^ i.succ.succ.val) = 0 := rfl
        rw [hZ, add_zero]
        change (-(1 : AlgElem (baseAlg Rational))) ^ 0 + (-(1 : AlgElem (baseAlg Rational))) ^ 1 = 0
        rw [pow_zero, pow_one]; ring1⟩⟩
    else
      let G := cyclotomicAutoGroup p hp
      let chain := Subgroup.solvablePrimeChain G.toFinGroup (cyclotomicAutoGroup_solvable p hp)
      let rec stackSub : (qs : List Nat) → (∀ q ∈ qs, q < p ∧ NumberTheory.Prime q) →
          Σ (h r : Nat) (Z : FinAlgebra Rational r),
            PureRadicalTower Rational h r Z ×
              ((q : Nat) → q ∈ qs → { ζ : AlgElem Z // sumFin (fun j : Fin q => ζ ^ j.val) = 0 })
        | [], _ => ⟨0, 1, baseAlg Rational, PureRadicalTower.nil,
            fun _ h => False.elim (List.not_mem_nil h)⟩
        | q :: qs, hQ =>
            let hq := hQ q List.mem_cons_self
            let tq := rec q hq.1 hq.2
            let tRest := stackSub qs (fun r hr => hQ r (List.mem_cons_of_mem q hr))
            let st := PureRadicalTower.stack tq.2.2.2.1 tRest.2.2.2.1
            let Z := st.2.1
            let TZ := st.2.2.1
            let isoZ := st.2.2.2
            let inL : AlgHom tq.2.2.1 Z := isoZ.invHom.comp (tensorInl tq.2.2.1 tRest.2.2.1)
            let inR : AlgHom tRest.2.2.1 Z := isoZ.invHom.comp (tensorInr tq.2.2.1 tRest.2.2.1)
            let roots : (r : Nat) → r ∈ q :: qs →
                { ζ : AlgElem Z // sumFin (fun j : Fin r => ζ ^ j.val) = 0 } := fun r hr =>
              if hEq : r = q then
                ⟨inL.toFun tq.2.2.2.2.val, by
                  subst hEq
                  have h1 : sumFin (fun j : Fin r => (inL.toFun tq.2.2.2.2.val) ^ j.val) =
                      inL.toFun (sumFin fun j : Fin r => tq.2.2.2.2.val ^ j.val) := by
                    rw [inL.map_sumFin]
                    apply sumFin_congr; intro j; exact (inL.map_pow _ _).symm
                  rw [h1, tq.2.2.2.2.property, inL.map_zero]⟩
              else
                have hrTail : r ∈ qs := by
                  cases hr with
                  | head => exact False.elim (hEq rfl)
                  | tail _ hT => exact hT
                let ζr := tRest.2.2.2.2 r hrTail
                ⟨inR.toFun ζr.val, by
                  have h1 : sumFin (fun j : Fin r => (inR.toFun ζr.val) ^ j.val) =
                      inR.toFun (sumFin fun j : Fin r => ζr.val ^ j.val) := by
                    rw [inR.map_sumFin]
                    apply sumFin_congr; intro j; exact (inR.map_pow _ _).symm
                  rw [h1, ζr.property, inR.map_zero]⟩
            ⟨tq.1 + tRest.1, st.1, Z, TZ, roots⟩
      have hPrimesBound : ∀ q ∈ chain.primes, q < p ∧ NumberTheory.Prime q := fun q hq => by
        have hLe : q ≤ G.order := PrimeCyclicChain.primes_le_order chain q hq
        have hOrd : G.order = p - 1 := rfl
        have hLt : q < p := by have := hp.pos; omega0
        exact ⟨hLt, chain.primes_prime q hq⟩
      let subZ := stackSub chain.primes hPrimesBound
      let Z := subZ.2.2.1
      let TZ := subZ.2.2.2.1
      let roots := subZ.2.2.2.2
      let isoStart : AlgIso (tensorAlg (G.fixedField charZero_rational (Subgroup.top G.toFinGroup)).toFinAlgebra Z) Z :=
        (tensorIsoLeft (G.fixedFieldTopIso charZero_rational (cyclotomicAutoGroup_isGalois p hp)).symm Z).trans
          (tensorBaseLeftIso Z)
      let res := extendTowerAlongChain charZero_rational G Z chain TZ isoStart roots
      let A := res.2.2.1
      let TA := res.2.2.2.1
      let isoBot := res.2.2.2.2
      let emb : AlgHom (cyclotomicField p hp).toFinAlgebra A :=
        isoBot.toHom.comp ((tensorInl (G.fixedField charZero_rational (Subgroup.bot G.toFinGroup)).toFinAlgebra Z).comp
          (G.fixedFieldBotIso charZero_rational).symm.toHom)
      let ζp : AlgElem A := emb.toFun (cyclotomicGen p hp)
      ⟨res.1, res.2.1, A, TA, ⟨ζp, by
        have h1 : sumFin (fun j : Fin p => ζp ^ j.val) =
            emb.toFun (sumFin fun j : Fin p => (cyclotomicGen p hp) ^ j.val) := by
          rw [emb.map_sumFin]
          apply sumFin_congr; intro j; exact (emb.map_pow _ _).symm
        rw [h1, sumFin_cyclotomicGen p hp, emb.map_zero]⟩⟩)

/-- Any element `ζ` of a `ℚ`-algebra satisfying `1 + ζ + ... + ζ^{p-1} = 0` is a root of `cyclotomic p`. -/
theorem evalPolyAlg_cyclotomic_eq_zero_of_sumFin {p d : Nat} {A : FinAlgebra Rational d}
    (hp : NumberTheory.Prime p) {ζ : AlgElem A} (hSum : sumFin (fun j : Fin p => ζ ^ j.val) = 0) :
    evalPolyAlg (cyclotomic p) ζ = 0 := by
  rw [cyclotomic_prime_eq_polySumOnes hp, evalPolyAlg_polySumOnes]
  exact hSum

/-- Constructive pure radical tower over `ℚ` containing an explicit `p`-th root of unity
`ζ_p` (`1 + ζ_p + ... + ζ_p^{p-1} = 0`) for every prime `p` in a finite list `ps`. -/
def cyclotomicTowerForPrimes : (ps : List Nat) → (∀ p ∈ ps, NumberTheory.Prime p) →
    Σ (h r : Nat) (Z : FinAlgebra Rational r),
      PureRadicalTower Rational h r Z ×
        ((p : Nat) → p ∈ ps → { ζ : AlgElem Z // sumFin (fun j : Fin p => ζ ^ j.val) = 0 })
  | [], _ => ⟨0, 1, baseAlg Rational, PureRadicalTower.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | p :: ps, hPs =>
      let tp := cyclotomicRadicalTower p (hPs p List.mem_cons_self)
      let tRest := cyclotomicTowerForPrimes ps (fun q hq => hPs q (List.mem_cons_of_mem p hq))
      let st := PureRadicalTower.stack tp.2.2.2.1 tRest.2.2.2.1
      let Z := st.2.1
      let TZ := st.2.2.1
      let isoZ := st.2.2.2
      let inL : AlgHom tp.2.2.1 Z := isoZ.invHom.comp (tensorInl tp.2.2.1 tRest.2.2.1)
      let inR : AlgHom tRest.2.2.1 Z := isoZ.invHom.comp (tensorInr tp.2.2.1 tRest.2.2.1)
      let roots : (q : Nat) → q ∈ p :: ps →
          { ζ : AlgElem Z // sumFin (fun j : Fin q => ζ ^ j.val) = 0 } := fun q hq =>
        if hEq : q = p then
          ⟨inL.toFun tp.2.2.2.2.val, by
            subst hEq
            have h1 : sumFin (fun j : Fin q => (inL.toFun tp.2.2.2.2.val) ^ j.val) =
                inL.toFun (sumFin fun j : Fin q => tp.2.2.2.2.val ^ j.val) := by
              rw [inL.map_sumFin]
              apply sumFin_congr; intro j; exact (inL.map_pow _ _).symm
            rw [h1, tp.2.2.2.2.property, inL.map_zero]⟩
        else
          have hqTail : q ∈ ps := by
            cases hq with
            | head => exact False.elim (hEq rfl)
            | tail _ hT => exact hT
          let ζq := tRest.2.2.2.2 q hqTail
          ⟨inR.toFun ζq.val, by
            have h1 : sumFin (fun j : Fin q => (inR.toFun ζq.val) ^ j.val) =
                inR.toFun (sumFin fun j : Fin q => ζq.val ^ j.val) := by
              rw [inR.map_sumFin]
              apply sumFin_congr; intro j; exact (inR.map_pow _ _).symm
            rw [h1, ζq.property, inR.map_zero]⟩
      ⟨tp.1 + tRest.1, st.1, Z, TZ, roots⟩

/-- Canonical ring embedding `ℚ → K` into any characteristic-zero explicit field `K`. -/
def ratToCharZero {K : Type*} [ExplicitField K] (q : Rational) : K :=
  (q.num : K) * (q.den : K)⁻¹

theorem ratToCharZero_zero {K : Type*} [ExplicitField K] :
    ratToCharZero (K := K) 0 = 0 := by
  unfold ratToCharZero
  change ((0 : Int) : K) * ((1 : Nat) : K)⁻¹ = 0
  rw [IntCast.cast_zero, zero_mul]

theorem ratToCharZero_one {K : Type*} [ExplicitField K] (hK : CharZeroField K) :
    ratToCharZero (K := K) 1 = 1 := by
  unfold ratToCharZero
  change ((1 : Int) : K) * ((1 : Nat) : K)⁻¹ = 1
  have h1Eq : ((1 : Int) : K) = ((1 : Nat) : K) := AddGroupWithOne.intCast_ofNat 1
  rw [h1Eq]
  exact ExplicitField.mul_inv_cancel _ (hK 1 Nat.zero_lt_one)

private theorem ratToCharZero_mul_den {K : Type*} [ExplicitField K] (hK : CharZeroField K)
    (q : Rational) : ratToCharZero (K := K) q * (q.den : K) = (q.num : K) := by
  unfold ratToCharZero
  rw [mul_assoc, mul_comm ((q.den : K)⁻¹), ExplicitField.mul_inv_cancel _ (hK q.den q.den_pos), mul_one]

private theorem intCast_natCast_ring {R : Type*} [Ring R] (n : Nat) :
    (((n : Int) : R)) = (n : R) := AddGroupWithOne.intCast_ofNat n

theorem ratToCharZero_add {K : Type*} [ExplicitField K] (hK : CharZeroField K)
    (a b : Rational) :
    ratToCharZero (K := K) (a + b) = ratToCharZero (K := K) a + ratToCharZero (K := K) b := by
  have hMa := representative_mul_den a
  have hMb := representative_mul_den b
  have hMab := representative_mul_den (a + b)
  change a * (a.den : Rational) = (a.num : Rational) at hMa
  change b * (b.den : Rational) = (b.num : Rational) at hMb
  change (a + b) * ((a + b).den : Rational) = ((a + b).num : Rational) at hMab
  have hRat : (((a + b).num * ((a.den : Int) * (b.den : Int)) : Int) : Rational) =
      (((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) : Int) : Rational) := by
    rw [IntCast.intCast_mul, IntCast.intCast_mul, IntCast.intCast_mul, IntCast.add,
      IntCast.intCast_mul, IntCast.intCast_mul,
      intCast_natCast_ring, intCast_natCast_ring, intCast_natCast_ring]
    calc ((a + b).num : Rational) * ((a.den : Rational) * (b.den : Rational))
        = ((a + b) * ((a + b).den : Rational)) * ((a.den : Rational) * (b.den : Rational)) := by rw [hMab]
    _ = ((a * (a.den : Rational)) * (b.den : Rational) + (b * (b.den : Rational)) * (a.den : Rational)) *
          ((a + b).den : Rational) := by ring1
    _ = ((a.num : Rational) * (b.den : Rational) + (b.num : Rational) * (a.den : Rational)) *
          ((a + b).den : Rational) := by rw [hMa, hMb]
  have hInt : (a + b).num * ((a.den : Int) * (b.den : Int)) =
      (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) :=
    Order.intCast_injective_direct hRat
  have hCastK := congrArg (fun z : Int => (z : K)) hInt
  rw [IntCast.intCast_mul, IntCast.intCast_mul, IntCast.intCast_mul, IntCast.add,
    IntCast.intCast_mul, IntCast.intCast_mul,
    intCast_natCast_ring, intCast_natCast_ring, intCast_natCast_ring] at hCastK
  have hDa := hK a.den a.den_pos
  have hDb := hK b.den b.den_pos
  have hDab := hK (a + b).den (a + b).den_pos
  have hDProd : (((a + b).den : K) * (a.den : K) * (b.den : K)) *
      (((a + b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹) = 1 := by
    calc (((a + b).den : K) * (a.den : K) * (b.den : K)) *
          (((a + b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹)
        = (((a + b).den : K) * ((a + b).den : K)⁻¹) *
          ((a.den : K) * (a.den : K)⁻¹) * ((b.den : K) * (b.den : K)⁻¹) := by ring1
    _ = 1 := by
          rw [ExplicitField.mul_inv_cancel _ hDab, ExplicitField.mul_inv_cancel _ hDa,
            ExplicitField.mul_inv_cancel _ hDb]; ring1
  calc ratToCharZero (K := K) (a + b)
      = ratToCharZero (K := K) (a + b) * ((((a + b).den : K) * (a.den : K) * (b.den : K)) *
          (((a + b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹)) := by rw [hDProd, mul_one]
  _ = ((ratToCharZero (K := K) (a + b) * ((a + b).den : K)) * ((a.den : K) * (b.den : K))) *
        (((a + b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹) := by ring1
  _ = (((a.num : K) * (b.den : K) + (b.num : K) * (a.den : K)) * ((a + b).den : K)) *
        (((a + b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹) := by rw [ratToCharZero_mul_den hK, hCastK]
  _ = (ratToCharZero (K := K) a + ratToCharZero (K := K) b) *
        ((((a + b).den : K) * (a.den : K) * (b.den : K)) *
          (((a + b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹)) := by
        rw [← ratToCharZero_mul_den hK a, ← ratToCharZero_mul_den hK b]; ring1
  _ = ratToCharZero (K := K) a + ratToCharZero (K := K) b := by rw [hDProd, mul_one]

theorem ratToCharZero_mul {K : Type*} [ExplicitField K] (hK : CharZeroField K)
    (a b : Rational) :
    ratToCharZero (K := K) (a * b) = ratToCharZero (K := K) a * ratToCharZero (K := K) b := by
  have hMa := representative_mul_den a
  have hMb := representative_mul_den b
  have hMab := representative_mul_den (a * b)
  change a * (a.den : Rational) = (a.num : Rational) at hMa
  change b * (b.den : Rational) = (b.num : Rational) at hMb
  change (a * b) * ((a * b).den : Rational) = ((a * b).num : Rational) at hMab
  have hRat : (((a * b).num * ((a.den : Int) * (b.den : Int)) : Int) : Rational) =
      (((a.num * b.num) * ((a * b).den : Int) : Int) : Rational) := by
    rw [IntCast.intCast_mul, IntCast.intCast_mul, IntCast.intCast_mul, IntCast.intCast_mul,
      intCast_natCast_ring, intCast_natCast_ring, intCast_natCast_ring]
    calc ((a * b).num : Rational) * ((a.den : Rational) * (b.den : Rational))
        = ((a * b) * ((a * b).den : Rational)) * ((a.den : Rational) * (b.den : Rational)) := by rw [hMab]
    _ = ((a * (a.den : Rational)) * (b * (b.den : Rational))) * ((a * b).den : Rational) := by ring1
    _ = ((a.num : Rational) * (b.num : Rational)) * ((a * b).den : Rational) := by rw [hMa, hMb]
  have hInt : (a * b).num * ((a.den : Int) * (b.den : Int)) =
      (a.num * b.num) * ((a * b).den : Int) :=
    Order.intCast_injective_direct hRat
  have hCastK := congrArg (fun z : Int => (z : K)) hInt
  rw [IntCast.intCast_mul, IntCast.intCast_mul, IntCast.intCast_mul, IntCast.intCast_mul,
    intCast_natCast_ring, intCast_natCast_ring, intCast_natCast_ring] at hCastK
  have hDa := hK a.den a.den_pos
  have hDb := hK b.den b.den_pos
  have hDab := hK (a * b).den (a * b).den_pos
  have hDProd : (((a * b).den : K) * (a.den : K) * (b.den : K)) *
      (((a * b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹) = 1 := by
    calc (((a * b).den : K) * (a.den : K) * (b.den : K)) *
          (((a * b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹)
        = (((a * b).den : K) * ((a * b).den : K)⁻¹) *
          ((a.den : K) * (a.den : K)⁻¹) * ((b.den : K) * (b.den : K)⁻¹) := by ring1
    _ = 1 := by
          rw [ExplicitField.mul_inv_cancel _ hDab, ExplicitField.mul_inv_cancel _ hDa,
            ExplicitField.mul_inv_cancel _ hDb]; ring1
  calc ratToCharZero (K := K) (a * b)
      = ratToCharZero (K := K) (a * b) * ((((a * b).den : K) * (a.den : K) * (b.den : K)) *
          (((a * b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹)) := by rw [hDProd, mul_one]
  _ = ((ratToCharZero (K := K) (a * b) * ((a * b).den : K)) * ((a.den : K) * (b.den : K))) *
        (((a * b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹) := by ring1
  _ = (((a.num : K) * (b.num : K)) * ((a * b).den : K)) *
        (((a * b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹) := by rw [ratToCharZero_mul_den hK, hCastK]
  _ = (ratToCharZero (K := K) a * ratToCharZero (K := K) b) *
        ((((a * b).den : K) * (a.den : K) * (b.den : K)) *
          (((a * b).den : K)⁻¹ * (a.den : K)⁻¹ * (b.den : K)⁻¹)) := by
        rw [← ratToCharZero_mul_den hK a, ← ratToCharZero_mul_den hK b]; ring1
  _ = ratToCharZero (K := K) a * ratToCharZero (K := K) b := by rw [hDProd, mul_one]

/-- Constructive pure radical tower over ANY characteristic-zero explicit field `K` containing
an explicit `p`-th root of unity `ζ_p` (`1 + ζ_p + ... + ζ_p^{p-1} = 0`), obtained by base-changing
`cyclotomicRadicalTower p hp` along `ratToCharZero : ℚ → K`. -/
def cyclotomicRadicalTowerOver {K : Type*} [ExplicitField K] (hK : CharZeroField K)
    (p : Nat) (hp : NumberTheory.Prime p) :
    Σ (h r : Nat) (A : FinAlgebra K r),
      PureRadicalTower K h r A × { ζ : AlgElem A // sumFin (fun j : Fin p => ζ ^ j.val) = 0 } :=
  let base := cyclotomicRadicalTower p hp
  let mapped := PureRadicalTower.mapScalars (ratToCharZero (K := K)) base.2.2.2.1
  let ζK : AlgElem mapped.1 :=
    PureRadicalTower.mapScalarsElem (ratToCharZero (K := K)) base.2.2.2.1 base.2.2.2.2.val
  ⟨base.1, base.2.1, mapped.1, mapped.2, ⟨ζK, by
    have hSum : sumFin (fun j : Fin p => ζK ^ j.val) =
        PureRadicalTower.mapScalarsElem (ratToCharZero (K := K)) base.2.2.2.1
          (sumFin fun j : Fin p => base.2.2.2.2.val ^ j.val) := by
      rw [PureRadicalTower.mapScalarsElem_sumFin _ ratToCharZero_zero (ratToCharZero_add hK)]
      apply sumFin_congr; intro j
      exact (PureRadicalTower.mapScalarsElem_pow _ ratToCharZero_zero (ratToCharZero_one hK)
        (ratToCharZero_add hK) (ratToCharZero_mul hK) _ _ _).symm
    rw [hSum, base.2.2.2.2.property,
      PureRadicalTower.mapScalarsElem_zero _ ratToCharZero_zero]⟩⟩

/-- Constructive pure radical tower over ANY characteristic-zero explicit field `K` containing
an explicit `p`-th root of unity `ζ_p` (`1 + ζ_p + ... + ζ_p^{p-1} = 0`) for every prime `p ∈ ps`. -/
def cyclotomicTowerForPrimesOver {K : Type*} [ExplicitField K] (hK : CharZeroField K)
    (ps : List Nat) (hPs : ∀ p ∈ ps, NumberTheory.Prime p) :
    Σ (h r : Nat) (Z : FinAlgebra K r),
      PureRadicalTower K h r Z ×
        ((p : Nat) → p ∈ ps → { ζ : AlgElem Z // sumFin (fun j : Fin p => ζ ^ j.val) = 0 }) :=
  let base := cyclotomicTowerForPrimes ps hPs
  let mapped := PureRadicalTower.mapScalars (ratToCharZero (K := K)) base.2.2.2.1
  ⟨base.1, base.2.1, mapped.1, mapped.2, fun p hp =>
    let ζp := base.2.2.2.2 p hp
    ⟨PureRadicalTower.mapScalarsElem (ratToCharZero (K := K)) base.2.2.2.1 ζp.val, by
      have hSum : sumFin (fun j : Fin p =>
          (PureRadicalTower.mapScalarsElem (ratToCharZero (K := K)) base.2.2.2.1 ζp.val) ^ j.val) =
          PureRadicalTower.mapScalarsElem (ratToCharZero (K := K)) base.2.2.2.1
            (sumFin fun j : Fin p => ζp.val ^ j.val) := by
        rw [PureRadicalTower.mapScalarsElem_sumFin _ ratToCharZero_zero (ratToCharZero_add hK)]
        apply sumFin_congr; intro j
        exact (PureRadicalTower.mapScalarsElem_pow _ ratToCharZero_zero (ratToCharZero_one hK)
          (ratToCharZero_add hK) (ratToCharZero_mul hK) _ _ _).symm
      rw [hSum, ζp.property,
        PureRadicalTower.mapScalarsElem_zero _ ratToCharZero_zero]⟩⟩

end CyclotomicTower

end Purelib.Algebra.Galois

end
