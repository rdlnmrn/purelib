module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.Constructible
import Purelib.Algebra.Galois.Correspondence
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.Factorizer
public import Purelib.Algebra.Galois.FactorizerLift
public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Algebra.Galois.RadicalClosure
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Algebra.Galois.SplittingField
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.NumberTheory.Prime.Factor
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.Galois.NormalBasis
import Purelib.Algebra.Galois.RingDet
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Arithmetic Galois necessity for radical field towers and pure radical algebras

Proves the constructive necessity direction of Galois's criterion over any
characteristic-zero explicit field `K` equipped with a `PolyFactorizer K`:

1. `FieldRadicalTower`: inductive prime-degree radical field extensions over `K`.
2. `fieldRadicalTower_solvable_galois_closure` and `solvable_of_fieldRadicalTower`:
   every `FieldRadicalTower` embeds into a solvable Galois extension `(M, G_M)`, so
   every Galois subfield `(L, G)` embedding into a `FieldRadicalTower` has solvable `G`.
3. `pureRadicalTower_to_fieldRadicalTower` and `solvable_of_pureRadicalTower`:
   every `PureRadicalTower K h r A` admits a `K`-algebra homomorphism into a
   `FieldRadicalTower`, so any Galois `(L, G)` with `AlgEmbedding L.toFinAlgebra A`
   has solvable `G`.
4. `solvable_of_irred_root_in_galois` and `solvable_of_irred_root_in_pureRadicalTower`:
   if an irreducible polynomial `f ∈ K[X]` has even a single root in a solvable Galois
   extension or in any `PureRadicalTower K h r A`, then the splitting field's Galois
   group `Gal(f)` is solvable.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.List.Map (length_map)
open Purelib.Data.List.OfFn.Basic (ofFn_succ length_ofFn)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.GCD
  (gcd leftCoefficient rightCoefficient leftFactor rightFactor
   gcd_eval_identity leftFactor_eval_identity rightFactor_eval_identity gcd_isZero_false)
open Purelib.Polynomial.Dense.RootBound.Extensionality (nodup_zeros_length_lt_degreeCount)

/-! ## Private constructive helpers -/

private theorem ringProdFin_congr_rn {R : Type*} [CommRing R] :
    {n : Nat} → {f g : Fin n → R} → (∀ i, f i = g i) → ringProdFin f = ringProdFin g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f 0 * ringProdFin (fun i => f i.succ) = g 0 * ringProdFin (fun i => g i.succ)
      rw [h 0, ringProdFin_congr_rn (fun i => h i.succ)]

private theorem zero_ne_succ_rn (n : Nat) : (0 : Nat) ≠ n + 1 := fun h => Nat.noConfusion h

private theorem decide_eq_true_rn {P : Prop} [Decidable P] (hP : P) : decide P = true := by
  cases h : decide P with
  | true => rfl
  | false => exact False.elim (of_decide_eq_false h hP)

private theorem decide_eq_false_rn {P : Prop} [Decidable P] (hP : ¬ P) : decide P = false := by
  cases h : decide P with
  | false => rfl
  | true => exact False.elim (hP (of_decide_eq_true h))

private theorem field_inv_mul_cancel_rn {K : Type*} [ExplicitField K] {a : K} (ha : a ≠ 0) :
    a⁻¹ * a = 1 :=
  (mul_comm a⁻¹ a).trans (ExplicitField.mul_inv_cancel a ha)

private theorem field_mul_eq_zero_rn {K : Type*} [ExplicitField K] [DecidableEq K]
    {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  if ha : a = 0 then Or.inl ha
  else Or.inr (by
    calc b = (a⁻¹ * a) * b := by rw [field_inv_mul_cancel_rn ha, one_mul]
      _ = a⁻¹ * (a * b) := by ring1
      _ = a⁻¹ * 0 := by rw [h]
      _ = 0 := mul_zero _)

private theorem commRing_mul_pow_rn {R : Type*} [CommRing R] (a b : R) :
    (n : Nat) → (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
      rw [pow_succ, pow_succ, pow_succ, commRing_mul_pow_rn a b n]; ring1

private theorem evalPolyAlg_eq_evalPolyRing_rn {K : Type*} [ExplicitField K] [DecidableEq K]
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

private theorem evalPolyRing_monicBinomial {K W : Type*} [ExplicitField K] [DecidableEq K] [CommRing W]
    (φ : RingMap K W) {n : Nat} (hn : 1 ≤ n) (c : K) (x : W) :
    evalPolyRing φ (monicBinomial n c) x = x ^ n - φ.toFun c := by
  have hRep : ∀ (k : Nat) (acc : W),
      ((List.replicate k (0 : K) ++ [-c]).map φ.toFun).foldl (fun a b => a * x + b) acc =
        acc * x ^ (k + 1) - φ.toFun c := by
    intro k
    induction k with
    | zero =>
        intro acc
        change acc * x + φ.toFun (-c) = acc * x ^ 1 - φ.toFun c
        rw [φ.map_neg]; ring1
    | succ k ih =>
        intro acc
        change ((List.replicate k (0 : K) ++ [-c]).map φ.toFun).foldl (fun a b => a * x + b)
          (acc * x + φ.toFun 0) = _
        rw [ih, φ.map_zero, pow_succ]; ring1
  change ((List.replicate (n - 1) (0 : K) ++ [-c]).map φ.toFun).foldl (fun a b => a * x + b)
    (0 * x + φ.toFun 1) = x ^ n - φ.toFun c
  rw [hRep (n - 1), φ.map_one]
  have hSub : n - 1 + 1 = n := by omega0
  rw [hSub]; ring1

private theorem list_ofFn_mem_elim {α : Type*} :
    {n : Nat} → (f : Fin n → α) → (u : α) → u ∈ List.ofFn f → ∃ i : Fin n, f i = u
  | 0, _, _, h => False.elim (List.not_mem_nil h)
  | _ + 1, f, u, h => by
      rw [ofFn_succ] at h
      cases h with
      | head => exact ⟨0, rfl⟩
      | tail _ h' =>
          obtain ⟨j, hj⟩ := list_ofFn_mem_elim (fun i => f i.succ) u h'
          exact ⟨j.succ, hj⟩

private theorem list_ofFn_nodup_of_inj {α : Type*} :
    (n : Nat) → (f : Fin n → α) → (∀ i j : Fin n, i ≠ j → f i ≠ f j) → (List.ofFn f).Nodup
  | 0, _, _ => List.Pairwise.nil
  | n + 1, f, hf => by
      rw [ofFn_succ]
      apply List.Pairwise.cons
      · intro y hy hEq
        obtain ⟨j, hj⟩ := list_ofFn_mem_elim (fun i => f i.succ) y hy
        exact hf 0 j.succ (fun h0 => zero_ne_succ_rn j.val (congrArg Fin.val h0)) (hEq.trans hj.symm)
      · exact list_ofFn_nodup_of_inj n (fun i => f i.succ)
          (fun i j hij => hf i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))

private theorem mapDensePoly_props_of_inj {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (f : F1 → F2) (hf0 : f 0 = 0) (hfInj : ∀ a : F1, f a = 0 → a = 0)
    (p : DensePolynomial F1) :
    (mapDensePoly f p).isZero = p.isZero ∧ (mapDensePoly f p).natDegree = p.natDegree := by
  have hDrop : ∀ cs : List F1,
      (cs.map f).dropWhile (fun x => decide (x = 0)) =
        (cs.dropWhile (fun x => decide (x = 0))).map f := by
    intro cs
    induction cs with
    | nil => rfl
    | cons a rest ih =>
        rw [List.map_cons]
        change (match decide (f a = 0) with | true => (rest.map f).dropWhile _ | false => f a :: rest.map f) =
          (match decide (a = 0) with | true => rest.dropWhile _ | false => a :: rest).map f
        by_cases ha : a = 0
        · subst ha
          rw [decide_eq_true_rn hf0, decide_eq_true_rn (rfl : (0 : F1) = 0)]; exact ih
        · have hfa : f a ≠ 0 := fun h0 => ha (hfInj a h0)
          rw [decide_eq_false_rn hfa, decide_eq_false_rn ha]; rfl
  refine ⟨?_, ?_⟩
  · unfold DensePolynomial.isZero DensePolynomial.normalize mapDensePoly
    dsimp only; rw [hDrop]
    cases p.coeffs.dropWhile (fun x => decide (x = 0)) with | nil => rfl | cons _ _ => rfl
  · unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize mapDensePoly
    dsimp only; rw [hDrop, length_map]

/-! ## Section 1: Prime-degree `FieldRadicalTower` and solvable Galois closure -/

set_option genInjectivity false in
/-- A finite tower of prime-degree radical field extensions over a `CharZeroField K`,
starting from `baseFieldExt K` and adjoining at each stage an irreducible factor `m`
dividing `X^p - r` (`p` prime, `r ≠ 0`). -/
inductive FieldRadicalTower {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) : (h d : Nat) → FinFieldExt K d → Type (u + 1) where
  /-- Height-`0` base field `K / K`. -/
  | nil : FieldRadicalTower hK 0 1 (baseFieldExt K (one_ne_zero_of_charZero hK))
  /-- Adjoin a root of an irreducible factor `m | X^p - r` (`p` prime, `r ≠ 0`) over `F`. -/
  | snoc {h d : Nat} {F : FinFieldExt K d}
      (base : FieldRadicalTower hK h d F)
      (p : Nat) (hp : Purelib.NumberTheory.Prime p)
      (r : AlgElem F.toFinAlgebra) (hrNz : r ≠ 0)
      (m : DensePolynomial (AlgElem F.toFinAlgebra))
      (hmNz : m.isZero = false) (hmDeg : 1 ≤ m.natDegree) (hmIrred : PolyIrreducible m)
      (hDvd : ∃ q : DensePolynomial (AlgElem F.toFinAlgebra),
        ∀ x : AlgElem F.toFinAlgebra, (monicBinomial p r).eval x = m.eval x * q.eval x) :
      FieldRadicalTower hK (h + 1) (m.natDegree * d)
        (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt hK F) m hmNz hmDeg hmIrred))

set_option genInjectivity false in
/-- Solvable Galois closure witnessing an embedding `F ↪ M` into a solvable Galois `(M, G_M)`. -/
structure SolvableGaloisClosure {K : Type u} [ExplicitField K] [DecidableEq K]
    {dF : Nat} (F : FinFieldExt K dF) where
  /-- Degree of the Galois closure `M`. -/
  dim : Nat
  /-- The finite field extension `M`. -/
  field : FinFieldExt K dim
  /-- Galois automorphism group of `M`. -/
  autGroup : AutoGroup field
  /-- Galois certificate. -/
  isGalois : autGroup.IsGalois
  /-- Solvability derived depth. -/
  depth : Nat
  /-- Solvability certificate at `depth`. -/
  solvable : Action.Trivial (derivedAt autGroup.regularAction depth)
  /-- Embedding `F ↪ M`. -/
  emb : AlgEmbedding F.toFinAlgebra field.toFinAlgebra

/-- Trivial order-`1` Galois `AutoGroup` on `baseFieldExt K`. -/
private def baseFieldExtAutoGroup {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) :
    { G : AutoGroup (baseFieldExt K (one_ne_zero_of_charZero hK)) //
      G.IsGalois ∧ Action.Trivial (derivedAt G.regularAction 0) } :=
  let B := baseFieldExt K (one_ne_zero_of_charZero hK)
  let G : AutoGroup B :=
    { order := 1
      order_pos := Nat.zero_lt_one
      id := ⟨0, Nat.zero_lt_one⟩
      mul := fun _ _ => ⟨0, Nat.zero_lt_one⟩
      inv := fun _ => ⟨0, Nat.zero_lt_one⟩
      mul_assoc := fun _ _ _ => rfl
      id_mul := fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)).symm
      mul_id := fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)).symm
      inv_mul := fun _ => rfl
      mul_inv := fun _ => rfl
      aut := fun _ => AlgHom.id B.toFinAlgebra
      laws :=
        { aut_id := fun _ => rfl
          aut_mul := fun _ _ _ => rfl
          faithful := fun a b _ => Fin.ext
            ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)).trans
             (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b.isLt)).symm) } }
  have hGal : G.IsGalois := fun x _ =>
    ⟨x.val 0, AlgElem.ext fun i => by
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst hi
      change x.val 0 = vecSmul (x.val 0) B.one 0
      rw [vecSmul_apply]; change x.val 0 = x.val 0 * (vectorOfFn fun _ : Fin 1 => (1 : K)) 0
      rw [vectorOfFn_apply, mul_one]⟩
  have hSolv : Action.Trivial (derivedAt G.regularAction 0) := by
    apply (FinGroup.derivedAt_trivial_iff_derivedSeries_bot G.toFinGroup 0).mpr
    intro g _
    exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ g.isLt))
  ⟨G, hGal, hSolv⟩

/-- Extend a `SolvableGaloisClosure F` across one prime-degree radical step `m | X^p - r`. -/
private def extendSolvableClosureStep {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    {dF : Nat} {F : FinFieldExt K dF} (cl : SolvableGaloisClosure F)
    (p : Nat) (hp : Purelib.NumberTheory.Prime p)
    (r : AlgElem F.toFinAlgebra) (hrNz : r ≠ 0)
    (m : DensePolynomial (AlgElem F.toFinAlgebra))
    (hmNz : m.isZero = false) (hmDeg : 1 ≤ m.natDegree) (hmIrred : PolyIrreducible m)
    (hDvd : ∃ q : DensePolynomial (AlgElem F.toFinAlgebra),
      ∀ x : AlgElem F.toFinAlgebra, (monicBinomial p r).eval x = m.eval x * q.eval x) :
    SolvableGaloisClosure
      (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt hK F) m hmNz hmDeg hmIrred)) :=
  have hp2 : 2 ≤ p := Purelib.NumberTheory.Prime.two_le hp
  have hp1 : 1 ≤ p := by omega0
  let zCl := galois_solvable_adjoin_prime_zeta hK facK cl.autGroup cl.isGalois cl.solvable hp
  let emb1 : AlgEmbedding F.toFinAlgebra zCl.field.toFinAlgebra := zCl.emb.comp cl.emb
  let r1 : AlgElem zCl.field.toFinAlgebra := emb1.toFun r
  have hr1Nz : r1 ≠ 0 := fun h0 => hrNz (emb1.injective (h0.trans emb1.toAlgHom.map_zero.symm))
  let rCl := galois_solvable_adjoin_prime_radical hK facK zCl.autGroup zCl.isGalois zCl.solvable
    hp zCl.zeta zCl.zeta_pow zCl.zeta_ne_one r1 hr1Nz
  let emb2 : AlgEmbedding F.toFinAlgebra rCl.field.toFinAlgebra := rCl.emb.comp emb1
  let ζ2 : AlgElem rCl.field.toFinAlgebra := rCl.emb.toFun zCl.zeta
  have hZeta2Pow : ζ2 ^ p = 1 := by
    dsimp only [ζ2]; rw [← rCl.emb.toAlgHom.map_pow, zCl.zeta_pow, rCl.emb.toAlgHom.map_one]
  have hZeta2Ne : ζ2 ≠ 1 := fun h1 =>
    zCl.zeta_ne_one (rCl.emb.injective (h1.trans rCl.emb.toAlgHom.map_one.symm))
  have hZeta2Gen := prime_root_of_unity_generates rCl.field hp ζ2 hZeta2Pow hZeta2Ne
  let β : AlgElem rCl.field.toFinAlgebra := rCl.root
  have hBetaPow : β ^ p = emb2.toFun r := rCl.root_pow
  have hBetaNz : β ≠ 0 := fun h0 => by
    have hpNe0 : p ≠ 0 := by omega0
    rw [h0, zero_pow hpNe0] at hBetaPow
    exact hrNz (emb2.injective (hBetaPow.symm.trans emb2.toAlgHom.map_zero.symm))
  -- Among the `p` distinct roots `w k := ζ2 ^ k * β` of `X^p - emb2(r)`, at least one is a root of `m`!
  let w : Fin p → AlgElem rCl.field.toFinAlgebra := fun k => ζ2 ^ k.val * β
  have hWInj : ∀ a b : Fin p, a ≠ b → w a ≠ w b := fun a b hab hEq => by
    dsimp only [w] at hEq
    have hZEq : ζ2 ^ a.val = ζ2 ^ b.val := by
      calc ζ2 ^ a.val = (ζ2 ^ a.val * β) * β⁻¹ := by
            rw [mul_assoc, ExplicitField.mul_inv_cancel _ hBetaNz, mul_one]
        _ = (ζ2 ^ b.val * β) * β⁻¹ := by rw [hEq]
        _ = ζ2 ^ b.val := by rw [mul_assoc, ExplicitField.mul_inv_cancel _ hBetaNz, mul_one]
    exact hab (hZeta2Gen.1 a b hZEq)
  have hExRoot : ∃ k : Fin p, evalPolyRing emb2.toAlgHom.ringMap m (w k) = 0 := by
    cases decideExistsFin (fun k : Fin p => evalPolyRing emb2.toAlgHom.ringMap m (w k) = 0) with
    | isTrue hEx => exact hEx
    | isFalse hEx =>
      exfalso
      obtain ⟨q, hqEq⟩ := hDvd
      have hFChar : CharZeroField (AlgElem F.toFinAlgebra) := charZero_finFieldExt hK F
      have hBinP := monicBinomial_props hFChar hp1 r
      have hqNz : q.isZero = false := by
        cases hZ : q.isZero with
        | false => rfl
        | true =>
            exfalso
            have hAll0 : ∀ x : AlgElem F.toFinAlgebra, (monicBinomial p r).eval x = 0 := fun x => by
              rw [hqEq x, DensePolynomial.eval_eq_zero_of_isZero hZ x, mul_zero]
            have hBZ := charZero_isZero_of_eval_zero hFChar hAll0
            rw [hBZ] at hBinP; exact Bool.noConfusion hBinP.1
      have hDegSum : p = m.natDegree + q.natDegree := by
        have hNorm := charZero_normalize_eq_of_eval_eq hFChar (q := m * q) fun t =>
          (hqEq t).trans (DensePolynomial.eval_mul m q t).symm
        have h1 : (monicBinomial p r).natDegree = (m * q).natDegree := by
          rw [← DensePolynomial.natDegree_normalize (monicBinomial p r), hNorm, DensePolynomial.natDegree_normalize]
        rw [← hBinP.2.1, h1, charZero_natDegree_mul hmNz hqNz]
      let q2 : DensePolynomial (AlgElem rCl.field.toFinAlgebra) := mapDensePoly emb2.toFun q
      have hEmb2Inj0 : ∀ a : AlgElem F.toFinAlgebra, emb2.toFun a = 0 → a = 0 := fun a ha =>
        emb2.injective (ha.trans emb2.toAlgHom.map_zero.symm)
      have hq2P := mapDensePoly_props_of_inj emb2.toFun emb2.toAlgHom.map_zero hEmb2Inj0 q
      have hq2Nz : q2.isZero = false := by rw [hq2P.1, hqNz]
      have hq2Deg : q2.natDegree = q.natDegree := hq2P.2
      have hQ2Zeros : ∀ u ∈ List.ofFn w, q2.eval u = 0 := by
        intro u hu
        obtain ⟨k, hk⟩ := list_ofFn_mem_elim w u hu
        rw [← hk]
        have hProd0 : evalPolyRing emb2.toAlgHom.ringMap m (w k) *
            evalPolyRing emb2.toAlgHom.ringMap q (w k) = 0 := by
          rw [← evalPolyRing_mul hFChar, ← evalPolyRing_eval_congr hFChar emb2.toAlgHom.ringMap (w k)
            (fun t => (hqEq t).trans (DensePolynomial.eval_mul m q t).symm),
            evalPolyRing_monicBinomial emb2.toAlgHom.ringMap hp1]
          dsimp only [w]
          rw [commRing_mul_pow_rn, ← pow_mul, Nat.mul_comm k.val p, pow_mul, hZeta2Pow, one_pow, one_mul,
            hBetaPow]; change emb2.toFun r - emb2.toFun r = 0; ring1
        exact (field_mul_eq_zero_rn hProd0).resolve_left fun hm0 => hEx ⟨k, hm0⟩
      have hBound := nodup_zeros_length_lt_degreeCount q2 hq2Nz (List.ofFn w)
        (list_ofFn_nodup_of_inj p w hWInj) hQ2Zeros
      rw [length_ofFn, ← DensePolynomial.natDegree_add_one_eq_degreeCount hq2Nz, hq2Deg] at hBound
      omega0
  let k0 := findFinMatchRC (fun k : Fin p => evalPolyRing emb2.toAlgHom.ringMap m (w k) = 0) hExRoot
  let homExt := towerMonogenicHom hK F m hmNz hmDeg hmIrred emb2.toAlgHom (w k0.val) k0.property
  { dim := rCl.dim
    field := rCl.field
    autGroup := rCl.autGroup
    isGalois := rCl.isGalois
    depth := cl.depth + 2
    solvable := rCl.solvable
    emb := algEmbeddingOfFieldHom homExt }

/-- **Solvable Galois closure of any `FieldRadicalTower`**: every prime-degree radical field
tower `F` over `CharZeroField K` (with `PolyFactorizer K`) embeds into a finite solvable
Galois extension `(M, G_M)`. -/
def fieldRadicalTower_solvable_galois_closure {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K) :
    {h d : Nat} → {F : FinFieldExt K d} → FieldRadicalTower hK h d F →
    SolvableGaloisClosure F
  | 0, 1, _, .nil =>
      let bAut := baseFieldExtAutoGroup hK
      { dim := 1
        field := baseFieldExt K (one_ne_zero_of_charZero hK)
        autGroup := bAut.val
        isGalois := bAut.property.1
        depth := 0
        solvable := bAut.property.2
        emb := AlgEmbedding.id _ }
  | _ + 1, _, _, .snoc base p hp r hrNz m hmNz hmDeg hmIrred hDvd =>
      extendSolvableClosureStep hK facK
        (fieldRadicalTower_solvable_galois_closure hK facK base)
        p hp r hrNz m hmNz hmDeg hmIrred hDvd

/-- **Field-tower necessity theorem**: if a finite Galois extension `(L, G)` over `CharZeroField K`
(with `PolyFactorizer K`) embeds into any `FieldRadicalTower`, then `G` is solvable. -/
theorem solvable_of_fieldRadicalTower {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    {N h dF : Nat} {L : FinFieldExt K N} (G : AutoGroup L) (hGal : G.IsGalois)
    {F : FinFieldExt K dF} (T : FieldRadicalTower hK h dF F)
    (emb : AlgEmbedding L.toFinAlgebra F.toFinAlgebra) :
    ∃ s : Nat, Action.Trivial (derivedAt G.regularAction s) :=
  let cl := fieldRadicalTower_solvable_galois_closure hK facK T
  ⟨cl.depth, galois_solvable_of_embedding hK G hGal cl.autGroup cl.isGalois (cl.emb.comp emb) cl.solvable⟩

/-! ## Section 2: Algebra-to-field descent from `PureRadicalTower` to `FieldRadicalTower` -/

set_option genInjectivity false in
/-- Extension of a `FieldRadicalTower` `F` adjoining an arbitrary `deg`-th root of `c ∈ F`. -/
structure RootAdjunction {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dF : Nat} (F : FinFieldExt K dF) (deg : Nat) (c : AlgElem F.toFinAlgebra) where
  /-- Height of the extended radical field tower. -/
  height : Nat
  /-- Degree of the extended field. -/
  dim : Nat
  /-- Extended finite field extension. -/
  field : FinFieldExt K dim
  /-- Radical field tower witness. -/
  tower : FieldRadicalTower hK height dim field
  /-- Embedding of `F` into `field`. -/
  emb : AlgEmbedding F.toFinAlgebra field.toFinAlgebra
  /-- Element `α ∈ field` with `α ^ deg = emb c`. -/
  root : AlgElem field.toFinAlgebra
  /-- Radical power equation. -/
  root_pow : root ^ deg = emb.toFun c

/-- Adjoin a `deg`-th root (`1 ≤ deg`) of any `c ∈ F` on top of a `FieldRadicalTower` `F`
by factoring `deg` into primes and choosing an irreducible factor of `X^p - β` at each prime step. -/
def adjoinAnyRoot {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K) :
    (deg : Nat) → 1 ≤ deg →
    {h dF : Nat} → {F : FinFieldExt K dF} → FieldRadicalTower hK h dF F →
    (c : AlgElem F.toFinAlgebra) → RootAdjunction hK F deg c :=
  Nat.strongRec (motive := fun deg => 1 ≤ deg →
      {h dF : Nat} → {F : FinFieldExt K dF} → FieldRadicalTower hK h dF F →
      (c : AlgElem F.toFinAlgebra) → RootAdjunction hK F deg c)
    fun deg rec hDeg1 {_ _ F} T c =>
      if hDegEq1 : deg = 1 then
        { height := _
          dim := _
          field := F
          tower := T
          emb := AlgEmbedding.id F.toFinAlgebra
          root := c
          root_pow := by rw [hDegEq1, pow_one]; rfl }
      else
        have hDeg2 : 2 ≤ deg := by omega0
        if hc0 : c = 0 then
          { height := _
            dim := _
            field := F
            tower := T
            emb := AlgEmbedding.id F.toFinAlgebra
            root := 0
            root_pow := by rw [zero_pow (by omega0 : deg ≠ 0), hc0]; rfl }
        else
          let pf := Purelib.NumberTheory.Prime.Factor.compute deg hDeg2
          let p := pf.factor
          have hp : Purelib.NumberTheory.Prime p := pf.factorPrime
          have hp2 : 2 ≤ p := Purelib.NumberTheory.Prime.two_le hp
          let q := deg / p
          have hMulEq : p * q = deg := by
            obtain ⟨k, hk⟩ := pf.factorDivides
            have hMod0 : deg % p = 0 := by
              rw [hk, Nat.mul_mod_right]
            have h1 := Purelib.Data.Nat.Division.mod_add_div deg p
            rw [hMod0, Nat.zero_add] at h1
            exact h1
          have hqPos : 1 ≤ q := by
            cases hq0 : q with
            | zero =>
                exfalso; rw [hq0, Nat.mul_zero] at hMulEq; omega0
            | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
          have hqLt : q < deg := by
            have h1 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
            omega0
          let step1 := rec q hqLt hqPos T c
          let F1 := step1.field
          let β := step1.root
          have hBetaNz : β ≠ 0 := fun h0 => by
            have hqNe0 : q ≠ 0 := by omega0
            have hPow : β ^ q = step1.emb.toFun c := step1.root_pow
            rw [h0, zero_pow hqNe0] at hPow
            exact hc0 (step1.emb.injective (hPow.symm.trans step1.emb.toAlgHom.map_zero.symm))
          let facF1 := facK.liftFinFieldExt hK F1
          have hF1Char : CharZeroField (AlgElem F1.toFinAlgebra) := charZero_finFieldExt hK F1
          have hp1 : 1 ≤ p := by omega0
          have hBinP := monicBinomial_props hF1Char hp1 β
          let facBin := facF1.firstIrredFactor (monicBinomial p β) hBinP.1 (by rw [hBinP.2.1]; exact hp1)
          let m := facBin.val
          have hmP := facBin.property
          have hDvd : ∃ u : DensePolynomial (AlgElem F1.toFinAlgebra),
              ∀ x : AlgElem F1.toFinAlgebra, (monicBinomial p β).eval x = m.eval x * u.eval x :=
            Exists.elim hmP.2.2.2 fun u hu => ⟨u, hu.2⟩
          let E := monogenicFieldExt hF1Char m hmP.1 hmP.2.1 hmP.2.2.1
          let F2 := towerFieldExt F1 E
          let T2 : FieldRadicalTower hK (step1.height + 1) (m.natDegree * step1.dim) F2 :=
            .snoc step1.tower p hp β hBetaNz m hmP.1 hmP.2.1 hmP.2.2.1 hDvd
          let incl : AlgEmbedding F1.toFinAlgebra F2.toFinAlgebra :=
            { toAlgHom := towerIncl F1 E
              injective := fun h => RingMap.injective_of_field (towerIncl F1 E).ringMap
                (fun h1 => F2.one_ne_zero (congrArg AlgElem.val h1)) h }
          let α : AlgElem F2.toFinAlgebra := toTowerElem (monogenicGen hF1Char m hmP.1 hmP.2.1 hmP.2.2.1)
          have hAlphaPowP : α ^ p = incl.toFun β := by
            have hMRoot : evalPolyAlg m (monogenicGen hF1Char m hmP.1 hmP.2.1 hmP.2.2.1) = 0 :=
              evalPolyAlg_monogenicGen hF1Char m hmP.1 hmP.2.1 hmP.2.2.1
            have hBinRootE : evalPolyAlg (monicBinomial p β)
                (monogenicGen hF1Char m hmP.1 hmP.2.1 hmP.2.2.1) = 0 :=
              Exists.elim hDvd fun u hu => by
                have hEq := charZero_normalize_eq_of_eval_eq hF1Char (q := m * u) fun t =>
                  (hu t).trans (DensePolynomial.eval_mul m u t).symm
                rw [← evalPolyAlg_normalize (monicBinomial p β), hEq, evalPolyAlg_normalize,
                  evalPolyAlg_mul, hMRoot, zero_mul]
            rw [evalPolyAlg_monicBinomial hp1] at hBinRootE
            have hPowE : (monogenicGen hF1Char m hmP.1 hmP.2.1 hmP.2.2.1) ^ p =
                AlgElem.scalar (A := E.toFinAlgebra) β := by
              calc (monogenicGen hF1Char m hmP.1 hmP.2.1 hmP.2.2.1) ^ p
                  = ((monogenicGen hF1Char m hmP.1 hmP.2.1 hmP.2.2.1) ^ p - AlgElem.scalar β) +
                      AlgElem.scalar β := by ring1
                _ = 0 + AlgElem.scalar β := by rw [hBinRootE]
                _ = AlgElem.scalar β := zero_add _
            -- Transport `hPowE` along `toTowerElem`!
            have hToPow : ∀ (k : Nat) (x : AlgElem E.toFinAlgebra),
                (toTowerElem (F := F1) x) ^ k = toTowerElem (x ^ k) := by
              intro k x
              induction k with
              | zero => rw [pow_zero, pow_zero]; exact toTowerElem_one.symm
              | succ k ihk => rw [pow_succ, pow_succ, ihk, toTowerElem_mul]
            dsimp only [α]
            rw [hToPow p, hPowE]
            exact (towerIncl_apply F1 E β).symm
          { height := step1.height + 1
            dim := m.natDegree * step1.dim
            field := F2
            tower := T2
            emb := incl.comp step1.emb
            root := α
            root_pow := by
              rw [← hMulEq, pow_mul, hAlphaPowP, ← incl.toAlgHom.map_pow, step1.root_pow]; rfl }

set_option genInjectivity false in
/-- Homomorphism from a finite `K`-algebra `A` into a `FieldRadicalTower`. -/
structure FieldRadicalHom {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {r : Nat} (A : FinAlgebra K r) where
  /-- Height of the target radical field tower. -/
  height : Nat
  /-- Degree of the target field. -/
  dim : Nat
  /-- Target finite field extension. -/
  field : FinFieldExt K dim
  /-- Radical field tower witness. -/
  tower : FieldRadicalTower hK height dim field
  /-- `K`-algebra homomorphism `A → field`. -/
  hom : AlgHom A field.toFinAlgebra

/-- **Algebra-to-field descent**: every `PureRadicalTower K h r A` admits a `K`-algebra
homomorphism into a prime-degree `FieldRadicalTower` over `K`. -/
def pureRadicalTower_to_fieldRadicalTower {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K) :
    {h r : Nat} → {A : FinAlgebra K r} → PureRadicalTower K h r A →
    FieldRadicalHom hK A
  | 0, 1, _, .nil =>
      let B := baseFieldExt K (one_ne_zero_of_charZero hK)
      { height := 0
        dim := 1
        field := B
        tower := .nil
        hom :=
          { toFun := fun x => ⟨x.val⟩
            map_one := rfl
            map_add := fun _ _ => rfl
            map_mul := fun _ _ => rfl
            map_smul := fun _ _ => rfl } }
  | _ + 1, _, _, .snoc (A := B) base deg hDeg rad =>
      let prev := pureRadicalTower_to_fieldRadicalTower hK facK base
      have hDeg1 : 1 ≤ deg := by omega0
      let adj := adjoinAnyRoot hK facK deg hDeg1 prev.tower (prev.hom.toFun rad)
      let φ : AlgHom B adj.field.toFinAlgebra := adj.emb.toAlgHom.comp prev.hom
      let lifted := radicalStepLift hDeg φ adj.root adj.root_pow
      { height := adj.height
        dim := adj.dim
        field := adj.field
        tower := adj.tower
        hom := lifted }

/-- **Arithmetic Galois Necessity Theorem**:
If a finite Galois extension `(L, G)` over `CharZeroField K` (with `PolyFactorizer K`)
admits an injective `K`-algebra embedding into *any* `PureRadicalTower K h r A`, then
its Galois group `G` is solvable. -/
theorem solvable_of_pureRadicalTower {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    {N h r : Nat} {L : FinFieldExt K N} (G : AutoGroup L) (hGal : G.IsGalois)
    {A : FinAlgebra K r} (T : PureRadicalTower K h r A)
    (emb : AlgEmbedding L.toFinAlgebra A) :
    ∃ s : Nat, Action.Trivial (derivedAt G.regularAction s) :=
  let fh := pureRadicalTower_to_fieldRadicalTower hK facK T
  let embF : AlgEmbedding L.toFinAlgebra fh.field.toFinAlgebra :=
    algEmbeddingOfFieldHom (fh.hom.comp emb.toAlgHom)
  solvable_of_fieldRadicalTower hK facK G hGal fh.tower embF

/-! ## Section 3: Single-root necessity for irreducible polynomials -/

private def dedupList {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest =>
      let d := dedupList rest
      if d.any (fun x => decide (x = a)) then d else a :: d

private theorem mem_dedupList_iff {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l generalizing x with
  | nil => exact ⟨id, id⟩
  | cons a rest ih =>
      unfold dedupList; dsimp only
      cases hAny : (dedupList rest).any (fun y => decide (y = a)) with
      | true =>
          change x ∈ dedupList rest ↔ x ∈ a :: rest
          constructor
          · intro hx; exact List.mem_cons_of_mem a ((ih x).mp hx)
          · intro hx
            cases hx with
            | head =>
                have hAnyMem : ∀ (ls : List α) (f : α → Bool), ls.any f = true → ∃ y ∈ ls, f y = true := by
                  intro ls f
                  induction ls with
                  | nil => intro h; exact Bool.noConfusion h
                  | cons u us ihu =>
                      intro h
                      cases hfu : f u with
                      | true => exact ⟨u, List.mem_cons_self, hfu⟩
                      | false =>
                          have hR : us.any f = true := by
                            change (f u || us.any f) = true at h; rw [hfu] at h; exact h
                          obtain ⟨y, hyM, hyF⟩ := ihu hR
                          exact ⟨y, List.mem_cons_of_mem u hyM, hyF⟩
                obtain ⟨y, hyM, hyF⟩ := hAnyMem _ _ hAny
                have hEq : y = a := of_decide_eq_true hyF
                exact hEq ▸ hyM
            | tail _ h' => exact (ih x).mpr h'
      | false =>
          change x ∈ a :: dedupList rest ↔ x ∈ a :: rest
          constructor
          · intro hx
            cases hx with
            | head => exact List.mem_cons_self
            | tail _ h' => exact List.mem_cons_of_mem a ((ih x).mp h')
          · intro hx
            cases hx with
            | head => exact List.mem_cons_self
            | tail _ h' => exact List.mem_cons_of_mem a ((ih x).mpr h')

private theorem dedupList_nodup {α : Type*} [DecidableEq α] : (l : List α) → (dedupList l).Nodup
  | [] => List.Pairwise.nil
  | a :: rest => by
      unfold dedupList; dsimp only
      cases hAny : (dedupList rest).any (fun y => decide (y = a)) with
      | true => exact dedupList_nodup rest
      | false =>
          apply List.Pairwise.cons
          · intro y hy hEq
            have hNotAny : ∀ (ls : List α) (f : α → Bool), ls.any f = false → ∀ z ∈ ls, f z = false := by
              intro ls f
              induction ls with
              | nil => intro _ _ hz; exact False.elim (List.not_mem_nil hz)
              | cons u us ihu =>
                  intro h z hz
                  change (f u || us.any f) = false at h
                  cases hfu : f u with
                  | true => rw [hfu] at h; exact Bool.noConfusion h
                  | false =>
                      rw [hfu] at h
                      cases hz with
                      | head => exact hfu
                      | tail _ h' => exact ihu h z h'
            have hF := hNotAny _ _ hAny y hy
            rw [decide_eq_true_rn hEq.symm] at hF
            exact Bool.noConfusion hF
          · exact dedupList_nodup rest

/-- **Single-root Galois solvability**: if an irreducible polynomial `f ∈ K[X]` has even a single
root `α` in a solvable Galois extension `(M, G_M)`, then any splitting field `S : SplittingFieldData f`
has solvable `S.autGroup`. -/
theorem solvable_of_irred_root_in_galois {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    {f : DensePolynomial K} (hfNz : f.isZero = false)
    (hfIrred : PolyIrreducible f)
    (S : SplittingFieldData f)
    {dM : Nat} {M : FinFieldExt K dM} (G_M : AutoGroup M) (hGalM : G_M.IsGalois)
    {s : Nat} (hSolvM : Action.Trivial (derivedAt G_M.regularAction s))
    (α : AlgElem M.toFinAlgebra) (hRoot : evalPolyAlg f α = 0) :
    Action.Trivial (derivedAt S.autGroup.regularAction s) := by
  have hMChar : CharZeroField (AlgElem M.toFinAlgebra) := charZero_finFieldExt hK M
  -- Deduplicate the `G_M`-orbit of `α`: distinct elements `u : Fin k → M`, all roots of `f`!
  let orbRaw : List (AlgElem M.toFinAlgebra) := List.ofFn fun g : Fin G_M.order => (G_M.aut g).toFun α
  let orb : List (AlgElem M.toFinAlgebra) := dedupList orbRaw
  have hOrbNodup : orb.Nodup := dedupList_nodup orbRaw
  have hMemOrbIff : ∀ z : AlgElem M.toFinAlgebra, z ∈ orb ↔ ∃ g : Fin G_M.order, (G_M.aut g).toFun α = z := by
    intro z
    constructor
    · intro hz
      exact list_ofFn_mem_elim (fun g : Fin G_M.order => (G_M.aut g).toFun α) z ((mem_dedupList_iff orbRaw z).mp hz)
    · intro hEx
      obtain ⟨g, hg⟩ := hEx
      apply (mem_dedupList_iff orbRaw z).mpr
      have hInOfFn : ∀ {n : Nat} (fn : Fin n → AlgElem M.toFinAlgebra) (i : Fin n), fn i ∈ List.ofFn fn := by
        intro n
        induction n with
        | zero => intro _ i; exact Fin.elim0 i
        | succ n ihn =>
            intro fn i
            rw [ofFn_succ]
            cases i using Fin.cases with
            | zero => exact List.mem_cons_self
            | succ j => exact List.mem_cons_of_mem _ (ihn (fun t => fn t.succ) j)
      rw [← hg]; exact hInOfFn (fun g : Fin G_M.order => (G_M.aut g).toFun α) g
  let k := orb.length
  let u : Fin k → AlgElem M.toFinAlgebra := fun i => orb.get i
  have hUInj : ∀ i j : Fin k, i ≠ j → u i ≠ u j := fun i j hij hEq => by
    have hGetInj : ∀ (l : List (AlgElem M.toFinAlgebra)), l.Nodup →
        ∀ a b : Fin l.length, l.get a = l.get b → a = b := by
      intro l
      induction l with
      | nil => intro _ a; exact Fin.elim0 a
      | cons hd tl iht =>
          intro hN a b hE
          cases hN with
          | cons hHead hTail =>
              cases a using Fin.cases with
              | zero =>
                  cases b using Fin.cases with
                  | zero => rfl
                  | succ b' => exact False.elim (hHead (tl.get b') (List.get_mem tl b') hE)
              | succ a' =>
                  cases b using Fin.cases with
                  | zero => exact False.elim (hHead (tl.get a') (List.get_mem tl a') hE.symm)
                  | succ b' => exact congrArg Fin.succ (iht hTail a' b' hE)
    exact hij (hGetInj orb hOrbNodup i j hEq)
  have hURoot : ∀ i : Fin k, evalPolyAlg f (u i) = 0 := fun i => by
    obtain ⟨g, hg⟩ := (hMemOrbIff (u i)).mp (List.get_mem orb i)
    rw [← hg, ← evalPolyAlg_hom (G_M.aut g) f α, hRoot, (G_M.aut g).map_zero]
  -- Form `P(X) = ∏_{i : Fin k} (X - u i) ∈ M[X]`; it is `G_M`-invariant and descends to `PK ∈ K[X]` of degree `k`!
  let P : DensePolynomial (AlgElem M.toFinAlgebra) := polyProdFin fun i : Fin k => monicBinomial 1 (u i)
  have hPNz : P.isZero = false :=
    polyProdFin_isZero_false hMChar _ fun i => (monicBinomial_props hMChar (Nat.le_refl 1) (u i)).1
  have hPDeg : P.natDegree = k := by
    have hGo : ∀ (n : Nat) (bs : Fin n → AlgElem M.toFinAlgebra),
        (polyProdFin fun i : Fin n => monicBinomial 1 (bs i)).isZero = false ∧
        (polyProdFin fun i : Fin n => monicBinomial 1 (bs i)).natDegree = n := by
      intro n
      induction n with
      | zero =>
          intro _
          have h1Nz : (1 : AlgElem M.toFinAlgebra) ≠ 0 := one_ne_zero_of_charZero hMChar
          have hNorm : (DensePolynomial.constant (1 : AlgElem M.toFinAlgebra)).normalize = ⟨[1]⟩ := by
            unfold DensePolynomial.normalize DensePolynomial.constant
            dsimp only
            change (⟨match decide ((1 : AlgElem M.toFinAlgebra) = 0) with | true => _ | false => _⟩ :
              DensePolynomial _) = ⟨[1]⟩
            rw [decide_eq_false_rn h1Nz]
          refine ⟨?_, ?_⟩
          · change (DensePolynomial.constant (1 : AlgElem M.toFinAlgebra)).isZero = false
            unfold DensePolynomial.isZero; rw [hNorm]; rfl
          · change (DensePolynomial.constant (1 : AlgElem M.toFinAlgebra)).natDegree = 0
            unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]; rfl
      | succ n ihn =>
          intro bs
          have h0 := monicBinomial_props hMChar (Nat.le_refl 1) (bs 0)
          have h1 := ihn (fun i => bs i.succ)
          refine ⟨DensePolynomial.isZero_mul_eq_false h0.1 h1.1, ?_⟩
          change (monicBinomial 1 (bs 0) * _).natDegree = n + 1
          rw [charZero_natDegree_mul h0.1 h1.1, h0.2.1, h1.2]; omega0
    exact (hGo k u).2
  have hPInv : ∀ (h : Fin G_M.order) (x : AlgElem M.toFinAlgebra),
      (mapDensePoly (G_M.aut h).toFun P).eval x = P.eval x := fun h x => by
    have hMapProd : ∀ (n : Nat) (fs : Fin n → DensePolynomial (AlgElem M.toFinAlgebra)),
        (mapDensePoly (G_M.aut h).toFun (polyProdFin fs)).eval x =
          ringProdFin fun i => (mapDensePoly (G_M.aut h).toFun (fs i)).eval x := by
      intro n
      induction n with
      | zero =>
          intro _
          change (0 : AlgElem M.toFinAlgebra) * x + (G_M.aut h).toFun 1 = 1
          rw [(G_M.aut h).map_one]; ring1
      | succ n ihn =>
          intro fs
          change evalPolyRing (G_M.aut h).ringMap (fs 0 * polyProdFin (fun i => fs i.succ)) x =
            (mapDensePoly (G_M.aut h).toFun (fs 0)).eval x *
              ringProdFin fun i => (mapDensePoly (G_M.aut h).toFun (fs i.succ)).eval x
          rw [evalPolyRing_mul hMChar]
          exact congrArg ((mapDensePoly (G_M.aut h).toFun (fs 0)).eval x * ·) (ihn (fun i => fs i.succ))
    rw [hMapProd k, eval_polyProdFin]
    have hEach : ∀ i : Fin k, (mapDensePoly (G_M.aut h).toFun (monicBinomial 1 (u i))).eval x =
        x - (G_M.aut h).toFun (u i) := fun i => by
      change evalPolyRing (G_M.aut h).ringMap (monicBinomial 1 (u i)) x = _
      rw [evalPolyRing_monicBinomial (G_M.aut h).ringMap (Nat.le_refl 1), pow_one]; rfl
    have hRhs : ∀ i : Fin k, (monicBinomial 1 (u i)).eval x = x - u i := fun i => by
      rw [eval_monicBinomial (Nat.le_refl 1), pow_one]
    -- `G_M.aut h` permutes `u : Fin k → M`!
    have hPermEx : ∀ (m : Fin G_M.order) (i : Fin k), ∃ j : Fin k, (G_M.aut m).toFun (u i) = u j := fun m i => by
      obtain ⟨g, hg⟩ := (hMemOrbIff (u i)).mp (List.get_mem orb i)
      have hMem : (G_M.aut m).toFun (u i) ∈ orb :=
        (hMemOrbIff _).mpr ⟨G_M.mul m g, by rw [G_M.aut_mul, hg]⟩
      have hExGet : ∀ (l : List (AlgElem M.toFinAlgebra)) (z : AlgElem M.toFinAlgebra),
          z ∈ l → ∃ j : Fin l.length, l.get j = z := by
        intro l z
        induction l with
        | nil => intro hz; exact False.elim (List.not_mem_nil hz)
        | cons a as iha =>
            intro hz
            cases hz with
            | head => exact ⟨0, rfl⟩
            | tail _ h' =>
                obtain ⟨j, hj⟩ := iha h'
                exact ⟨j.succ, hj⟩
      obtain ⟨j, hj⟩ := hExGet orb _ hMem
      exact ⟨j, hj.symm⟩
    let σ (i : Fin k) : Fin k :=
      (findFinMatchRC (fun j : Fin k => (G_M.aut h).toFun (u i) = u j) (hPermEx h i)).val
    let σInv (i : Fin k) : Fin k :=
      (findFinMatchRC (fun j : Fin k => (G_M.aut (G_M.inv h)).toFun (u i) = u j) (hPermEx (G_M.inv h) i)).val
    have hσSpec : ∀ i, (G_M.aut h).toFun (u i) = u (σ i) := fun i =>
      (findFinMatchRC (fun j : Fin k => (G_M.aut h).toFun (u i) = u j) (hPermEx h i)).property
    have hσInvSpec : ∀ i, (G_M.aut (G_M.inv h)).toFun (u i) = u (σInv i) := fun i =>
      (findFinMatchRC (fun j : Fin k => (G_M.aut (G_M.inv h)).toFun (u i) = u j) (hPermEx (G_M.inv h) i)).property
    have hInjU : ∀ a b : Fin k, u a = u b → a = b := fun a b hEq =>
      if hab : a = b then hab else False.elim (hUInj a b hab hEq)
    have hRight : ∀ i, σ (σInv i) = i := fun i => hInjU _ _ (by
      rw [← hσSpec (σInv i), ← hσInvSpec i, ← G_M.aut_mul, G_M.mul_inv, G_M.aut_id])
    have hLeft : ∀ i, σInv (σ i) = i := fun i => hInjU _ _ (by
      rw [← hσInvSpec (σ i), ← hσSpec i, ← G_M.aut_mul, G_M.inv_mul, G_M.aut_id])
    have hEq1 : ringProdFin (fun i => (mapDensePoly (G_M.aut h).toFun (monicBinomial 1 (u i))).eval x) =
        ringProdFin (fun i => x - u (σ i)) := by
      apply ringProdFin_congr_rn; intro i; rw [hEach i, hσSpec i]
    have hEq2 : ringProdFin (fun i => (monicBinomial 1 (u i)).eval x) =
        ringProdFin (fun i => x - u i) := by
      apply ringProdFin_congr_rn; intro i; exact hRhs i
    rw [hEq1, hEq2]
    exact ringProdFin_bijection σ σInv hRight hLeft (fun i => x - u i)
  let desc := descendInvariantPoly hK G_M hGalM P hPNz hPInv
  let PK : DensePolynomial K := desc.val
  have hPKNz : PK.isZero = false := desc.property.1
  have hPKEval : ∀ x : AlgElem M.toFinAlgebra, evalPolyAlg PK x = P.eval x := desc.property.2
  -- Compute `PK.natDegree = k`, and show `f.natDegree = k`!
  have hPKDeg : PK.natDegree = k := by
    let pKM : DensePolynomial (AlgElem M.toFinAlgebra) := mapDensePoly (AlgElem.scalar (A := M.toFinAlgebra)) PK
    have hMapP := mapDensePoly_props_of_inj (AlgElem.scalar (A := M.toFinAlgebra)) AlgElem.scalar_zero
      (fun a ha => M.scalar_injective (by rw [AlgElem.scalar_zero]; exact ha)) PK
    have hNorm : pKM.normalize = P.normalize :=
      charZero_normalize_eq_of_eval_eq hMChar fun t => by
        have h1 : pKM.eval t = evalPolyAlg PK t := by rw [evalPolyAlg_eq_evalPolyRing_rn]; rfl
        rw [h1, hPKEval t]
    have hDeg1 : pKM.natDegree = P.natDegree := by
      rw [← DensePolynomial.natDegree_normalize pKM, hNorm, DensePolynomial.natDegree_normalize]
    rw [← hMapP.2, hDeg1, hPDeg]
  have hPKAlpha : evalPolyAlg PK α = 0 := by
    rw [hPKEval α, eval_polyProdFin]
    have hAlphaInOrb : α ∈ orb := (hMemOrbIff α).mpr ⟨G_M.id, G_M.aut_id α⟩
    have hExGet : ∀ (l : List (AlgElem M.toFinAlgebra)), α ∈ l → ∃ i : Fin l.length, l.get i = α := by
      intro l
      induction l with
      | nil => intro hz; exact False.elim (List.not_mem_nil hz)
      | cons a as iha =>
          intro hz
          cases hz with
          | head => exact ⟨0, rfl⟩
          | tail _ h' =>
              obtain ⟨j, hj⟩ := iha h'
              exact ⟨j.succ, hj⟩
    obtain ⟨i0, hi0⟩ := hExGet orb hAlphaInOrb
    -- `ringProdFin` vanishes at `i0`!
    have hZeroAt : ∀ {n : Nat} (fn : Fin n → AlgElem M.toFinAlgebra) (i : Fin n),
        fn i = 0 → ringProdFin fn = 0 := by
      intro n
      induction n with
      | zero => intro _ i; exact Fin.elim0 i
      | succ n ihn =>
          intro fn i hi
          change fn 0 * ringProdFin (fun j => fn j.succ) = 0
          cases i using Fin.cases with
          | zero => rw [hi, zero_mul]
          | succ j => rw [ihn (fun r => fn r.succ) j hi, mul_zero]
    exact hZeroAt _ i0 (by
      rw [eval_monicBinomial (Nat.le_refl 1), pow_one]
      change α - orb.get i0 = 0; rw [hi0, sub_self])
  -- Since `f` is irreducible and `evalPolyAlg f α = 0` and `evalPolyAlg PK α = 0`, `f | PK`, hence `f.natDegree ≤ k`.
  have hDegLeK : f.natDegree ≤ k := by
    let g := gcd f PK
    have hgNz : g.isZero = false := gcd_isZero_false (Or.inl hfNz)
    have hGAlpha : evalPolyAlg g α = 0 := by
      have hId := charZero_normalize_eq_of_eval_eq hK
        (p := leftCoefficient f PK * f + rightCoefficient f PK * PK)
        (q := g) fun t => by
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
          exact (gcd_eval_identity f PK t).symm
      rw [← evalPolyAlg_normalize g, ← hId, evalPolyAlg_normalize, evalPolyAlg_add,
        evalPolyAlg_mul, evalPolyAlg_mul, hRoot, hPKAlpha, mul_zero, mul_zero, add_zero]
    have hgDegPos : 1 ≤ g.natDegree := by
      by_cases h0 : g.natDegree = 0
      · exfalso
        have hLen : g.normalize.coeffs.length = 1 := by
          have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hgNz
          unfold DensePolynomial.degreeCount at h1; omega0
        cases hCs : g.normalize.coeffs with
        | nil => rw [hCs] at hLen; exact Nat.zero_ne_one hLen
        | cons c rest =>
            cases rest with
            | cons _ _ => rw [hCs] at hLen; cases hLen
            | nil =>
                have hLcEq : g.leadingCoeff = c := by unfold DensePolynomial.leadingCoeff; rw [hCs]; rfl
                have hLcNz : g.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgNz
                have hEv : evalPolyAlg g α = AlgElem.scalar c := by
                  rw [← evalPolyAlg_normalize g]
                  change g.normalize.coeffs.foldl (fun a b => a * α + AlgElem.scalar b) 0 = AlgElem.scalar c
                  rw [hCs]; change 0 * α + AlgElem.scalar c = AlgElem.scalar c; ring1
                rw [hEv] at hGAlpha
                exact hLcNz (hLcEq.trans (M.scalar_injective (by rw [AlgElem.scalar_zero]; exact hGAlpha)))
      · omega0
    let lf := leftFactor f PK
    have hFacF : ∀ x : K, f.eval x = g.eval x * lf.eval x :=
      fun x => leftFactor_eval_identity f PK x
    have hLfNz : lf.isZero = false := by
      cases hZ : lf.isZero with
      | false => rfl
      | true =>
          exfalso
          have hAll0 : ∀ x : K, f.eval x = 0 := fun x => by
            rw [hFacF x, DensePolynomial.eval_eq_zero_of_isZero hZ x, mul_zero]
          have hfZ := charZero_isZero_of_eval_zero hK hAll0
          rw [hfZ] at hfNz; exact Bool.noConfusion hfNz
    have hLfDeg0 : lf.natDegree = 0 :=
      (hfIrred g lf hgNz hLfNz hFacF).resolve_left (by omega0)
    have hFDegEqG : f.natDegree = g.natDegree := by
      have hNorm := charZero_normalize_eq_of_eval_eq hK (q := g * lf) fun t =>
        (hFacF t).trans (DensePolynomial.eval_mul g lf t).symm
      rw [← DensePolynomial.natDegree_normalize f, hNorm, DensePolynomial.natDegree_normalize,
        charZero_natDegree_mul hgNz hLfNz, hLfDeg0, Nat.add_zero]
    let rf := rightFactor f PK
    have hFacPK : ∀ x : K, PK.eval x = g.eval x * rf.eval x :=
      fun x => rightFactor_eval_identity f PK x
    have hRfNz : rf.isZero = false := by
      cases hZ : rf.isZero with
      | false => rfl
      | true =>
          exfalso
          have hAll0 : ∀ x : K, PK.eval x = 0 := fun x => by
            rw [hFacPK x, DensePolynomial.eval_eq_zero_of_isZero hZ x, mul_zero]
          have hPZ := charZero_isZero_of_eval_zero hK hAll0
          rw [hPZ] at hPKNz; exact Bool.noConfusion hPKNz
    have hPKDegEq : PK.natDegree = g.natDegree + rf.natDegree := by
      have hNorm := charZero_normalize_eq_of_eval_eq hK (q := g * rf) fun t =>
        (hFacPK t).trans (DensePolynomial.eval_mul g rf t).symm
      rw [← DensePolynomial.natDegree_normalize PK, hNorm, DensePolynomial.natDegree_normalize,
        charZero_natDegree_mul hgNz hRfNz]
    omega0
  -- Form compositum of `(M, G_M)` with `(S.field, S.autGroup)` via a primitive element of `S.field`!
  let primS := S.autGroup.primitive_element hK S.isGalois (AlgEmbedding.id S.field.toFinAlgebra)
  let mS := primS.minPoly
  let comp := galoisCompositum hK facK G_M hGalM mS primS.minPoly_ne_zero
  let C := comp.split
  have hMSDvdQ : ∃ r : DensePolynomial K, r.isZero = false ∧
      ∀ x : K, comp.poly.eval x = mS.eval x * r.eval x :=
    comp.g_irred_dvd primS.minPoly_ne_zero primS.minPoly_deg_pos primS.minPoly_irred
      ⟨DensePolynomial.constant 1, fun x => by rw [DensePolynomial.eval_constant, mul_one]⟩
  have hExRootMS : ∃ i : Fin comp.poly.natDegree, evalPolyAlg mS (C.roots i) = 0 :=
    Exists.elim hMSDvdQ fun r hr =>
      exists_root_of_dvd_splits hK C.field primS.minPoly_ne_zero primS.minPoly_deg_pos hr.1 hr.2
        C.roots C.splits comp.roots_nodup
  let iMS := findFinMatchRC (fun i : Fin comp.poly.natDegree => evalPolyAlg mS (C.roots i) = 0) hExRootMS
  let homS : AlgHom S.field.toFinAlgebra C.field.toFinAlgebra :=
    (monogenicHom hK mS primS.minPoly_ne_zero primS.minPoly_deg_pos primS.minPoly_irred
      (C.roots iMS.val) iMS.property).comp primS.iso.invHom
  let embS : AlgEmbedding S.field.toFinAlgebra C.field.toFinAlgebra := algEmbeddingOfFieldHom homS
  -- Every root `embS (S.roots j)` of `f` in `C.field` lies in `{comp.emb (u i) | i : Fin k}` (since `k ≥ f.natDegree`)!
  have hRootInEmbM : ∀ j : Fin f.natDegree, ∃ i : Fin k, embS.toFun (S.roots j) = comp.emb.toFun (u i) := by
    intro j
    cases decideExistsFin (fun i : Fin k => embS.toFun (S.roots j) = comp.emb.toFun (u i)) with
    | isTrue hHit => exact hHit
    | isFalse hHit =>
      exfalso
      let imgU : Fin k → AlgElem C.field.toFinAlgebra := fun i => comp.emb.toFun (u i)
      let zs : List (AlgElem C.field.toFinAlgebra) := embS.toFun (S.roots j) :: List.ofFn imgU
      have hImgUInj : ∀ a b : Fin k, a ≠ b → imgU a ≠ imgU b := fun a b hab hEq =>
        hUInj a b hab (comp.emb.injective hEq)
      have hZsNodup : zs.Nodup := by
        apply List.Pairwise.cons
        · intro y hy hEq
          obtain ⟨i, hi⟩ := list_ofFn_mem_elim imgU y hy
          exact hHit ⟨i, hEq.trans hi.symm⟩
        · exact list_ofFn_nodup_of_inj k imgU hImgUInj
      let fC : DensePolynomial (AlgElem C.field.toFinAlgebra) :=
        mapDensePoly (AlgElem.scalar (A := C.field.toFinAlgebra)) f
      have hfCP := mapDensePoly_props_of_inj (AlgElem.scalar (A := C.field.toFinAlgebra)) AlgElem.scalar_zero
        (fun a ha => C.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact ha)) f
      have hfCNz : fC.isZero = false := by rw [hfCP.1, hfNz]
      have hfCDeg : fC.natDegree = f.natDegree := hfCP.2
      have hZsZeros : ∀ z ∈ zs, fC.eval z = 0 := by
        intro z hz
        have hEv : fC.eval z = evalPolyAlg f z := by rw [evalPolyAlg_eq_evalPolyRing_rn]; rfl
        rw [hEv]
        dsimp only [zs] at hz
        cases hz with
        | head =>
            rw [← evalPolyAlg_hom embS.toAlgHom f (S.roots j)]
            have hSR0 : evalPolyAlg f (S.roots j) = 0 := by
              rw [S.splits (S.roots j)]
              have hZeroAt : ∀ {n : Nat} (fn : Fin n → AlgElem S.field.toFinAlgebra) (i : Fin n),
                  fn i = 0 → ringProdFin fn = 0 := by
                intro n
                induction n with
                | zero => intro _ i; exact Fin.elim0 i
                | succ n ihn =>
                    intro fn i hi
                    change fn 0 * ringProdFin (fun r => fn r.succ) = 0
                    cases i using Fin.cases with
                    | zero => rw [hi, zero_mul]
                    | succ r => rw [ihn (fun t => fn t.succ) r hi, mul_zero]
              rw [hZeroAt (fun r => S.roots j - S.roots r) j (sub_self _), mul_zero]
            rw [hSR0, embS.toAlgHom.map_zero]
        | tail _ h' =>
            obtain ⟨i, hi⟩ := list_ofFn_mem_elim imgU z h'
            rw [← hi]; dsimp only [imgU]
            rw [← evalPolyAlg_hom comp.emb.toAlgHom f (u i), hURoot i, comp.emb.toAlgHom.map_zero]
      have hBound := nodup_zeros_length_lt_degreeCount fC hfCNz zs hZsNodup hZsZeros
      change (List.ofFn imgU).length + 1 < fC.degreeCount at hBound
      rw [length_ofFn, ← DensePolynomial.natDegree_add_one_eq_degreeCount hfCNz, hfCDeg] at hBound
      omega0
  -- Hence `H_M := Stab(comp.emb) ≤ Stab(embS)`, so `C.autGroup / H_M` surjects onto `S.autGroup`.
  let HM := C.autGroup.stabilizer comp.emb
  have hNormM : HM.Normal (Subgroup.top C.autGroup.toFinGroup) :=
    stabilizer_normal_of_galois hK G_M hGalM C.autGroup comp.emb
  let qResM := galoisQuotientRestrictionHom hK G_M hGalM C.autGroup comp.emb hNormM
  have hSolvQM : Action.Trivial (derivedAt (HM.quotientGroup hNormM).regularAction s) :=
    FinGroup.solvable_of_injective_hom qResM.val (fun h => qResM.property _ _ h) hSolvM
  let resS := galoisRestrictionHom hK S.autGroup S.isGalois C.autGroup embS
  have hHMLeKerS : ∀ σ : Fin C.autGroup.order, HM.mem σ = true → resS.val.toFun σ = S.autGroup.id := by
    intro σ hσ
    apply (resS.property.2 σ).mpr
    apply (C.autGroup.mem_stabilizer_iff embS σ).mpr
    exact S.gen_unique C.field ((C.autGroup.aut σ).comp embS.toAlgHom) embS.toAlgHom fun j => by
      obtain ⟨i, hi⟩ := hRootInEmbM j
      change (C.autGroup.aut σ).toFun (embS.toFun (S.roots j)) = embS.toFun (S.roots j)
      rw [hi]
      exact (C.autGroup.mem_stabilizer_iff comp.emb σ).mp hσ (u i)
  have hCanonS : ∀ σ : Fin C.autGroup.order, resS.val.toFun (HM.canonRep σ) = resS.val.toFun σ := fun σ => by
    have hMem := HM.canonRep_mem_coset σ
    have hId := hHMLeKerS _ hMem
    rw [resS.val.map_mul, resS.val.map_inv] at hId
    calc resS.val.toFun (HM.canonRep σ)
        = S.autGroup.mul (resS.val.toFun σ)
            (S.autGroup.mul (S.autGroup.inv (resS.val.toFun σ)) (resS.val.toFun (HM.canonRep σ))) := by
              rw [← S.autGroup.mul_assoc, S.autGroup.mul_inv, S.autGroup.id_mul]
      _ = S.autGroup.mul (resS.val.toFun σ) S.autGroup.id := by rw [hId]
      _ = resS.val.toFun σ := S.autGroup.mul_id _
  let qToS : FinGroupHom (HM.quotientGroup hNormM) S.autGroup.toFinGroup :=
    { toFun := fun i => resS.val.toFun (HM.cosetRep i)
      map_mul := fun i j => by
        change resS.val.toFun (HM.cosetRep (HM.cosetIdx (C.autGroup.mul (HM.cosetRep i) (HM.cosetRep j)))) =
          S.autGroup.mul (resS.val.toFun (HM.cosetRep i)) (resS.val.toFun (HM.cosetRep j))
        rw [HM.cosetRep_cosetIdx, hCanonS, resS.val.map_mul] }
  -- Surjectivity of `resS : C.autGroup → S.autGroup` gives surjectivity of `qToS`!
  have hResSSurj : ∀ y : Fin S.autGroup.order, ∃ σ : Fin C.autGroup.order, resS.val.toFun σ = y := by
    let HS := C.autGroup.stabilizer embS
    have hIndexS : HS.index = S.autGroup.order := by
      have hLag := HS.index_mul_card
      have hArt := C.autGroup.artin_card_mul_fixedDim hK HS
      have hOrdC : C.autGroup.order = C.dim := AutoGroup.order_eq_of_isGalois hK C.autGroup C.isGalois
      have hOrdS : S.autGroup.order = S.dim := AutoGroup.order_eq_of_isGalois hK S.autGroup S.isGalois
      have hDimS : S.dim = C.autGroup.fixedDim HS := C.autGroup.dim_eq_fixedDim_stabilizer hK C.isGalois embS
      rw [hOrdC, Nat.mul_comm] at hLag
      have h1 := Nat.eq_of_mul_eq_mul_left HS.card_pos (hLag.trans hArt.symm)
      rw [hOrdS, hDimS]; exact h1
    let fCast : Fin S.autGroup.order → Fin S.autGroup.order :=
      fun a => resS.val.toFun (HS.cosetRep ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hIndexS.symm⟩)
    have hfInj : ∀ a b : Fin S.autGroup.order, fCast a = fCast b → a = b := fun a b hEq => by
      let ia : Fin HS.index := ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hIndexS.symm⟩
      let ib : Fin HS.index := ⟨b.val, Nat.lt_of_lt_of_eq b.isLt hIndexS.symm⟩
      have hDiffId : resS.val.toFun (C.autGroup.mul (C.autGroup.inv (HS.cosetRep ia)) (HS.cosetRep ib)) =
          S.autGroup.id := by
        rw [resS.val.map_mul, resS.val.map_inv]
        change S.autGroup.mul (S.autGroup.inv (fCast a)) (fCast b) = S.autGroup.id
        rw [hEq, S.autGroup.inv_mul]
      have hMem : HS.mem (C.autGroup.mul (C.autGroup.inv (HS.cosetRep ia)) (HS.cosetRep ib)) = true :=
        (resS.property.2 _).mp hDiffId
      have hIdxEq : HS.cosetIdx (HS.cosetRep ia) = HS.cosetIdx (HS.cosetRep ib) :=
        (HS.cosetIdx_eq_iff _ _).mpr hMem
      have hia := HS.cosetIdx_cosetRep ia
      have hib := HS.cosetIdx_cosetRep ib
      rw [hia, hib] at hIdxEq
      exact Fin.ext (congrArg (Fin.val (n := HS.index)) hIdxEq)
    intro y
    cases decideExistsFin (fun a : Fin S.autGroup.order => fCast a = y) with
    | isTrue hHit =>
        obtain ⟨a, ha⟩ := hHit
        exact ⟨HS.cosetRep ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hIndexS.symm⟩, ha⟩
    | isFalse hHit =>
        exfalso
        let hasPre (z : Fin S.autGroup.order) : Bool :=
          anyFin (fun a : Fin S.autGroup.order => decide (fCast a = z))
        have hIff : ∀ z, hasPre z = true ↔ ∃ a, fCast a = z := fun z =>
          ⟨fun h => Exists.elim (anyFin_eq_true.mp h) fun a ha => ⟨a, of_decide_eq_true ha⟩,
           fun h => Exists.elim h fun a ha => anyFin_eq_true.mpr ⟨a, decide_eq_true_rn ha⟩⟩
        have hCount : countFin hasPre = S.autGroup.order := by
          let bwd (z : Fin S.autGroup.order) : Fin S.autGroup.order :=
            if h : hasPre z = true then (findFinMatchRC (fun a => fCast a = z) ((hIff z).mp h)).val else y
          have hBij := countFin_eq_of_bij (p := fun _ => true) (q := hasPre) fCast bwd
            (fun a _ => (hIff (fCast a)).mpr ⟨a, rfl⟩) (fun _ _ => rfl)
            (fun a _ => by
              dsimp only [bwd]
              have hT : hasPre (fCast a) = true := (hIff (fCast a)).mpr ⟨a, rfl⟩
              rw [dite_eq_left hT]
              exact hfInj _ _ (findFinMatchRC (fun t => fCast t = fCast a) ((hIff (fCast a)).mp hT)).property)
            (fun z hz => by
              dsimp only [bwd]; rw [dite_eq_left hz]
              exact (findFinMatchRC (fun t => fCast t = z) ((hIff z).mp hz)).property)
          rw [← hBij, countFin_true]
        have hNot : hasPre y = false := by
          cases h : hasPre y with
          | false => rfl
          | true => exact False.elim (hHit ((hIff y).mp h))
        have hLt := countFin_lt_of_extra (p := hasPre) (q := fun _ => true) (fun _ _ => rfl) y hNot rfl
        rw [hCount, countFin_true] at hLt
        exact Nat.lt_irrefl _ hLt
  have hQToSSurj : ∀ y : Fin S.autGroup.order, ∃ i : Fin (HM.quotientGroup hNormM).order, qToS.toFun i = y := by
    intro y
    obtain ⟨σ, hσ⟩ := hResSSurj y
    refine ⟨HM.cosetIdx σ, ?_⟩
    change resS.val.toFun (HM.cosetRep (HM.cosetIdx σ)) = y
    rw [HM.cosetRep_cosetIdx, hCanonS, hσ]
  exact FinGroup.solvable_of_surjective_hom qToS hQToSSurj hSolvQM

/-- **Single-root necessity for `PureRadicalTower`**: if an irreducible polynomial `f ∈ K[X]` has
a root in *any* `PureRadicalTower K h r A`, then its splitting field's Galois group is solvable. -/
theorem solvable_of_irred_root_in_pureRadicalTower {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    {f : DensePolynomial K} (hfNz : f.isZero = false)
    (hfIrred : PolyIrreducible f)
    (S : SplittingFieldData f)
    {h r : Nat} {A : FinAlgebra K r} (T : PureRadicalTower K h r A)
    (α : AlgElem A) (hRoot : evalPolyAlg f α = 0) :
    ∃ s : Nat, Action.Trivial (derivedAt S.autGroup.regularAction s) :=
  let fh := pureRadicalTower_to_fieldRadicalTower hK facK T
  let cl := fieldRadicalTower_solvable_galois_closure hK facK fh.tower
  let αM : AlgElem cl.field.toFinAlgebra := cl.emb.toFun (fh.hom.toFun α)
  have hRootM : evalPolyAlg f αM = 0 := by
    dsimp only [αM]
    rw [← evalPolyAlg_hom cl.emb.toAlgHom f, ← evalPolyAlg_hom fh.hom f,
      hRoot, fh.hom.map_zero, cl.emb.toAlgHom.map_zero]
  ⟨cl.depth, solvable_of_irred_root_in_galois hK facK hfNz hfIrred S
    cl.autGroup cl.isGalois cl.solvable αM hRootM⟩

end Purelib.Algebra.Galois
