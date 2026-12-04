module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.LagrangeResolvent
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.Galois.NormalBasis
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-!
# Constructive Kummer descent: solvable Galois extensions embed into pure radical towers

Assembles quotient-free pure radical towers, prime-cyclic solvable series,
deterministic normal bases, Lagrange resolvents, and base-changed rational
cyclotomic towers into the general constructive converse to Abel–Ruffini:
every finite solvable Galois extension `L / K` over any characteristic-zero
explicit field `K` embeds into an explicit denominator-free `PureRadicalTower`
over `K`, and every polynomial `f ∈ K[X]` splitting in `L` splits completely
inside that radical tower algebra.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Every pure radical tower algebra over a commutative ring has an explicit coordinate
of `1` equal to `1 : K`, guaranteeing injectivity of `tensorInl` and `tensorInr`. -/
def PureRadicalTower.exists_one_coord {K : Type*} [CommRing K] :
    {h r : Nat} → {A : FinAlgebra K r} → PureRadicalTower K h r A →
    { j0 : Fin r // A.one j0 = 1 }
  | 0, 1, _, .nil =>
      ⟨⟨0, Nat.zero_lt_one⟩, by
        unfold baseAlg; dsimp only
        exact vectorOfFn_apply _ ⟨0, Nat.zero_lt_one⟩⟩
  | _ + 1, _, _, .snoc (A := B) base deg hDeg rad => by
      obtain ⟨j0, hj0⟩ := PureRadicalTower.exists_one_coord base
      have hDegPos : 0 < deg := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hDeg
      refine ⟨pairIdx ⟨0, hDegPos⟩ j0, ?_⟩
      have hOne : (1 : AlgElem (radicalStepAlg B deg hDegPos rad)) =
          (radicalBaseIncl B deg hDegPos rad).toFun 1 :=
        (radicalBaseIncl B deg hDegPos rad).map_one.symm
      change (1 : AlgElem (radicalStepAlg B deg hDegPos rad)).val (pairIdx ⟨0, hDegPos⟩ j0) = 1
      rw [hOne]
      unfold radicalBaseIncl; dsimp only
      rw [unflattenVec_pairIdx]
      change (if (0 : Nat) = 0 then (1 : AlgElem B).val else vecZero _) j0 = 1
      rw [ite_eq_left rfl, AlgElem.one_val, hj0]

/-- **Constructive Solvable-Galois Sufficiency Theorem**:
Given any finite Galois extension `L / K` over a characteristic-zero explicit field `K`
(`hK : CharZeroField K`, `L : FinFieldExt K N`, `G : AutoGroup L`, `G.IsGalois`) whose
Galois group is solvable (`Action.Trivial (derivedAt G.regularAction d)`), constructively
builds an explicit denominator-free `PureRadicalTower K h r A` over `K` (with prime-degree
radical stages) and an injective `K`-algebra embedding `ι : L ↪ A`. -/
def solvable_galois_radical_tower {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {N : Nat} (L : FinFieldExt K N)
    (G : AutoGroup L) (hGal : G.IsGalois)
    {d : Nat} (hSolv : Action.Trivial (derivedAt G.regularAction d)) :
    Σ (h r : Nat) (A : FinAlgebra K r),
      PureRadicalTower K h r A × AlgEmbedding L.toFinAlgebra A := by
  let chain := Subgroup.solvablePrimeChain G.toFinGroup hSolv
  let cyc := cyclotomicTowerForPrimesOver hK chain.primes chain.primes_prime
  let Z := cyc.2.2.1
  let TZ := cyc.2.2.2.1
  let roots := cyc.2.2.2.2
  let isoStart : AlgIso (tensorAlg (G.fixedField hK (Subgroup.top G.toFinGroup)).toFinAlgebra Z) Z :=
    (tensorIsoLeft (G.fixedFieldTopIso hK hGal).symm Z).trans (tensorBaseLeftIso Z)
  let res := extendTowerAlongChain hK G Z chain TZ isoStart roots
  let A := res.2.2.1
  let TA := res.2.2.2.1
  let isoBot := res.2.2.2.2
  let botIso := (G.fixedFieldBotIso hK).symm
  let inlHom := tensorInl (G.fixedField hK (Subgroup.bot G.toFinGroup)).toFinAlgebra Z
  let hom : AlgHom L.toFinAlgebra A := isoBot.toHom.comp (inlHom.comp botIso.toHom)
  have hZ1 := PureRadicalTower.exists_one_coord TZ
  have hInj : ∀ {x y : AlgElem L.toFinAlgebra}, hom.toFun x = hom.toFun y → x = y := fun {x y} hEq => by
    have h1 : inlHom.toFun (botIso.toHom.toFun x) = inlHom.toFun (botIso.toHom.toFun y) := by
      have hInv := congrArg isoBot.invHom.toFun hEq
      change isoBot.invHom.toFun (isoBot.toHom.toFun (inlHom.toFun (botIso.toHom.toFun x))) =
        isoBot.invHom.toFun (isoBot.toHom.toFun (inlHom.toFun (botIso.toHom.toFun y))) at hInv
      rw [isoBot.left_inv, isoBot.left_inv] at hInv
      exact hInv
    have h2 : botIso.toHom.toFun x = botIso.toHom.toFun y :=
      tensorInl_injective _ Z hZ1.property h1
    have h3 := congrArg botIso.invHom.toFun h2
    rw [botIso.left_inv, botIso.left_inv] at h3
    exact h3
  exact ⟨res.1, res.2.1, A, TA,
    { toAlgHom := hom
      injective := hInj }⟩

/-- Evaluate a descending list of algebra coefficients `cs : List (AlgElem A)` at `x : AlgElem A`. -/
@[expose] def evalRingCoeffs {R : Type*} [CommRing R] (cs : List R) (x : R) : R :=
  cs.foldl (fun acc c => acc * x + c) 0

/-- Evaluating mapped scalar coefficients with `evalRingCoeffs` agrees with `evalPolyAlgCoeffs`. -/
theorem evalRingCoeffs_map_scalar {K : Type*} [Purelib.Algebra.Field.ExplicitField K]
    {d : Nat} {A : FinAlgebra K d} (cs : List K) (x : AlgElem A) :
    evalRingCoeffs (cs.map (AlgElem.scalar (A := A))) x = evalPolyAlgCoeffs cs x := by
  unfold evalRingCoeffs evalPolyAlgCoeffs
  have hGo : ∀ (ls : List K) (acc : AlgElem A),
      (ls.map (AlgElem.scalar (A := A))).foldl (fun acc c => acc * x + c) acc =
        ls.foldl (fun acc c => acc * x + AlgElem.scalar c) acc := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons c rest ih => intro acc; exact ih (acc * x + AlgElem.scalar c)
  exact hGo cs 0

private theorem evalRingCoeffs_add {R : Type*} [CommRing R] (x : R) :
    ∀ (cs : List R) (acc1 acc2 : R),
      cs.foldl (fun acc c => acc * x + c) (acc1 + acc2) =
        cs.foldl (fun acc c => acc * x + c) acc1 + acc2 * x ^ cs.length
  | [], acc1, acc2 => by
      change acc1 + acc2 = acc1 + acc2 * x ^ 0
      rw [pow_zero, mul_one]
  | c :: rest, acc1, acc2 => by
      change rest.foldl _ ((acc1 + acc2) * x + c) =
        rest.foldl _ (acc1 * x + c) + acc2 * x ^ (rest.length + 1)
      have hStep : (acc1 + acc2) * x + c = (acc1 * x + c) + acc2 * x := by ring1
      rw [hStep, evalRingCoeffs_add x rest, pow_succ]; ring1

/-- Horner step for a prepended leading coefficient in `evalRingCoeffs`. -/
theorem evalRingCoeffs_cons {R : Type*} [CommRing R] (c : R) (cs : List R) (x : R) :
    evalRingCoeffs (c :: cs) x = c * x ^ cs.length + evalRingCoeffs cs x := by
  unfold evalRingCoeffs
  change cs.foldl _ (0 * x + c) = c * x ^ cs.length + cs.foldl _ 0
  rw [zero_mul, zero_add]
  have h := evalRingCoeffs_add x cs 0 c
  rw [zero_add] at h
  rw [h, add_comm]

private theorem evalRingCoeffs_scale {R : Type*} [CommRing R] (s : R) (cs : List R) (x : R) :
    evalRingCoeffs (cs.map (s * ·)) x = s * evalRingCoeffs cs x := by
  induction cs with
  | nil => exact (mul_zero s).symm
  | cons c rest ih =>
      rw [List.map_cons, evalRingCoeffs_cons, evalRingCoeffs_cons,
        Purelib.Data.List.Map.length_map, ih]
      ring1

/-- Multiply a descending polynomial coefficient list by `(X - r)`. -/
@[expose] def mulLinearCoeffs {R : Type*} [CommRing R] (r : R) (cs : List R) : List R :=
  let rec go : R → List R → List R
    | prev, [] => [-(r * prev)]
    | prev, c :: rest => (c - r * prev) :: go c rest
  go 0 cs

private theorem mulLinearCoeffs_go_map {K : Type*} [CommRing K] {d1 d2 : Nat}
    {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    (φ : AlgHom A1 A2) (r : AlgElem A1) :
    ∀ (prev : AlgElem A1) (cs : List (AlgElem A1)),
      (mulLinearCoeffs.go r prev cs).map φ.toFun =
        mulLinearCoeffs.go (φ.toFun r) (φ.toFun prev) (cs.map φ.toFun)
  | prev, [] => by
      change [φ.toFun (-(r * prev))] = [-(φ.toFun r * φ.toFun prev)]
      rw [φ.map_neg, φ.map_mul]
  | prev, c :: rest => by
      change φ.toFun (c - r * prev) :: (mulLinearCoeffs.go r c rest).map φ.toFun =
        (φ.toFun c - φ.toFun r * φ.toFun prev) ::
          mulLinearCoeffs.go (φ.toFun r) (φ.toFun c) (rest.map φ.toFun)
      rw [φ.map_sub, φ.map_mul, mulLinearCoeffs_go_map φ r c rest]

private theorem mulLinearCoeffs_map {K : Type*} [CommRing K] {d1 d2 : Nat}
    {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    (φ : AlgHom A1 A2) (r : AlgElem A1) (cs : List (AlgElem A1)) :
    (mulLinearCoeffs r cs).map φ.toFun = mulLinearCoeffs (φ.toFun r) (cs.map φ.toFun) := by
  unfold mulLinearCoeffs
  rw [mulLinearCoeffs_go_map φ r 0 cs, φ.map_zero]

private theorem mulLinearCoeffs_go_length {R : Type*} [CommRing R] (r : R) :
    ∀ (prev : R) (cs : List R), (mulLinearCoeffs.go r prev cs).length = cs.length + 1
  | _, [] => rfl
  | _, c :: rest => by
      change (mulLinearCoeffs.go r c rest).length + 1 = rest.length + 1 + 1
      rw [mulLinearCoeffs_go_length r c rest]

private theorem evalRingCoeffs_mulLinearCoeffs_go {R : Type*} [CommRing R] (r x : R) :
    ∀ (prev : R) (cs : List R),
      evalRingCoeffs (mulLinearCoeffs.go r prev cs) x =
        evalRingCoeffs cs x * (x - r) - r * prev * x ^ cs.length
  | prev, [] => by
      change evalRingCoeffs [-(r * prev)] x = 0 * (x - r) - r * prev * x ^ 0
      rw [evalRingCoeffs_cons, List.length_nil, pow_zero, mul_one, zero_mul]
      change -(r * prev) + 0 = 0 - r * prev * 1
      ring1
  | prev, c :: rest => by
      change evalRingCoeffs ((c - r * prev) :: mulLinearCoeffs.go r c rest) x = _
      rw [evalRingCoeffs_cons, mulLinearCoeffs_go_length,
        evalRingCoeffs_mulLinearCoeffs_go r x c rest, evalRingCoeffs_cons, List.length_cons, pow_succ]
      ring1

/-- Descending coefficients of the monic polynomial `∏_{i : Fin n} (X - rs i)` over `R`. -/
@[expose] def prodLinearCoeffs {R : Type*} [CommRing R] : {n : Nat} → (Fin n → R) → List R
  | 0, _ => [1]
  | _ + 1, rs => mulLinearCoeffs (rs 0) (prodLinearCoeffs fun i => rs i.succ)

theorem prodLinearCoeffs_map {K : Type*} [CommRing K] {d1 d2 n : Nat}
    {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    (φ : AlgHom A1 A2) (rs : Fin n → AlgElem A1) :
    (prodLinearCoeffs rs).map φ.toFun = prodLinearCoeffs (fun i => φ.toFun (rs i)) := by
  induction n with
  | zero =>
      change [φ.toFun 1] = [1]
      rw [φ.map_one]
  | succ n ih =>
      unfold prodLinearCoeffs
      rw [mulLinearCoeffs_map, ih (fun i => rs i.succ)]

theorem evalRingCoeffs_prodLinearCoeffs {R : Type*} [CommRing R] {n : Nat}
    (rs : Fin n → R) (x : R) :
    evalRingCoeffs (prodLinearCoeffs rs) x = prodFin (fun i => x - rs i) := by
  induction n with
  | zero =>
      change evalRingCoeffs [1] x = 1
      rw [evalRingCoeffs_cons, List.length_nil, pow_zero, mul_one]
      exact add_zero 1
  | succ n ih =>
      unfold prodLinearCoeffs prodFin
      unfold mulLinearCoeffs
      rw [evalRingCoeffs_mulLinearCoeffs_go, ih (fun i => rs i.succ)]
      ring1

private theorem evalRingCoeffs_map_dropWhile_zero {K : Type*} [CommRing K] {d1 d2 : Nat}
    {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2} [DecidableEq (AlgElem A1)]
    (φ : AlgHom A1 A2) (cs : List (AlgElem A1)) (x : AlgElem A2) :
    evalRingCoeffs ((cs.dropWhile (fun c => decide (c = 0))).map φ.toFun) x =
      evalRingCoeffs (cs.map φ.toFun) x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      by_cases hc : c = 0
      · subst hc
        have hDrop : ((0 : AlgElem A1) :: rest).dropWhile (fun y => decide (y = 0)) =
            rest.dropWhile (fun y => decide (y = 0)) := by
          change (match decide ((0 : AlgElem A1) = 0) with
            | true => rest.dropWhile (fun y => decide (y = 0))
            | false => (0 : AlgElem A1) :: rest) = _
          rw [decide_eq_true rfl]
        rw [hDrop, ih, List.map_cons, evalRingCoeffs_cons, φ.map_zero, zero_mul, zero_add]
      · have hDrop : (c :: rest).dropWhile (fun y => decide (y = 0)) = c :: rest := by
          change (match decide (c = 0) with
            | true => rest.dropWhile (fun y => decide (y = 0))
            | false => c :: rest) = _
          rw [decide_eq_false hc]
        rw [hDrop]

/-- **Polynomial Roots Corollary**:
Every polynomial `f ∈ K[X]` whose roots `roots : Fin n → AlgElem L.toFinAlgebra`
lie in a solvable Galois extension `(L, G)` over a characteristic-zero explicit field `K`
has those exact roots (preserving distinctness) inside the pure radical tower algebra `A`
produced by `solvable_galois_radical_tower`. -/
theorem solvable_galois_roots_in_radical_tower {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {N n : Nat} (L : FinFieldExt K N)
    (G : AutoGroup L) (hGal : G.IsGalois)
    {d : Nat} (hSolv : Action.Trivial (derivedAt G.regularAction d))
    (f : DensePolynomial K) (roots : Fin n → AlgElem L.toFinAlgebra)
    (hRoots : ∀ i : Fin n, evalPolyAlg f (roots i) = 0) :
    let res := solvable_galois_radical_tower hK L G hGal hSolv
    let ι := res.2.2.2.2
    (∀ i : Fin n, evalPolyAlg f (ι.toFun (roots i)) = 0) ∧
    (∀ i j : Fin n, ι.toFun (roots i) = ι.toFun (roots j) → roots i = roots j) := by
  let res := solvable_galois_radical_tower hK L G hGal hSolv
  let ι := res.2.2.2.2
  refine ⟨fun i => ?_, fun i j hEq => ι.injective hEq⟩
  rw [← evalPolyAlg_hom ι.toAlgHom f (roots i), hRoots i, ι.toAlgHom.map_zero]

private theorem dropWhile_zero_map_of_embedding {K : Type*} [CommRing K] {d1 d2 : Nat}
    {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    [DecidableEq (AlgElem A1)] [DecidableEq (AlgElem A2)]
    (ι : AlgEmbedding A1 A2) (cs : List (AlgElem A1)) :
    (cs.map ι.toFun).dropWhile (fun c => decide (c = 0)) =
      (cs.dropWhile (fun c => decide (c = 0))).map ι.toFun := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      by_cases hc : c = 0
      · subst hc
        have h1 : (0 : AlgElem A1) :: rest |> fun ls => ls.dropWhile (fun y => decide (y = 0)) =
            rest.dropWhile (fun y => decide (y = 0)) := by
          change (match decide ((0 : AlgElem A1) = 0) with
            | true => rest.dropWhile (fun y => decide (y = 0))
            | false => (0 : AlgElem A1) :: rest) = _
          rw [decide_eq_true rfl]
        have h2 : (ι.toFun 0 :: rest.map ι.toFun).dropWhile (fun y => decide (y = 0)) =
            (rest.map ι.toFun).dropWhile (fun y => decide (y = 0)) := by
          rw [ι.toAlgHom.map_zero]
          change (match decide ((0 : AlgElem A2) = 0) with
            | true => (rest.map ι.toFun).dropWhile (fun y => decide (y = 0))
            | false => (0 : AlgElem A2) :: rest.map ι.toFun) = _
          rw [decide_eq_true rfl]
        rw [List.map_cons, h2, ih]
        dsimp only at h1
        rw [h1]
      · have hImgNz : ι.toFun c ≠ 0 := fun hZ =>
          hc (ι.injective (hZ.trans ι.toAlgHom.map_zero.symm))
        have h1 : (c :: rest).dropWhile (fun y => decide (y = 0)) = c :: rest := by
          change (match decide (c = 0) with
            | true => rest.dropWhile (fun y => decide (y = 0))
            | false => c :: rest) = _
          rw [decide_eq_false hc]
        have h2 : (ι.toFun c :: rest.map ι.toFun).dropWhile (fun y => decide (y = 0)) =
            ι.toFun c :: rest.map ι.toFun := by
          change (match decide (ι.toFun c = 0) with
            | true => (rest.map ι.toFun).dropWhile (fun y => decide (y = 0))
            | false => ι.toFun c :: rest.map ι.toFun) = _
          rw [decide_eq_false hImgNz]
        rw [List.map_cons, h2, h1, List.map_cons]

/-- Normalized coefficient identity inside the radical tower algebra `A` induced by pointwise
polynomial splitting in a solvable Galois extension `(L, G)`. -/
theorem solvable_galois_splits_norm_coeffs {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {N n : Nat} (L : FinFieldExt K N)
    (G : AutoGroup L) (hGal : G.IsGalois)
    {d : Nat} (hSolv : Action.Trivial (derivedAt G.regularAction d))
    (f : DensePolynomial K) (lead : K) (roots : Fin n → AlgElem L.toFinAlgebra)
    (hSplit : ∀ x : AlgElem L.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar lead * prodFin (fun i => x - roots i)) :
    let res := solvable_galois_radical_tower hK L G hGal hSolv
    let A := res.2.2.1
    let ι := res.2.2.2.2
    (f.coeffs.map (AlgElem.scalar (A := A))).dropWhile (fun c => decide (c = 0)) =
      ((prodLinearCoeffs fun i => ι.toFun (roots i)).map (AlgElem.scalar lead * ·)).dropWhile
        (fun c => decide (c = 0)) := by
  let res := solvable_galois_radical_tower hK L G hGal hSolv
  let A := res.2.2.1
  let ι := res.2.2.2.2
  let p : DensePolynomial (AlgElem L.toFinAlgebra) :=
    ⟨f.coeffs.map (AlgElem.scalar (A := L.toFinAlgebra))⟩
  let q : DensePolynomial (AlgElem L.toFinAlgebra) :=
    ⟨(prodLinearCoeffs roots).map (AlgElem.scalar lead * ·)⟩
  have hEvalL : ∀ x : AlgElem L.toFinAlgebra, p.eval x = q.eval x := fun x => by
    change evalRingCoeffs (f.coeffs.map (AlgElem.scalar (A := L.toFinAlgebra))) x =
      evalRingCoeffs ((prodLinearCoeffs roots).map (AlgElem.scalar lead * ·)) x
    rw [evalRingCoeffs_map_scalar, evalRingCoeffs_scale, evalRingCoeffs_prodLinearCoeffs]
    exact hSplit x
  have hNormEq : p.normalize.coeffs = q.normalize.coeffs :=
    congrArg DensePolynomial.coeffs (charZero_normalize_eq_of_eval_eq (charZero_finFieldExt hK L) hEvalL)
  have hLMap : f.coeffs.map (AlgElem.scalar (A := A)) = p.coeffs.map ι.toFun := by
    dsimp only [p]
    induction f.coeffs with
    | nil => rfl
    | cons c rest ih =>
        rw [List.map_cons, List.map_cons, List.map_cons, ih, ι.toAlgHom.map_scalar]
  have hRMap : q.coeffs.map ι.toFun =
      (prodLinearCoeffs fun i => ι.toFun (roots i)).map (AlgElem.scalar lead * ·) := by
    dsimp only [q]
    rw [← prodLinearCoeffs_map ι.toAlgHom roots]
    induction prodLinearCoeffs roots with
    | nil => rfl
    | cons c rest ih =>
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          ι.toAlgHom.map_mul, ι.toAlgHom.map_scalar, ih]
  dsimp only
  rw [hLMap, ← hRMap, dropWhile_zero_map_of_embedding ι p.coeffs,
    dropWhile_zero_map_of_embedding ι q.coeffs]
  exact congrArg (List.map ι.toFun) hNormEq

/-- **Polynomial Splitting Corollary**:
If a polynomial `f ∈ K[X]` over a characteristic-zero explicit field `K` splits pointwise
in a solvable Galois extension `(L, G)` as `evalPolyAlg f x = lead · ∏_{i : Fin n} (x - roots i)`
for all `x ∈ L`, then `f` splits completely inside the pure radical tower algebra `A`
produced by `solvable_galois_radical_tower`: for every `x : AlgElem A`,
`evalPolyAlg f x = AlgElem.scalar lead * ∏_{i : Fin n} (x - ι (roots i))`,
every `ι (roots i)` is a root of `f`, and root distinctness is preserved. -/
theorem solvable_galois_splits_in_radical_tower {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {N n : Nat} (L : FinFieldExt K N)
    (G : AutoGroup L) (hGal : G.IsGalois)
    {d : Nat} (hSolv : Action.Trivial (derivedAt G.regularAction d))
    (f : DensePolynomial K) (lead : K) (roots : Fin n → AlgElem L.toFinAlgebra)
    (hSplit : ∀ x : AlgElem L.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar lead * prodFin (fun i => x - roots i)) :
    let res := solvable_galois_radical_tower hK L G hGal hSolv
    let A := res.2.2.1
    let ι := res.2.2.2.2
    (∀ x : AlgElem A, evalPolyAlg f x = AlgElem.scalar lead * prodFin (fun i => x - ι.toFun (roots i))) ∧
    (∀ i : Fin n, evalPolyAlg f (ι.toFun (roots i)) = 0) ∧
    (∀ i j : Fin n, ι.toFun (roots i) = ι.toFun (roots j) → roots i = roots j) := by
  let res := solvable_galois_radical_tower hK L G hGal hSolv
  let A := res.2.2.1
  let ι := res.2.2.2.2
  have hNorm := solvable_galois_splits_norm_coeffs hK L G hGal hSolv f lead roots hSplit
  have hDropId : ∀ (cs : List (AlgElem A)) (x : AlgElem A),
      evalRingCoeffs (cs.dropWhile (fun c => decide (c = 0))) x = evalRingCoeffs cs x := fun cs x => by
    have h := evalRingCoeffs_map_dropWhile_zero (AlgHom.id A) cs x
    have hMapId : ∀ (ls : List (AlgElem A)), ls.map (AlgHom.id A).toFun = ls := fun ls => by
      induction ls with
      | nil => rfl
      | cons a tl ih => rw [List.map_cons, ih]; rfl
    rwa [hMapId, hMapId] at h
  have hEval : ∀ x : AlgElem A,
      evalPolyAlg f x = AlgElem.scalar lead * prodFin (fun i => x - ι.toFun (roots i)) := fun x => by
    unfold evalPolyAlg
    rw [← evalRingCoeffs_map_scalar, ← hDropId _ x, hNorm, hDropId _ x,
      evalRingCoeffs_scale, evalRingCoeffs_prodLinearCoeffs]
  refine ⟨hEval, fun i => ?_, fun i j hEq => ι.injective hEq⟩
  rw [hEval (ι.toFun (roots i))]
  have hProd0 : ∀ {m : Nat} (g : Fin m → AlgElem A) (j : Fin m), g j = 0 → prodFin g = 0 := by
    intro m
    induction m with
    | zero => intro _ j _; exact Fin.elim0 j
    | succ m ih =>
        intro g j hj
        unfold prodFin
        cases j using Fin.cases with
        | zero => rw [hj, zero_mul]
        | succ j' => rw [ih (fun k => g k.succ) j' hj, mul_zero]
  rw [hProd0 _ i (sub_self _), mul_zero]

end Purelib.Algebra.Galois

end
