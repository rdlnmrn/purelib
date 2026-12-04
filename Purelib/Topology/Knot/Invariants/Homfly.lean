module

public import Purelib.Polynomial.Laurent.BivariateInt
public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Word.Writhe
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Invariants.Homfly.Hecke
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive HOMFLY-PT and Conway polynomials via the Ocneanu Markov trace

Defines the exact recursive Ocneanu Markov trace `ocneanuTrace`, the bivariate HOMFLY-PT
polynomial `homflyPoly`, and the Conway polynomial `conwayPoly` on top of
`Homfly.Hecke`. Proves full Artin invariance, oriented HOMFLY-PT and Conway skein relations,
unknot/unlink formulas, and `v`-support bounds for the Morton–Franks–Williams inequality.
-/

namespace Purelib.Topology.Knot.Invariants.Homfly

open Purelib.Data.List
open Purelib.Data.List.Nat.Order
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.BivariateInt
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Invariants.Homfly.Hecke

public section

/-! ## Exact recursive Ocneanu Markov trace, HOMFLY-PT, and Conway polynomials -/

/-- Find the index of `target` in `p` (returns `p.length` if absent). -/
@[expose] def findIndex (target : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => if a = target then 0 else findIndex target rest + 1

/-- Delete the first occurrence of `target` from `p`. -/
@[expose] def deleteVal (target : Nat) : List Nat → List Nat
  | [] => []
  | a :: rest => if a = target then rest else a :: deleteVal target rest

/-- Apply descending Hecke generators `g_{start}, g_{start - 1}, ..., g_{stop}` (for `stop ≤ start`)
on the right to `x : HeckeElem`. -/
@[expose] def applyDescendingGens : Nat → Nat → HeckeElem → HeckeElem
  | 0, _, x => x
  | count + 1, idx, x => applyDescendingGens count (idx - 1) (heckeGenPos idx x)

/-- Ocneanu Markov trace parameter `μ = (v⁻¹ - v) · z⁻¹ ∈ BivLaurentInt`. -/
@[expose] def ocneanuMu : BivLaurentInt :=
  BivariateInt.mul (BivariateInt.sub (vPow (-1)) (vPow 1)) (zPow (-1))

/-- Exact recursive Ocneanu Markov trace `τ_n : HeckeElem → BivLaurentInt` on `H_n(v, z)`:
- `τ_0 = 0`,
- `τ_1(c · T_{[0]}) = c`,
- for `n = m + 1` (`m ≥ 1`), on each basis permutation `p` with `p(k) = m`:
  - if `k = m`: `μ · τ_m(T_{p'})`,
  - if `k < m`: `v⁻¹ · τ_m(T_{deleteVal m p} · g_{m-2} · ... · g_k)`. -/
@[expose] def ocneanuTrace : Nat → HeckeElem → BivLaurentInt
  | 0, _ => BivariateInt.zero
  | 1, x => x.terms.foldl (fun acc t => BivariateInt.add acc t.2) BivariateInt.zero
  | m + 1, x =>
      x.terms.foldl (fun acc t =>
        let p := t.1
        let c := t.2
        let k := findIndex m p
        let termTrace :=
          if k = m then
            BivariateInt.mul ocneanuMu (ocneanuTrace m (heckeBasis (deleteVal m p)))
          else
            let alpha := deleteVal m p
            let count := m - 1 - k
            let startIdx := m - 2
            let reduced := applyDescendingGens count startIdx (heckeBasis alpha)
            BivariateInt.mul (vPow (-1)) (ocneanuTrace m reduced)
        BivariateInt.add acc (BivariateInt.mul c termTrace)) BivariateInt.zero

/-- HOMFLY-PT polynomial `P_L(v, z) ∈ ℤ[v^{±1}, z^{±1}]` of a braid closure `c : Closure`,
satisfying the skein relation `v⁻¹ P(L_+) - v P(L_-) = z P(L_0)` and `P(0_1) = 1`. -/
@[expose] def homflyPoly (c : Closure) : BivLaurentInt :=
  ocneanuTrace c.strands (braidHecke c.word)

/-- Conway polynomial `∇_L(z) ∈ ℤ[z^{±1}]` of a braid closure `c : Closure`,
obtained by specializing `v = 1` in `homflyPoly c`. -/
@[expose] def conwayPoly (c : Closure) : LaurentInt :=
  toConway (homflyPoly c)

/-- Artin invariance of the HOMFLY-PT polynomial `homflyPoly`. -/
theorem homflyPoly_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    homflyPoly ⟨n, w₁⟩ = homflyPoly ⟨n, w₂⟩ := by
  unfold homflyPoly
  rw [braidHecke_artin hEq]

/-- Artin invariance of the Conway polynomial `conwayPoly`. -/
theorem conwayPoly_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    conwayPoly ⟨n, w₁⟩ = conwayPoly ⟨n, w₂⟩ := by
  unfold conwayPoly
  rw [homflyPoly_artin hEq]

/-- The 1-strand empty braid closure (unknot) has HOMFLY-PT polynomial `1`. -/
theorem homflyPoly_unknot : homflyPoly ⟨1, []⟩ = BivariateInt.one := by
  decide

/-- The 1-strand empty braid closure (unknot) has Conway polynomial `1`. -/
theorem conwayPoly_unknot : conwayPoly ⟨1, []⟩ = Integer.one := by
  decide

/-! ## Linearity of `ocneanuTrace` and `heckeWord`, skein relations, and unlinks -/

/-- Basis value of `ocneanuTrace n` on a single permutation `p`. -/
@[expose] def ocneanuTraceBasis : Nat → List Nat → BivLaurentInt
  | 0, _ => BivariateInt.zero
  | 1, _ => BivariateInt.one
  | m + 1, p =>
      let k := findIndex m p
      if k = m then
        BivariateInt.mul ocneanuMu (ocneanuTrace m (heckeBasis (deleteVal m p)))
      else
        let alpha := deleteVal m p
        let count := m - 1 - k
        let startIdx := m - 2
        let reduced := applyDescendingGens count startIdx (heckeBasis alpha)
        BivariateInt.mul (vPow (-1)) (ocneanuTrace m reduced)

/-- Linear combination sum evaluating `ocneanuTrace` term-by-term. -/
@[expose] def traceList (f : List Nat → BivLaurentInt) :
    List (List Nat × BivLaurentInt) → BivLaurentInt
  | [] => BivariateInt.zero
  | (p, c) :: rest => BivariateInt.add (BivariateInt.mul c (f p)) (traceList f rest)

private theorem traceList_foldl_eq (f : List Nat → BivLaurentInt)
    (xs : List (List Nat × BivLaurentInt)) (init : BivLaurentInt) :
    xs.foldl (fun acc t => BivariateInt.add acc (BivariateInt.mul t.2 (f t.1))) init =
      BivariateInt.add init (traceList f xs) := by
  induction xs generalizing init with
  | nil => exact (BivariateInt.add_zero init).symm
  | cons hd tl ih =>
      rcases hd with ⟨p, c⟩
      change tl.foldl (fun acc t => BivariateInt.add acc (BivariateInt.mul t.2 (f t.1)))
          (BivariateInt.add init (BivariateInt.mul c (f p))) =
        BivariateInt.add init (BivariateInt.add (BivariateInt.mul c (f p)) (traceList f tl))
      rw [ih, BivariateInt.add_assoc]

private theorem traceList_zero_fn :
    ∀ xs : List (List Nat × BivLaurentInt),
      traceList (fun _ => BivariateInt.zero) xs = BivariateInt.zero
  | [] => rfl
  | (_, c) :: rest => by
      change BivariateInt.add (BivariateInt.mul c BivariateInt.zero)
          (traceList (fun _ => BivariateInt.zero) rest) = BivariateInt.zero
      rw [BivariateInt.mul_zero, traceList_zero_fn rest, BivariateInt.add_zero]

private theorem foldl_add_snd_eq_traceList (xs : List (List Nat × BivLaurentInt))
    (init : BivLaurentInt) :
    xs.foldl (fun acc t => BivariateInt.add acc t.2) init =
      BivariateInt.add init (traceList (fun _ => BivariateInt.one) xs) := by
  induction xs generalizing init with
  | nil => exact (BivariateInt.add_zero init).symm
  | cons hd tl ih =>
      rcases hd with ⟨p, c⟩
      change tl.foldl (fun acc t => BivariateInt.add acc t.2) (BivariateInt.add init c) =
        BivariateInt.add init
          (BivariateInt.add (BivariateInt.mul c BivariateInt.one)
            (traceList (fun _ => BivariateInt.one) tl))
      rw [BivariateInt.mul_one, ih, BivariateInt.add_assoc]

/-- `ocneanuTrace` equals `traceList` on underlying terms. -/
theorem ocneanuTrace_eq_traceList (n : Nat) (x : HeckeElem) :
    ocneanuTrace n x = traceList (ocneanuTraceBasis n) x.terms := by
  cases n with
  | zero => exact (traceList_zero_fn x.terms).symm
  | succ m =>
      cases m with
      | zero =>
          change x.terms.foldl (fun acc t => BivariateInt.add acc t.2) BivariateInt.zero =
            traceList (fun _ => BivariateInt.one) x.terms
          rw [foldl_add_snd_eq_traceList, BivariateInt.zero_add]
      | succ k =>
          change x.terms.foldl
              (fun acc t => BivariateInt.add acc (BivariateInt.mul t.2 (ocneanuTraceBasis (k + 2) t.1)))
              BivariateInt.zero =
            traceList (ocneanuTraceBasis (k + 2)) x.terms
          rw [traceList_foldl_eq, BivariateInt.zero_add]

private theorem traceList_addHInsert (f : List Nat → BivLaurentInt)
    (p0 : List Nat) (c0 : BivLaurentInt) :
    ∀ (ys : List (List Nat × BivLaurentInt)),
      traceList f (addHInsert p0 c0 ys) =
        BivariateInt.add (BivariateInt.mul c0 (f p0)) (traceList f ys)
  | [] => by
      rw [addHInsert.eq_1]
      by_cases hc : c0 = BivariateInt.zero
      · rw [ite_eq_left hc, hc, BivariateInt.zero_mul, BivariateInt.zero_add]
      · rw [ite_eq_right hc]; rfl
  | (p2, c2) :: rest => by
      rw [addHInsert.eq_2]
      cases listNatLt p0 p2 with
      | true =>
          dsimp only
          by_cases hc : c0 = BivariateInt.zero
          · rw [ite_eq_left hc, hc, BivariateInt.zero_mul, BivariateInt.zero_add]
          · rw [ite_eq_right hc]; rfl
      | false =>
          dsimp only
          by_cases hEq : p0 = p2
          · rw [ite_eq_left hEq]
            by_cases hs : BivariateInt.add c0 c2 = BivariateInt.zero
            · rw [ite_eq_left hs]
              change traceList f rest =
                BivariateInt.add (BivariateInt.mul c0 (f p0))
                  (BivariateInt.add (BivariateInt.mul c2 (f p2)) (traceList f rest))
              rw [hEq, ← BivariateInt.add_assoc, ← BivariateInt.add_mul, hs,
                  BivariateInt.zero_mul, BivariateInt.zero_add]
            · rw [ite_eq_right hs]
              change BivariateInt.add (BivariateInt.mul (BivariateInt.add c0 c2) (f p0))
                  (traceList f rest) =
                BivariateInt.add (BivariateInt.mul c0 (f p0))
                  (BivariateInt.add (BivariateInt.mul c2 (f p2)) (traceList f rest))
              rw [hEq, ← BivariateInt.add_assoc, BivariateInt.add_mul]
          · rw [ite_eq_right hEq]
            change BivariateInt.add (BivariateInt.mul c2 (f p2))
                (traceList f (addHInsert p0 c0 rest)) =
              BivariateInt.add (BivariateInt.mul c0 (f p0))
                (BivariateInt.add (BivariateInt.mul c2 (f p2)) (traceList f rest))
            rw [traceList_addHInsert f p0 c0 rest, ← BivariateInt.add_assoc,
                BivariateInt.add_comm (BivariateInt.mul c2 (f p2)) (BivariateInt.mul c0 (f p0)),
                BivariateInt.add_assoc]

private theorem traceList_addHTerms (f : List Nat → BivLaurentInt) :
    ∀ (xs ys : List (List Nat × BivLaurentInt)),
      traceList f (addHTerms xs ys) = BivariateInt.add (traceList f xs) (traceList f ys)
  | [], ys => (BivariateInt.zero_add _).symm
  | (p, c) :: xs, ys => by
      change traceList f (addHTerms xs (addHInsert p c ys)) =
        BivariateInt.add (BivariateInt.add (BivariateInt.mul c (f p)) (traceList f xs))
          (traceList f ys)
      rw [traceList_addHTerms f xs (addHInsert p c ys), traceList_addHInsert f p c ys,
          ← BivariateInt.add_assoc,
          BivariateInt.add_comm (traceList f xs) (BivariateInt.mul c (f p)),
          BivariateInt.add_assoc]

private theorem traceList_scaleHTerms (f : List Nat → BivLaurentInt) (s : BivLaurentInt) :
    ∀ (xs : List (List Nat × BivLaurentInt)),
      traceList f (scaleHTerms s xs) = BivariateInt.mul s (traceList f xs)
  | [] => (BivariateInt.mul_zero s).symm
  | (p, c) :: rest => by
      rw [scaleHTerms.eq_2]
      dsimp only
      by_cases hz : BivariateInt.mul s c = BivariateInt.zero
      · rw [ite_eq_left hz]
        change traceList f (scaleHTerms s rest) =
          BivariateInt.mul s (BivariateInt.add (BivariateInt.mul c (f p)) (traceList f rest))
        rw [BivariateInt.mul_add, ← BivariateInt.mul_assoc, hz, BivariateInt.zero_mul,
            BivariateInt.zero_add, traceList_scaleHTerms f s rest]
      · rw [ite_eq_right hz]
        change BivariateInt.add (BivariateInt.mul (BivariateInt.mul s c) (f p))
            (traceList f (scaleHTerms s rest)) =
          BivariateInt.mul s (BivariateInt.add (BivariateInt.mul c (f p)) (traceList f rest))
        rw [BivariateInt.mul_add, BivariateInt.mul_assoc, traceList_scaleHTerms f s rest]

/-- `ocneanuTrace` vanishes on `heckeZero`. -/
theorem ocneanuTrace_zero (n : Nat) : ocneanuTrace n heckeZero = BivariateInt.zero := by
  rw [ocneanuTrace_eq_traceList]; rfl

/-- `ocneanuTrace` on a basis element `heckeBasis p` equals `ocneanuTraceBasis n p`. -/
theorem ocneanuTrace_basis (n : Nat) (p : List Nat) :
    ocneanuTrace n (heckeBasis p) = ocneanuTraceBasis n p := by
  rw [ocneanuTrace_eq_traceList]
  change BivariateInt.add (BivariateInt.mul BivariateInt.one (ocneanuTraceBasis n p))
      BivariateInt.zero = ocneanuTraceBasis n p
  rw [BivariateInt.one_mul, BivariateInt.add_zero]

/-- `ocneanuTrace` is additive on `HeckeElem`. -/
theorem ocneanuTrace_add (n : Nat) (x y : HeckeElem) :
    ocneanuTrace n (heckeAdd x y) = BivariateInt.add (ocneanuTrace n x) (ocneanuTrace n y) := by
  rw [ocneanuTrace_eq_traceList, ocneanuTrace_eq_traceList, ocneanuTrace_eq_traceList]
  exact traceList_addHTerms (ocneanuTraceBasis n) x.terms y.terms

/-- `ocneanuTrace` is `BivLaurentInt`-homogeneous on `HeckeElem`. -/
theorem ocneanuTrace_scale (n : Nat) (s : BivLaurentInt) (x : HeckeElem) :
    ocneanuTrace n (heckeScale s x) = BivariateInt.mul s (ocneanuTrace n x) := by
  rw [ocneanuTrace_eq_traceList, ocneanuTrace_eq_traceList]
  exact traceList_scaleHTerms (ocneanuTraceBasis n) s x.terms

private theorem ocneanuTrace_linExtH (n : Nat) (f : List Nat → HeckeElem) :
    ∀ xs : List (List Nat × BivLaurentInt),
      ocneanuTrace n (linExtH f xs) = traceList (fun p => ocneanuTrace n (f p)) xs
  | [] => ocneanuTrace_zero n
  | (p, c) :: rest => by
      change ocneanuTrace n (heckeAdd (heckeScale c (f p)) (linExtH f rest)) =
        BivariateInt.add (BivariateInt.mul c (ocneanuTrace n (f p)))
          (traceList (fun q => ocneanuTrace n (f q)) rest)
      rw [ocneanuTrace_add, ocneanuTrace_scale, ocneanuTrace_linExtH n f rest]

/-- Linearity of `ocneanuTrace` under `applyLinH`. -/
theorem ocneanuTrace_applyLinH (n : Nat) (f : List Nat → HeckeElem) (x : HeckeElem) :
    ocneanuTrace n (applyLinH f x) = traceList (fun p => ocneanuTrace n (f p)) x.terms :=
  ocneanuTrace_linExtH n f x.terms

/-- `heckeBraidStep` preserves `heckeAdd`. -/
theorem heckeBraidStep_add {n : Nat} (g : Generator n) (x y : HeckeElem) :
    heckeBraidStep g (heckeAdd x y) = heckeAdd (heckeBraidStep g x) (heckeBraidStep g y) := by
  unfold heckeBraidStep heckeGenPos heckeGenNeg
  cases g.sign with
  | positive => dsimp only; rw [applyLinH_add, heckeScale_add]
  | negative => dsimp only; rw [applyLinH_add, heckeScale_add]

/-- `heckeBraidStep` preserves `heckeScale`. -/
theorem heckeBraidStep_scale {n : Nat} (g : Generator n) (s : BivLaurentInt) (x : HeckeElem) :
    heckeBraidStep g (heckeScale s x) = heckeScale s (heckeBraidStep g x) := by
  unfold heckeBraidStep heckeGenPos heckeGenNeg
  cases g.sign with
  | positive => dsimp only; rw [applyLinH_scale, heckeScale_scale, heckeScale_scale, BivariateInt.mul_comm]
  | negative => dsimp only; rw [applyLinH_scale, heckeScale_scale, heckeScale_scale, BivariateInt.mul_comm]

/-- `heckeWord` preserves `heckeAdd`. -/
theorem heckeWord_add {n : Nat} (w : Word n) (x y : HeckeElem) :
    heckeWord w (heckeAdd x y) = heckeAdd (heckeWord w x) (heckeWord w y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons g rest ih =>
      change heckeWord rest (heckeBraidStep g (heckeAdd x y)) = _
      rw [heckeBraidStep_add, ih]; rfl

/-- `heckeWord` preserves `heckeScale`. -/
theorem heckeWord_scale {n : Nat} (w : Word n) (s : BivLaurentInt) (x : HeckeElem) :
    heckeWord w (heckeScale s x) = heckeScale s (heckeWord w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g rest ih =>
      change heckeWord rest (heckeBraidStep g (heckeScale s x)) = _
      rw [heckeBraidStep_scale, ih]; rfl

private theorem heckeGenPos_sub_genNeg_basis (i : Nat) (p : List Nat) :
    heckeAdd (heckeGenPosBasis i p)
      (heckeScale (BivariateInt.neg BivariateInt.one) (heckeGenNegBasis i p)) =
      heckeScale (zPow 1) (heckeBasis p) := by
  unfold heckeGenPosBasis heckeGenNegBasis
  by_cases hLt : getAt i p < getAt (i + 1) p
  · rw [ite_eq_left hLt, ite_eq_left hLt]
    refine hecke_ext (fun q => ?_)
    rw [coeffH_add, coeffH_scale, coeffH_add, coeffH_scale, coeffH_scale,
        BivariateInt.mul_add, BivariateInt.neg_mul, BivariateInt.one_mul,
        ← BivariateInt.mul_assoc, BivariateInt.neg_mul, BivariateInt.one_mul,
        BivariateInt.neg_neg, ← BivariateInt.add_assoc, BivariateInt.add_neg,
        BivariateInt.zero_add]
  · rw [ite_eq_right hLt, ite_eq_right hLt]
    refine hecke_ext (fun q => ?_)
    rw [coeffH_add, coeffH_add, coeffH_scale, coeffH_scale,
        BivariateInt.neg_mul, BivariateInt.one_mul,
        BivariateInt.add_comm (coeffH q (heckeBasis (swapAt i p))),
        BivariateInt.add_assoc, BivariateInt.add_neg, BivariateInt.add_zero]

/-- Exact Hecke skein relation: for every positive generator `g` and `x : HeckeElem`,
`v⁻¹ · (x · σ_i) - v · (x · σ_i⁻¹) = z · x`. -/
theorem heckeBraidStep_skein {n : Nat} (g : Generator n) (hg : g.sign = .positive)
    (x : HeckeElem) :
    heckeAdd (heckeScale (vPow (-1)) (heckeBraidStep g x))
      (heckeScale (BivariateInt.neg (vPow 1)) (heckeBraidStep g.reverse x)) =
      heckeScale (zPow 1) x := by
  have hRev : g.reverse.sign = .negative := by
    change g.sign.reverse = .negative; rw [hg]; rfl
  have h1 : heckeScale (vPow (-1)) (heckeBraidStep g x) = heckeGenPos g.index.val x := by
    unfold heckeBraidStep
    rw [hg]
    dsimp only
    rw [heckeScale_scale, BivariateInt.vPow_mul]
    change heckeScale (vPow 0) (heckeGenPos g.index.val x) = _
    rw [BivariateInt.vPow_zero, heckeScale_one]
  have h2 : heckeScale (BivariateInt.neg (vPow 1)) (heckeBraidStep g.reverse x) =
      heckeScale (BivariateInt.neg BivariateInt.one) (heckeGenNeg g.index.val x) := by
    unfold heckeBraidStep
    rw [hRev]
    dsimp only
    rw [heckeScale_scale, BivariateInt.neg_mul, BivariateInt.vPow_mul]
    change heckeScale (BivariateInt.neg (vPow 0)) (heckeGenNeg g.index.val x) = _
    rw [BivariateInt.vPow_zero]
  rw [h1, h2]
  unfold heckeGenPos heckeGenNeg applyLinH
  have hLin : ∀ xs : List (List Nat × BivLaurentInt),
      heckeAdd (linExtH (heckeGenPosBasis g.index.val) xs)
        (heckeScale (BivariateInt.neg BivariateInt.one) (linExtH (heckeGenNegBasis g.index.val) xs)) =
        linExtH (fun p => heckeScale (zPow 1) (heckeBasis p)) xs := by
    intro xs
    induction xs with
    | nil =>
        change heckeAdd heckeZero (heckeScale (BivariateInt.neg BivariateInt.one) heckeZero) = heckeZero
        rw [heckeScale_heckeZero, heckeAdd_zero]
    | cons hd tl ih =>
        rcases hd with ⟨p, c⟩
        change heckeAdd (heckeAdd (heckeScale c (heckeGenPosBasis g.index.val p))
            (linExtH (heckeGenPosBasis g.index.val) tl))
          (heckeScale (BivariateInt.neg BivariateInt.one)
            (heckeAdd (heckeScale c (heckeGenNegBasis g.index.val p))
              (linExtH (heckeGenNegBasis g.index.val) tl))) =
          heckeAdd (heckeScale c (heckeScale (zPow 1) (heckeBasis p)))
            (linExtH (fun q => heckeScale (zPow 1) (heckeBasis q)) tl)
        rw [heckeScale_add, ← heckeGenPos_sub_genNeg_basis g.index.val p, heckeScale_add,
            heckeScale_scale, heckeScale_scale,
            BivariateInt.mul_comm c (BivariateInt.neg BivariateInt.one), ← ih]
        refine hecke_ext (fun q => ?_)
        repeat rw [coeffH_add]
        refine BivariateInt.ext (fun ev ez => ?_)
        repeat rw [BivariateInt.coeff_add]
        omega0
  rw [hLin x.terms]
  have hId : linExtH (fun p => heckeScale (zPow 1) (heckeBasis p)) x.terms =
      heckeScale (zPow 1) x := by
    have hAux : ∀ xs : List (List Nat × BivLaurentInt),
        linExtH (fun p => heckeScale (zPow 1) (heckeBasis p)) xs =
          heckeScale (zPow 1) (linExtH heckeBasis xs) := by
      intro xs
      induction xs with
      | nil => exact (heckeScale_heckeZero (zPow 1)).symm
      | cons hd tl ih =>
          rcases hd with ⟨p, c⟩
          change heckeAdd (heckeScale c (heckeScale (zPow 1) (heckeBasis p)))
              (linExtH (fun q => heckeScale (zPow 1) (heckeBasis q)) tl) =
            heckeScale (zPow 1) (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl))
          rw [ih, heckeScale_add, heckeScale_scale, heckeScale_scale, BivariateInt.mul_comm]
    have hLinId : linExtH heckeBasis x.terms = x := by
      have hT : ∀ {xs : List (List Nat × BivLaurentInt)}, isCanH xs = true →
          ∀ q, coeffH q (linExtH heckeBasis xs) = coeffHTerms q xs := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons hd tl ih =>
            rcases hd with ⟨p, c⟩
            intro hCan q
            have ⟨_, hRest⟩ := and_true_iff.mp hCan
            change coeffH q (heckeAdd (heckeScale c (heckeBasis p)) (linExtH heckeBasis tl)) =
              if q = p then c else coeffHTerms q tl
            rw [coeffH_add, coeffH_scale, coeffH_basis, ih (isCanH_of_from hRest) q]
            by_cases hq : q = p
            · rw [ite_eq_left hq, ite_eq_left hq, BivariateInt.mul_one]
              have hZ : coeffHTerms q tl = BivariateInt.zero := by
                rw [hq]; exact coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p) hRest
              rw [hZ, BivariateInt.add_zero]
            · rw [ite_eq_right hq, ite_eq_right hq, BivariateInt.mul_zero, BivariateInt.zero_add]
      exact hecke_ext (fun q => hT x.canonical q)
    rw [hAux x.terms, hLinId]
  exact hId

/-- **General HOMFLY-PT skein relation** on arbitrary braid words: for every positive generator
`g : Generator n` and prefix/suffix words `pre, suf : Word n`,
`v⁻¹ P(pre ++ [g] ++ suf) - v P(pre ++ [g⁻¹] ++ suf) = z P(pre ++ suf)`. -/
theorem homflyPoly_skein {n : Nat} (pre suf : Word n) (g : Generator n) (hg : g.sign = .positive) :
    BivariateInt.sub
      (BivariateInt.mul (vPow (-1)) (homflyPoly ⟨n, pre ++ [g] ++ suf⟩))
      (BivariateInt.mul (vPow 1) (homflyPoly ⟨n, pre ++ [g.reverse] ++ suf⟩)) =
    BivariateInt.mul (zPow 1) (homflyPoly ⟨n, pre ++ suf⟩) := by
  unfold homflyPoly braidHecke
  dsimp only
  rw [heckeWord_append, heckeWord_append, heckeWord_append, heckeWord_append, heckeWord_append]
  change BivariateInt.sub
      (BivariateInt.mul (vPow (-1)) (ocneanuTrace n (heckeWord suf (heckeBraidStep g (heckeWord pre (heckeOne n))))))
      (BivariateInt.mul (vPow 1)
        (ocneanuTrace n (heckeWord suf (heckeBraidStep g.reverse (heckeWord pre (heckeOne n)))))) =
    BivariateInt.mul (zPow 1) (ocneanuTrace n (heckeWord suf (heckeWord pre (heckeOne n))))
  rw [BivariateInt.sub_eq_add_neg, ← BivariateInt.neg_mul,
      ← ocneanuTrace_scale, ← ocneanuTrace_scale, ← ocneanuTrace_add,
      ← heckeWord_scale, ← heckeWord_scale, ← heckeWord_add,
      heckeBraidStep_skein g hg, heckeWord_scale, ocneanuTrace_scale]

/-- **General Conway skein relation** on arbitrary braid words: for every positive generator
`g : Generator n` and prefix/suffix words `pre, suf : Word n`,
`∇(pre ++ [g] ++ suf) - ∇(pre ++ [g⁻¹] ++ suf) = z · ∇(pre ++ suf)`. -/
theorem conwayPoly_skein {n : Nat} (pre suf : Word n) (g : Generator n) (hg : g.sign = .positive) :
    Integer.sub (conwayPoly ⟨n, pre ++ [g] ++ suf⟩) (conwayPoly ⟨n, pre ++ [g.reverse] ++ suf⟩) =
      Integer.mul (Integer.varPow 1) (conwayPoly ⟨n, pre ++ suf⟩) := by
  have hSkein := congrArg toConway (homflyPoly_skein pre suf g hg)
  rw [toConway_sub, toConway_mul, toConway_mul, toConway_mul,
      toConway_vPow, toConway_vPow, toConway_zPow,
      Integer.one_mul, Integer.one_mul] at hSkein
  exact hSkein

/-- `findIndex` of a value present in the prefix ignores appended tails. -/
theorem findIndex_append_of_lt {m : Nat} :
    ∀ (xs : List Nat), (∀ k, k < xs.length → getAt k xs < m) →
      findIndex m (xs ++ [m]) = xs.length
  | [], _ => by change (if m = m then 0 else _) = 0; rw [ite_eq_left rfl]
  | a :: rest, hLt => by
      have haLt : a < m := hLt 0 (Nat.zero_lt_succ rest.length)
      have hNe : a ≠ m := fun h => by omega0
      change (if a = m then 0 else findIndex m (rest ++ [m]) + 1) = rest.length + 1
      rw [ite_eq_right hNe, findIndex_append_of_lt rest (fun k hk => hLt (k + 1) (Nat.succ_lt_succ hk))]

/-- `deleteVal` of a value present in the prefix commutes with list append. -/
theorem deleteVal_append_of_lt {m : Nat} :
    ∀ (xs : List Nat), (∀ k, k < xs.length → getAt k xs < m) →
      deleteVal m (xs ++ [m]) = xs
  | [], _ => by change (if m = m then [] else _) = []; rw [ite_eq_left rfl]
  | a :: rest, hLt => by
      have haLt : a < m := hLt 0 (Nat.zero_lt_succ rest.length)
      have hNe : a ≠ m := fun h => by omega0
      change (if a = m then rest ++ [m] else a :: deleteVal m (rest ++ [m])) = a :: rest
      rw [ite_eq_right hNe, deleteVal_append_of_lt rest (fun k hk => hLt (k + 1) (Nat.succ_lt_succ hk))]

private theorem getAt_idPerm_lt (n k : Nat) (hk : k < (idPerm n).length) :
    getAt k (idPerm n) < n := by
  rw [length_idPerm] at hk
  rw [getAt_idPerm n k hk]
  exact hk

/-- **General HOMFLY-PT unlink formula**: the `n`-component unlink (`n ≥ 1`) has
`homflyPoly ⟨n, []⟩ = ocneanuMu^(n - 1)`. -/
theorem homflyPoly_unlink (n : Nat) (hn : 0 < n) :
    homflyPoly ⟨n, []⟩ = BivariateInt.pow ocneanuMu (n - 1) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hn)
  | succ m =>
      induction m with
      | zero => exact homflyPoly_unknot
      | succ k ih =>
          unfold homflyPoly braidHecke heckeWord heckeOne
          dsimp only
          rw [ocneanuTrace_basis]
          change (if findIndex (k + 1) (idPerm (k + 1) ++ [k + 1]) = k + 1 then
              BivariateInt.mul ocneanuMu
                (ocneanuTrace (k + 1) (heckeBasis (deleteVal (k + 1) (idPerm (k + 1) ++ [k + 1]))))
            else _) = BivariateInt.pow ocneanuMu (k + 1)
          have hFind : findIndex (k + 1) (idPerm (k + 1) ++ [k + 1]) = k + 1 := by
            rw [findIndex_append_of_lt (idPerm (k + 1)) (getAt_idPerm_lt (k + 1)), length_idPerm]
          have hDel : deleteVal (k + 1) (idPerm (k + 1) ++ [k + 1]) = idPerm (k + 1) :=
            deleteVal_append_of_lt (idPerm (k + 1)) (getAt_idPerm_lt (k + 1))
          rw [ite_eq_left hFind, hDel]
          change BivariateInt.mul ocneanuMu (homflyPoly ⟨k + 1, []⟩) =
            BivariateInt.mul ocneanuMu (BivariateInt.pow ocneanuMu k)
          rw [ih (Nat.zero_lt_succ k)]; rfl

/-- The Conway specialization of `ocneanuMu` vanishes (`v = 1` kills `v⁻¹ - v`). -/
theorem toConway_ocneanuMu : toConway ocneanuMu = Integer.zero := by
  decide

/-- **General Conway unlink vanishing**: every split unlink with `n ≥ 2` components has
`conwayPoly ⟨n, []⟩ = 0`. -/
theorem conwayPoly_unlink (n : Nat) (hn : 2 ≤ n) :
    conwayPoly ⟨n, []⟩ = Integer.zero := by
  unfold conwayPoly
  rw [homflyPoly_unlink n (by omega0), toConway_pow, toConway_ocneanuMu]
  cases hSub : n - 1 with
  | zero => exact False.elim (by omega0)
  | succ k => exact Integer.zero_mul _

/-! ## `v`-support bounds for the Morton–Franks–Williams inequality -/

/-- Every permutation coefficient in `x : HeckeElem` has `v`-support in `[lo, hi]`. -/
def HeckeHasVSupportIn (x : HeckeElem) (lo hi : Int) : Prop :=
  ∀ p, HasVSupportIn (coeffH p x) lo hi

private theorem heckeHasVSupportIn_zero (lo hi : Int) :
    HeckeHasVSupportIn heckeZero lo hi :=
  fun _ => hasVSupportIn_zero lo hi

private theorem heckeHasVSupportIn_basis (p : List Nat) :
    HeckeHasVSupportIn (heckeBasis p) 0 0 := fun q => by
  rw [coeffH_basis]
  by_cases h : q = p
  · rw [ite_eq_left h]; exact hasVSupportIn_one
  · rw [ite_eq_right h]; exact hasVSupportIn_zero 0 0

private theorem heckeHasVSupportIn_add {x y : HeckeElem} {lo hi : Int}
    (hx : HeckeHasVSupportIn x lo hi) (hy : HeckeHasVSupportIn y lo hi) :
    HeckeHasVSupportIn (heckeAdd x y) lo hi := fun p => by
  rw [coeffH_add]; exact hasVSupportIn_add (hx p) (hy p)

private theorem heckeHasVSupportIn_scale {s : BivLaurentInt} {x : HeckeElem}
    {lo1 hi1 lo2 hi2 : Int}
    (hs : HasVSupportIn s lo1 hi1) (hx : HeckeHasVSupportIn x lo2 hi2) :
    HeckeHasVSupportIn (heckeScale s x) (lo1 + lo2) (hi1 + hi2) := fun p => by
  rw [coeffH_scale]; exact hasVSupportIn_mul hs (hx p)

private theorem heckeHasVSupportIn_terms {x : HeckeElem} {lo hi : Int}
    (hx : HeckeHasVSupportIn x lo hi) :
    ∀ {xs : List (List Nat × BivLaurentInt)},
      isCanH xs = true → (∀ p, HasVSupportIn (coeffHTerms p xs) lo hi) →
      ∀ t, t ∈ xs → HasVSupportIn t.2 lo hi
  | [], _, _, _, hMem => False.elim (by cases hMem)
  | (p1, c1) :: rest, hCan, hAll, t, hMem => by
      have ⟨_, hRest⟩ := and_true_iff.mp hCan
      cases hMem with
      | head =>
          have hP := hAll p1
          change HasVSupportIn (if p1 = p1 then c1 else coeffHTerms p1 rest) lo hi at hP
          rw [ite_eq_left rfl] at hP
          exact hP
      | tail _ hIn =>
          refine heckeHasVSupportIn_terms hx (isCanH_of_from hRest) (fun q => ?_) t hIn
          by_cases hq : q = p1
          · rw [hq, coeffHTerms_eq_zero_of_lt (listNatLt_irrefl p1) hRest]
            exact hasVSupportIn_zero lo hi
          · have hQ := hAll q
            change HasVSupportIn (if q = p1 then c1 else coeffHTerms q rest) lo hi at hQ
            rw [ite_eq_right hq] at hQ
            exact hQ

private theorem heckeHasVSupportIn_linExtH {f : List Nat → HeckeElem} {lo hi : Int}
    (hf : ∀ p, HeckeHasVSupportIn (f p) 0 0) :
    ∀ {xs : List (List Nat × BivLaurentInt)},
      (∀ t, t ∈ xs → HasVSupportIn t.2 lo hi) →
      HeckeHasVSupportIn (linExtH f xs) lo hi
  | [], _ => heckeHasVSupportIn_zero lo hi
  | (p, c) :: rest, hT => by
      change HeckeHasVSupportIn (heckeAdd (heckeScale c (f p)) (linExtH f rest)) lo hi
      have hHead : HeckeHasVSupportIn (heckeScale c (f p)) lo hi := by
        have hS := heckeHasVSupportIn_scale (hT (p, c) List.mem_cons_self) (hf p)
        intro q
        exact hasVSupportIn_weaken (hS q) (by omega0) (by omega0)
      exact heckeHasVSupportIn_add hHead
        (heckeHasVSupportIn_linExtH hf (fun t ht => hT t (List.mem_cons_of_mem _ ht)))

private theorem heckeHasVSupportIn_applyLinH {f : List Nat → HeckeElem} {x : HeckeElem} {lo hi : Int}
    (hf : ∀ p, HeckeHasVSupportIn (f p) 0 0) (hx : HeckeHasVSupportIn x lo hi) :
    HeckeHasVSupportIn (applyLinH f x) lo hi :=
  heckeHasVSupportIn_linExtH hf (heckeHasVSupportIn_terms hx x.canonical hx)

private theorem heckeHasVSupportIn_genPos (i : Nat) {x : HeckeElem} {lo hi : Int}
    (hx : HeckeHasVSupportIn x lo hi) :
    HeckeHasVSupportIn (heckeGenPos i x) lo hi := by
  refine heckeHasVSupportIn_applyLinH (fun p => ?_) hx
  unfold heckeGenPosBasis
  by_cases hLt : getAt i p < getAt (i + 1) p
  · rw [ite_eq_left hLt]; exact heckeHasVSupportIn_basis _
  · rw [ite_eq_right hLt]
    exact heckeHasVSupportIn_add (heckeHasVSupportIn_basis _)
      (heckeHasVSupportIn_scale (hasVSupportIn_zPow 1) (heckeHasVSupportIn_basis _))

private theorem heckeHasVSupportIn_genNeg (i : Nat) {x : HeckeElem} {lo hi : Int}
    (hx : HeckeHasVSupportIn x lo hi) :
    HeckeHasVSupportIn (heckeGenNeg i x) lo hi := by
  refine heckeHasVSupportIn_applyLinH (fun p => ?_) hx
  unfold heckeGenNegBasis
  by_cases hLt : getAt i p < getAt (i + 1) p
  · rw [ite_eq_left hLt]
    exact heckeHasVSupportIn_add (heckeHasVSupportIn_basis _)
      (heckeHasVSupportIn_scale (hasVSupportIn_neg (hasVSupportIn_zPow 1))
        (heckeHasVSupportIn_basis _))
  · rw [ite_eq_right hLt]; exact heckeHasVSupportIn_basis _

private theorem heckeHasVSupportIn_applyDescendingGens :
    ∀ (count startIdx : Nat) {x : HeckeElem} {lo hi : Int},
      HeckeHasVSupportIn x lo hi →
      HeckeHasVSupportIn (applyDescendingGens count startIdx x) lo hi
  | 0, _, _, _, _, hx => hx
  | count + 1, startIdx, _, _, _, hx =>
      heckeHasVSupportIn_applyDescendingGens count (startIdx - 1) (heckeHasVSupportIn_genPos startIdx hx)

private theorem heckeHasVSupportIn_braidStep {n : Nat} (g : Generator n)
    {x : HeckeElem} {lo hi : Int} (hx : HeckeHasVSupportIn x lo hi) :
    HeckeHasVSupportIn (heckeBraidStep g x) (lo + g.weight) (hi + g.weight) := by
  unfold heckeBraidStep Generator.weight
  cases g.sign with
  | positive =>
      have hS := heckeHasVSupportIn_scale (hasVSupportIn_vPow 1) (heckeHasVSupportIn_genPos g.index.val hx)
      intro p
      exact hasVSupportIn_weaken (hS p) (by change lo + 1 ≤ 1 + lo; omega0)
        (by change 1 + hi ≤ hi + 1; omega0)
  | negative =>
      have hS := heckeHasVSupportIn_scale (hasVSupportIn_vPow (-1)) (heckeHasVSupportIn_genNeg g.index.val hx)
      intro p
      exact hasVSupportIn_weaken (hS p) (by change lo + (-1) ≤ (-1) + lo; omega0)
        (by change (-1) + hi ≤ hi + (-1); omega0)

private theorem heckeHasVSupportIn_heckeWord {n : Nat} (w : Word n) :
    ∀ {x : HeckeElem} {lo hi : Int}, HeckeHasVSupportIn x lo hi →
      HeckeHasVSupportIn (heckeWord w x) (lo + w.writhe) (hi + w.writhe) := by
  induction w with
  | nil =>
      intro x lo hi hx p
      exact hasVSupportIn_weaken (hx p) (by change lo + 0 ≤ lo; omega0) (by change hi ≤ hi + 0; omega0)
  | cons g rest ih =>
      intro x lo hi hx p
      have hStep := ih (heckeHasVSupportIn_braidStep g hx) p
      exact hasVSupportIn_weaken hStep
        (by change lo + (g.weight + Word.writhe rest) ≤ lo + g.weight + Word.writhe rest; omega0)
        (by change hi + g.weight + Word.writhe rest ≤ hi + (g.weight + Word.writhe rest); omega0)

/-- Every coefficient of `braidHecke w` is supported solely at `v`-exponent `w.writhe`. -/
theorem braidHecke_hasVSupportIn {n : Nat} (w : Word n) :
    HeckeHasVSupportIn (braidHecke w) w.writhe w.writhe := fun p => by
  have hW := heckeHasVSupportIn_heckeWord w (heckeHasVSupportIn_basis (idPerm n)) p
  exact hasVSupportIn_weaken hW (by omega0) (by omega0)

private theorem ocneanuMu_hasVSupportIn : HasVSupportIn ocneanuMu (-1) 1 := by
  unfold ocneanuMu
  have hSub : HasVSupportIn (BivariateInt.sub (vPow (-1)) (vPow 1)) (-1) 1 :=
    hasVSupportIn_sub (hasVSupportIn_weaken (hasVSupportIn_vPow (-1)) (by omega0) (by omega0))
      (hasVSupportIn_weaken (hasVSupportIn_vPow 1) (by omega0) (by omega0))
  have hMul := hasVSupportIn_mul hSub (hasVSupportIn_zPow (-1))
  exact hasVSupportIn_weaken hMul (by omega0) (by omega0)

private theorem traceList_hasVSupportIn {f : List Nat → BivLaurentInt}
    {lo1 hi1 lo2 hi2 : Int}
    (hf : ∀ p, HasVSupportIn (f p) lo2 hi2) :
    ∀ {xs : List (List Nat × BivLaurentInt)},
      (∀ t, t ∈ xs → HasVSupportIn t.2 lo1 hi1) →
      HasVSupportIn (traceList f xs) (lo1 + lo2) (hi1 + hi2)
  | [], _ => hasVSupportIn_zero _ _
  | (p, c) :: _rest, hT =>
      hasVSupportIn_add
        (hasVSupportIn_mul (hT (p, c) List.mem_cons_self) (hf p))
        (traceList_hasVSupportIn hf (fun t ht => hT t (List.mem_cons_of_mem _ ht)))

/-- For every `n ≥ 1`, `ocneanuTrace n x` shifts `v`-support by at most `±(n - 1)`. -/
theorem ocneanuTrace_hasVSupportIn :
    ∀ (n : Nat), 0 < n → ∀ {x : HeckeElem} {lo hi : Int},
      HeckeHasVSupportIn x lo hi →
      HasVSupportIn (ocneanuTrace n x) (lo - (n - 1 : Int)) (hi + (n - 1 : Int))
  | 0, hn, _, _, _, _ => False.elim (Nat.not_lt_zero 0 hn)
  | 1, _, x, lo, hi, hx => by
      rw [ocneanuTrace_eq_traceList]
      have h := traceList_hasVSupportIn (f := ocneanuTraceBasis 1)
        (fun _ => hasVSupportIn_one) (heckeHasVSupportIn_terms hx x.canonical hx)
      exact hasVSupportIn_weaken h (by omega0) (by omega0)
  | m + 2, _, x, lo, hi, hx => by
      have hBasis : ∀ p, HasVSupportIn (ocneanuTraceBasis (m + 2) p)
          (-((m + 1 : Nat) : Int)) ((m + 1 : Nat) : Int) := fun p => by
        change HasVSupportIn (if findIndex (m + 1) p = m + 1 then
            BivariateInt.mul ocneanuMu (ocneanuTrace (m + 1) (heckeBasis (deleteVal (m + 1) p)))
          else
            BivariateInt.mul (vPow (-1))
              (ocneanuTrace (m + 1)
                (applyDescendingGens (m - findIndex (m + 1) p) (m - 1)
                  (heckeBasis (deleteVal (m + 1) p)))))
          (-((m + 1 : Nat) : Int)) ((m + 1 : Nat) : Int)
        by_cases hk : findIndex (m + 1) p = m + 1
        · rw [ite_eq_left hk]
          have hRec := ocneanuTrace_hasVSupportIn (m + 1) (Nat.zero_lt_succ m)
            (heckeHasVSupportIn_basis (deleteVal (m + 1) p))
          have hM := hasVSupportIn_mul ocneanuMu_hasVSupportIn hRec
          exact hasVSupportIn_weaken hM (by omega0) (by omega0)
        · rw [ite_eq_right hk]
          have hRed := heckeHasVSupportIn_applyDescendingGens (m - findIndex (m + 1) p) (m - 1)
            (heckeHasVSupportIn_basis (deleteVal (m + 1) p))
          have hRec := ocneanuTrace_hasVSupportIn (m + 1) (Nat.zero_lt_succ m) hRed
          have hM := hasVSupportIn_mul (hasVSupportIn_vPow (-1)) hRec
          exact hasVSupportIn_weaken hM (by omega0) (by omega0)
      rw [ocneanuTrace_eq_traceList]
      have h := traceList_hasVSupportIn hBasis (heckeHasVSupportIn_terms hx x.canonical hx)
      exact hasVSupportIn_weaken h (by omega0) (by omega0)

/-- **Morton–Franks–Williams `v`-degree support theorem**: for every nonempty braid closure `c`,
every nonzero monomial of `homflyPoly c` has `v`-exponent in
`[c.word.writhe - (c.strands - 1), c.word.writhe + (c.strands - 1)]`. -/
theorem homflyPoly_hasVSupportIn (c : Closure) (hn : 0 < c.strands) :
    HasVSupportIn (homflyPoly c)
      (c.word.writhe - ((c.strands - 1 : Nat) : Int))
      (c.word.writhe + ((c.strands - 1 : Nat) : Int)) := by
  unfold homflyPoly
  have h := ocneanuTrace_hasVSupportIn c.strands hn (braidHecke_hasVSupportIn c.word)
  exact hasVSupportIn_weaken h (by omega0) (by omega0)

end

end Purelib.Topology.Knot.Invariants.Homfly
