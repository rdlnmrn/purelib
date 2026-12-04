module

public import Purelib.LinearAlgebra.Matrix.Integral.Rank
public import Purelib.Polynomial.Laurent.BivariateInt
public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Homology.Khovanov.ChainComplex
public import Purelib.Topology.Knot.Invariants.Jones
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.All
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive bigraded Khovanov homology and Jones categorification

Computes exact rational bigraded Khovanov homology `khovanovBetti`, the bivariate Poincaré
polynomial `khovanovPoincare`, and the graded Euler characteristic `khovanovEulerQ` on top of
`Khovanov.ChainComplex` and `LinearAlgebra.Matrix.Integral.Rank`. Proves universal chain-level
categorification `qToA (chainEulerQ D) = unnormalizedJones D` and homology-level categorification
`qToA (khovanovEulerQ D) = unnormalizedJones D` under `checkDSquaredZero D = true`.
-/

namespace Purelib.Topology.Knot.Homology.Khovanov

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.LinearAlgebra.Matrix.Integral.Rank
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.BivariateInt
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Homology.Khovanov.ChainComplex
open Purelib.Topology.Knot.Invariants.Jones
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic

public section

/-! ## Bigraded Khovanov homology, Poincaré polynomial, and Euler characteristic -/

/-- Minimum possible homological degree `i_min = -n_-` of `C^{i, j}(D)`. -/
@[expose] def minHomDeg (D : LinkDiagram) : Int :=
  -(negCrossings D : Int)

/-- Maximum possible homological degree `i_max = n_+` of `C^{i, j}(D)`. -/
@[expose] def maxHomDeg (D : LinkDiagram) : Int :=
  (posCrossings D : Int)

/-- Minimum possible quantum degree `j_min` across all states of `D`. -/
@[expose] def minQuantDeg (D : LinkDiagram) : Int :=
  let maxCircles := 2 * D.crossings + D.trivialCircles
  0 - (maxCircles : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)

/-- Maximum possible quantum degree `j_max` across all states of `D`. -/
@[expose] def maxQuantDeg (D : LinkDiagram) : Int :=
  let maxCircles := 2 * D.crossings + D.trivialCircles
  (maxCircles : Int) + (D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)

/-- Exact rational Khovanov Betti number `dim_ℚ Kh^{i, j}(D; ℚ)` using precomputed circle
table `tbl`. -/
@[expose] def khovanovDimTable (D : LinkDiagram) (tbl : List (List (List Nat)))
    (i j : Int) : Nat :=
  let dimC := (basisAtTable D tbl i j).length
  if dimC = 0 then 0
  else
    let rOut := matRank (diffMatrixTable D tbl i j)
    let rIn := matRank (diffMatrixTable D tbl (i - 1) j)
    dimC - rOut - rIn

/-- Exact rational Khovanov Betti number `dim_ℚ Kh^{i, j}(D; ℚ)` at bigrading `(i, j)`. -/
@[expose] def khovanovDim (D : LinkDiagram) (i j : Int) : Nat :=
  khovanovDimTable D (buildCircleTable D) i j

/-- List of all integers `[lo, lo + 1, ..., hi]` (empty if `hi < lo`). -/
@[expose] def intRange (lo hi : Int) : List Int :=
  if hi < lo then []
  else (natRange ((hi - lo).toNat + 1)).map (fun (k : Nat) => lo + (k : Int))

/-- Single-sweep `d² = 0` check at fixed quantum degree `j`, carrying `prevDiff = d^{i-1, j}` so
each differential matrix is built at most once and empty chain groups short-circuit. -/
@[expose] def checkDSquaredZeroJ (D : LinkDiagram) (tbl : List (List (List Nat))) (j : Int) :
    List Int → List (List Int) → Bool
  | [], _ => true
  | [_], _ => true
  | i :: rest, prevDiff =>
      let dimC := (basisAtTable D tbl i j).length
      if dimC = 0 then
        checkDSquaredZeroJ D tbl j rest []
      else
        let currDiff := diffMatrixTable D tbl i j
        let ok := if prevDiff.isEmpty || currDiff.isEmpty then true
                  else matIsZero (matMulRect currDiff prevDiff)
        ok && checkDSquaredZeroJ D tbl j rest currDiff

/-- Exhaustive executable verification that `d^{i+1, j} ∘ d^{i, j} = 0` for every bigrading
`(i, j)` of the Khovanov chain complex of `D`. -/
@[expose] def checkDSquaredZero (D : LinkDiagram) : Bool :=
  let tbl := buildCircleTable D
  let is := intRange (minHomDeg D) (maxHomDeg D)
  let js := intRange (minQuantDeg D) (maxQuantDeg D)
  js.all (fun j => checkDSquaredZeroJ D tbl j is [])

/-- Sweep homological degrees `is` at fixed quantum degree `j`, carrying `rIn = rank d^{i-1, j}`
so each differential matrix and its rank is computed at most once. -/
@[expose] def khovanovSweepJ (D : LinkDiagram) (tbl : List (List (List Nat))) (j : Int) :
    List Int → Nat → BivLaurentInt → BivLaurentInt
  | [], _, acc => acc
  | [i], rIn, acc =>
      let dimC := (basisAtTable D tbl i j).length
      if dimC = 0 then acc
      else
        let d := dimC - rIn
        if d = 0 then acc else BivariateInt.add acc (BivariateInt.monomial (d : Int) i j)
  | i :: rest, rIn, acc =>
      let dimC := (basisAtTable D tbl i j).length
      if dimC = 0 then
        khovanovSweepJ D tbl j rest 0 acc
      else
        let rOut := matRank (diffMatrixTable D tbl i j)
        let d := dimC - rOut - rIn
        let acc' :=
          if d = 0 then acc
          else BivariateInt.add acc (BivariateInt.monomial (d : Int) i j)
        khovanovSweepJ D tbl j rest rOut acc'

/-- Bigraded rational Khovanov Poincaré polynomial
`Kh_D(t, q) = ∑_{i, j} dim_ℚ Kh^{i, j}(D; ℚ) · t^i q^j ∈ BivLaurentInt`,
storing homological degree `i` as the first (`v`) exponent and quantum degree `j` as the
second (`z`) exponent. -/
@[expose] def khovanovPoly (D : LinkDiagram) : BivLaurentInt :=
  let tbl := buildCircleTable D
  let is := intRange (minHomDeg D) (maxHomDeg D)
  let js := intRange (minQuantDeg D) (maxQuantDeg D)
  js.foldl (fun acc j => khovanovSweepJ D tbl j is 0 acc) BivariateInt.zero

/-- Total rank `∑_{i, j} dim_ℚ Kh^{i, j}(D; ℚ)` of the rational Khovanov homology of `D`. -/
@[expose] def khovanovTotalRank (D : LinkDiagram) : Nat :=
  (khovanovPoly D).terms.foldl (fun acc t => acc + t.2.toNat) 0

/-- Evaluate a bivariate Laurent polynomial `P(t, q)` at `t = -1`, returning `P(-1, q) ∈ ℤ[q, q⁻¹]`. -/
@[expose] def evalBivAtNegOne (p : BivLaurentInt) : LaurentInt :=
  p.terms.foldl (fun acc t =>
    let i := t.1.1
    let j := t.1.2
    let c := t.2
    let signedC := if i % 2 = 0 then c else -c
    Integer.add acc (Integer.monomial signedC j)) Integer.zero

/-- Graded Euler characteristic `χ_q(Kh_D) = Kh_D(-1, q) ∈ ℤ[q, q⁻¹]`, obtained by setting
`t = -1` in `khovanovPoly D`. Under `q = -A⁻²`, this equals the unnormalized Jones polynomial
`(-A² - A⁻²) · jones D`. -/
@[expose] def khovanovEulerQ (D : LinkDiagram) : LaurentInt :=
  evalBivAtNegOne (khovanovPoly D)

/-- Chain-level graded Euler characteristic `χ_q(C_D) = ∑_{i, j} (-1)^i dim C^{i, j}(D) · q^j`
in `ℤ[q, q⁻¹]`, computed directly from the bigraded chain-group dimensions. -/
@[expose] def chainEulerQ (D : LinkDiagram) : LaurentInt :=
  let tbl := buildCircleTable D
  let is := intRange (minHomDeg D) (maxHomDeg D)
  let js := intRange (minQuantDeg D) (maxQuantDeg D)
  js.foldl (fun acc j =>
    let coeff : Int := is.foldl (fun s i =>
      let d : Int := ((basisAtTable D tbl i j).length : Int)
      s + if i % 2 = 0 then d else -d) 0
    Integer.add acc (Integer.monomial coeff j)) Integer.zero

/-- The Khovanov graded dimension `q + q⁻¹ ∈ ℤ[q, q⁻¹]` of the Frobenius algebra `V = ℚ[X]/(X²)`. -/
@[expose] def kauffmanQ : LaurentInt :=
  Integer.add (Integer.monomial 1 1) (Integer.monomial 1 (-1))

/-- Convert a `q`-Laurent polynomial (`ℤ[q, q⁻¹]`) into an `A`-Laurent polynomial (`ℤ[A, A⁻¹]`)
under the Khovanov–Kauffman change of variables `q = -A⁻²`. -/
@[expose] def qToA (p : LaurentInt) : LaurentInt :=
  p.terms.foldl (fun acc t =>
    let j := t.1
    let c := t.2
    let signedC := if j % 2 = 0 then c else -c
    Integer.add acc (Integer.monomial signedC (-2 * j))) Integer.zero

/-- Unnormalized Jones polynomial `(-A² - A⁻²) · jones D` in `ℤ[A, A⁻¹]`. -/
@[expose] def unnormalizedJones (D : LinkDiagram) : LaurentInt :=
  Integer.mul kauffmanD (jones D)

/-! ## General algebraic telescoping theorem for finite chain complexes -/

/-- Alternating finite sum `∑_{k < n} (-1)^k f(k)`. -/
@[expose] def altSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => altSum f k + if k % 2 = 0 then f k else -f k

/-- Exact alternating Euler-characteristic telescoping for any finite chain complex:
if `dim C_k = dim H_k + rank d_{k+1} + rank d_k` at every degree `k < n` with `rank d_0 = 0`
and `rank d_n = 0`, then `∑_{k < n} (-1)^k dim H_k = ∑_{k < n} (-1)^k dim C_k`. -/
theorem euler_characteristic_telescopes
    (n : Nat) (dimC dimH rankD : Nat → Int)
    (hStart : rankD 0 = 0)
    (hExact : ∀ k, k < n → dimC k = dimH k + rankD (k + 1) + rankD k)
    (hEnd : rankD n = 0) :
    altSum dimH n = altSum dimC n := by
  suffices hGen : ∀ m ≤ n,
      altSum dimC m = altSum dimH m + (if m % 2 = 0 then -rankD m else rankD m) by
    have hFull := hGen n (Nat.le_refl n)
    rw [hEnd] at hFull
    by_cases hEven : n % 2 = 0
    · rw [ite_eq_left hEven] at hFull; omega0
    · rw [ite_eq_right hEven] at hFull; omega0
  intro m hm
  induction m with
  | zero =>
      change (0 : Int) = 0 + (if 0 % 2 = 0 then -rankD 0 else rankD 0)
      rw [hStart]; rfl
  | succ k ih =>
      have hkLt : k < n := hm
      have hPrev := ih (Nat.le_of_succ_le hm)
      have hRel := hExact k hkLt
      change altSum dimC k + (if k % 2 = 0 then dimC k else -dimC k) =
        (altSum dimH k + (if k % 2 = 0 then dimH k else -dimH k)) +
        (if (k + 1) % 2 = 0 then -rankD (k + 1) else rankD (k + 1))
      by_cases hEven : k % 2 = 0
      · have hOdd : (k + 1) % 2 ≠ 0 := by omega0
        rw [ite_eq_left hEven] at hPrev
        rw [ite_eq_left hEven, ite_eq_left hEven, ite_eq_right hOdd]
        omega0
      · have hEven' : (k + 1) % 2 = 0 := by omega0
        rw [ite_eq_right hEven] at hPrev
        rw [ite_eq_right hEven, ite_eq_right hEven, ite_eq_left hEven']
        omega0

/-- The unknot diagram `LinkDiagram.unknot` has Khovanov Poincaré polynomial `q⁻¹ + q`
(total rank `2`), `d² = 0`, and Euler characteristic matching `unnormalizedJones`. -/
theorem khovanov_unknot :
    checkDSquaredZero LinkDiagram.unknot = true ∧
    khovanovPoly LinkDiagram.unknot =
      BivariateInt.add (BivariateInt.monomial 1 0 (-1)) (BivariateInt.monomial 1 0 1) ∧
    qToA (khovanovEulerQ LinkDiagram.unknot) = unnormalizedJones LinkDiagram.unknot := by
  decide +kernel

/-! ## Chain-level and homology-level Euler characteristic categorification -/

private theorem int_add_assoc_kh (a b c : Int) : a + b + c = a + (b + c) := by omega0

private theorem int_add_zero_kh (a : Int) : a + 0 = a := by omega0

private theorem int_zero_add_kh (a : Int) : 0 + a = a := by omega0

private theorem foldl_add_int_shift {α : Type} (f : α → Int) :
    ∀ (xs : List α) (init : Int),
      xs.foldl (fun s x => s + f x) init = init + xs.foldl (fun s x => s + f x) 0
  | [], init => (int_add_zero_kh init).symm
  | x :: rest, init => by
      change rest.foldl (fun s y => s + f y) (init + f x) =
        init + rest.foldl (fun s y => s + f y) (0 + f x)
      rw [foldl_add_int_shift f rest (init + f x),
          foldl_add_int_shift f rest (0 + f x), int_zero_add_kh, int_add_assoc_kh]

private theorem foldl_add_int_cons {α : Type} (f : α → Int) (x : α) (xs : List α) :
    (x :: xs).foldl (fun s y => s + f y) 0 = f x + xs.foldl (fun s y => s + f y) 0 := by
  change xs.foldl (fun s y => s + f y) (0 + f x) = _
  rw [int_zero_add_kh]
  exact foldl_add_int_shift f xs (f x)

private theorem foldl_add_int_append {α : Type} (f : α → Int) :
    ∀ (xs ys : List α),
      (xs ++ ys).foldl (fun s x => s + f x) 0 =
        xs.foldl (fun s x => s + f x) 0 + ys.foldl (fun s x => s + f x) 0
  | [], ys => (int_zero_add_kh _).symm
  | x :: rest, ys => by
      change (x :: (rest ++ ys)).foldl (fun s y => s + f y) 0 = _
      rw [foldl_add_int_cons f x (rest ++ ys), foldl_add_int_cons f x rest,
          foldl_add_int_append f rest ys, int_add_assoc_kh]

private theorem foldl_add_int_map {α β : Type} (g : α → β) (f : β → Int) :
    ∀ (xs : List α) (init : Int),
      (xs.map g).foldl (fun s y => s + f y) init = xs.foldl (fun s x => s + f (g x)) init
  | [], _ => rfl
  | x :: rest, init => foldl_add_int_map g f rest (init + f (g x))

private theorem foldl_add_int_congr {α : Type} (f g : α → Int) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) →
      xs.foldl (fun s x => s + f x) 0 = xs.foldl (fun s x => s + g x) 0
  | [], _ => rfl
  | x :: rest, h => by
      rw [foldl_add_int_cons f x rest, foldl_add_int_cons g x rest,
          h x List.mem_cons_self,
          foldl_add_int_congr f g rest (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem foldl_add_int_zero {α : Type} (f : α → Int) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = 0) → xs.foldl (fun s x => s + f x) 0 = 0
  | [], _ => rfl
  | x :: rest, h => by
      rw [foldl_add_int_cons f x rest, h x List.mem_cons_self,
          foldl_add_int_zero f rest (fun y hy => h y (List.mem_cons_of_mem x hy))]
      rfl

private theorem foldl_add_int_swap {α β : Type} (f : α → β → Int) :
    ∀ (xs : List α) (ys : List β),
      xs.foldl (fun s x => s + ys.foldl (fun t y => t + f x y) 0) 0 =
        ys.foldl (fun t y => t + xs.foldl (fun s x => s + f x y) 0) 0
  | [], ys => by
      change (0 : Int) = ys.foldl (fun t _ => t + 0) 0
      exact (foldl_add_int_zero (fun _ => (0 : Int)) ys (fun _ _ => rfl)).symm
  | x :: rest, ys => by
      rw [foldl_add_int_cons _ x rest, foldl_add_int_swap f rest ys]
      have hDist : ∀ (zs : List β) (g1 g2 : β → Int),
          zs.foldl (fun t y => t + g1 y) 0 + zs.foldl (fun t y => t + g2 y) 0 =
            zs.foldl (fun t y => t + (g1 y + g2 y)) 0 := by
        intro zs g1 g2
        induction zs with
        | nil => rfl
        | cons z zs' ih =>
            rw [foldl_add_int_cons g1 z zs', foldl_add_int_cons g2 z zs',
                foldl_add_int_cons (fun y => g1 y + g2 y) z zs', ← ih]
            omega0
      rw [hDist]
      refine foldl_add_int_congr _ _ ys (fun y _ => ?_)
      exact (foldl_add_int_cons (fun a => f a y) x rest).symm

private theorem foldl_add_int_mul_left {α : Type} (c : Int) (f : α → Int) :
    ∀ (xs : List α),
      c * xs.foldl (fun s x => s + f x) 0 = xs.foldl (fun s x => s + c * f x) 0
  | [] => Int.mul_zero c
  | x :: rest => by
      rw [foldl_add_int_cons f x rest, foldl_add_int_cons (fun y => c * f y) x rest,
          Data.Int.Arithmetic.mul_add, foldl_add_int_mul_left c f rest]

private theorem foldl_add_laurent_shift {α : Type} (f : α → LaurentInt) :
    ∀ (xs : List α) (init : LaurentInt),
      xs.foldl (fun acc x => Integer.add acc (f x)) init =
        Integer.add init (xs.foldl (fun acc x => Integer.add acc (f x)) Integer.zero)
  | [], init => (Integer.add_zero init).symm
  | x :: rest, init => by
      change rest.foldl (fun acc y => Integer.add acc (f y)) (Integer.add init (f x)) =
        Integer.add init (rest.foldl (fun acc y => Integer.add acc (f y)) (Integer.add Integer.zero (f x)))
      rw [foldl_add_laurent_shift f rest (Integer.add init (f x)),
          foldl_add_laurent_shift f rest (Integer.add Integer.zero (f x)),
          Integer.zero_add, Integer.add_assoc]

private theorem foldl_add_laurent_cons {α : Type} (f : α → LaurentInt) (x : α) (xs : List α) :
    (x :: xs).foldl (fun acc y => Integer.add acc (f y)) Integer.zero =
      Integer.add (f x) (xs.foldl (fun acc y => Integer.add acc (f y)) Integer.zero) := by
  change xs.foldl (fun acc y => Integer.add acc (f y)) (Integer.add Integer.zero (f x)) = _
  rw [Integer.zero_add]
  exact foldl_add_laurent_shift f xs (f x)

private theorem foldl_add_laurent_append {α : Type} (f : α → LaurentInt) :
    ∀ (xs ys : List α),
      (xs ++ ys).foldl (fun acc x => Integer.add acc (f x)) Integer.zero =
        Integer.add (xs.foldl (fun acc x => Integer.add acc (f x)) Integer.zero)
          (ys.foldl (fun acc x => Integer.add acc (f x)) Integer.zero)
  | [], ys => (Integer.zero_add _).symm
  | x :: rest, ys => by
      change (x :: (rest ++ ys)).foldl (fun acc y => Integer.add acc (f y)) Integer.zero = _
      rw [foldl_add_laurent_cons f x (rest ++ ys), foldl_add_laurent_cons f x rest,
          foldl_add_laurent_append f rest ys, Integer.add_assoc]

private theorem foldl_add_laurent_map {α β : Type} (g : α → β) (f : β → LaurentInt) :
    ∀ (xs : List α) (init : LaurentInt),
      (xs.map g).foldl (fun acc y => Integer.add acc (f y)) init =
        xs.foldl (fun acc x => Integer.add acc (f (g x))) init
  | [], _ => rfl
  | x :: rest, init => foldl_add_laurent_map g f rest (Integer.add init (f (g x)))

private theorem foldl_add_laurent_congr {α : Type} (f g : α → LaurentInt) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) →
      xs.foldl (fun acc x => Integer.add acc (f x)) Integer.zero =
        xs.foldl (fun acc x => Integer.add acc (g x)) Integer.zero
  | [], _ => rfl
  | x :: rest, h => by
      rw [foldl_add_laurent_cons f x rest, foldl_add_laurent_cons g x rest,
          h x List.mem_cons_self,
          foldl_add_laurent_congr f g rest (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem foldl_add_laurent_mul_left {α : Type} (c : LaurentInt) (f : α → LaurentInt) :
    ∀ (xs : List α),
      Integer.mul c (xs.foldl (fun acc x => Integer.add acc (f x)) Integer.zero) =
        xs.foldl (fun acc x => Integer.add acc (Integer.mul c (f x))) Integer.zero
  | [] => Integer.mul_zero c
  | x :: rest => by
      rw [foldl_add_laurent_cons f x rest,
          foldl_add_laurent_cons (fun y => Integer.mul c (f y)) x rest,
          Integer.mul_add, foldl_add_laurent_mul_left c f rest]

private theorem coeff_foldl_add_laurent {α : Type} (f : α → LaurentInt) (e : Int) :
    ∀ (xs : List α),
      Integer.coeff (xs.foldl (fun acc x => Integer.add acc (f x)) Integer.zero) e =
        xs.foldl (fun s x => s + Integer.coeff (f x) e) 0
  | [] => rfl
  | x :: rest => by
      rw [foldl_add_laurent_cons f x rest, foldl_add_int_cons (fun y => Integer.coeff (f y) e) x rest,
          Integer.coeff_add, coeff_foldl_add_laurent f e rest]

/-! ### `qToA` homomorphism lemmas (`q = -A⁻²`) -/

private theorem int_mod2_eq_zero_of_neg_two_mul {t e : Int} (h : -2 * t = e) : e % 2 = 0 := by omega0

private theorem int_eq_neg_div2_of_neg_two_mul {t e : Int} (h : -2 * t = e) : t = -(e / 2) := by omega0

private theorem int_neg_two_mul_of_eq_neg_div2 {t e : Int} (hMod : e % 2 = 0) (hEq : t = -(e / 2)) :
    -2 * t = e := by omega0

private theorem int_lt_trans_kh {a b c : Int} (h1 : a < b) (h2 : b < c) : a < c := by omega0

private theorem int_ne_of_lt_kh {a b : Int} (h : a < b) : b ≠ a := by omega0

private theorem foldl_qToA_terms_eq (e : Int) :
    ∀ (xs : List (Int × Int)), Integer.isCanonical xs = true →
      xs.foldl (fun s (t : Int × Int) =>
        s + Integer.coeff (Integer.monomial (if t.1 % 2 = 0 then t.2 else -t.2) (-2 * t.1)) e) 0 =
      if e % 2 = 0 then
        if (-(e / 2)) % 2 = 0 then Integer.coeffList (-(e / 2)) xs
        else -Integer.coeffList (-(e / 2)) xs
      else 0
  | [], _ => by
      change (0 : Int) = if e % 2 = 0 then (if (-(e / 2)) % 2 = 0 then 0 else -(0 : Int)) else 0
      by_cases hE : e % 2 = 0
      · rw [ite_eq_left hE]
        by_cases hJ : (-(e / 2)) % 2 = 0
        · rw [ite_eq_left hJ]
        · rw [ite_eq_right hJ]; rfl
      · rw [ite_eq_right hE]
  | (e', c') :: rest, hCan => by
      have ⟨_, hFrom⟩ := Integer.and_true_iff.mp hCan
      rw [foldl_add_int_cons _ (e', c') rest,
          foldl_qToA_terms_eq e rest (Integer.isCanonical_of_from hFrom),
          Integer.coeff_monomial]
      change (if -2 * e' = e then (if e' % 2 = 0 then c' else -c') else 0) + _ = _
      by_cases hE : e % 2 = 0
      · rw [ite_eq_left hE, ite_eq_left hE]
        change (if -2 * e' = e then (if e' % 2 = 0 then c' else -c') else 0) + _ =
          if (-(e / 2)) % 2 = 0 then (if e' = -(e / 2) then c' else Integer.coeffList (-(e / 2)) rest)
          else -(if e' = -(e / 2) then c' else Integer.coeffList (-(e / 2)) rest)
        by_cases hMatch : e' = -(e / 2)
        · have hNeg2 : -2 * e' = e := int_neg_two_mul_of_eq_neg_div2 hE hMatch
          rw [ite_eq_left hNeg2, ite_eq_left hMatch]
          have hRestZero : Integer.coeffList (-(e / 2)) rest = 0 := by
            have hAux : ∀ {ys : List (Int × Int)},
                (∀ t ∈ ys, -(e / 2) < t.1) → Integer.coeffList (-(e / 2)) ys = 0 := by
              intro ys
              induction ys with
              | nil => intro _; rfl
              | cons u us ih =>
                  intro hAll
                  have hu : -(e / 2) < u.1 := hAll u List.mem_cons_self
                  change (if u.1 = -(e / 2) then u.2 else Integer.coeffList (-(e / 2)) us) = 0
                  rw [ite_eq_right (int_ne_of_lt_kh hu)]
                  exact ih (fun t ht => hAll t (List.mem_cons_of_mem u ht))
            exact hAux (fun t ht => hMatch ▸ Integer.isCanonicalFrom_mem_gt hFrom t ht)
          rw [hRestZero, ← hMatch]
          by_cases hPar : e' % 2 = 0
          · rw [ite_eq_left hPar, ite_eq_left hPar]; exact int_add_zero_kh c'
          · rw [ite_eq_right hPar, ite_eq_right hPar]; change -c' + -0 = -c'; omega0
        · have hNeNeg2 : -2 * e' ≠ e := fun h => hMatch (int_eq_neg_div2_of_neg_two_mul h)
          rw [ite_eq_right hNeNeg2, ite_eq_right hMatch]
          exact int_zero_add_kh _
      · have hNeNeg2 : -2 * e' ≠ e := fun h => hE (int_mod2_eq_zero_of_neg_two_mul h)
        rw [ite_eq_right hE, ite_eq_right hE, ite_eq_right hNeNeg2]
        rfl

/-- Exact coefficient formula for `qToA p` (`q = -A⁻²`): `A^e` has coefficient
`(-1)^{-e/2} · coeff p (-e/2)` for even `e`, and `0` for odd `e`. -/
theorem coeff_qToA (p : LaurentInt) (e : Int) :
    Integer.coeff (qToA p) e =
      if e % 2 = 0 then
        if (-(e / 2)) % 2 = 0 then Integer.coeff p (-(e / 2))
        else -Integer.coeff p (-(e / 2))
      else 0 := by
  unfold qToA
  rw [coeff_foldl_add_laurent _ e p.terms]
  exact foldl_qToA_terms_eq e p.terms p.canonical

/-- `qToA` preserves `0`. -/
theorem qToA_zero : qToA Integer.zero = Integer.zero := rfl

/-- `qToA` preserves `1`. -/
theorem qToA_one : qToA Integer.one = Integer.one := by
  refine Integer.ext (fun e => ?_)
  rw [coeff_qToA]
  have hOne : Integer.coeff Integer.one = Integer.coeff (Integer.monomial 1 0) := rfl
  by_cases h0 : e = 0
  · subst h0; rfl
  · by_cases hE : e % 2 = 0
    · rw [ite_eq_left hE]
      have hJNe : (0 : Int) ≠ -(e / 2) := by omega0
      have h0Ne : (0 : Int) ≠ e := fun h => h0 h.symm
      rw [hOne, Integer.coeff_monomial, Integer.coeff_monomial,
          ite_eq_right hJNe, ite_eq_right h0Ne]
      by_cases hJ : (-(e / 2)) % 2 = 0
      · rw [ite_eq_left hJ]
      · rw [ite_eq_right hJ]; rfl
    · rw [ite_eq_right hE, hOne, Integer.coeff_monomial, ite_eq_right (fun h => h0 h.symm)]

/-- `qToA` is additive: `qToA (p + q) = qToA p + qToA q`. -/
theorem qToA_add (p q : LaurentInt) :
    qToA (Integer.add p q) = Integer.add (qToA p) (qToA q) := by
  refine Integer.ext (fun e => ?_)
  rw [Integer.coeff_add, coeff_qToA, coeff_qToA, coeff_qToA, Integer.coeff_add]
  by_cases hE : e % 2 = 0
  · rw [ite_eq_left hE, ite_eq_left hE, ite_eq_left hE]
    by_cases hJ : (-(e / 2)) % 2 = 0
    · rw [ite_eq_left hJ, ite_eq_left hJ, ite_eq_left hJ]
    · rw [ite_eq_right hJ, ite_eq_right hJ, ite_eq_right hJ]; omega0
  · rw [ite_eq_right hE, ite_eq_right hE, ite_eq_right hE]; rfl

/-- `qToA` on a monomial `c · q^j` gives `((-1)^j · c) · A^{-2j}`. -/
theorem qToA_monomial (c j : Int) :
    qToA (Integer.monomial c j) =
      Integer.monomial (if j % 2 = 0 then c else -c) (-2 * j) := by
  refine Integer.ext (fun e => ?_)
  rw [coeff_qToA, Integer.coeff_monomial, Integer.coeff_monomial]
  by_cases hE : e % 2 = 0
  · rw [ite_eq_left hE]
    by_cases hMatch : j = -(e / 2)
    · have hNeg2 : -2 * j = e := int_neg_two_mul_of_eq_neg_div2 hE hMatch
      rw [ite_eq_left hMatch, ite_eq_left hNeg2, ← hMatch]
    · have hNeNeg2 : -2 * j ≠ e := fun h => hMatch (int_eq_neg_div2_of_neg_two_mul h)
      rw [ite_eq_right hMatch, ite_eq_right hNeNeg2]
      by_cases hPar : (-(e / 2)) % 2 = 0
      · rw [ite_eq_left hPar]
      · rw [ite_eq_right hPar]; rfl
  · have hNeNeg2 : -2 * j ≠ e := fun h => hE (int_mod2_eq_zero_of_neg_two_mul h)
    rw [ite_eq_right hE, ite_eq_right hNeNeg2]

private theorem int_div2_sub_two_mul {e j : Int} (hE : e % 2 = 0) :
    -((e - -2 * j) / 2) = -(e / 2) - j := by omega0

private theorem int_sub_neg_two_mul_mod2 {e j : Int} (hE : e % 2 = 0) :
    (e - -2 * j) % 2 = 0 := by omega0

private theorem int_sub_neg_two_mul_mod2_ne {e j : Int} (hE : e % 2 ≠ 0) :
    (e - -2 * j) % 2 ≠ 0 := by omega0

private theorem int_signed_mul_parity (c v a b : Int) :
    (if a % 2 = 0 then c * v else -(c * v)) =
      (if b % 2 = 0 then c else -c) * (if (a - b) % 2 = 0 then v else -v) := by
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a - b) % 2 = 0 := by omega0
    rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left hab]
  · have hab : (a - b) % 2 ≠ 0 := by omega0
    rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right hab]
    have h1 : (-c) * (-v) = c * v := by
      have hNeg1 : (-c) * (-v) + (-c) * v = 0 := by
        rw [← Data.Int.Arithmetic.mul_add]
        have hz : -v + v = 0 := Data.Int.Arithmetic.neg_add_cancel v
        rw [hz, Int.mul_zero]
      have hNeg2 : (-c) * v + c * v = 0 := by
        rw [← Data.Int.Arithmetic.add_mul]
        have hz : -c + c = 0 := Data.Int.Arithmetic.neg_add_cancel c
        rw [hz, Data.Int.Arithmetic.zero_mul]
      omega0
    exact h1.symm
  · have hab : (a - b) % 2 ≠ 0 := by omega0
    rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right hab]
    have h1 : c * (-v) + c * v = 0 := by
      rw [← Data.Int.Arithmetic.mul_add]
      have hz : -v + v = 0 := Data.Int.Arithmetic.neg_add_cancel v
      rw [hz, Int.mul_zero]
    omega0
  · have hab : (a - b) % 2 = 0 := by omega0
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left hab]
    have h1 : (-c) * v + c * v = 0 := by
      rw [← Data.Int.Arithmetic.add_mul]
      have hz : -c + c = 0 := Data.Int.Arithmetic.neg_add_cancel c
      rw [hz, Data.Int.Arithmetic.zero_mul]
    omega0

/-- `qToA` commutes with multiplication by a monomial `c · q^j`. -/
theorem qToA_mul_monomial (c j : Int) (p : LaurentInt) :
    qToA (Integer.mul (Integer.monomial c j) p) =
      Integer.mul (qToA (Integer.monomial c j)) (qToA p) := by
  refine Integer.ext (fun e => ?_)
  rw [qToA_monomial, Integer.monomial_mul, Integer.monomial_mul,
      coeff_qToA, Integer.coeff_mulMonomial, Integer.coeff_mulMonomial, coeff_qToA]
  by_cases hE : e % 2 = 0
  · rw [ite_eq_left hE, ite_eq_left (int_sub_neg_two_mul_mod2 hE),
        int_div2_sub_two_mul hE]
    exact int_signed_mul_parity c (Integer.coeff p (-(e / 2) - j)) (-(e / 2)) j
  · rw [ite_eq_right hE, ite_eq_right (int_sub_neg_two_mul_mod2_ne hE), Int.mul_zero]

/-- `qToA` maps the Frobenius graded dimension `q + q⁻¹` to the Kauffman loop value `d = -A² - A⁻²`. -/
theorem qToA_kauffmanQ : qToA kauffmanQ = kauffmanD := by
  unfold kauffmanQ kauffmanD
  rw [qToA_add, qToA_monomial, qToA_monomial, Integer.add_comm]
  rfl

/-- `qToA` commutes with multiplication by `q + q⁻¹`. -/
theorem qToA_mul_kauffmanQ (p : LaurentInt) :
    qToA (Integer.mul kauffmanQ p) = Integer.mul kauffmanD (qToA p) := by
  unfold kauffmanQ
  rw [Integer.add_mul, qToA_add, qToA_mul_monomial, qToA_mul_monomial,
      ← Integer.add_mul, ← qToA_add]
  change Integer.mul (qToA kauffmanQ) (qToA p) = _
  rw [qToA_kauffmanQ]

/-- `qToA` maps `(q + q⁻¹)^k` to `d^k = (-A² - A⁻²)^k`. -/
theorem qToA_pow_kauffmanQ : ∀ k : Nat,
    qToA (Integer.pow kauffmanQ k) = Integer.pow kauffmanD k
  | 0 => qToA_one
  | k + 1 => by
      rw [Integer.pow_succ, Integer.pow_succ, qToA_mul_kauffmanQ, qToA_pow_kauffmanQ k]

private theorem qToA_foldl_add {α : Type} (f : α → LaurentInt) :
    ∀ (xs : List α),
      qToA (xs.foldl (fun acc x => Integer.add acc (f x)) Integer.zero) =
        xs.foldl (fun acc x => Integer.add acc (qToA (f x))) Integer.zero
  | [] => qToA_zero
  | x :: rest => by
      rw [foldl_add_laurent_cons f x rest,
          foldl_add_laurent_cons (fun y => qToA (f y)) x rest,
          qToA_add, qToA_foldl_add f rest]

/-! ### Range splitting, mask polynomial, and `qToA (chainEulerQ D) = unnormalizedJones D` -/

private theorem natRangeAux_append_acc :
    ∀ (n : Nat) (acc1 acc2 : List Nat),
      natRangeAux n (acc1 ++ acc2) = natRangeAux n acc1 ++ acc2
  | 0, _, _ => rfl
  | n + 1, acc1, acc2 => natRangeAux_append_acc n (n :: acc1) acc2

private theorem natRange_succ (n : Nat) : natRange (n + 1) = natRange n ++ [n] := by
  unfold natRange
  change natRangeAux n (n :: []) = natRangeAux n [] ++ [n]
  exact natRangeAux_append_acc n [] [n]

private theorem list_append_nil_kh {α : Type} : ∀ xs : List α, xs ++ [] = xs
  | [] => rfl
  | x :: rest => congrArg (x :: ·) (list_append_nil_kh rest)

private theorem list_append_assoc_kh {α : Type} :
    ∀ xs ys zs : List α, (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: rest, ys, zs => congrArg (x :: ·) (list_append_assoc_kh rest ys zs)

private theorem list_append_length_kh {α : Type} :
    ∀ xs ys : List α, (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: rest, ys => by
      change (rest ++ ys).length + 1 = (rest.length + 1) + ys.length
      rw [list_append_length_kh rest ys]; omega0

private theorem natRange_add (a : Nat) :
    ∀ b : Nat, natRange (a + b) = natRange a ++ (natRange b).map (fun x => x + a)
  | 0 => by
      change natRange a = natRange a ++ []
      exact (list_append_nil_kh _).symm
  | b + 1 => by
      have hStep : a + (b + 1) = (a + b) + 1 := Nat.add_assoc a b 1
      rw [hStep, natRange_succ, natRange_add a b, natRange_succ]
      have hMapAppend : ∀ (xs ys : List Nat) (g : Nat → Nat),
          (xs ++ ys).map g = xs.map g ++ ys.map g := by
        intro xs ys g
        induction xs with
        | nil => rfl
        | cons z zs ih => change g z :: (zs ++ ys).map g = g z :: (zs.map g ++ ys.map g); rw [ih]
      rw [hMapAppend]
      have hComm : b + a = a + b := Nat.add_comm b a
      change (natRange a ++ (natRange b).map (fun x => x + a)) ++ [a + b] =
        natRange a ++ ((natRange b).map (fun x => x + a) ++ [b + a])
      rw [hComm, list_append_assoc_kh]

private theorem foldl_natRange_ite_eq_of_lt (f : Nat → Int) :
    ∀ (n k : Nat), k < n →
      (natRange n).foldl (fun s m => s + if m = k then f m else 0) 0 = f k
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, k, h => by
      rw [natRange_succ, foldl_add_int_append]
      change (natRange n).foldl (fun s m => s + if m = k then f m else 0) 0 +
        (0 + if n = k then f n else 0) = f k
      cases Nat.decLt k n with
      | isTrue hLt =>
          have hNe : n ≠ k := fun hEq => Nat.lt_irrefl n (hEq ▸ hLt)
          rw [ite_eq_right hNe, foldl_natRange_ite_eq_of_lt f n k hLt]
          omega0
      | isFalse hGe =>
          have hEq : n = k := by omega0
          subst hEq
          have hZero : (natRange n).foldl (fun s m => s + if m = n then f m else 0) 0 = 0 := by
            refine foldl_add_int_zero _ (natRange n) (fun m hm => ?_)
            have hMLt : m < n := (mem_natRange_iff n m).mp hm
            exact ite_eq_right (fun (hEq : m = n) => Nat.lt_irrefl n (hEq ▸ hMLt))
          rw [hZero, ite_eq_left rfl]
          omega0

private theorem foldl_natRange_ite_eq_of_ge (f : Nat → Int) (n k : Nat) (hGe : ¬ k < n) :
    (natRange n).foldl (fun s m => s + if m = k then f m else 0) 0 = 0 := by
  refine foldl_add_int_zero _ (natRange n) (fun m hm => ?_)
  have hMLt : m < n := (mem_natRange_iff n m).mp hm
  exact ite_eq_right (fun (hEq : m = k) => hGe (hEq ▸ hMLt))

private theorem int_ofNat_toNat_eq {x : Int} (h : 0 ≤ x) : ((x.toNat : Nat) : Int) = x := by
  cases x with
  | ofNat n => rfl
  | negSucc n => exact False.elim (by omega0)

private theorem int_nat_lt_succ_of_cast_le {a b : Nat} {lo x hi : Int}
    (ha : (a : Int) = x - lo) (hb : (b : Int) = hi - lo) (h2 : x ≤ hi) : a < b + 1 := by omega0

private theorem int_nat_eq_of_add_eq {k a : Nat} {lo x : Int}
    (ha : (a : Int) = x - lo) (h : lo + (k : Int) = x) : k = a := by omega0

private theorem int_add_eq_of_nat_eq {k a : Nat} {lo x : Int}
    (ha : (a : Int) = x - lo) (h : k = a) : lo + (k : Int) = x := by omega0

private theorem int_add_ne_of_out {k b : Nat} {lo hi x : Int}
    (hb : (b : Int) = hi - lo) (hk : k < b + 1) (hOut : x < lo ∨ hi < x) :
    lo + (k : Int) ≠ x := by
  rcases hOut with h1 | h2 <;> omega0

private theorem int_toNat_lt_succ_of_le {lo x hi : Int} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    (x - lo).toNat < (hi - lo).toNat + 1 :=
  int_nat_lt_succ_of_cast_le (int_ofNat_toNat_eq (by omega0)) (int_ofNat_toNat_eq (by omega0)) h2

private theorem int_lo_add_eq_iff {lo x : Int} (k : Nat) (h1 : lo ≤ x) :
    lo + (k : Int) = x ↔ k = (x - lo).toNat :=
  let ha := int_ofNat_toNat_eq (x := x - lo) (by omega0)
  ⟨int_nat_eq_of_add_eq ha, int_add_eq_of_nat_eq ha⟩

private theorem foldl_intRange_ite_eq_of_mem (f : Int → Int) {lo hi x : Int}
    (hLo : lo ≤ x) (hHi : x ≤ hi) :
    (intRange lo hi).foldl (fun s y => s + if y = x then f y else 0) 0 = f x := by
  unfold intRange
  have hNotLt : ¬ hi < lo := by omega0
  rw [ite_eq_right hNotLt, foldl_add_int_map]
  have hK : (x - lo).toNat < (hi - lo).toNat + 1 := int_toNat_lt_succ_of_le hLo hHi
  have hCongr : (natRange ((hi - lo).toNat + 1)).foldl
      (fun s (k : Nat) => s + if lo + (k : Int) = x then f (lo + (k : Int)) else 0) 0 =
      (natRange ((hi - lo).toNat + 1)).foldl
      (fun s (k : Nat) => s + if k = (x - lo).toNat then f (lo + (k : Int)) else 0) 0 := by
    refine foldl_add_int_congr _ _ _ (fun k _ => ?_)
    by_cases hEq : k = (x - lo).toNat
    · rw [ite_eq_left ((int_lo_add_eq_iff k hLo).mpr hEq), ite_eq_left hEq]
    · rw [ite_eq_right (fun h => hEq ((int_lo_add_eq_iff k hLo).mp h)), ite_eq_right hEq]
  rw [hCongr, foldl_natRange_ite_eq_of_lt _ _ _ hK]
  have hVal : lo + (((x - lo).toNat : Nat) : Int) = x :=
    int_add_eq_of_nat_eq (int_ofNat_toNat_eq (by omega0)) rfl
  rw [hVal]

private theorem foldl_intRange_ite_eq_of_not_mem (f : Int → Int) {lo hi x : Int}
    (hOut : x < lo ∨ hi < x) :
    (intRange lo hi).foldl (fun s y => s + if y = x then f y else 0) 0 = 0 := by
  unfold intRange
  by_cases hEmpty : hi < lo
  · rw [ite_eq_left hEmpty]; rfl
  · rw [ite_eq_right hEmpty, foldl_add_int_map]
    refine foldl_add_int_zero _ _ (fun k hk => ?_)
    have hKLt : k < (hi - lo).toNat + 1 := (mem_natRange_iff _ k).mp hk
    have hHiSub : (((hi - lo).toNat : Nat) : Int) = hi - lo :=
      int_ofNat_toNat_eq (by clear hOut hKLt hk; omega0)
    exact ite_eq_right (int_add_ne_of_out hHiSub hKLt hOut)

private theorem getBit_lt_two_pow_false {m k : Nat} (hLt : m < 2 ^ k) : getBit m k = false := by
  unfold getBit
  rw [Data.Nat.Division.div_eq_of_lt hLt]
  rfl

private theorem popCountAux_add_two_pow_eq (m k : Nat) :
    popCountAux (m + 2 ^ k) k = popCountAux m k := by
  suffices hGen : ∀ n ≤ k, popCountAux (m + 2 ^ k) n = popCountAux m n from hGen k (Nat.le_refl k)
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      change popCountAux (m + 2 ^ k) n + (if getBit (m + 2 ^ k) n = true then 1 else 0) =
        popCountAux m n + (if getBit m n = true then 1 else 0)
      rw [ih (Nat.le_of_succ_le hn)]
      have hBit : getBit (setBit m k) n = getBit m n := getBit_setBit_lt m k n hn
      exact congrArg (fun b => popCountAux m n + if b = true then 1 else 0) hBit

private def maskPoly (k : Nat) : LaurentInt :=
  (natRange (2 ^ k)).foldl (fun acc mask =>
    Integer.add acc (Integer.monomial 1 ((k : Int) - 2 * (popCountAux mask k : Int)))) Integer.zero

private theorem maskPoly_eq_pow_kauffmanQ : ∀ k : Nat, maskPoly k = Integer.pow kauffmanQ k
  | 0 => by
      unfold maskPoly
      change Integer.add Integer.zero (Integer.monomial 1 0) = Integer.one
      exact Integer.zero_add Integer.one
  | k + 1 => by
      unfold maskPoly
      have hPow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        change 2 ^ k * 2 = 2 ^ k + 2 ^ k; exact nat_mul_two_eq_add (2 ^ k)
      rw [hPow, natRange_add, foldl_add_laurent_append, foldl_add_laurent_map]
      have hLeft : (natRange (2 ^ k)).foldl (fun acc mask =>
          Integer.add acc (Integer.monomial 1 (((k + 1 : Nat) : Int) - 2 * (popCountAux mask (k + 1) : Int))))
          Integer.zero = Integer.mul (Integer.monomial 1 1) (maskPoly k) := by
        unfold maskPoly
        rw [foldl_add_laurent_mul_left]
        refine foldl_add_laurent_congr _ _ (natRange (2 ^ k)) (fun mask hm => ?_)
        have hLt : mask < 2 ^ k := (mem_natRange_iff (2 ^ k) mask).mp hm
        have hBit : getBit mask k = false := getBit_lt_two_pow_false hLt
        have hPop : popCountAux mask (k + 1) = popCountAux mask k := by
          change popCountAux mask k + (if getBit mask k = true then 1 else 0) = popCountAux mask k
          rw [hBit]; rfl
        rw [hPop, Integer.monomial_mul_monomial, Int.one_mul]
        have hExp : ((k + 1 : Nat) : Int) - 2 * (popCountAux mask k : Int) =
            1 + ((k : Int) - 2 * (popCountAux mask k : Int)) := by omega0
        rw [hExp]
      have hRight : (natRange (2 ^ k)).foldl (fun acc mask =>
          Integer.add acc (Integer.monomial 1
            (((k + 1 : Nat) : Int) - 2 * (popCountAux (mask + 2 ^ k) (k + 1) : Int))))
          Integer.zero = Integer.mul (Integer.monomial 1 (-1)) (maskPoly k) := by
        unfold maskPoly
        rw [foldl_add_laurent_mul_left]
        refine foldl_add_laurent_congr _ _ (natRange (2 ^ k)) (fun mask hm => ?_)
        have hLt : mask < 2 ^ k := (mem_natRange_iff (2 ^ k) mask).mp hm
        have hBit0 : getBit mask k = false := getBit_lt_two_pow_false hLt
        have hBit1 : getBit (setBit mask k) k = true := getBit_setBit_same mask k hBit0
        have hPop : popCountAux (mask + 2 ^ k) (k + 1) = popCountAux mask k + 1 := by
          change popCountAux (mask + 2 ^ k) k + (if getBit (setBit mask k) k = true then 1 else 0) = _
          rw [popCountAux_add_two_pow_eq mask k, hBit1]; rfl
        rw [hPop, Integer.monomial_mul_monomial, Int.one_mul]
        have hExp : ((k + 1 : Nat) : Int) - 2 * (((popCountAux mask k + 1 : Nat) : Int)) =
            (-1) + ((k : Int) - 2 * (popCountAux mask k : Int)) := by omega0
        rw [hExp]
      rw [hLeft, hRight, ← Integer.add_mul, maskPoly_eq_pow_kauffmanQ k]
      exact (Integer.pow_succ kauffmanQ k).symm

private theorem posCrossingsAux_le (D : LinkDiagram) :
    ∀ (k : Nat) (hk : k ≤ D.crossings), posCrossingsAux D k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
      have ih := posCrossingsAux_le D k (Nat.le_of_succ_le hk)
      change posCrossingsAux D k (Nat.le_of_succ_le hk) +
        (match D.signs ⟨k, hk⟩ with | .positive => 1 | .negative => 0) ≤ k + 1
      cases D.signs ⟨k, hk⟩ <;> (dsimp only; omega0)

/-- Positive and negative crossing counts partition `D.crossings`. -/
theorem posCrossings_add_negCrossings (D : LinkDiagram) :
    posCrossings D + negCrossings D = D.crossings := by
  unfold negCrossings posCrossings
  have hLe := posCrossingsAux_le D D.crossings (Nat.le_refl _)
  omega0

private theorem sumWeights_eq_two_mul_pos_sub (D : LinkDiagram) :
    ∀ (k : Nat) (hk : k ≤ D.crossings),
      LinkDiagram.sumWeights k (fun i => D.signs ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
        2 * (posCrossingsAux D k hk : Int) - (k : Int)
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := sumWeights_eq_two_mul_pos_sub D k (Nat.le_of_succ_le hk)
      change LinkDiagram.sumWeights k (fun i => D.signs ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) +
        (D.signs ⟨k, hk⟩).weight =
        2 * ((posCrossingsAux D k (Nat.le_of_succ_le hk) +
          match D.signs ⟨k, hk⟩ with | .positive => 1 | .negative => 0 : Nat) : Int) - ((k + 1 : Nat) : Int)
      rw [ih]
      cases D.signs ⟨k, hk⟩
      · change 2 * (posCrossingsAux D k (Nat.le_of_succ_le hk) : Int) - (k : Int) + 1 =
          2 * ((posCrossingsAux D k (Nat.le_of_succ_le hk) + 1 : Nat) : Int) - ((k + 1 : Nat) : Int)
        omega0
      · change 2 * (posCrossingsAux D k (Nat.le_of_succ_le hk) : Int) - (k : Int) + (-1) =
          2 * ((posCrossingsAux D k (Nat.le_of_succ_le hk) + 0 : Nat) : Int) - ((k + 1 : Nat) : Int)
        omega0

/-- The diagram writhe equals `posCrossings D - negCrossings D`. -/
theorem writhe_eq_pos_sub_neg (D : LinkDiagram) :
    D.writhe = (posCrossings D : Int) - (negCrossings D : Int) := by
  unfold LinkDiagram.writhe
  have hSum := sumWeights_eq_two_mul_pos_sub D D.crossings (Nat.le_refl _)
  have hPart := posCrossings_add_negCrossings D
  have hEq : LinkDiagram.sumWeights D.crossings D.signs =
      LinkDiagram.sumWeights D.crossings (fun i => D.signs ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl _)⟩) := rfl
  rw [hEq, hSum]
  change 2 * (posCrossings D : Int) - (D.crossings : Int) = (posCrossings D : Int) - (negCrossings D : Int)
  omega0

private theorem stateExp_maskToState :
    ∀ (n s : Nat), stateExp n (maskToState s) = (n : Int) - 2 * (popCountAux s n : Int)
  | 0, _ => rfl
  | n + 1, s => by
      change stateExp n (maskToState s) + (if getBit s n = true then (-1 : Int) else 1) =
        ((n + 1 : Nat) : Int) - 2 * ((popCountAux s n + if getBit s n = true then 1 else 0 : Nat) : Int)
      rw [stateExp_maskToState n s]
      cases getBit s n with
      | false =>
          rw [ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true)]
          omega0
      | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]
          omega0

/-- Homological degree `homDeg D s` always lies in `[minHomDeg D, maxHomDeg D]`. -/
theorem homDeg_bounds (D : LinkDiagram) (s : Nat) :
    minHomDeg D ≤ homDeg D s ∧ homDeg D s ≤ maxHomDeg D := by
  unfold minHomDeg maxHomDeg homDeg
  have hPop := popCountAux_le s D.crossings
  have hPart := posCrossings_add_negCrossings D
  exact ⟨by omega0, by omega0⟩

/-- Quantum degree `quantDeg D s mask` always lies in `[minQuantDeg D, maxQuantDeg D]`. -/
theorem quantDeg_bounds (D : LinkDiagram) (s mask : Nat) :
    minQuantDeg D ≤ quantDeg D s mask ∧ quantDeg D s mask ≤ maxQuantDeg D := by
  unfold minQuantDeg maxQuantDeg quantDeg quantDegWithCount
  dsimp only
  have hCirc : stateCircleCount D s ≤ 2 * D.crossings + D.trivialCircles := by
    rw [stateCircleCount_eq_totalCircles]
    unfold totalCircles
    have hLe := stateCircles_le D (maskToState s)
    omega0
  have hPopW := popCountAux_le mask (stateCircleCount D s)
  have hPopS := popCountAux_le s D.crossings
  exact ⟨by omega0, by omega0⟩

private def chainStateTerm (D : LinkDiagram) (s : Nat) : LaurentInt :=
  let r := popCountAux s D.crossings
  let h := homDeg D s
  let sgn : Int := if h % 2 = 0 then 1 else -1
  let shift : Int := (r : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)
  Integer.mul (Integer.monomial sgn shift) (Integer.pow kauffmanQ (stateCircleCount D s))

private theorem flatMap_length_sum {α β : Type} (f : α → List β) :
    ∀ (xs : List α),
      ((xs.flatMap f).length : Int) = xs.foldl (fun s x => s + ((f x).length : Int)) 0
  | [] => rfl
  | x :: rest => by
      change ((f x ++ rest.flatMap f).length : Int) = _
      rw [list_append_length_kh, foldl_add_int_cons _ x rest, ← flatMap_length_sum f rest]
      omega0

private theorem coeff_chainStateTerm (D : LinkDiagram) (s : Nat) (j : Int) :
    Integer.coeff (chainStateTerm D s) j =
      (if homDeg D s % 2 = 0 then (1 : Int) else -1) *
        (((natRange (2 ^ stateCircleCount D s)).flatMap (fun mask =>
          if quantDegWithCount D s (stateCircleCount D s) mask = j
          then [ChainBasis.mk s mask] else [])).length : Int) := by
  unfold chainStateTerm
  dsimp only
  rw [← maskPoly_eq_pow_kauffmanQ, Integer.monomial_mul, Integer.coeff_mulMonomial]
  unfold maskPoly
  rw [coeff_foldl_add_laurent, flatMap_length_sum, foldl_add_int_mul_left, foldl_add_int_mul_left]
  refine foldl_add_int_congr _ _ (natRange (2 ^ stateCircleCount D s)) (fun mask _ => ?_)
  rw [Integer.coeff_monomial]
  unfold quantDegWithCount
  dsimp only
  by_cases hEq :
      ((stateCircleCount D s : Int) - 2 * (popCountAux mask (stateCircleCount D s) : Int)) +
        (popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int) = j
  · have hSub :
        (stateCircleCount D s : Int) - 2 * (popCountAux mask (stateCircleCount D s) : Int) =
          j - ((popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)) := by
      omega0
    rw [ite_eq_left hSub, ite_eq_left hEq]
    rfl
  · have hSub :
        (stateCircleCount D s : Int) - 2 * (popCountAux mask (stateCircleCount D s) : Int) ≠
          j - ((popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)) := by
      omega0
    rw [ite_eq_right hSub, ite_eq_right hEq]
    change _ * 0 = _ * 0
    rfl

private theorem int_ite_sign_mul (i : Int) (d : Int) :
    (if i % 2 = 0 then d else -d) = (if i % 2 = 0 then (1 : Int) else -1) * d := by
  by_cases h : i % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h, Int.one_mul]
  · rw [ite_eq_right h, ite_eq_right h]
    have h1 : (-1 : Int) * d + d = 0 := by
      have h2 : (-1 : Int) * d + 1 * d = (-1 + 1) * d := (Data.Int.Arithmetic.add_mul (-1) 1 d).symm
      rw [Int.one_mul] at h2
      rw [h2]
      exact Data.Int.Arithmetic.zero_mul d
    omega0

private theorem chainEulerQ_eq_stateSum (D : LinkDiagram) :
    chainEulerQ D =
      (natRange (2 ^ D.crossings)).foldl (fun acc s => Integer.add acc (chainStateTerm D s)) Integer.zero := by
  refine Integer.ext (fun j => ?_)
  unfold chainEulerQ
  dsimp only
  rw [coeff_foldl_add_laurent, coeff_foldl_add_laurent]
  have hLHS :
      (intRange (minQuantDeg D) (maxQuantDeg D)).foldl
        (fun s y => s + Integer.coeff
          (Integer.monomial
            ((intRange (minHomDeg D) (maxHomDeg D)).foldl
              (fun acc i => acc + if i % 2 = 0 then ((basisAtTable D (buildCircleTable D) i y).length : Int)
                                  else -((basisAtTable D (buildCircleTable D) i y).length : Int)) 0) y) j) 0 =
      (intRange (minQuantDeg D) (maxQuantDeg D)).foldl
        (fun s y => s + if y = j then
          (intRange (minHomDeg D) (maxHomDeg D)).foldl
            (fun acc i => acc + if i % 2 = 0 then ((basisAtTable D (buildCircleTable D) i y).length : Int)
                                else -((basisAtTable D (buildCircleTable D) i y).length : Int)) 0 else 0) 0 := by
    refine foldl_add_int_congr _ _ _ (fun y _ => Integer.coeff_monomial _ y j)
  rw [hLHS]
  by_cases hJIn : minQuantDeg D ≤ j ∧ j ≤ maxQuantDeg D
  · rw [foldl_intRange_ite_eq_of_mem _ hJIn.1 hJIn.2]
    have hExpandI :
        (intRange (minHomDeg D) (maxHomDeg D)).foldl
          (fun acc i => acc + if i % 2 = 0 then ((basisAtTable D (buildCircleTable D) i j).length : Int)
                              else -((basisAtTable D (buildCircleTable D) i j).length : Int)) 0 =
        (intRange (minHomDeg D) (maxHomDeg D)).foldl
          (fun acc i => acc + (natRange (2 ^ D.crossings)).foldl
            (fun t s => t + if homDeg D s = i then
              (if i % 2 = 0 then (1 : Int) else -1) *
                (((natRange (2 ^ stateCircleCount D s)).flatMap (fun mask =>
                  if quantDegWithCount D s (stateCircleCount D s) mask = j then [ChainBasis.mk s mask]
                  else [])).length : Int)
              else 0) 0) 0 := by
      refine foldl_add_int_congr _ _ _ (fun i _ => ?_)
      rw [int_ite_sign_mul]
      unfold basisAtTable
      rw [flatMap_length_sum, foldl_add_int_mul_left]
      refine foldl_add_int_congr _ _ (natRange (2 ^ D.crossings)) (fun s hs => ?_)
      have hSLt : s < 2 ^ D.crossings := (mem_natRange_iff (2 ^ D.crossings) s).mp hs
      have hLookup : (lookupCircles (buildCircleTable D) s).length + D.trivialCircles =
          stateCircleCount D s := by
        unfold stateCircleCount
        rw [lookupCircles_buildCircleTable D hSLt]
      by_cases hH : homDeg D s = i
      · rw [ite_eq_left hH, ite_eq_left hH]
        dsimp only
        rw [hLookup]
      · rw [ite_eq_right hH, ite_eq_right hH]
        exact Int.mul_zero _
    rw [hExpandI, foldl_add_int_swap]
    refine foldl_add_int_congr _ _ (natRange (2 ^ D.crossings)) (fun s _ => ?_)
    have hEqSym :
        (intRange (minHomDeg D) (maxHomDeg D)).foldl
          (fun t i => t + if homDeg D s = i then
            (if i % 2 = 0 then (1 : Int) else -1) *
              (((natRange (2 ^ stateCircleCount D s)).flatMap (fun mask =>
                if quantDegWithCount D s (stateCircleCount D s) mask = j then [ChainBasis.mk s mask]
                else [])).length : Int)
            else 0) 0 =
        (intRange (minHomDeg D) (maxHomDeg D)).foldl
          (fun t i => t + if i = homDeg D s then
            (if i % 2 = 0 then (1 : Int) else -1) *
              (((natRange (2 ^ stateCircleCount D s)).flatMap (fun mask =>
                if quantDegWithCount D s (stateCircleCount D s) mask = j then [ChainBasis.mk s mask]
                else [])).length : Int)
            else 0) 0 := by
      refine foldl_add_int_congr _ _ _ (fun i _ => ?_)
      by_cases hH : i = homDeg D s
      · rw [ite_eq_left hH.symm, ite_eq_left hH]
      · rw [ite_eq_right (fun h => hH h.symm), ite_eq_right hH]
    rw [hEqSym]
    have hHB := homDeg_bounds D s
    rw [foldl_intRange_ite_eq_of_mem _ hHB.1 hHB.2, coeff_chainStateTerm D s j]
  · have hJOut : j < minQuantDeg D ∨ maxQuantDeg D < j := by
      by_cases h1 : j < minQuantDeg D
      · exact Or.inl h1
      · exact Or.inr (by
          by_cases h2 : maxQuantDeg D < j
          · exact h2
          · exact False.elim (hJIn ⟨by omega0, by omega0⟩))
    rw [foldl_intRange_ite_eq_of_not_mem _ hJOut]
    symm
    refine foldl_add_int_zero _ (natRange (2 ^ D.crossings)) (fun s _ => ?_)
    rw [coeff_chainStateTerm D s j, flatMap_length_sum]
    have hInnerZero : (natRange (2 ^ stateCircleCount D s)).foldl
        (fun t mask => t + (((if quantDegWithCount D s (stateCircleCount D s) mask = j
          then [ChainBasis.mk s mask] else []).length : Nat) : Int)) 0 = 0 := by
      refine foldl_add_int_zero _ _ (fun mask _ => ?_)
      have hQB := quantDeg_bounds D s mask
      have hNe : quantDegWithCount D s (stateCircleCount D s) mask ≠ j := by
        change quantDeg D s mask ≠ j
        rcases hJOut with h1 | h2 <;> omega0
      rw [ite_eq_right hNe]
      rfl
    rw [hInnerZero, Int.mul_zero]

private theorem foldl_natRange_two_pow_eq_sumStates :
    ∀ (n : Nat) (f : (Fin n → Bool) → LaurentInt),
      (∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → f s₁ = f s₂) →
      (natRange (2 ^ n)).foldl (fun acc s => Integer.add acc (f (maskToState s))) Integer.zero =
        sumStates n f
  | 0, f, hCongr => by
      change Integer.add Integer.zero (f (maskToState 0)) =
        f (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
      rw [Integer.zero_add]
      exact hCongr _ _ (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
  | n + 1, f, hCongr => by
      have hPow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        change 2 ^ n * 2 = 2 ^ n + 2 ^ n; exact nat_mul_two_eq_add (2 ^ n)
      rw [hPow, natRange_add, foldl_add_laurent_append, foldl_add_laurent_map]
      have hLeft : (natRange (2 ^ n)).foldl (fun acc s => Integer.add acc (f (maskToState s))) Integer.zero =
          sumStates n (fun st => f (snocBool st false)) := by
        rw [← foldl_natRange_two_pow_eq_sumStates n (fun st => f (snocBool st false))
          (fun s1 s2 h => hCongr _ _ (fun i => by
            unfold snocBool
            by_cases hi : i.val < n
            · rw [dite_eq_left hi, dite_eq_left hi]; exact h ⟨i.val, hi⟩
            · rw [dite_eq_right hi, dite_eq_right hi]))]
        refine foldl_add_laurent_congr _ _ (natRange (2 ^ n)) (fun s hs => ?_)
        have hLt : s < 2 ^ n := (mem_natRange_iff (2 ^ n) s).mp hs
        refine hCongr _ _ (fun i => ?_)
        unfold snocBool maskToState
        by_cases hi : i.val < n
        · rw [dite_eq_left hi]
        · rw [dite_eq_right hi]
          have hiEq : i.val = n := by have := i.isLt; omega0
          rw [hiEq]
          exact getBit_lt_two_pow_false hLt
      have hRight : (natRange (2 ^ n)).foldl
          (fun acc s => Integer.add acc (f (maskToState (s + 2 ^ n)))) Integer.zero =
          sumStates n (fun st => f (snocBool st true)) := by
        rw [← foldl_natRange_two_pow_eq_sumStates n (fun st => f (snocBool st true))
          (fun s1 s2 h => hCongr _ _ (fun i => by
            unfold snocBool
            by_cases hi : i.val < n
            · rw [dite_eq_left hi, dite_eq_left hi]; exact h ⟨i.val, hi⟩
            · rw [dite_eq_right hi, dite_eq_right hi]))]
        refine foldl_add_laurent_congr _ _ (natRange (2 ^ n)) (fun s hs => ?_)
        have hLt : s < 2 ^ n := (mem_natRange_iff (2 ^ n) s).mp hs
        refine hCongr _ _ (fun i => ?_)
        unfold snocBool maskToState
        by_cases hi : i.val < n
        · rw [dite_eq_left hi]
          exact getBit_setBit_lt s n i.val hi
        · rw [dite_eq_right hi]
          have hiEq : i.val = n := by have := i.isLt; omega0
          rw [hiEq]
          exact getBit_setBit_same s n (getBit_lt_two_pow_false hLt)
      rw [hLeft, hRight]
      rfl

private theorem sumStates_mul_left_kh (c : LaurentInt) :
    ∀ (n : Nat) (f : (Fin n → Bool) → LaurentInt),
      Integer.mul c (sumStates n f) = sumStates n (fun s => Integer.mul c (f s))
  | 0, _ => rfl
  | n + 1, f => by
      change Integer.mul c (Integer.add (sumStates n _) (sumStates n _)) =
        Integer.add (sumStates n _) (sumStates n _)
      rw [Integer.mul_add, sumStates_mul_left_kh c n _, sumStates_mul_left_kh c n _]

private theorem qToA_chainStateTerm_sign (r np nm : Int) :
    (if (r + np - 2 * nm) % 2 = 0 then (if (r - nm) % 2 = 0 then (1 : Int) else -1)
     else -(if (r - nm) % 2 = 0 then (1 : Int) else -1)) =
      if (-(np - nm)) % 2 = 0 then 1 else -1 := by
  by_cases h1 : (r - nm) % 2 = 0 <;> by_cases h2 : (np - nm) % 2 = 0
  · rw [ite_eq_left h1, ite_eq_left (by omega0 : (r + np - 2 * nm) % 2 = 0),
        ite_eq_left (by omega0 : (-(np - nm)) % 2 = 0)]
  · rw [ite_eq_left h1, ite_eq_right (by omega0 : (r + np - 2 * nm) % 2 ≠ 0),
        ite_eq_right (by omega0 : (-(np - nm)) % 2 ≠ 0)]
  · rw [ite_eq_right h1, ite_eq_right (by omega0 : (r + np - 2 * nm) % 2 ≠ 0),
        ite_eq_left (by omega0 : (-(np - nm)) % 2 = 0)]
    rfl
  · rw [ite_eq_right h1, ite_eq_left (by omega0 : (r + np - 2 * nm) % 2 = 0),
        ite_eq_right (by omega0 : (-(np - nm)) % 2 ≠ 0)]

private theorem qToA_chainStateTerm_exp (r np nm c : Int) (hPart : np + nm = c) :
    -2 * (r + np - 2 * nm) = 3 * (-(np - nm)) + (c - 2 * r) := by omega0

private theorem nat_add_pos_of_pos_right {a b : Nat} (hb : 0 < b) : 0 < a + b := by omega0

private theorem nat_add_pos_of_pos_left {a b : Nat} (ha : 0 < a) : 0 < a + b := by omega0

private theorem nat_eq_sub_one_add_one {n : Nat} (hPos : 0 < n) : n = (n - 1) + 1 := by omega0

private theorem int_mul_one_kh (a : Int) : a * 1 = a :=
  (Data.Int.Arithmetic.mul_comm a 1).trans (Int.one_mul a)

private theorem int_cast_add_eq_of_nat {a b c : Nat} (h : a + b = c) :
    (a : Int) + (b : Int) = (c : Int) := by omega0

/-- **Unconditional chain-level Jones categorification**: for every non-empty oriented link
diagram `D` (`0 < D.crossings ∨ 0 < D.trivialCircles`), substituting `q = -A⁻²` into the
chain-level Khovanov Euler characteristic `chainEulerQ D` recovers the exact unnormalized
Jones polynomial `(-A² - A⁻²) · jones D`. -/
theorem qToA_chainEulerQ (D : LinkDiagram)
    (hNonEmpty : 0 < D.crossings ∨ 0 < D.trivialCircles) :
    qToA (chainEulerQ D) = unnormalizedJones D := by
  rw [chainEulerQ_eq_stateSum D, qToA_foldl_add]
  have hTerm : ∀ s : Nat,
      qToA (chainStateTerm D s) =
        Integer.mul (Integer.mul kauffmanD (negA3Pow (-D.writhe)))
          (stateTerm D (maskToState s)) := by
    intro s
    unfold chainStateTerm
    dsimp only
    rw [qToA_mul_monomial, qToA_monomial, qToA_pow_kauffmanQ, stateCircleCount_eq_totalCircles D s]
    have hCircPos : 0 < totalCircles D (maskToState s) := by
      unfold totalCircles
      rcases hNonEmpty with hC | hT
      · exact nat_add_pos_of_pos_right (stateCircles_pos_of_crossings_pos D hC (maskToState s))
      · exact nat_add_pos_of_pos_left hT
    have hCircSucc : totalCircles D (maskToState s) = (totalCircles D (maskToState s) - 1) + 1 :=
      nat_eq_sub_one_add_one hCircPos
    have hPowStep : Integer.pow kauffmanD (totalCircles D (maskToState s)) =
        Integer.mul kauffmanD (Integer.pow kauffmanD (totalCircles D (maskToState s) - 1)) :=
      (congrArg (Integer.pow kauffmanD) hCircSucc).trans (Integer.pow_succ _ _)
    rw [hPowStep]
    unfold stateTerm negA3Pow
    dsimp only
    rw [writhe_eq_pos_sub_neg D, stateExp_maskToState D.crossings s]
    have hVarPow : Integer.varPow ((D.crossings : Int) - 2 * (popCountAux s D.crossings : Int)) =
        Integer.monomial 1 ((D.crossings : Int) - 2 * (popCountAux s D.crossings : Int)) :=
      Integer.ext (fun _ => rfl)
    rw [hVarPow]
    have hSign :
        (if ((popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)) % 2 = 0
         then (if homDeg D s % 2 = 0 then (1 : Int) else -1)
         else -(if homDeg D s % 2 = 0 then (1 : Int) else -1)) =
        if (-((posCrossings D : Int) - (negCrossings D : Int))) % 2 = 0 then 1 else -1 :=
      qToA_chainStateTerm_sign (popCountAux s D.crossings) (posCrossings D) (negCrossings D)
    have hPartInt : (posCrossings D : Int) + (negCrossings D : Int) = (D.crossings : Int) :=
      int_cast_add_eq_of_nat (posCrossings_add_negCrossings D)
    have hExp := qToA_chainStateTerm_exp (popCountAux s D.crossings) (posCrossings D)
      (negCrossings D) D.crossings hPartInt
    rw [hSign, hExp]
    have hMonEq :
        Integer.monomial
          (if (-((posCrossings D : Int) - (negCrossings D : Int))) % 2 = 0 then 1 else -1)
          (3 * -((posCrossings D : Int) - (negCrossings D : Int)) +
            ((D.crossings : Int) - 2 * (popCountAux s D.crossings : Int))) =
        Integer.mul
          (Integer.monomial
            (if (-((posCrossings D : Int) - (negCrossings D : Int))) % 2 = 0 then 1 else -1)
            (3 * -((posCrossings D : Int) - (negCrossings D : Int))))
          (Integer.monomial 1 ((D.crossings : Int) - 2 * (popCountAux s D.crossings : Int))) := by
      rw [Integer.monomial_mul_monomial, int_mul_one_kh]
    rw [hMonEq]
    let M1 := Integer.monomial
      (if (-((posCrossings D : Int) - (negCrossings D : Int))) % 2 = 0 then 1 else -1)
      (3 * -((posCrossings D : Int) - (negCrossings D : Int)))
    let M2 := Integer.monomial 1 ((D.crossings : Int) - 2 * (popCountAux s D.crossings : Int))
    let P := Integer.pow kauffmanD (totalCircles D (maskToState s) - 1)
    change Integer.mul (Integer.mul M1 M2) (Integer.mul kauffmanD P) =
      Integer.mul (Integer.mul kauffmanD M1) (Integer.mul M2 P)
    rw [← Integer.mul_assoc, Integer.mul_assoc M1 M2 kauffmanD,
        Integer.mul_comm M2 kauffmanD, ← Integer.mul_assoc M1 kauffmanD M2,
        Integer.mul_comm M1 kauffmanD, Integer.mul_assoc (Integer.mul kauffmanD M1) M2 P]
  rw [foldl_add_laurent_congr _ _ (natRange (2 ^ D.crossings)) (fun s _ => hTerm s)]
  rw [foldl_natRange_two_pow_eq_sumStates D.crossings
    (fun st => Integer.mul (Integer.mul kauffmanD (negA3Pow (-D.writhe))) (stateTerm D st))
    (fun s1 s2 h => congrArg _ (stateTerm_congr D h))]
  rw [← sumStates_mul_left_kh]
  unfold unnormalizedJones jones bracket
  rw [Integer.mul_assoc]

/-! ### Homology-level Euler telescoping (`khovanovEulerQ D = chainEulerQ D`) -/

private def evalBivTerms (ts : List ((Int × Int) × Int)) : LaurentInt :=
  ts.foldl (fun acc t =>
    let signedC := if t.1.1 % 2 = 0 then t.2 else -t.2
    Integer.add acc (Integer.monomial signedC t.1.2)) Integer.zero

private theorem evalBivTerms_cons (e : Int × Int) (c : Int) (rest : List ((Int × Int) × Int)) :
    evalBivTerms ((e, c) :: rest) =
      Integer.add (Integer.monomial (if e.1 % 2 = 0 then c else -c) e.2) (evalBivTerms rest) :=
  foldl_add_laurent_cons _ (e, c) rest

private theorem monomial_add_same_exp (c1 c2 j : Int) :
    Integer.add (Integer.monomial c1 j) (Integer.monomial c2 j) =
      Integer.monomial (c1 + c2) j := by
  refine Integer.ext (fun e => ?_)
  rw [Integer.coeff_add, Integer.coeff_monomial, Integer.coeff_monomial, Integer.coeff_monomial]
  by_cases h : j = e
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; rfl

private theorem int_neg_add_neg_kh (a b : Int) : -a + -b = -(a + b) := by omega0

private theorem evalBivTerms_addTermsInsert (e : Int × Int) (c : Int) :
    ∀ (ys : List ((Int × Int) × Int)),
      evalBivTerms (BivariateInt.addTermsInsert e c ys) =
        Integer.add (Integer.monomial (if e.1 % 2 = 0 then c else -c) e.2) (evalBivTerms ys)
  | [] => by
      change evalBivTerms (if c = 0 then [] else [(e, c)]) = _
      by_cases hc : c = 0
      · rw [ite_eq_left hc, hc]
        have hSign0 : (if e.1 % 2 = 0 then (0 : Int) else -(0 : Int)) = 0 := by
          by_cases h : e.1 % 2 = 0
          · rw [ite_eq_left h]
          · rw [ite_eq_right h]; rfl
        rw [hSign0]
        exact (Integer.zero_add Integer.zero).symm
      · rw [ite_eq_right hc]
        change Integer.add Integer.zero (Integer.monomial _ e.2) =
          Integer.add (Integer.monomial _ e.2) Integer.zero
        rw [Integer.zero_add, Integer.add_zero]
  | (e2, c2) :: rest => by
      change evalBivTerms (match BivariateInt.expLt e e2 with
        | true => if c = 0 then (e2, c2) :: rest else (e, c) :: (e2, c2) :: rest
        | false =>
            if e = e2 then
              if c + c2 = 0 then rest else (e, c + c2) :: rest
            else (e2, c2) :: BivariateInt.addTermsInsert e c rest) = _
      cases BivariateInt.expLt e e2 with
      | true =>
          dsimp only
          by_cases hc : c = 0
          · rw [ite_eq_left hc, hc]
            have hSign0 : (if e.1 % 2 = 0 then (0 : Int) else -(0 : Int)) = 0 := by
              by_cases h : e.1 % 2 = 0
              · rw [ite_eq_left h]
              · rw [ite_eq_right h]; rfl
            rw [hSign0]
            exact (Integer.zero_add _).symm
          · rw [ite_eq_right hc, evalBivTerms_cons]
      | false =>
          dsimp only
          by_cases hEq : e = e2
          · rw [ite_eq_left hEq]
            rw [← hEq, evalBivTerms_cons, ← Integer.add_assoc, monomial_add_same_exp]
            have hSum : (if e.1 % 2 = 0 then c else -c) + (if e.1 % 2 = 0 then c2 else -c2) =
                if e.1 % 2 = 0 then c + c2 else -(c + c2) := by
              by_cases h : e.1 % 2 = 0
              · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
              · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; exact int_neg_add_neg_kh c c2
            rw [hSum]
            by_cases hs : c + c2 = 0
            · rw [ite_eq_left hs, hs]
              have hSign0 : (if e.1 % 2 = 0 then (0 : Int) else -(0 : Int)) = 0 := by
                by_cases h : e.1 % 2 = 0
                · rw [ite_eq_left h]
                · rw [ite_eq_right h]; rfl
              rw [hSign0]
              exact (Integer.zero_add _).symm
            · rw [ite_eq_right hs, evalBivTerms_cons]
          · rw [ite_eq_right hEq, evalBivTerms_cons, evalBivTerms_cons,
                evalBivTerms_addTermsInsert e c rest, ← Integer.add_assoc,
                Integer.add_comm (Integer.monomial _ e2.2) (Integer.monomial _ e.2),
                Integer.add_assoc]

private theorem evalBivTerms_addTerms :
    ∀ (xs ys : List ((Int × Int) × Int)),
      evalBivTerms (BivariateInt.addTerms xs ys) =
        Integer.add (evalBivTerms xs) (evalBivTerms ys)
  | [], ys => (Integer.zero_add _).symm
  | (e, c) :: rest, ys => by
      change evalBivTerms (BivariateInt.addTerms rest (BivariateInt.addTermsInsert e c ys)) = _
      rw [evalBivTerms_addTerms rest (BivariateInt.addTermsInsert e c ys),
          evalBivTerms_addTermsInsert e c ys, evalBivTerms_cons,
          ← Integer.add_assoc, Integer.add_comm (evalBivTerms rest) (Integer.monomial _ e.2),
          Integer.add_assoc]

/-- Evaluating `0` at `t = -1` gives `0`. -/
theorem evalBivAtNegOne_zero : evalBivAtNegOne BivariateInt.zero = Integer.zero := rfl

/-- Evaluating `c · t^i q^j` at `t = -1` gives `((-1)^i · c) · q^j`. -/
theorem evalBivAtNegOne_monomial (c i j : Int) :
    evalBivAtNegOne (BivariateInt.monomial c i j) =
      Integer.monomial (if i % 2 = 0 then c else -c) j := by
  unfold evalBivAtNegOne BivariateInt.monomial
  by_cases hc : c = 0
  · rw [dite_eq_left hc, hc]
    have hSign0 : (if i % 2 = 0 then (0 : Int) else -(0 : Int)) = 0 := by
      by_cases h : i % 2 = 0
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; rfl
    rw [hSign0]; rfl
  · rw [dite_eq_right hc]
    exact Integer.zero_add _

/-- Evaluating a sum of bivariate polynomials at `t = -1` is additive. -/
theorem evalBivAtNegOne_add (p q : BivLaurentInt) :
    evalBivAtNegOne (BivariateInt.add p q) =
      Integer.add (evalBivAtNegOne p) (evalBivAtNegOne q) :=
  evalBivTerms_addTerms p.terms q.terms

private theorem basisAtTable_eq_nil_of_lt_min (D : LinkDiagram) (tbl : List (List (List Nat)))
    (i j : Int) (hLt : i < minHomDeg D) :
    basisAtTable D tbl i j = [] := by
  unfold basisAtTable
  suffices hGen : ∀ xs : List Nat,
      xs.flatMap (fun s =>
        if homDeg D s = i then
          let k := (lookupCircles tbl s).length + D.trivialCircles
          (natRange (2 ^ k)).flatMap (fun mask =>
            if quantDegWithCount D s k mask = j then [ChainBasis.mk s mask] else [])
        else []) = [] from hGen _
  intro xs
  induction xs with
  | nil => rfl
  | cons s rest ih =>
      have hHB := homDeg_bounds D s
      have hNe : homDeg D s ≠ i := by omega0
      change (if homDeg D s = i then _ else []) ++ _ = []
      rw [ite_eq_right hNe]
      exact ih

private theorem basisAtTable_eq_nil_of_gt_max (D : LinkDiagram) (tbl : List (List (List Nat)))
    (i j : Int) (hGt : maxHomDeg D < i) :
    basisAtTable D tbl i j = [] := by
  unfold basisAtTable
  suffices hGen : ∀ xs : List Nat,
      xs.flatMap (fun s =>
        if homDeg D s = i then
          let k := (lookupCircles tbl s).length + D.trivialCircles
          (natRange (2 ^ k)).flatMap (fun mask =>
            if quantDegWithCount D s k mask = j then [ChainBasis.mk s mask] else [])
        else []) = [] from hGen _
  intro xs
  induction xs with
  | nil => rfl
  | cons s rest ih =>
      have hHB := homDeg_bounds D s
      have hNe : homDeg D s ≠ i := by omega0
      change (if homDeg D s = i then _ else []) ++ _ = []
      rw [ite_eq_right hNe]
      exact ih

private theorem diffMatrixTable_eq_nil_of_src_nil (D : LinkDiagram) (tbl : List (List (List Nat)))
    (i j : Int) (hSrc : basisAtTable D tbl i j = []) :
    diffMatrixTable D tbl i j = [] := by
  unfold diffMatrixTable
  rw [hSrc]
  rfl

private theorem diffMatrixTable_eq_nil_of_tgt_nil (D : LinkDiagram) (tbl : List (List (List Nat)))
    (i j : Int) (hTgt : basisAtTable D tbl (i + 1) j = []) :
    diffMatrixTable D tbl i j = [] := by
  unfold diffMatrixTable
  rw [hTgt]
  dsimp only
  cases (basisAtTable D tbl i j).isEmpty <;> rfl

private def khovanovSweepList (lo : Int) (len : Nat) : List Int :=
  (natRange len).map (fun (k : Nat) => lo + (k : Int))

private theorem khovanovSweepList_succ (lo : Int) (n : Nat) :
    khovanovSweepList lo (n + 1) = lo :: khovanovSweepList (lo + 1) n := by
  unfold khovanovSweepList
  have hNatRangeCons : ∀ m : Nat, natRange (m + 1) = 0 :: (natRange m).map (fun x => x + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        conv => lhs; rw [natRange_succ, ih]
        conv => rhs; rw [natRange_succ]
        have hMapApp : ∀ (xs ys : List Nat) (g : Nat → Nat),
            (xs ++ ys).map g = xs.map g ++ ys.map g := by
          intro xs ys g
          induction xs with
          | nil => rfl
          | cons z zs ih2 =>
              change g z :: (zs ++ ys).map g = g z :: (zs.map g ++ ys.map g)
              rw [ih2]
        rw [hMapApp]
        rfl
  rw [hNatRangeCons n]
  change (lo + (0 : Int)) :: ((natRange n).map (fun x => x + 1)).map (fun (k : Nat) => lo + (k : Int)) = _
  rw [int_add_zero_kh]
  congr 1
  have hMapComp : ∀ (xs : List Nat),
      (xs.map (fun x => x + 1)).map (fun (k : Nat) => lo + (k : Int)) =
        xs.map (fun (k : Nat) => (lo + 1) + (k : Int)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons z zs ih =>
        change (lo + ((z + 1 : Nat) : Int)) :: _ = ((lo + 1) + (z : Int)) :: _
        rw [ih]
        have hE : lo + ((z + 1 : Nat) : Int) = (lo + 1) + (z : Int) := by omega0
        rw [hE]
  exact hMapComp (natRange n)

private theorem evalBiv_khovanovSweepJ_coeff (D : LinkDiagram) (tbl : List (List (List Nat))) (j : Int) :
    ∀ (len : Nat) (lo : Int) (rIn : Nat) (acc : BivLaurentInt),
      rIn = matRank (diffMatrixTable D tbl (lo - 1) j) →
      (len > 0 → matRank (diffMatrixTable D tbl (lo + ((len - 1 : Nat) : Int)) j) = 0) →
      evalBivAtNegOne (khovanovSweepJ D tbl j (khovanovSweepList lo len) rIn acc) =
        Integer.add (evalBivAtNegOne acc)
          (Integer.monomial
            ((khovanovSweepList lo len).foldl (fun s i =>
              let d : Int := (khovanovDimTable D tbl i j : Int)
              s + if i % 2 = 0 then d else -d) 0) j)
  | 0, lo, _, acc, _, _ => by
      change evalBivAtNegOne acc = Integer.add (evalBivAtNegOne acc) Integer.zero
      exact (Integer.add_zero _).symm
  | 1, lo, rIn, acc, hRIn, hEnd => by
      have hList : khovanovSweepList lo 1 = [lo] := by
        unfold khovanovSweepList
        change [lo + (0 : Int)] = [lo]
        rw [int_add_zero_kh]
      rw [hList]
      unfold khovanovSweepJ
      have hFold : ([lo] : List Int).foldl (fun s i =>
          s + if i % 2 = 0 then (khovanovDimTable D tbl i j : Int)
              else -(khovanovDimTable D tbl i j : Int)) 0 =
          if lo % 2 = 0 then (khovanovDimTable D tbl lo j : Int)
          else -(khovanovDimTable D tbl lo j : Int) := by
        change (0 : Int) + _ = _; exact int_zero_add_kh _
      rw [hFold]
      have hROut0 : matRank (diffMatrixTable D tbl lo j) = 0 := by
        have h := hEnd (Nat.zero_lt_one)
        have hLo : lo + ((0 : Nat) : Int) = lo := int_add_zero_kh lo
        rw [hLo] at h; exact h
      unfold khovanovDimTable
      by_cases hDim0 : (basisAtTable D tbl lo j).length = 0
      · rw [ite_eq_left hDim0, ite_eq_left hDim0]
        have hSign0 : (if lo % 2 = 0 then ((0 : Nat) : Int) else -((0 : Nat) : Int)) = 0 := by
          by_cases h : lo % 2 = 0
          · rw [ite_eq_left h]; rfl
          · rw [ite_eq_right h]; rfl
        rw [hSign0]
        exact (Integer.add_zero _).symm
      · rw [ite_eq_right hDim0, ite_eq_right hDim0, hROut0]
        dsimp only
        rw [Nat.sub_zero, ← hRIn]
        by_cases hD0 : (basisAtTable D tbl lo j).length - rIn = 0
        · rw [ite_eq_left hD0, hD0]
          have hSign0 : (if lo % 2 = 0 then ((0 : Nat) : Int) else -((0 : Nat) : Int)) = 0 := by
            by_cases h : lo % 2 = 0
            · rw [ite_eq_left h]; rfl
            · rw [ite_eq_right h]; rfl
          rw [hSign0]
          exact (Integer.add_zero _).symm
        · rw [ite_eq_right hD0, evalBivAtNegOne_add, evalBivAtNegOne_monomial]
  | n + 2, lo, rIn, acc, hRIn, hEnd => by
      rw [khovanovSweepList_succ lo (n + 1)]
      have hRestEq : khovanovSweepList (lo + 1) (n + 1) =
          (lo + 1) :: khovanovSweepList (lo + 1 + 1) n :=
        khovanovSweepList_succ (lo + 1) n
      have hEndNext : n + 1 > 0 →
          matRank (diffMatrixTable D tbl ((lo + 1) + (((n + 1) - 1 : Nat) : Int)) j) = 0 := by
        intro _
        have h := hEnd (Nat.zero_lt_succ _)
        have hEq : (lo + 1) + (((n + 1) - 1 : Nat) : Int) = lo + (((n + 2) - 1 : Nat) : Int) := by
          omega0
        rw [hEq]; exact h
      have hLoSub : (lo + 1) - 1 = lo := by omega0
      rw [foldl_add_int_cons]
      have hStepMatch : ∀ (rNext : Nat) (acc' : BivLaurentInt),
          rNext = matRank (diffMatrixTable D tbl lo j) →
          evalBivAtNegOne (khovanovSweepJ D tbl j (khovanovSweepList (lo + 1) (n + 1)) rNext acc') =
            Integer.add (evalBivAtNegOne acc')
              (Integer.monomial
                ((khovanovSweepList (lo + 1) (n + 1)).foldl (fun s i =>
                  s + if i % 2 = 0 then (khovanovDimTable D tbl i j : Int)
                      else -(khovanovDimTable D tbl i j : Int)) 0) j) := by
        intro rNext acc' hRN
        have hRN' : rNext = matRank (diffMatrixTable D tbl ((lo + 1) - 1) j) := by
          rw [hLoSub]; exact hRN
        exact evalBiv_khovanovSweepJ_coeff D tbl j (n + 1) (lo + 1) rNext acc' hRN' hEndNext
      rw [hRestEq]
      unfold khovanovSweepJ
      rw [← hRestEq]
      by_cases hDim0 : (basisAtTable D tbl lo j).length = 0
      · rw [ite_eq_left hDim0]
        have hNil : basisAtTable D tbl lo j = [] := by
          cases hB : basisAtTable D tbl lo j with
          | nil => rfl
          | cons _ _ => rw [hB] at hDim0; exact False.elim (Nat.noConfusion hDim0)
        have hROut0 : (0 : Nat) = matRank (diffMatrixTable D tbl lo j) := by
          rw [diffMatrixTable_eq_nil_of_src_nil D tbl lo j hNil]; rfl
        rw [hStepMatch 0 acc hROut0]
        have hKh0 : khovanovDimTable D tbl lo j = 0 := by
          unfold khovanovDimTable; rw [ite_eq_left hDim0]
        rw [hKh0]
        have hSign0 : (if lo % 2 = 0 then ((0 : Nat) : Int) else -((0 : Nat) : Int)) = 0 := by
          by_cases h : lo % 2 = 0
          · rw [ite_eq_left h]; rfl
          · rw [ite_eq_right h]; rfl
        rw [hSign0, int_zero_add_kh]
      · rw [ite_eq_right hDim0]
        dsimp only
        let rOut := matRank (diffMatrixTable D tbl lo j)
        let d := (basisAtTable D tbl lo j).length - rOut - rIn
        have hKhD : khovanovDimTable D tbl lo j = d := by
          unfold khovanovDimTable
          rw [ite_eq_right hDim0, ← hRIn]
        rw [hKhD]
        by_cases hD0 : d = 0
        · rw [ite_eq_left hD0, hD0]
          rw [hStepMatch rOut acc rfl]
          have hSign0 : (if lo % 2 = 0 then ((0 : Nat) : Int) else -((0 : Nat) : Int)) = 0 := by
            by_cases h : lo % 2 = 0
            · rw [ite_eq_left h]; rfl
            · rw [ite_eq_right h]; rfl
          rw [hSign0, int_zero_add_kh]
        · rw [ite_eq_right hD0, hStepMatch rOut _ rfl,
              evalBivAtNegOne_add, evalBivAtNegOne_monomial,
              Integer.add_assoc, monomial_add_same_exp]

private theorem altSum_eq_foldl_natRange (f : Nat → Int) :
    ∀ n : Nat, altSum f n =
      (natRange n).foldl (fun s k => s + if k % 2 = 0 then f k else -f k) 0
  | 0 => rfl
  | n + 1 => by
      rw [natRange_succ, foldl_add_int_append]
      change altSum f n + (if n % 2 = 0 then f n else -f n) =
        (natRange n).foldl (fun s k => s + if k % 2 = 0 then f k else -f k) 0 +
          (0 + if n % 2 = 0 then f n else -f n)
      rw [altSum_eq_foldl_natRange f n, int_zero_add_kh]

private theorem int_shift_sign_parity (lo : Int) (k : Nat) (v : Int) :
    (if (lo + (k : Int)) % 2 = 0 then v else -v) =
      (if lo % 2 = 0 then (1 : Int) else -1) * (if k % 2 = 0 then v else -v) := by
  by_cases hL : lo % 2 = 0 <;> by_cases hK : k % 2 = 0
  · rw [ite_eq_left hL, ite_eq_left hK, ite_eq_left (by omega0), Int.one_mul]
  · rw [ite_eq_left hL, ite_eq_right hK, ite_eq_right (by omega0), Int.one_mul]
  · rw [ite_eq_right hL, ite_eq_left hK, ite_eq_right (by omega0)]
    have h1 : (-1 : Int) * v + v = 0 := by
      have h2 := (Data.Int.Arithmetic.add_mul (-1) 1 v).symm
      rw [Int.one_mul] at h2; rw [h2]; exact Data.Int.Arithmetic.zero_mul v
    omega0
  · rw [ite_eq_right hL, ite_eq_right hK, ite_eq_left (by omega0)]
    have h1 : (-1 : Int) * (-v) + (-v) = 0 := by
      have h2 := (Data.Int.Arithmetic.add_mul (-1) 1 (-v)).symm
      rw [Int.one_mul] at h2; rw [h2]; exact Data.Int.Arithmetic.zero_mul (-v)
    omega0

private theorem nat_sub_sub_cast_eq {c a b : Nat} (hLe : a + b ≤ c) :
    (c : Int) = ((c - a - b : Nat) : Int) + (a : Int) + (b : Int) := by omega0

/-- **Homology Euler-characteristic telescoping**: whenever the differential ranks satisfy
`matRank (diffMatrix D i j) + matRank (diffMatrix D (i - 1) j) ≤ (basisAt D i j).length`
at every bigrading `(i, j)`, the Khovanov homology graded Euler characteristic equals the
chain-level graded Euler characteristic: `khovanovEulerQ D = chainEulerQ D`. -/
theorem khovanovEulerQ_eq_chainEulerQ (D : LinkDiagram)
    (hRankLe : ∀ i j,
      matRank (diffMatrix D i j) + matRank (diffMatrix D (i - 1) j) ≤ (basisAt D i j).length) :
    khovanovEulerQ D = chainEulerQ D := by
  unfold khovanovEulerQ khovanovPoly chainEulerQ
  dsimp only
  let tbl := buildCircleTable D
  let is := intRange (minHomDeg D) (maxHomDeg D)
  let js := intRange (minQuantDeg D) (maxQuantDeg D)
  have hMinLeMax : minHomDeg D ≤ maxHomDeg D := by
    unfold minHomDeg maxHomDeg; omega0
  have hLenEq : (maxHomDeg D - minHomDeg D).toNat + 1 = D.crossings + 1 := by
    have hDiff : maxHomDeg D - minHomDeg D = (D.crossings : Int) := by
      unfold maxHomDeg minHomDeg
      have hP := posCrossings_add_negCrossings D; omega0
    rw [hDiff]; rfl
  have hIsEq : is = khovanovSweepList (minHomDeg D) (D.crossings + 1) := by
    unfold is intRange khovanovSweepList
    rw [ite_eq_right (by omega0 : ¬ maxHomDeg D < minHomDeg D), hLenEq]
  have hStepJ : ∀ (j : Int) (acc : BivLaurentInt),
      evalBivAtNegOne (khovanovSweepJ D tbl j is 0 acc) =
        Integer.add (evalBivAtNegOne acc)
          (Integer.monomial
            (is.foldl (fun s i =>
              let d : Int := ((basisAtTable D tbl i j).length : Int)
              s + if i % 2 = 0 then d else -d) 0) j) := by
    intro j acc
    rw [hIsEq]
    have hR0 : (0 : Nat) = matRank (diffMatrixTable D tbl (minHomDeg D - 1) j) := by
      rw [diffMatrixTable_eq_nil_of_src_nil D tbl (minHomDeg D - 1) j
        (basisAtTable_eq_nil_of_lt_min D tbl (minHomDeg D - 1) j (by omega0))]
      rfl
    have hREnd : D.crossings + 1 > 0 →
        matRank (diffMatrixTable D tbl (minHomDeg D + (((D.crossings + 1) - 1 : Nat) : Int)) j) = 0 := by
      intro _
      have hGt : maxHomDeg D < (minHomDeg D + (((D.crossings + 1) - 1 : Nat) : Int)) + 1 := by
        unfold minHomDeg maxHomDeg
        have hP := posCrossings_add_negCrossings D; omega0
      rw [diffMatrixTable_eq_nil_of_tgt_nil D tbl _ j (basisAtTable_eq_nil_of_gt_max D tbl _ j hGt)]
      rfl
    rw [evalBiv_khovanovSweepJ_coeff D tbl j (D.crossings + 1) (minHomDeg D) 0 acc hR0 hREnd]
    congr 1
    congr 1
    let dimC : Nat → Int := fun k => ((basisAtTable D tbl (minHomDeg D + (k : Int)) j).length : Int)
    let dimH : Nat → Int := fun k => (khovanovDimTable D tbl (minHomDeg D + (k : Int)) j : Int)
    let rankD : Nat → Int := fun k =>
      (matRank (diffMatrixTable D tbl (minHomDeg D + (k : Int) - 1) j) : Int)
    have hStart : rankD 0 = 0 := by
      change (matRank (diffMatrixTable D tbl (minHomDeg D + (0 : Int) - 1) j) : Int) = 0
      have hEq : minHomDeg D + (0 : Int) - 1 = minHomDeg D - 1 := by omega0
      rw [hEq, ← hR0]; rfl
    have hEndT : rankD (D.crossings + 1) = 0 := by
      change (matRank (diffMatrixTable D tbl (minHomDeg D + ((D.crossings + 1 : Nat) : Int) - 1) j) : Int) = 0
      have hEq : minHomDeg D + ((D.crossings + 1 : Nat) : Int) - 1 =
          minHomDeg D + (((D.crossings + 1) - 1 : Nat) : Int) := by omega0
      rw [hEq, hREnd (Nat.zero_lt_succ _)]; rfl
    have hExact : ∀ k, k < D.crossings + 1 → dimC k = dimH k + rankD (k + 1) + rankD k := by
      intro k _
      let i := minHomDeg D + (k : Int)
      have hNext : minHomDeg D + ((k + 1 : Nat) : Int) - 1 = i := by omega0
      change ((basisAtTable D tbl i j).length : Int) =
        (khovanovDimTable D tbl i j : Int) +
          (matRank (diffMatrixTable D tbl (minHomDeg D + ((k + 1 : Nat) : Int) - 1) j) : Int) +
          (matRank (diffMatrixTable D tbl (i - 1) j) : Int)
      rw [hNext]
      unfold khovanovDimTable
      by_cases hDim0 : (basisAtTable D tbl i j).length = 0
      · rw [ite_eq_left hDim0]
        have hNil : basisAtTable D tbl i j = [] := by
          cases hB : basisAtTable D tbl i j with
          | nil => rfl
          | cons _ _ => rw [hB] at hDim0; exact False.elim (Nat.noConfusion hDim0)
        have hO : matRank (diffMatrixTable D tbl i j) = 0 := by
          rw [diffMatrixTable_eq_nil_of_src_nil D tbl i j hNil]; rfl
        have hI : matRank (diffMatrixTable D tbl (i - 1) j) = 0 := by
          have hSub : (i - 1) + 1 = i := by omega0
          have hTgtNil : basisAtTable D tbl ((i - 1) + 1) j = [] := by rw [hSub]; exact hNil
          rw [diffMatrixTable_eq_nil_of_tgt_nil D tbl (i - 1) j hTgtNil]; rfl
        rw [hDim0, hO, hI]; rfl
      · rw [ite_eq_right hDim0]
        exact nat_sub_sub_cast_eq (hRankLe i j)
    have hTele := euler_characteristic_telescopes (D.crossings + 1) dimC dimH rankD hStart hExact hEndT
    unfold khovanovSweepList
    rw [foldl_add_int_map, foldl_add_int_map]
    have hSignH :
        (natRange (D.crossings + 1)).foldl
          (fun s (k : Nat) => s + if (minHomDeg D + (k : Int)) % 2 = 0 then dimH k else -dimH k) 0 =
        (if minHomDeg D % 2 = 0 then (1 : Int) else -1) * altSum dimH (D.crossings + 1) := by
      rw [altSum_eq_foldl_natRange, foldl_add_int_mul_left]
      exact foldl_add_int_congr _ _ _ (fun k _ => int_shift_sign_parity (minHomDeg D) k (dimH k))
    have hSignC :
        (natRange (D.crossings + 1)).foldl
          (fun s (k : Nat) => s + if (minHomDeg D + (k : Int)) % 2 = 0 then dimC k else -dimC k) 0 =
        (if minHomDeg D % 2 = 0 then (1 : Int) else -1) * altSum dimC (D.crossings + 1) := by
      rw [altSum_eq_foldl_natRange, foldl_add_int_mul_left]
      exact foldl_add_int_congr _ _ _ (fun k _ => int_shift_sign_parity (minHomDeg D) k (dimC k))
    change (natRange (D.crossings + 1)).foldl
        (fun s (k : Nat) => s + if (minHomDeg D + (k : Int)) % 2 = 0 then dimH k else -dimH k) 0 =
      (natRange (D.crossings + 1)).foldl
        (fun s (k : Nat) => s + if (minHomDeg D + (k : Int)) % 2 = 0 then dimC k else -dimC k) 0
    rw [hSignH, hSignC, hTele]
  suffices hFold : ∀ (ys : List Int) (acc : BivLaurentInt),
      evalBivAtNegOne (ys.foldl (fun a j => khovanovSweepJ D tbl j is 0 a) acc) =
        ys.foldl (fun a j =>
          let coeff : Int := is.foldl (fun s i =>
            let d : Int := ((basisAtTable D tbl i j).length : Int)
            s + if i % 2 = 0 then d else -d) 0
          Integer.add a (Integer.monomial coeff j)) (evalBivAtNegOne acc) from
    hFold js BivariateInt.zero
  intro ys
  induction ys with
  | nil => intro _; rfl
  | cons y rest ih =>
      intro acc
      change evalBivAtNegOne (rest.foldl _ (khovanovSweepJ D tbl y is 0 acc)) = _
      rw [ih (khovanovSweepJ D tbl y is 0 acc), hStepJ y acc]
      rfl

/-- **Homology-level Jones categorification** (from rank-nullity bound): for every non-empty
oriented link diagram `D` satisfying the chain-complex rank bound
`matRank (diffMatrix D i j) + matRank (diffMatrix D (i - 1) j) ≤ (basisAt D i j).length`,
substituting `q = -A⁻²` into `khovanovEulerQ D` recovers `unnormalizedJones D`. -/
theorem qToA_khovanovEulerQ (D : LinkDiagram)
    (hNonEmpty : 0 < D.crossings ∨ 0 < D.trivialCircles)
    (hRankLe : ∀ i j,
      matRank (diffMatrix D i j) + matRank (diffMatrix D (i - 1) j) ≤ (basisAt D i j).length) :
    qToA (khovanovEulerQ D) = unnormalizedJones D := by
  rw [khovanovEulerQ_eq_chainEulerQ D hRankLe]
  exact qToA_chainEulerQ D hNonEmpty

/-! ## Fraction-free rank-nullity bound from `d² = 0` (`matRank_add_le_of_mul_zero`) -/

private theorem list_map_length_kh {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (list_map_length_kh f rest)

private theorem mem_map_intro_kh {α β : Type} {f : α → β} {a : α} :
    ∀ {xs : List α}, a ∈ xs → f a ∈ xs.map f
  | [], h => by cases h
  | _ :: _, h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ hIn => exact List.mem_cons_of_mem _ (mem_map_intro_kh hIn)

private theorem mem_map_elim_kh {α β : Type} {f : α → β} {b : β} :
    ∀ {xs : List α}, b ∈ xs.map f → ∃ a ∈ xs, f a = b
  | [], h => by cases h
  | a :: rest, h => by
      cases h with
      | head => exact ⟨a, List.mem_cons_self, rfl⟩
      | tail _ hIn =>
          rcases mem_map_elim_kh hIn with ⟨x, hx, hEq⟩
          exact ⟨x, List.mem_cons_of_mem a hx, hEq⟩

private theorem diffMatrixTable_dims (D : LinkDiagram) (tbl : List (List (List Nat))) (i j : Int)
    (hNonEmpty : diffMatrixTable D tbl i j ≠ []) :
    (diffMatrixTable D tbl i j).length = (basisAtTable D tbl (i + 1) j).length ∧
    ∀ row ∈ diffMatrixTable D tbl i j, row.length = (basisAtTable D tbl i j).length := by
  unfold diffMatrixTable at hNonEmpty ⊢
  dsimp only at hNonEmpty ⊢
  cases hEmp : ((basisAtTable D tbl i j).isEmpty || (basisAtTable D tbl (i + 1) j).isEmpty) with
  | true =>
      rw [hEmp, ite_eq_left rfl] at hNonEmpty
      exact False.elim (hNonEmpty rfl)
  | false =>
      rw [ite_eq_right (by decide : false ≠ true)]
      refine ⟨list_map_length_kh _ _, fun row hRow => ?_⟩
      rcases mem_map_elim_kh hRow with ⟨_, _, hEq⟩
      rw [← hEq, list_map_length_kh, list_map_length_kh]

private theorem checkDSquaredZeroJ_spec (D : LinkDiagram) (tbl : List (List (List Nat))) (j : Int) :
    ∀ (len : Nat) (lo : Int) (prevDiff : List (List Int)),
      prevDiff = diffMatrixTable D tbl (lo - 1) j →
      checkDSquaredZeroJ D tbl j (khovanovSweepList lo len) prevDiff = true →
      ∀ k : Nat, k + 1 < len →
        diffMatrixTable D tbl (lo + (k : Int)) j ≠ [] →
        diffMatrixTable D tbl (lo + (k : Int) - 1) j ≠ [] →
        matIsZero (matMulRect (diffMatrixTable D tbl (lo + (k : Int)) j)
          (diffMatrixTable D tbl (lo + (k : Int) - 1) j)) = true
  | 0, _, _, _, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | 1, _, _, _, _, _, hk => False.elim (by omega0)
  | n + 2, lo, prevDiff, hPrev, hCheck, k, hk => by
      rw [khovanovSweepList_succ lo (n + 1)] at hCheck
      have hRestEq : khovanovSweepList (lo + 1) (n + 1) =
          (lo + 1) :: khovanovSweepList (lo + 1 + 1) n :=
        khovanovSweepList_succ (lo + 1) n
      rw [hRestEq] at hCheck
      unfold checkDSquaredZeroJ at hCheck
      rw [← hRestEq] at hCheck
      dsimp only at hCheck
      by_cases hDim0 : (basisAtTable D tbl lo j).length = 0
      · rw [ite_eq_left hDim0] at hCheck
        have hNil : basisAtTable D tbl lo j = [] := by
          cases hB : basisAtTable D tbl lo j with
          | nil => rfl
          | cons _ _ => rw [hB] at hDim0; exact False.elim (Nat.noConfusion hDim0)
        have hCurrNil : diffMatrixTable D tbl lo j = [] :=
          diffMatrixTable_eq_nil_of_src_nil D tbl lo j hNil
        cases k with
        | zero =>
            intro hA _
            have hLo : lo + ((0 : Nat) : Int) = lo := int_add_zero_kh lo
            rw [hLo, hCurrNil] at hA
            exact False.elim (hA rfl)
        | succ k' =>
            have hLoSub : (lo + 1) - 1 = lo := by omega0
            have hNextPrev : ([] : List (List Int)) = diffMatrixTable D tbl ((lo + 1) - 1) j := by
              rw [hLoSub, hCurrNil]
            have hRec := checkDSquaredZeroJ_spec D tbl j (n + 1) (lo + 1) [] hNextPrev hCheck k'
              (Nat.lt_of_succ_lt_succ hk)
            have hShift : lo + ((k' + 1 : Nat) : Int) = (lo + 1) + (k' : Int) := by omega0
            intro hA hB
            rw [hShift] at hA hB ⊢
            exact hRec hA hB
      · rw [ite_eq_right hDim0] at hCheck
        have ⟨hOk, hRecCheck⟩ := Integer.and_true_iff.mp hCheck
        cases k with
        | zero =>
            intro hA hB
            have hLo : lo + ((0 : Nat) : Int) = lo := int_add_zero_kh lo
            rw [hLo] at hA hB ⊢
            have hAFalse : (diffMatrixTable D tbl lo j).isEmpty = false := by
              cases hAEq : diffMatrixTable D tbl lo j with
              | nil => exact False.elim (hA hAEq)
              | cons _ _ => rfl
            have hBFalse : prevDiff.isEmpty = false := by
              rw [hPrev]
              cases hBEq : diffMatrixTable D tbl (lo - 1) j with
              | nil => exact False.elim (hB hBEq)
              | cons _ _ => rfl
            rw [hBFalse, hAFalse] at hOk
            change (if false = true then true
              else matIsZero (matMulRect (diffMatrixTable D tbl lo j) prevDiff)) = true at hOk
            rw [ite_eq_right (by decide : false ≠ true), hPrev] at hOk
            exact hOk
        | succ k' =>
            have hLoSub : (lo + 1) - 1 = lo := by omega0
            have hNextPrev : diffMatrixTable D tbl lo j = diffMatrixTable D tbl ((lo + 1) - 1) j := by
              rw [hLoSub]
            have hRec := checkDSquaredZeroJ_spec D tbl j (n + 1) (lo + 1)
              (diffMatrixTable D tbl lo j) hNextPrev hRecCheck k' (Nat.lt_of_succ_lt_succ hk)
            have hShift : lo + ((k' + 1 : Nat) : Int) = (lo + 1) + (k' : Int) := by omega0
            intro hA hB
            rw [hShift] at hA hB ⊢
            exact hRec hA hB

private theorem basisAt_eq_nil_of_j_out (D : LinkDiagram) (i j : Int)
    (hJOut : j < minQuantDeg D ∨ maxQuantDeg D < j) :
    basisAtTable D (buildCircleTable D) i j = [] := by
  unfold basisAtTable
  suffices hGen : ∀ xs : List Nat, (∀ s ∈ xs, s < 2 ^ D.crossings) →
      xs.flatMap (fun s =>
        if homDeg D s = i then
          let k := (lookupCircles (buildCircleTable D) s).length + D.trivialCircles
          (natRange (2 ^ k)).flatMap (fun mask =>
            if quantDegWithCount D s k mask = j then [ChainBasis.mk s mask] else [])
        else []) = [] by
    exact hGen (natRange (2 ^ D.crossings)) (fun s hs => (mem_natRange_iff (2 ^ D.crossings) s).mp hs)
  intro xs hXs
  induction xs with
  | nil => rfl
  | cons s rest ih =>
      have hRest := ih (fun x hx => hXs x (List.mem_cons_of_mem s hx))
      change (if homDeg D s = i then
        let k := (lookupCircles (buildCircleTable D) s).length + D.trivialCircles
        (natRange (2 ^ k)).flatMap (fun mask =>
          if quantDegWithCount D s k mask = j then [ChainBasis.mk s mask] else [])
        else []) ++
        rest.flatMap (fun s =>
          if homDeg D s = i then
            let k := (lookupCircles (buildCircleTable D) s).length + D.trivialCircles
            (natRange (2 ^ k)).flatMap (fun mask =>
              if quantDegWithCount D s k mask = j then [ChainBasis.mk s mask] else [])
          else []) = []
      rw [hRest]
      by_cases hH : homDeg D s = i
      · rw [ite_eq_left hH]
        dsimp only
        have hSLt : s < 2 ^ D.crossings := hXs s List.mem_cons_self
        have hLookup : (lookupCircles (buildCircleTable D) s).length + D.trivialCircles =
            stateCircleCount D s := by
          unfold stateCircleCount
          rw [lookupCircles_buildCircleTable D hSLt]
        rw [hLookup]
        have hInnerNil : ∀ (ys : List Nat),
            ys.flatMap (fun mask =>
              if quantDegWithCount D s (stateCircleCount D s) mask = j
              then [ChainBasis.mk s mask] else []) = [] := by
          intro ys
          induction ys with
          | nil => rfl
          | cons m ms ih2 =>
              have hQB := quantDeg_bounds D s m
              have hNe : quantDegWithCount D s (stateCircleCount D s) m ≠ j := by
                change quantDeg D s m ≠ j
                rcases hJOut with h1 | h2 <;> omega0
              change (if quantDegWithCount D s (stateCircleCount D s) m = j
                then [ChainBasis.mk s m] else []) ++
                ms.flatMap (fun mask =>
                  if quantDegWithCount D s (stateCircleCount D s) mask = j
                  then [ChainBasis.mk s mask] else []) = []
              rw [ite_eq_right hNe, ih2]; rfl
        rw [hInnerNil]; rfl
      · rw [ite_eq_right hH]; rfl

private theorem int_sub_one_add_one_kh (i : Int) : (i - 1) + 1 = i := by omega0

private theorem int_le_of_not_lt_kh {a b : Int} (h : ¬ b < a) : a ≤ b := by omega0

private theorem int_lt_of_not_lt_succ_kh {a b : Int} (h : ¬ b < a + 1) : a < b := by omega0

private theorem int_not_lt_of_le_le_kh {lo x hi : Int} (h1 : lo ≤ x) (h2 : x ≤ hi) : ¬ hi < lo := by omega0

private theorem int_sub_nonneg_of_le_kh {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by omega0

private theorem int_not_lt_of_lt_le_kh {lo x hi : Int} (h1 : lo ≤ x) (h2 : x < hi) : ¬ hi < lo := by omega0

private theorem int_sub_one_lt_kh (a : Int) : a - 1 < a := by omega0

private theorem int_sub_lt_sub_kh {a b c : Int} (h : b < c) : b - a < c - a := by omega0

private theorem nat_lt_of_int_cast_lt_kh {a b : Nat} {x y : Int}
    (hx : (a : Int) = x) (hy : (b : Int) = y) (hLt : x < y) : a < b := by omega0

private theorem maxHomDeg_sub_minHomDeg (D : LinkDiagram) :
    maxHomDeg D - minHomDeg D = (D.crossings : Int) := by
  unfold maxHomDeg minHomDeg
  have hP := posCrossings_add_negCrossings D
  omega0

/-- **Homology Euler-characteristic telescoping from `checkDSquaredZero`**: whenever the
executable differential check `checkDSquaredZero D = true` passes, every bigrading satisfies
`matRank (diffMatrix D i j) + matRank (diffMatrix D (i - 1) j) ≤ (basisAt D i j).length`,
and therefore `khovanovEulerQ D = chainEulerQ D`. -/
theorem khovanovEulerQ_eq_chainEulerQ_of_dSquaredZero (D : LinkDiagram)
    (hD2 : checkDSquaredZero D = true) :
    khovanovEulerQ D = chainEulerQ D := by
  refine khovanovEulerQ_eq_chainEulerQ D (fun i j => ?_)
  let tbl := buildCircleTable D
  have hRankPair :
      matRank (diffMatrixTable D tbl i j) + matRank (diffMatrixTable D tbl (i - 1) j) ≤
        (basisAtTable D tbl i j).length := by
    cases hA : diffMatrixTable D tbl i j with
    | nil =>
        have hR0 : matRank ([] : List (List Int)) = 0 := rfl
        rw [hR0, Nat.zero_add]
        cases hB : diffMatrixTable D tbl (i - 1) j with
        | nil => exact Nat.zero_le _
        | cons b0 bs =>
            have hBNe : diffMatrixTable D tbl (i - 1) j ≠ [] := fun h => by rw [hB] at h; cases h
            have hDimsB := (diffMatrixTable_dims D tbl (i - 1) j hBNe).1
            rw [int_sub_one_add_one_kh i, hB] at hDimsB
            exact hDimsB ▸ matRank_le_length (b0 :: bs)
    | cons a0 as =>
        have hANe : diffMatrixTable D tbl i j ≠ [] := fun h => by rw [hA] at h; cases h
        have hDimsA := diffMatrixTable_dims D tbl i j hANe
        cases hB : diffMatrixTable D tbl (i - 1) j with
        | nil =>
            have hR0 : matRank ([] : List (List Int)) = 0 := rfl
            rw [hR0, Nat.add_zero]
            exact matRank_le_cols (a0 :: as) (basisAtTable D tbl i j).length (fun row hr =>
              hDimsA.2 row (hA.symm ▸ hr))
        | cons b0 bs =>
            have hBNe : diffMatrixTable D tbl (i - 1) j ≠ [] := fun h => by rw [hB] at h; cases h
            have hDimsB := diffMatrixTable_dims D tbl (i - 1) j hBNe
            have hRowsB : (b0 :: bs).length = (basisAtTable D tbl i j).length := by
              rw [← hB, hDimsB.1, int_sub_one_add_one_kh i]
            have hColsB : ∀ row ∈ (b0 :: bs), row.length = (basisAtTable D tbl (i - 1) j).length :=
              fun row hr => hDimsB.2 row (hB.symm ▸ hr)
            have hColsA : ∀ row ∈ (a0 :: as), row.length = (basisAtTable D tbl i j).length :=
              fun row hr => hDimsA.2 row (hA.symm ▸ hr)
            have hIIn : minHomDeg D ≤ i ∧ i < maxHomDeg D := by
              have hLo : minHomDeg D ≤ i := by
                by_cases hLt : i < minHomDeg D
                · have hNil := basisAtTable_eq_nil_of_lt_min D tbl i j hLt
                  exact False.elim (hANe (diffMatrixTable_eq_nil_of_src_nil D tbl i j hNil))
                · exact int_le_of_not_lt_kh hLt
              have hHi : i < maxHomDeg D := by
                by_cases hGe : maxHomDeg D < i + 1
                · have hNil := basisAtTable_eq_nil_of_gt_max D tbl (i + 1) j hGe
                  exact False.elim (hANe (diffMatrixTable_eq_nil_of_tgt_nil D tbl i j hNil))
                · exact int_lt_of_not_lt_succ_kh hGe
              exact ⟨hLo, hHi⟩
            have hJIn : minQuantDeg D ≤ j ∧ j ≤ maxQuantDeg D := by
              by_cases h1 : j < minQuantDeg D
              · have hNil := basisAt_eq_nil_of_j_out D i j (Or.inl h1)
                exact False.elim (hANe (diffMatrixTable_eq_nil_of_src_nil D tbl i j hNil))
              · by_cases h2 : maxQuantDeg D < j
                · have hNil := basisAt_eq_nil_of_j_out D i j (Or.inr h2)
                  exact False.elim (hANe (diffMatrixTable_eq_nil_of_src_nil D tbl i j hNil))
                · exact ⟨int_le_of_not_lt_kh h1, int_le_of_not_lt_kh h2⟩
            have hCheckJ : checkDSquaredZeroJ D tbl j (intRange (minHomDeg D) (maxHomDeg D)) [] = true := by
              unfold checkDSquaredZero at hD2
              have hJMem : j ∈ intRange (minQuantDeg D) (maxQuantDeg D) := by
                unfold intRange
                rw [ite_eq_right (int_not_lt_of_le_le_kh hJIn.1 hJIn.2)]
                have hK := int_toNat_lt_succ_of_le hJIn.1 hJIn.2
                have hVal : minQuantDeg D + (((j - minQuantDeg D).toNat : Nat) : Int) = j :=
                  int_add_eq_of_nat_eq (int_ofNat_toNat_eq (int_sub_nonneg_of_le_kh hJIn.1)) rfl
                rw [← hVal]
                exact mem_map_intro_kh ((mem_natRange_iff _ _).mpr hK)
              exact Purelib.Data.List.All.all_eq_true.mp hD2 j hJMem
            have hLenEq : (maxHomDeg D - minHomDeg D).toNat + 1 = D.crossings + 1 := by
              rw [maxHomDeg_sub_minHomDeg D]; rfl
            have hIsEq : intRange (minHomDeg D) (maxHomDeg D) =
                khovanovSweepList (minHomDeg D) (D.crossings + 1) := by
              unfold intRange khovanovSweepList
              rw [ite_eq_right (int_not_lt_of_lt_le_kh hIIn.1 hIIn.2), hLenEq]
            rw [hIsEq] at hCheckJ
            have hPrev0 : ([] : List (List Int)) = diffMatrixTable D tbl (minHomDeg D - 1) j :=
              (diffMatrixTable_eq_nil_of_src_nil D tbl (minHomDeg D - 1) j
                (basisAtTable_eq_nil_of_lt_min D tbl (minHomDeg D - 1) j (int_sub_one_lt_kh _))).symm
            let k := (i - minHomDeg D).toNat
            have hCast : (k : Int) = i - minHomDeg D :=
              int_ofNat_toNat_eq (int_sub_nonneg_of_le_kh hIIn.1)
            have hkEq : minHomDeg D + (k : Int) = i :=
              int_add_eq_of_nat_eq hCast rfl
            have hkLt : k + 1 < D.crossings + 1 :=
              Nat.succ_lt_succ (nat_lt_of_int_cast_lt_kh hCast (maxHomDeg_sub_minHomDeg D).symm
                (int_sub_lt_sub_kh hIIn.2))
            have hMulZero := checkDSquaredZeroJ_spec D tbl j (D.crossings + 1) (minHomDeg D) []
              hPrev0 hCheckJ k hkLt (hkEq.symm ▸ hANe) (hkEq.symm ▸ hBNe)
            rw [hkEq, hA, hB] at hMulZero
            exact matRank_add_le_of_mul_zero (a0 :: as) (b0 :: bs)
              (basisAtTable D tbl i j).length (basisAtTable D tbl (i - 1) j).length
              hColsA hRowsB hColsB hMulZero
  exact hRankPair

/-- **Full homology-level Jones categorification from `checkDSquaredZero`**: for every non-empty
oriented link diagram `D` with `checkDSquaredZero D = true`, substituting `q = -A⁻²` into the
Khovanov homology Euler characteristic `khovanovEulerQ D` recovers `unnormalizedJones D`. -/
theorem qToA_khovanovEulerQ_of_dSquaredZero (D : LinkDiagram)
    (hNonEmpty : 0 < D.crossings ∨ 0 < D.trivialCircles)
    (hD2 : checkDSquaredZero D = true) :
    qToA (khovanovEulerQ D) = unnormalizedJones D := by
  rw [khovanovEulerQ_eq_chainEulerQ_of_dSquaredZero D hD2]
  exact qToA_chainEulerQ D hNonEmpty

end

end Purelib.Topology.Knot.Homology.Khovanov
