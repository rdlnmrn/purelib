module

public import Purelib.Polynomial.Laurent.Toeplitz
public import Purelib.RootIsolation.Multiplicity.Circle.Roots.Reading.Bounds.Outside
public import Purelib.Polynomial.Dense.Roots.Units
import Purelib.RootIsolation.Multiplicity.Circle.Comparison.Shift
import Purelib.Polynomial.Dense.Reflection
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Append
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Replicate
import Purelib.Data.List.Reverse
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Finite Wiener–Hopf factorization of boundary-clear scalar Laurent symbols

Constructs explicit inside and outside polynomial factors `insidePoly` ($P_-$) and
`outsidePoly` ($P_+$) over the retained splitting algebra of a boundary-clear scalar
`Toeplitz.Comparison`, yielding $f(z) = z^w f_-(z) f_+(z)$ with $f_-(z) = z^{-m} P_-(z)$,
$f_+(z) = P_+(z)$, explicit zero-root compensation, an explicit unit inverse of
$P_+(0)$, and certified inside-ceiling / outside-floor radial tail bounds.
-/

public section

namespace Purelib.Polynomial.Laurent.WienerHopf

open Purelib.Data
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Field
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.Monogenic
open Purelib.Algebra.Monogenic.Cyclic (Element)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Roots.Stages
open Purelib.Polynomial.Dense.Roots
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial)
open Purelib.Polynomial.Laurent.Normalization (Normalized)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.RootIsolation.Multiplicity.Circle (Inventory SideLocations SideArgument)
open Purelib.RootIsolation.Multiplicity.Circle renaming Recurrence → RootRecurrence
open Purelib.RootIsolation.Multiplicity.Circle renaming Comparison → CircleComparison
open Purelib.RootIsolation.Multiplicity.Circle.Roots.Reading.Bounds (Outside)

/-! ## General commutative-ring polynomial helpers: monicity and shift-operator action -/

section RingHelpers

variable {K : Type*} [CommRing K] [DecidableEq K]

/-- A dense polynomial `p` is monic of exact degree `d` when its coefficient list is `1 :: tail`
with `tail.length = d`. -/
@[expose] def IsMonic (p : DensePolynomial K) (d : Nat) : Prop :=
  ∃ tail : List K, p.coeffs = 1 :: tail ∧ tail.length = d

/-- Monic polynomials remain fixed under `normalize` when `1 ≠ 0`. -/
theorem IsMonic.normalize_eq {p : DensePolynomial K} {d : Nat} (hOne : (1 : K) ≠ 0)
    (hm : IsMonic p d) : p.normalize = p := by
  rcases hm with ⟨tail, hCoeffs, _⟩
  apply DensePolynomial.ext
  change p.coeffs.dropWhile (fun x => decide (x = 0)) = p.coeffs
  rw [hCoeffs]
  exact Purelib.Data.List.DropWhile.cons_of_false (fun x : K => decide (x = 0)) 1 tail
    (decide_eq_false hOne)

/-- Monic polynomials are nonzero when `1 ≠ 0`. -/
theorem IsMonic.isZero_false {p : DensePolynomial K} {d : Nat} (hOne : (1 : K) ≠ 0)
    (hm : IsMonic p d) : p.isZero = false := by
  have hNorm := hm.normalize_eq hOne
  rcases hm with ⟨tail, hCoeffs, _⟩
  unfold DensePolynomial.isZero
  rw [hNorm, hCoeffs]
  rfl

omit [DecidableEq K] in
/-- The constant polynomial `1` is monic of degree `0`. -/
theorem isMonic_constant_one : IsMonic (DensePolynomial.constant (1 : K)) 0 :=
  ⟨[], rfl, rfl⟩

/-- Shifting a monic polynomial of degree `d` by `k` yields a monic polynomial of degree `d + k`. -/
theorem IsMonic.shift {p : DensePolynomial K} {d : Nat} (hOne : (1 : K) ≠ 0)
    (hm : IsMonic p d) (k : Nat) : IsMonic (DensePolynomial.shift k p) (d + k) := by
  have hNz := hm.isZero_false hOne
  have hNorm := hm.normalize_eq hOne
  rcases hm with ⟨tail, hCoeffs, hLen⟩
  refine ⟨tail ++ List.replicate k 0, ?_, ?_⟩
  · unfold DensePolynomial.shift
    rw [ite_eq_right (by intro h; rw [h] at hNz; cases hNz), hNorm, hCoeffs]
    rfl
  · rw [Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate, hLen]

/-- Helper: `dropWhile` length is at most the original list length. -/
private theorem dropWhile_length_le {α : Type*} (pred : α → Bool) (xs : List α) :
    (xs.dropWhile pred).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
      unfold List.dropWhile
      cases pred x
      · exact Nat.le_refl _
      · exact Nat.le_trans ih (Nat.le_succ _)

/-- Helper: `scale a p` has at most `p.coeffs.length` coefficients. -/
private theorem scale_coeffs_length_le (a : K) (p : DensePolynomial K) :
    (DensePolynomial.scale a p).coeffs.length ≤ p.coeffs.length := by
  unfold DensePolynomial.scale DensePolynomial.normalize
  have h1 := dropWhile_length_le (fun x : K => decide (x = 0)) (p.coeffs.map (a * ·))
  rw [Purelib.Data.List.Map.length_map] at h1
  exact h1

/-- Helper: `zipWith f` on equal-length lists preserves length. -/
private theorem zipWith_length_eq {α β γ : Type*} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length → (List.zipWith f xs ys).length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: xs, _ :: ys, h =>
      congrArg Nat.succ (zipWith_length_eq f xs ys (Nat.succ.inj h))

omit [DecidableEq K] in
/-- Helper: `padLeft k xs` has length `k + xs.length`. -/
private theorem padLeft_length (k : Nat) (xs : List K) :
    (DensePolynomial.padLeft k xs).length = k + xs.length := by
  unfold DensePolynomial.padLeft
  rw [Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate]

/-- Commutativity of dense polynomial multiplication over any commutative ring. -/
theorem densePoly_mul_comm (first second : DensePolynomial K) : first * second = second * first := by
  have same : (first * second).normalize = (second * first).normalize := by
    apply Reflection.normalize_eq
    let left := first * second
    let right := second * first
    let dimension := Nat.max left.coeffs.length right.coeffs.length + 1
    let cyc := Cyclic.shift K dimension (Nat.zero_lt_succ _)
    let fn := Element.scalar cyc
    let pt := Element.root cyc
    have h0 := Element.scalar_zero cyc
    have hInj : Function.Injective fn := fun _ _ eq => Element.scalar_injective cyc eq
    have hAdd := Element.scalar_add cyc
    have hMul := Element.scalar_mul cyc
    change (Dense.Map.map fn left).eval pt = (Dense.Map.map fn right).eval pt
    dsimp only [left, right]
    rw [Dense.Map.map_mul fn h0 hInj hAdd hMul, Dense.Map.map_mul fn h0 hInj hAdd hMul,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    exact _root_.mul_comm _ _
  exact (DensePolynomial.normalize_mul _ _).symm.trans (same.trans (DensePolynomial.normalize_mul _ _))

/-- Multiplying on the left by `constant 1` recovers `p.normalize`. -/
theorem densePoly_constant_one_mul (p : DensePolynomial K) :
    DensePolynomial.constant (1 : K) * p = p.normalize :=
  (densePoly_mul_comm _ p).trans (DensePolynomial.mul_constant_one p)

/-- Linear left multiplication `(z - r) * p` equals `shift 1 p + scale (-r) p`. -/
theorem linear_mul_eq (r : K) (p : DensePolynomial K) :
    (⟨[1, -r]⟩ : DensePolynomial K) * p = DensePolynomial.shift 1 p + DensePolynomial.scale (-r) p := by
  have same : ((⟨[1, -r]⟩ : DensePolynomial K) * p).normalize =
      (DensePolynomial.shift 1 p + DensePolynomial.scale (-r) p).normalize := by
    apply Reflection.normalize_eq
    let left := (⟨[1, -r]⟩ : DensePolynomial K) * p
    let right := DensePolynomial.shift 1 p + DensePolynomial.scale (-r) p
    let dimension := Nat.max left.coeffs.length right.coeffs.length + 1
    let cyc := Cyclic.shift K dimension (Nat.zero_lt_succ _)
    let fn := Element.scalar cyc
    let pt := Element.root cyc
    have h0 : fn 0 = 0 := Element.scalar_zero cyc
    have h1 : fn 1 = 1 := Element.scalar_one cyc
    have hInj : Function.Injective fn := fun _ _ eq => Element.scalar_injective cyc eq
    have hAdd : ∀ a b, fn (a + b) = fn a + fn b := Element.scalar_add cyc
    have hMul : ∀ a b, fn (a * b) = fn a * fn b := Element.scalar_mul cyc
    have hNeg : ∀ a, fn (-a) = -fn a := Element.scalar_neg cyc
    change (Dense.Map.map fn left).eval pt = (Dense.Map.map fn right).eval pt
    dsimp only [left, right]
    rw [Dense.Map.map_mul fn h0 hInj hAdd hMul, Dense.Map.map_add fn h0 hInj hAdd,
      Dense.Map.map_shift fn h0 hInj, Dense.Map.map_scale fn h0 hInj hMul,
      DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_shift,
      DensePolynomial.eval_scale, pow_one]
    change (((0 * pt + fn 1) * pt + fn (-r))) * (Dense.Map.map fn p).eval pt =
      (Dense.Map.map fn p).eval pt * pt + fn (-r) * (Dense.Map.map fn p).eval pt
    rw [h1]
    ring0
  exact (DensePolynomial.normalize_mul _ _).symm.trans (same.trans (DensePolynomial.normalize_add _ _))

/-- Left-multiplying a monic polynomial of degree `d` by `z - r` yields a monic polynomial
of degree `d + 1`. -/
theorem isMonic_linear_mul {p : DensePolynomial K} {d : Nat} (hOne : (1 : K) ≠ 0)
    (hm : IsMonic p d) (r : K) :
    IsMonic ((⟨[1, -r]⟩ : DensePolynomial K) * p) (d + 1) := by
  rw [linear_mul_eq]
  have hmShift := hm.shift hOne 1
  rcases hmShift with ⟨sTail, hShiftCoeffs, hShiftLen⟩
  let q := DensePolynomial.scale (-r) p
  have hPLen : p.coeffs.length = d + 1 := by
    rcases hm with ⟨t, ht, htl⟩; rw [ht, List.length_cons, htl]
  have hQLenLe : q.coeffs.length ≤ d + 1 := (scale_coeffs_length_le (-r) p).trans_eq hPLen
  have hSLen : (DensePolynomial.shift 1 p).coeffs.length = d + 2 := by
    rw [hShiftCoeffs, List.length_cons, hShiftLen]
  have hQLeS : q.coeffs.length ≤ d + 2 := Nat.le_trans hQLenLe (Nat.le_succ _)
  have hMax : Nat.max (DensePolynomial.shift 1 p).coeffs.length q.coeffs.length = d + 2 := by
    rw [hSLen]
    change (if d + 2 ≤ q.coeffs.length then q.coeffs.length else d + 2) = d + 2
    by_cases h : d + 2 ≤ q.coeffs.length
    · rw [ite_eq_left h]; omega0
    · rw [ite_eq_right h]
  have hPadLeft0 : d + 2 - (DensePolynomial.shift 1 p).coeffs.length = 0 := by rw [hSLen]; omega0
  have hPadRightPos : ∃ k, d + 2 - q.coeffs.length = k + 1 := ⟨d + 1 - q.coeffs.length, by omega0⟩
  rcases hPadRightPos with ⟨k, hk⟩
  have hZipHead : ∃ zTail : List K,
      List.zipWith (· + ·)
        (DensePolynomial.padLeft (Nat.max (DensePolynomial.shift 1 p).coeffs.length q.coeffs.length -
          (DensePolynomial.shift 1 p).coeffs.length) (DensePolynomial.shift 1 p).coeffs)
        (DensePolynomial.padLeft (Nat.max (DensePolynomial.shift 1 p).coeffs.length q.coeffs.length -
          q.coeffs.length) q.coeffs) = 1 :: zTail ∧ zTail.length = d + 1 := by
    rw [hMax, hPadLeft0, hk]
    have hL : DensePolynomial.padLeft 0 (DensePolynomial.shift 1 p).coeffs = 1 :: sTail := by
      change (DensePolynomial.shift 1 p).coeffs = 1 :: sTail
      exact hShiftCoeffs
    have hR : DensePolynomial.padLeft (k + 1) q.coeffs = 0 :: (List.replicate k 0 ++ q.coeffs) := rfl
    rw [hL, hR]
    refine ⟨List.zipWith (· + ·) sTail (List.replicate k 0 ++ q.coeffs), ?_, ?_⟩
    · change (1 + 0) :: List.zipWith (· + ·) sTail (List.replicate k 0 ++ q.coeffs) = _
      rw [add_zero]
    · have hEqLen : sTail.length = (List.replicate k 0 ++ q.coeffs).length := by
        rw [hShiftLen, Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate]
        omega0
      rw [zipWith_length_eq (· + ·) sTail (List.replicate k 0 ++ q.coeffs) hEqLen, hShiftLen]
  rcases hZipHead with ⟨zTail, hZip, hZLen⟩
  refine ⟨zTail, ?_, hZLen⟩
  change (DensePolynomial.add (DensePolynomial.shift 1 p) q).coeffs = 1 :: zTail
  unfold DensePolynomial.add
  dsimp only
  rw [hZip]
  change (1 :: zTail).dropWhile (fun x => decide (x = 0)) = 1 :: zTail
  exact Purelib.Data.List.DropWhile.cons_of_false (fun x : K => decide (x = 0)) 1 zTail
    (decide_eq_false hOne)

/-- Multiplication by any `Block.polynomial` on the left preserves monicity and adds its multiplicity. -/
theorem isMonic_block_mul {p : DensePolynomial K} {d : Nat} (hOne : (1 : K) ≠ 0)
    (b : Block K) (hm : IsMonic p d) : IsMonic (b.polynomial * p) (b.multiplicity + d) := by
  have aux : ∀ (m : Nat),
      IsMonic (((List.replicate m (⟨[1, -b.point]⟩ : DensePolynomial K)).foldr
        (fun factor remaining => factor * remaining) (DensePolynomial.constant 1)) * p) (m + d) := by
    intro m
    induction m with
    | zero =>
        change IsMonic (DensePolynomial.constant (1 : K) * p) (0 + d)
        rw [densePoly_constant_one_mul, hm.normalize_eq hOne, Nat.zero_add]
        exact hm
    | succ m ih =>
        change IsMonic (((⟨[1, -b.point]⟩ : DensePolynomial K) * _) * p) (m + 1 + d)
        rw [DensePolynomial.mul_assoc]
        have hStep := isMonic_linear_mul hOne ih b.point
        have hDeg : m + d + 1 = m + 1 + d := by omega0
        rw [hDeg] at hStep
        exact hStep
  exact aux b.multiplicity

/-- The ordered product of any list of root blocks is monic of exact degree `totalMultiplicity`. -/
theorem isMonic_product (hOne : (1 : K) ≠ 0) (blocks : List (Block K)) :
    IsMonic (Roots.product blocks) (Roots.totalMultiplicity blocks) := by
  induction blocks with
  | nil => exact isMonic_constant_one
  | cons b rest ih =>
      change IsMonic (b.polynomial * Roots.product rest) (b.multiplicity + Roots.totalMultiplicity rest)
      exact isMonic_block_mul hOne b ih

/-- Apply a descending coefficient list directly to a scalar sequence `u : Nat → K` at index `start`. -/
@[expose] def applyCoeffs : List K → (Nat → K) → Nat → K
  | [], _, _ => 0
  | a :: rest, u, start => a * u (start + rest.length) + applyCoeffs rest u start

/-- Apply a dense polynomial as a forward-shift difference operator on sequences `u : Nat → K`. -/
@[expose] def applyPoly (p : DensePolynomial K) (u : Nat → K) (start : Nat) : K :=
  applyCoeffs p.coeffs u start

omit [DecidableEq K] in
/-- Prepending zeros does not change `applyCoeffs`. -/
theorem applyCoeffs_zero_cons (rest : List K) (u : Nat → K) (start : Nat) :
    applyCoeffs (0 :: rest) u start = applyCoeffs rest u start := by
  change (0 : K) * u (start + rest.length) + applyCoeffs rest u start = applyCoeffs rest u start
  rw [zero_mul, zero_add]

omit [DecidableEq K] in
/-- Prepending any block of zeros does not change `applyCoeffs`. -/
theorem applyCoeffs_replicate_zero_append (k : Nat) (cs : List K) (u : Nat → K) (start : Nat) :
    applyCoeffs (List.replicate k 0 ++ cs) u start = applyCoeffs cs u start := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, applyCoeffs_zero_cons, ih]

omit [DecidableEq K] in
/-- Appending `k` trailing zeros shifts the evaluation index of `applyCoeffs` by `+ k`. -/
theorem applyCoeffs_append_replicate_zero (cs : List K) (k : Nat) (u : Nat → K) (start : Nat) :
    applyCoeffs (cs ++ List.replicate k 0) u start = applyCoeffs cs u (start + k) := by
  induction cs with
  | nil =>
      rw [List.nil_append]
      have hZ : ∀ m, applyCoeffs (List.replicate m (0 : K)) u start = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [List.replicate_succ, applyCoeffs_zero_cons, ih]
      exact hZ k
  | cons a rest ih =>
      rw [List.cons_append, applyCoeffs, applyCoeffs, Purelib.Data.List.Append.length_append,
        Purelib.Data.List.Replicate.length_replicate, ih]
      have hIdx : start + (rest.length + k) = start + k + rest.length := by omega0
      rw [hIdx]

/-- Dropping leading zeros does not change `applyCoeffs`. -/
theorem applyCoeffs_dropWhile_zero (cs : List K) (u : Nat → K) (start : Nat) :
    applyCoeffs (cs.dropWhile (· = 0)) u start = applyCoeffs cs u start := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
      unfold List.dropWhile
      by_cases ha : a = 0
      · subst ha
        rw [decide_eq_true rfl, ih, applyCoeffs_zero_cons]
      · rw [decide_eq_false ha]

/-- `applyPoly` is invariant under polynomial normalization. -/
theorem applyPoly_normalize (p : DensePolynomial K) (u : Nat → K) (start : Nat) :
    applyPoly p.normalize u start = applyPoly p u start :=
  applyCoeffs_dropWhile_zero p.coeffs u start

omit [DecidableEq K] in
/-- `applyCoeffs` distributes over equal-length `zipWith (· + ·)`. -/
private theorem applyCoeffs_zipWith_add :
    ∀ (as bs : List K), as.length = bs.length →
      ∀ (u : Nat → K) (start : Nat),
        applyCoeffs (List.zipWith (· + ·) as bs) u start =
          applyCoeffs as u start + applyCoeffs bs u start
  | [], [], _, _, _ => by change (0 : K) = 0 + 0; ring0
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | a :: as, b :: bs, h, u, start => by
      have hTail : as.length = bs.length := Nat.succ.inj h
      change (a + b) * u (start + (List.zipWith (· + ·) as bs).length) +
          applyCoeffs (List.zipWith (· + ·) as bs) u start =
        (a * u (start + as.length) + applyCoeffs as u start) +
          (b * u (start + bs.length) + applyCoeffs bs u start)
      rw [zipWith_length_eq (· + ·) as bs hTail, hTail, applyCoeffs_zipWith_add as bs hTail u start]
      ring0

/-- `applyPoly` is additive in the polynomial. -/
theorem applyPoly_add (p q : DensePolynomial K) (u : Nat → K) (start : Nat) :
    applyPoly (p + q) u start = applyPoly p u start + applyPoly q u start := by
  change applyCoeffs ((DensePolynomial.add p q).coeffs) u start = _
  unfold DensePolynomial.add
  change applyCoeffs ((List.zipWith (· + ·) _ _).dropWhile (· = 0)) u start = _
  rw [applyCoeffs_dropWhile_zero]
  have hLen : (DensePolynomial.padLeft (Nat.max p.coeffs.length q.coeffs.length - p.coeffs.length) p.coeffs).length =
      (DensePolynomial.padLeft (Nat.max p.coeffs.length q.coeffs.length - q.coeffs.length) q.coeffs).length := by
    rw [padLeft_length, padLeft_length]
    change ((if p.coeffs.length ≤ q.coeffs.length then q.coeffs.length else p.coeffs.length) -
        p.coeffs.length) + p.coeffs.length =
      ((if p.coeffs.length ≤ q.coeffs.length then q.coeffs.length else p.coeffs.length) -
        q.coeffs.length) + q.coeffs.length
    by_cases h : p.coeffs.length ≤ q.coeffs.length
    · rw [ite_eq_left h]; omega0
    · rw [ite_eq_right h]; omega0
  rw [applyCoeffs_zipWith_add _ _ hLen]
  unfold DensePolynomial.padLeft applyPoly
  rw [applyCoeffs_replicate_zero_append, applyCoeffs_replicate_zero_append]

omit [DecidableEq K] in
/-- `applyCoeffs` scales linearly with `map (c * ·)`. -/
private theorem applyCoeffs_map_mul (c : K) (cs : List K) (u : Nat → K) (start : Nat) :
    applyCoeffs (cs.map (c * ·)) u start = c * applyCoeffs cs u start := by
  induction cs with
  | nil => change (0 : K) = c * 0; rw [mul_zero]
  | cons a rest ih =>
      change (c * a) * u (start + (rest.map (c * ·)).length) + applyCoeffs (rest.map (c * ·)) u start =
        c * (a * u (start + rest.length) + applyCoeffs rest u start)
      rw [Purelib.Data.List.Map.length_map, ih]
      ring0

/-- `applyPoly` scales linearly in the polynomial. -/
theorem applyPoly_scale (c : K) (p : DensePolynomial K) (u : Nat → K) (start : Nat) :
    applyPoly (DensePolynomial.scale c p) u start = c * applyPoly p u start := by
  change applyCoeffs ((p.coeffs.map (c * ·)).dropWhile (· = 0)) u start = _
  rw [applyCoeffs_dropWhile_zero, applyCoeffs_map_mul]
  rfl

/-- `applyPoly` shifts the sequence index under `DensePolynomial.shift`. -/
theorem applyPoly_shift (k : Nat) (p : DensePolynomial K) (u : Nat → K) (start : Nat) :
    applyPoly (DensePolynomial.shift k p) u start = applyPoly p u (start + k) := by
  unfold applyPoly DensePolynomial.shift
  by_cases hz : p.isZero = true
  · rw [ite_eq_left hz]
    have hNormZ : p.normalize = 0 := DensePolynomial.normalize_eq_zero_of_isZero hz
    have hEq := applyPoly_normalize p u (start + k)
    rw [hNormZ] at hEq
    exact hEq
  · rw [ite_eq_right hz, applyCoeffs_append_replicate_zero]
    exact applyPoly_normalize p u (start + k)

/-- `applyPoly` turns polynomial multiplication into operator composition. -/
theorem applyPoly_mul (p q : DensePolynomial K) (u : Nat → K) (start : Nat) :
    applyPoly (p * q) u start = applyPoly p (applyPoly q u) start := by
  have foldLaw : ∀ (cs : List K) (acc : DensePolynomial K) (s : Nat),
      applyPoly (cs.foldl (fun a c => DensePolynomial.shift 1 a + DensePolynomial.scale c q) acc) u s =
        applyPoly acc u (s + cs.length) + applyCoeffs cs (applyPoly q u) s := by
    intro cs
    induction cs with
    | nil =>
        intro acc s
        change applyPoly acc u s = applyPoly acc u (s + 0) + 0
        rw [Nat.add_zero, add_zero]
    | cons c rest ih =>
        intro acc s
        change applyPoly (rest.foldl (fun a x => DensePolynomial.shift 1 a + DensePolynomial.scale x q)
          (DensePolynomial.shift 1 acc + DensePolynomial.scale c q)) u s = _
        rw [ih, applyPoly_add, applyPoly_shift, applyPoly_scale]
        change applyPoly acc u (s + rest.length + 1) + c * applyPoly q u (s + rest.length) +
          applyCoeffs rest (applyPoly q u) s =
          applyPoly acc u (s + (rest.length + 1)) +
            (c * applyPoly q u (s + rest.length) + applyCoeffs rest (applyPoly q u) s)
        have hIdx : s + rest.length + 1 = s + (rest.length + 1) := by omega0
        rw [hIdx]
        ring0
  change applyPoly (p.coeffs.foldl (fun a c => DensePolynomial.shift 1 a + DensePolynomial.scale c q) 0) u start = _
  rw [foldLaw]
  change (0 : K) + applyCoeffs p.coeffs (applyPoly q u) start = _
  rw [zero_add]
  rfl

omit [DecidableEq K] in
/-- `applyPoly` is additive in the sequence `u`. -/
theorem applyPoly_seq_add (p : DensePolynomial K) (u v : Nat → K) (start : Nat) :
    applyPoly p (fun n => u n + v n) start = applyPoly p u start + applyPoly p v start := by
  unfold applyPoly
  induction p.coeffs with
  | nil => change (0 : K) = 0 + 0; ring0
  | cons a rest ih =>
      rw [applyCoeffs, applyCoeffs, applyCoeffs, ih]
      ring0

omit [DecidableEq K] in
/-- `applyPoly` is homogeneous in the sequence `u`. -/
theorem applyPoly_seq_scale (p : DensePolynomial K) (c : K) (u : Nat → K) (start : Nat) :
    applyPoly p (fun n => c * u n) start = c * applyPoly p u start := by
  unfold applyPoly
  induction p.coeffs with
  | nil => change (0 : K) = c * 0; rw [mul_zero]
  | cons a rest ih =>
      rw [applyCoeffs, applyCoeffs, ih]
      ring0

omit [DecidableEq K] in
/-- `applyPoly` on the zero sequence is zero. -/
theorem applyPoly_seq_zero (p : DensePolynomial K) (start : Nat) :
    applyPoly p (fun _ => 0) start = 0 := by
  unfold applyPoly
  induction p.coeffs with
  | nil => rfl
  | cons a rest ih => rw [applyCoeffs, mul_zero, zero_add, ih]

omit [DecidableEq K] in
/-- `applyCoeffs` depends only on `u` at indices `start, ..., start + cs.length - 1`. -/
theorem applyCoeffs_congr (cs : List K) (u v : Nat → K) (start : Nat)
    (hEq : ∀ j, j < cs.length → u (start + j) = v (start + j)) :
    applyCoeffs cs u start = applyCoeffs cs v start := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
      rw [applyCoeffs, applyCoeffs, hEq rest.length (Nat.lt_succ_self rest.length)]
      rw [ih (fun j hj => hEq j (Nat.lt_succ_of_lt hj))]

omit [DecidableEq K] in
/-- `applyCoeffs` agrees with the ascending `sumFin` over `cs.reverse`. -/
theorem applyCoeffs_eq_sumFin_reverse (cs : List K) (u : Nat → K) (start : Nat) :
    applyCoeffs cs u start =
      sumFin (fun j : Fin cs.reverse.length => Purelib.Data.List.getD cs.reverse j.val 0 * u (start + j.val)) := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
      rw [applyCoeffs, ih]
      have hRev : (a :: rest).reverse = rest.reverse ++ [a] := Purelib.Data.List.Reverse.reverse_cons a rest
      have hLen : (a :: rest).reverse.length = rest.reverse.length + 1 := by
        rw [hRev, Purelib.Data.List.Append.length_append]; rfl
      have hSplit : sumFin (fun j : Fin (a :: rest).reverse.length =>
            Purelib.Data.List.getD (a :: rest).reverse j.val 0 * u (start + j.val)) =
          sumFin (fun j : Fin (rest.reverse.length + 1) =>
            Purelib.Data.List.getD (rest.reverse ++ [a]) j.val 0 * u (start + j.val)) := by
        apply sumFin_congr_size hLen
        intro x y hxy
        rw [hxy]
        exact congrArg (fun l => Purelib.Data.List.getD l y.val 0 * u (start + y.val)) hRev
      rw [hSplit, sumFin_split]
      have hOne : sumFin (fun j : Fin 1 =>
            Purelib.Data.List.getD (rest.reverse ++ [a]) (Fin.natAdd rest.reverse.length j).val 0 *
              u (start + (Fin.natAdd rest.reverse.length j).val)) =
          a * u (start + rest.length) := by
        rw [sumFin_succ]
        change Purelib.Data.List.getD (rest.reverse ++ [a]) (rest.reverse.length + 0) 0 *
          u (start + (rest.reverse.length + 0)) + 0 = _
        have hLast : ∀ (xs : List K), Purelib.Data.List.getD (xs ++ [a]) xs.length 0 = a := by
          intro xs
          induction xs with
          | nil => rfl
          | cons _ ts ihs => exact ihs
        rw [Nat.add_zero, hLast rest.reverse, Purelib.Data.List.Reverse.length_reverse, add_zero]
      have hInit : sumFin (fun j : Fin rest.reverse.length =>
            Purelib.Data.List.getD (rest.reverse ++ [a]) (Fin.castAdd 1 j).val 0 *
              u (start + (Fin.castAdd 1 j).val)) =
          sumFin (fun j : Fin rest.reverse.length =>
            Purelib.Data.List.getD rest.reverse j.val 0 * u (start + j.val)) := by
        apply sumFin_congr; intro j
        have hGet : ∀ (xs : List K) (k : Nat), k < xs.length →
            Purelib.Data.List.getD (xs ++ [a]) k 0 = Purelib.Data.List.getD xs k 0 := by
          intro xs
          induction xs with
          | nil => intro k hk; cases hk
          | cons x ts ihs =>
              intro k hk
              cases k with
              | zero => rfl
              | succ k => exact ihs k (Nat.lt_of_succ_lt_succ hk)
        change Purelib.Data.List.getD (rest.reverse ++ [a]) j.val 0 * u (start + j.val) = _
        rw [hGet rest.reverse j.val j.isLt]
      rw [hInit, hOne, add_comm]

/-! ## Partitioning root blocks by radial labels -/

/-- Select blocks whose label matches `target` (`true` for inside, `false` for outside). -/
@[expose] def selectBlocks : (bs : List (Block K)) → (Fin bs.length → Bool) → Bool → List (Block K)
  | [], _, _ => []
  | b :: rest, pred, target =>
      let tail := selectBlocks rest (fun i => pred i.succ) target
      if pred 0 = target then b :: tail else tail

/-- Exact polynomial factorization `product bs = product (select true) * product (select false)`
when `1 ≠ 0` in `K`. -/
theorem product_partition (hOne : (1 : K) ≠ 0) (bs : List (Block K)) (pred : Fin bs.length → Bool) :
    Roots.product bs =
      Roots.product (selectBlocks bs pred true) * Roots.product (selectBlocks bs pred false) := by
  induction bs with
  | nil =>
      change DensePolynomial.constant (1 : K) =
        DensePolynomial.constant 1 * DensePolynomial.constant 1
      rw [DensePolynomial.mul_constant_one]
      exact (isMonic_constant_one.normalize_eq hOne).symm
  | cons b rest ih =>
      unfold selectBlocks
      have hRest := ih (fun i => pred i.succ)
      cases h0 : pred 0 with
      | true =>
          change b.polynomial * Roots.product rest =
            (b.polynomial * Roots.product (selectBlocks rest (fun i => pred i.succ) true)) *
              Roots.product (selectBlocks rest (fun i => pred i.succ) false)
          rw [DensePolynomial.mul_assoc, hRest]
      | false =>
          change b.polynomial * Roots.product rest =
            Roots.product (selectBlocks rest (fun i => pred i.succ) true) *
              (b.polynomial * Roots.product (selectBlocks rest (fun i => pred i.succ) false))
          rw [hRest, ← DensePolynomial.mul_assoc,
            densePoly_mul_comm b.polynomial (Roots.product (selectBlocks rest (fun i => pred i.succ) true)),
            DensePolynomial.mul_assoc]

omit [CommRing K] [DecidableEq K] in
/-- The total multiplicity of selected `true` blocks equals the label-weighted fold sum. -/
theorem totalMultiplicity_selectBlocks_true (bs : List (Block K)) (pred : Fin bs.length → Bool) :
    Roots.totalMultiplicity (selectBlocks bs pred true) =
      (List.ofFn (fun i : Fin bs.length => if pred i then (bs[i.val]'i.isLt).multiplicity else 0)).foldr Nat.add 0 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ, List.foldr_cons]
      have hTail := ih (fun i => pred i.succ)
      unfold selectBlocks
      cases h0 : pred 0 with
      | true =>
          dsimp only
          change b.multiplicity + Roots.totalMultiplicity (selectBlocks rest (fun i => pred i.succ) true) =
            b.multiplicity +
              (List.ofFn (fun i : Fin rest.length =>
                if pred i.succ then (rest[i.val]'i.isLt).multiplicity else 0)).foldr Nat.add 0
          rw [hTail]
      | false =>
          dsimp only
          change Roots.totalMultiplicity (selectBlocks rest (fun i => pred i.succ) true) =
            0 + (List.ofFn (fun i : Fin rest.length =>
                if pred i.succ then (rest[i.val]'i.isLt).multiplicity else 0)).foldr Nat.add 0
          rw [Nat.zero_add, hTail]

/-- Evaluating a single block polynomial at `0` gives `(-block.point) ^ block.multiplicity`. -/
theorem block_eval_zero (b : Block K) : b.polynomial.eval 0 = (-b.point) ^ b.multiplicity := by
  have aux : ∀ m : Nat,
      ((List.replicate m (⟨[1, -b.point]⟩ : DensePolynomial K)).foldr
        (fun factor remaining => factor * remaining) (DensePolynomial.constant 1)).eval 0 =
        (-b.point) ^ m := by
    intro m
    induction m with
    | zero =>
        change (0 : K) * 0 + 1 = (-b.point) ^ 0
        rw [zero_mul, zero_add, pow_zero]
    | succ m ih =>
        change ((⟨[1, -b.point]⟩ : DensePolynomial K) * _).eval 0 = (-b.point) ^ (m + 1)
        rw [DensePolynomial.eval_mul, ih, pow_succ]
        change ((0 * 0 + 1) * 0 + -b.point) * (-b.point) ^ m = (-b.point) ^ m * -b.point
        ring0
  exact aux b.multiplicity

/-- Compute the explicit inverse of `(Roots.product (selectBlocks bs pred false)).eval 0`
from an explicit per-block root-inverse table. -/
@[expose] def outsideProductConstInv : (bs : List (Block K)) → (Fin bs.length → Bool) →
    (Fin bs.length → K) → K
  | [], _, _ => 1
  | b :: rest, pred, invs =>
      let tailInv := outsideProductConstInv rest (fun i => pred i.succ) (fun i => invs i.succ)
      if pred 0 = false then (-(invs 0)) ^ b.multiplicity * tailInv else tailInv

/-- The computed `outsideProductConstInv` is an exact unit inverse of `(product outside).eval 0`. -/
theorem outsideProductConstInv_unit (bs : List (Block K)) (pred : Fin bs.length → Bool)
    (invs : Fin bs.length → K) (hUnit : ∀ i : Fin bs.length, (bs[i.val]'i.isLt).point * invs i = 1) :
    (Roots.product (selectBlocks bs pred false)).eval 0 * outsideProductConstInv bs pred invs = 1 := by
  induction bs with
  | nil =>
      change ((0 : K) * 0 + 1) * 1 = 1
      ring0
  | cons b rest ih =>
      unfold selectBlocks outsideProductConstInv
      have hTail := ih (fun i => pred i.succ) (fun i => invs i.succ) (fun i => hUnit i.succ)
      cases h0 : pred 0 with
      | true => exact hTail
      | false =>
          change (b.polynomial * Roots.product (selectBlocks rest (fun i => pred i.succ) false)).eval 0 *
            ((-(invs 0)) ^ b.multiplicity *
              outsideProductConstInv rest (fun i => pred i.succ) (fun i => invs i.succ)) = 1
          rw [DensePolynomial.eval_mul, block_eval_zero]
          have hPair : (-b.point) ^ b.multiplicity * (-(invs 0)) ^ b.multiplicity = 1 := by
            have hPow : ∀ m : Nat, (-b.point) ^ m * (-(invs 0)) ^ m = 1 := by
              intro m
              induction m with
              | zero => rw [pow_zero, pow_zero, one_mul]
              | succ m ihm =>
                  rw [pow_succ, pow_succ]
                  have hBase : (-b.point) * (-(invs 0)) = 1 := by
                    have hu := hUnit 0
                    calc
                      (-b.point) * (-(invs 0)) = b.point * invs 0 := by ring0
                      _ = 1 := hu
                  calc
                    (-b.point) ^ m * -b.point * ((-(invs 0)) ^ m * -(invs 0)) =
                        ((-b.point) ^ m * (-(invs 0)) ^ m) * ((-b.point) * (-(invs 0))) := by ring0
                    _ = 1 * 1 := by rw [ihm, hBase]
                    _ = 1 := one_mul 1
            exact hPow b.multiplicity
          calc
            (-b.point) ^ b.multiplicity * (Roots.product (selectBlocks rest (fun i => pred i.succ) false)).eval 0 *
                ((-(invs 0)) ^ b.multiplicity *
                  outsideProductConstInv rest (fun i => pred i.succ) (fun i => invs i.succ)) =
              ((-b.point) ^ b.multiplicity * (-(invs 0)) ^ b.multiplicity) *
                ((Roots.product (selectBlocks rest (fun i => pred i.succ) false)).eval 0 *
                  outsideProductConstInv rest (fun i => pred i.succ) (fun i => invs i.succ)) := by ring0
            _ = 1 * 1 := by rw [hPair, hTail]
            _ = 1 := one_mul 1

end RingHelpers

/-! ## Integer powers on `Canonical` and inside-ceiling computation -/

/-- Exact signed integer power `z ^ w` for a nonzero Gaussian rational `z`. -/
@[expose] def zPow (w : Int) (z : Canonical) : Canonical :=
  match w with
  | .ofNat n => z ^ n
  | .negSucc n => (z⁻¹) ^ (n + 1)

/-- Signed power law `zPow (a - b) z * z ^ b = z ^ a` for `z ≠ 0`. -/
theorem zPow_sub_mul_pow (a b : Nat) {z : Canonical} (hz : z ≠ 0) :
    zPow ((a : Int) - (b : Int)) z * z ^ b = z ^ a := by
  have hInv : z⁻¹ * z = 1 := (Gaussian.Basic.mul_comm _ _).trans (Canonical.mul_inv_cancel z hz)
  have hInvPow : ∀ k : Nat, (z⁻¹) ^ k * z ^ k = 1 := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul]
    | succ k ih =>
        rw [pow_succ, pow_succ]
        calc
          (z⁻¹) ^ k * z⁻¹ * (z ^ k * z) = ((z⁻¹) ^ k * z ^ k) * (z⁻¹ * z) := by ring1
          _ = 1 * 1 := by rw [ih, hInv]
          _ = 1 := one_mul 1
  by_cases hLe : b ≤ a
  · have hEq : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega0
    rw [hEq]
    change z ^ (a - b) * z ^ b = z ^ a
    rw [← pow_add, Nat.sub_add_cancel hLe]
  · have hLt : a < b := Nat.lt_of_not_ge hLe
    obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega0⟩
    have hEqNeg : (a : Int) - (b : Int) = -((k + 1 : Nat) : Int) := by omega0
    have hEq : (a : Int) - (b : Int) = Int.negSucc k := hEqNeg.trans (Int.negSucc_eq k).symm
    have hb : b = (k + 1) + a := by omega0
    have hPowAdd : z ^ (k + 1 + a) = z ^ (k + 1) * z ^ a := pow_add z (k + 1) a
    rw [hEq, zPow, hb, hPowAdd]
    calc
      (z⁻¹) ^ (k + 1) * (z ^ (k + 1) * z ^ a) = ((z⁻¹) ^ (k + 1) * z ^ (k + 1)) * z ^ a := by ring1
      _ = 1 * z ^ a := by rw [hInvPow (k + 1)]
      _ = z ^ a := one_mul _

/-- Signed power law `zPow (m - p) z * (z⁻¹) ^ m * z ^ p = 1` for `z ≠ 0`. -/
theorem zPow_winding_balance (m p : Nat) {z : Canonical} (hz : z ≠ 0) :
    zPow ((m : Int) - (p : Int)) z * (z⁻¹) ^ m * z ^ p = 1 := by
  have hInv : z⁻¹ * z = 1 := (Gaussian.Basic.mul_comm _ _).trans (Canonical.mul_inv_cancel z hz)
  have hInvPow : ∀ k : Nat, (z⁻¹) ^ k * z ^ k = 1 := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul]
    | succ k ih =>
        rw [pow_succ, pow_succ]
        calc
          (z⁻¹) ^ k * z⁻¹ * (z ^ k * z) = ((z⁻¹) ^ k * z ^ k) * (z⁻¹ * z) := by ring1
          _ = 1 * 1 := by rw [ih, hInv]
          _ = 1 := one_mul 1
  calc
    zPow ((m : Int) - (p : Int)) z * (z⁻¹) ^ m * z ^ p =
        (zPow ((m : Int) - (p : Int)) z * z ^ p) * (z⁻¹) ^ m := by ring1
    _ = z ^ m * (z⁻¹) ^ m := by rw [zPow_sub_mul_pow m p hz]
    _ = (z⁻¹) ^ m * z ^ m := mul_comm _ _
    _ = 1 := hInvPow m

/-- Maximum of a finite list of rationals bounded by `0` below. -/
@[expose] def maxRatList : List Rational → Rational
  | [] => 0
  | x :: rest => max x (maxRatList rest)

/-- `maxRatList` is always nonnegative. -/
theorem maxRatList_nonneg (xs : List Rational) : 0 ≤ maxRatList xs := by
  induction xs with
  | nil => exact Basic.le_refl 0
  | cons x rest ih => exact ih.trans (Basic.le_max_right x _)

/-- If every entry of `xs` is strictly less than `1`, then `maxRatList xs < 1`. -/
theorem maxRatList_lt_one (xs : List Rational) (hLt : ∀ x ∈ xs, x < 1) : maxRatList xs < 1 := by
  induction xs with
  | nil => exact (by decide : (0 : Rational) < 1)
  | cons x rest ih =>
      exact Basic.max_lt (hLt x (List.mem_cons_self ..))
        (ih (fun y hy => hLt y (List.mem_cons_of_mem x hy)))

/-- Every member of `xs` is at most `maxRatList xs`. -/
theorem le_maxRatList {xs : List Rational} {x : Rational} (hMem : x ∈ xs) : x ≤ maxRatList xs := by
  induction xs with
  | nil => cases hMem
  | cons y rest ih =>
      cases hMem with
      | head => exact Basic.le_max_left x _
      | tail _ h => exact (ih h).trans (Basic.le_max_right y _)

/-! ## Shared scalar extension and radial-bound sub-records -/

set_option genInjectivity false in
/-- Nontriviality and injective ring-homomorphism laws for a `ScalarExtension`. -/
structure ScalarExtensionLaws (Scalar : Type) [CommRing Scalar] (embed : Canonical → Scalar) : Prop where
  /-- Nontriviality `1 ≠ 0` in `Scalar`. -/
  one_ne_zero : (1 : Scalar) ≠ 0
  /-- Embedding preserves `0`. -/
  embed_zero : embed 0 = 0
  /-- Embedding preserves `1`. -/
  embed_one : embed 1 = 1
  /-- Embedding preserves `+`. -/
  embed_add : ∀ a b, embed (a + b) = embed a + embed b
  /-- Embedding preserves `*`. -/
  embed_mul : ∀ a b, embed (a * b) = embed a * embed b
  /-- Embedding preserves `-`. -/
  embed_neg : ∀ a, embed (-a) = -embed a
  /-- Embedding is injective. -/
  embed_injective : Function.Injective embed

set_option genInjectivity false in
/-- Retained finite commutative splitting algebra together with its injective ring
embedding from `Canonical`. -/
structure ScalarExtension where
  /-- The retained finite commutative coefficient ring (`Canonical` or tower splitting algebra). -/
  Scalar : Type
  /-- Commutative ring structure on `Scalar`. -/
  commRing : CommRing Scalar
  /-- Decidable equality on `Scalar`. -/
  decEq : DecidableEq Scalar
  /-- Injective ring embedding `Canonical → Scalar`. -/
  embed : Canonical → Scalar
  /-- Nontriviality and injective ring-homomorphism laws for `embed`. -/
  laws : @ScalarExtensionLaws Scalar commRing embed

attribute [instance] ScalarExtension.commRing ScalarExtension.decEq

namespace ScalarExtension

/-- Nontriviality `1 ≠ 0` in `ext.Scalar`. -/
theorem one_ne_zero (ext : ScalarExtension) : (1 : ext.Scalar) ≠ 0 :=
  ext.laws.one_ne_zero

/-- Embedding preserves `0`. -/
theorem embed_zero (ext : ScalarExtension) : ext.embed 0 = 0 :=
  ext.laws.embed_zero

/-- Embedding preserves `1`. -/
theorem embed_one (ext : ScalarExtension) : ext.embed 1 = 1 :=
  ext.laws.embed_one

/-- Embedding preserves `+`. -/
theorem embed_add (ext : ScalarExtension) (a b : Canonical) :
    ext.embed (a + b) = ext.embed a + ext.embed b :=
  ext.laws.embed_add a b

/-- Embedding preserves `*`. -/
theorem embed_mul (ext : ScalarExtension) (a b : Canonical) :
    ext.embed (a * b) = ext.embed a * ext.embed b :=
  ext.laws.embed_mul a b

/-- Embedding preserves `-`. -/
theorem embed_neg (ext : ScalarExtension) (a : Canonical) : ext.embed (-a) = -ext.embed a :=
  ext.laws.embed_neg a

/-- Embedding is injective. -/
theorem embed_injective (ext : ScalarExtension) : Function.Injective ext.embed :=
  ext.laws.embed_injective

/-- Trivial identity scalar extension on `Canonical`. -/
abbrev id : ScalarExtension where
  Scalar := Canonical
  commRing := inferInstance
  decEq := inferInstance
  embed := fun x => x
  laws :=
    { one_ne_zero := by decide
      embed_zero := rfl
      embed_one := rfl
      embed_add := fun _ _ => rfl
      embed_mul := fun _ _ => rfl
      embed_neg := fun _ => rfl
      embed_injective := fun _ _ h => h }

/-- Embedding preserves natural powers. -/
theorem embed_pow (ext : ScalarExtension) (a : Canonical) (k : Nat) :
    ext.embed (a ^ k) = ext.embed a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ext.embed_one]
  | succ k ih => rw [pow_succ, pow_succ, ext.embed_mul, ih]

end ScalarExtension

set_option genInjectivity false in
/-- Certified radial quadrance ceiling `< 1` for inside roots and floor `> 1` for outside roots. -/
structure RadialBounds where
  /-- Certified radial quadrance ceiling `< 1` for all inside roots. -/
  insideCeiling : Rational
  /-- `0 ≤ insideCeiling`. -/
  insideCeiling_nonneg : 0 ≤ insideCeiling
  /-- `insideCeiling < 1`. -/
  insideCeiling_lt_one : insideCeiling < 1
  /-- Certified radial quadrance floor `> 1` for all outside roots. -/
  outsideFloor : Rational
  /-- `1 < outsideFloor`. -/
  outsideFloor_gt_one : 1 < outsideFloor

/-! ## Direct factorization of a nonzero-constant polynomial recurrence -/

set_option genInjectivity false in
/-- Monic inside core polynomial factor `P_-(z) = ∏_{inside} (z - λ_i)^{m_i}` with its degree and ordered blocks. -/
structure CoreInsideFactor (extension : ScalarExtension) where
  /-- Number of inside roots counted with multiplicity. -/
  degree : Nat
  /-- Ordered algebraic inside root blocks. -/
  blocks : List (Block extension.Scalar)
  /-- Monic inside factor `P_-(z) = ∏_{inside} (z - λ_i)^{m_i}`. -/
  poly : DensePolynomial extension.Scalar
  /-- `poly` is the exact product of `blocks`. -/
  poly_eq : poly = Roots.product blocks
  /-- `poly` is monic of exact degree `degree`. -/
  poly_monic : IsMonic poly degree

set_option genInjectivity false in
/-- Outside Wiener–Hopf polynomial factor `P_+(z) = c * ∏_{outside} (z - μ_j)^{n_j}`
together with its ordered outside root blocks and explicit unit inverse of `P_+(0)`. -/
structure OutsideFactor (extension : ScalarExtension) (leadingCoeff : Canonical) where
  /-- Ordered algebraic outside root blocks (from `normalized.core`). -/
  blocks : List (Block extension.Scalar)
  /-- Outside polynomial factor `f_+(z) = P_+(z) = c * ∏_{outside} (z - μ_j)^{n_j}`. -/
  poly : DensePolynomial extension.Scalar
  /-- `poly` is the scaled product of `blocks`. -/
  poly_eq : poly = DensePolynomial.scale (extension.embed leadingCoeff) (Roots.product blocks)
  /-- Explicit computed inverse of `poly.eval 0` in `extension.Scalar`. -/
  constInv : extension.Scalar
  /-- Exact unit identity `poly.eval 0 * constInv = 1`. -/
  const_unit : poly.eval 0 * constInv = 1

set_option genInjectivity false in
/-- Finite Wiener–Hopf polynomial splitting `P(z) = P_-(z) P_+(z)` for a boundary-clear
normalized polynomial `P` with `P(0) ≠ 0`, constructed directly over its retained
`RootRecurrence` splitting algebra. -/
structure CoreFactorization (poly : CoefficientPolynomial) (poleRows : Nat) where
  /-- The retained finite splitting algebra and injective embedding from `Canonical`. -/
  extension : ScalarExtension
  /-- Monic inside core factor `P_-(z)` with its degree and ordered inside root blocks. -/
  inside : CoreInsideFactor extension
  /-- Outside factor `P_+(z)` with ordered outside root blocks and explicit unit inverse at `0`. -/
  outside : OutsideFactor extension poly.leadingCoeff
  /-- Certified radial quadrance ceiling `< 1` and floor `> 1`. -/
  radial : RadialBounds
  /-- Exact normalized polynomial factorization identity `map embed poly = P_- * P_+`. -/
  poly_factor_eq : (Dense.Map.map extension.embed poly).normalize = inside.poly * outside.poly

namespace CoreFactorization

/-- Number of inside roots counted with multiplicity. -/
abbrev insideDegree {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) : Nat :=
  cf.inside.degree

/-- Ordered algebraic inside root blocks. -/
abbrev insideBlocks {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) :
    List (Block cf.extension.Scalar) :=
  cf.inside.blocks

/-- Ordered algebraic outside root blocks. -/
abbrev outsideBlocks {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) :
    List (Block cf.extension.Scalar) :=
  cf.outside.blocks

/-- Monic inside factor `P_-(z) = ∏_{inside} (z - λ_i)^{m_i}`. -/
abbrev insidePoly {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) :
    DensePolynomial cf.extension.Scalar :=
  cf.inside.poly

/-- `insidePoly` is the exact product of `insideBlocks`. -/
theorem insidePoly_eq {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) :
    cf.insidePoly = Roots.product cf.insideBlocks :=
  cf.inside.poly_eq

/-- `insidePoly` is monic of exact degree `insideDegree`. -/
theorem insidePoly_monic {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) :
    IsMonic cf.insidePoly cf.insideDegree :=
  cf.inside.poly_monic

/-- Outside factor `P_+(z) = c * ∏_{outside} (z - μ_j)^{n_j}`. -/
abbrev outsidePoly {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) :
    DensePolynomial cf.extension.Scalar :=
  cf.outside.poly

/-- `outsidePoly` is the scaled product of `outsideBlocks`. -/
theorem outsidePoly_eq {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) :
    cf.outsidePoly = DensePolynomial.scale (cf.extension.embed poly.leadingCoeff) (Roots.product cf.outsideBlocks) :=
  cf.outside.poly_eq

/-- Explicit computed inverse of `outsidePoly.eval 0` in `extension.Scalar`. -/
abbrev outsideConstInv {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) :
    cf.extension.Scalar :=
  cf.outside.constInv

/-- `outsidePoly.eval 0 * outsideConstInv = 1`. -/
theorem outsideConst_unit {poly : CoefficientPolynomial} {poleRows : Nat} (cf : CoreFactorization poly poleRows) :
    cf.outsidePoly.eval 0 * cf.outsideConstInv = 1 :=
  cf.outside.const_unit

/-- Branch-indexed builder of `CoreFactorization` directly on `SideResult` and `RootRecurrence.Side`. -/
@[expose] def ofSide {poly opposite : CoefficientPolynomial} {clearance : Certificate poly}
    {rows : Nat} (hPolyNorm : poly.normalize = poly) (hConstNe : poly.eval 0 ≠ 0) :
    (side : Purelib.RootIsolation.Multiplicity.Side.Basic.SideResult poly opposite) →
    (locations : SideLocations clearance side) →
    (argument : SideArgument side locations) →
    RootRecurrence.Side rows side locations argument →
    CoreFactorization poly rows
  | .constant nonzero degreeZero _, _, _, _ =>
      let leadInv : Canonical := poly.leadingCoeff⁻¹
      have hLeadUnit : poly.leadingCoeff * leadInv = 1 :=
        Canonical.mul_inv_cancel _ (DensePolynomial.leadingCoeff_ne_zero nonzero)
      have hPolyConst : poly = DensePolynomial.constant poly.leadingCoeff :=
        hPolyNorm.symm.trans
          (DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nonzero degreeZero)
      have hMapId : Dense.Map.map (fun x : Canonical => x) poly = poly := by
        apply DensePolynomial.ext
        change poly.coeffs.map (fun x : Canonical => x) = poly.coeffs
        induction poly.coeffs with
        | nil => rfl
        | cons a rest ih => exact congrArg (List.cons a) ih
      let outP := DensePolynomial.scale poly.leadingCoeff (DensePolynomial.constant (1 : Canonical))
      have hOutEq : outP = poly := by
        change DensePolynomial.scale poly.leadingCoeff (DensePolynomial.constant (1 : Canonical)) = poly
        rw [DensePolynomial.scale_constant_one, ← hPolyConst, hPolyNorm]
      have hOutEval0 : outP.eval 0 = poly.leadingCoeff := by
        rw [hOutEq]
        exact (congrArg (fun p : CoefficientPolynomial => p.eval 0) hPolyConst).trans
          (DensePolynomial.eval_constant poly.leadingCoeff 0)
      { extension := ScalarExtension.id
        inside :=
          { degree := 0
            blocks := []
            poly := DensePolynomial.constant 1
            poly_eq := rfl
            poly_monic := isMonic_constant_one }
        outside :=
          { blocks := []
            poly := outP
            poly_eq := rfl
            constInv := leadInv
            const_unit := by rw [hOutEval0]; exact hLeadUnit }
        radial :=
          { insideCeiling := 0
            insideCeiling_nonneg := Basic.le_refl 0
            insideCeiling_lt_one := by decide
            outsideFloor := 2
            outsideFloor_gt_one := by decide }
        poly_factor_eq := by
          dsimp only
          rw [hMapId, densePoly_constant_one_mul, hOutEq] }
  | .positive input family, locations, argument, rec =>
      let stages := rec.prepared.separation.prepared.stages
      let K := rec.prepared.separation.Scalar
      let emb : Canonical → K := Images.coefficientMap stages
      have hEmb0 : emb 0 = 0 := Images.coefficientMap_zero stages rfl
      have hEmb1 : emb 1 = 1 := Images.coefficientMap_one stages rfl
      have hEmbAdd : ∀ a b, emb (a + b) = emb a + emb b := Images.coefficientMap_add stages (fun _ _ => rfl)
      have hEmbMul : ∀ a b, emb (a * b) = emb a * emb b := Images.coefficientMap_mul stages (fun _ _ => rfl)
      have hEmbInj : Function.Injective emb := Images.coefficientMap_injective stages (fun _ _ eq => eq)
      have hEmbNeg : ∀ a, emb (-a) = -emb a := by
        intro a
        have hSum : emb a + emb (-a) = 0 := by rw [← hEmbAdd, add_neg_cancel, hEmb0]
        calc
          emb (-a) = 0 + emb (-a) := (zero_add _).symm
          _ = (-emb a + emb a) + emb (-a) := by rw [neg_add_cancel]
          _ = -emb a + (emb a + emb (-a)) := add_assoc _ _ _
          _ = -emb a + 0 := by rw [hSum]
          _ = -emb a := add_zero _
      have hOneNe : (1 : K) ≠ 0 := by
        intro h
        have hEq : emb 1 = emb 0 := by rw [hEmb1, hEmb0]; exact h
        exact (by decide : (1 : Canonical) ≠ 0) (hEmbInj hEq)
      let bank := rec.prepared.bank
      let labels : Fin bank.blocks.length → Bool := rec.owners.selection.labels
      let inBlocks := selectBlocks bank.blocks labels true
      let outBlocks := selectBlocks bank.blocks labels false
      let inPoly := Roots.product inBlocks
      let outPoly := DensePolynomial.scale (emb poly.leadingCoeff) (Roots.product outBlocks)
      have hInDeg : Roots.totalMultiplicity inBlocks = locations.insideCount := by
        rw [totalMultiplicity_selectBlocks_true]
        exact rec.owners.selection.count_eq.symm.trans rec.owners.count_eq
      have hMapped0 : rec.prepared.mapped.eval 0 = emb (poly.eval 0) :=
        Purelib.RootIsolation.Multiplicity.Circle.Roots.Boundary.mapped_constant rec.prepared
      have hMappedNorm : rec.prepared.mapped.normalize = rec.prepared.mapped :=
        Purelib.RootIsolation.Multiplicity.Circle.Roots.Boundary.mapped_normalized rec.prepared
      have hConstUnit : rec.prepared.mapped.normalize.eval 0 * emb (poly.eval 0)⁻¹ = 1 := by
        rw [hMappedNorm, hMapped0, ← hEmbMul, Canonical.mul_inv_cancel _ hConstNe, hEmb1]
      let units := Bank.Units.prepare bank (emb (poly.eval 0)⁻¹) hConstUnit
      have hPolyNz : poly.isZero = false := by
        cases hZ : poly.isZero with
        | false => rfl
        | true =>
            have hNorm0 := DensePolynomial.normalize_eq_zero_of_isZero hZ
            have hEval0 : poly.eval 0 = 0 := by
              rw [← DensePolynomial.eval_normalize, hNorm0]; rfl
            exact False.elim (hConstNe hEval0)
      have hLeadNe : poly.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hPolyNz
      let leadInv : K := emb poly.leadingCoeff⁻¹
      have hLeadUnit : emb poly.leadingCoeff * leadInv = 1 := by
        rw [← hEmbMul, Canonical.mul_inv_cancel _ hLeadNe, hEmb1]
      let outProdInv := outsideProductConstInv bank.blocks labels (fun i => units.inverseAt i)
      have hOutProdUnit : (Roots.product outBlocks).eval 0 * outProdInv = 1 :=
        outsideProductConstInv_unit bank.blocks labels (fun i => units.inverseAt i) (fun i => units.unitAt i)
      let outConstInv : K := leadInv * outProdInv
      have hOutConstUnit : outPoly.eval 0 * outConstInv = 1 := by
        change (DensePolynomial.scale (emb poly.leadingCoeff) (Roots.product outBlocks)).eval 0 *
          (leadInv * outProdInv) = 1
        rw [DensePolynomial.eval_scale]
        calc
          (emb poly.leadingCoeff * (Roots.product outBlocks).eval 0) * (leadInv * outProdInv) =
              (emb poly.leadingCoeff * leadInv) * ((Roots.product outBlocks).eval 0 * outProdInv) := by ring0
          _ = 1 * 1 := by rw [hLeadUnit, hOutProdUnit]
          _ = 1 := one_mul 1
      let ceilVec := rec.bounds.ceilings rec.owners
      let insideCeilList := List.ofFn (fun i : Fin bank.blocks.length =>
        if rec.owners.selection.labels i then ceilVec i else 0)
      let inCeil := maxRatList insideCeilList
      have hInCeilLt : inCeil < 1 := by
        apply maxRatList_lt_one
        intro x hx
        rcases Purelib.Data.List.OfFn.Basic.mem_ofFn.mp hx with ⟨idx, hEq⟩
        rw [← hEq]
        cases hLbl : rec.owners.selection.labels idx with
        | false => exact (by decide : (0 : Rational) < 1)
        | true => exact rec.bounds.ceilings_inside rec.owners idx hLbl
      let outBounds := Outside.prepare rec.bounds rec.owners
      have hLeadMapped : rec.prepared.mapped.leadingCoeff = emb poly.leadingCoeff := by
        rw [rec.prepared.mapped_eq]
        exact Dense.Map.map_leadingCoeff emb hEmb0 hEmbInj poly
      have hFactorEq : (Dense.Map.map emb poly).normalize = inPoly * outPoly := by
        rw [← rec.prepared.mapped_eq, bank.factorization, bank.product_eq, hLeadMapped]
        rw [product_partition hOneNe bank.blocks labels]
        exact (DensePolynomial.mul_scale inPoly (Roots.product outBlocks) (emb poly.leadingCoeff)).symm
      { extension :=
          { Scalar := K
            commRing := inferInstance
            decEq := inferInstance
            embed := emb
            laws := by
              exact
                { one_ne_zero := hOneNe
                  embed_zero := hEmb0
                  embed_one := hEmb1
                  embed_add := hEmbAdd
                  embed_mul := hEmbMul
                  embed_neg := hEmbNeg
                  embed_injective := hEmbInj } }
        inside :=
          { degree := locations.insideCount
            blocks := inBlocks
            poly := inPoly
            poly_eq := rfl
            poly_monic := hInDeg ▸ isMonic_product hOneNe inBlocks }
        outside :=
          { blocks := outBlocks
            poly := outPoly
            poly_eq := rfl
            constInv := outConstInv
            const_unit := hOutConstUnit }
        radial :=
          { insideCeiling := inCeil
            insideCeiling_nonneg := maxRatList_nonneg insideCeilList
            insideCeiling_lt_one := hInCeilLt
            outsideFloor := outBounds.commonFloor
            outsideFloor_gt_one := outBounds.commonFloorAboveOne }
        poly_factor_eq := hFactorEq }

/-- The inside degree of `ofSide` equals `SideLocations.insideCount`. -/
theorem ofSide_insideDegree {poly opposite : CoefficientPolynomial} {clearance : Certificate poly}
    {rows : Nat} (hPolyNorm : poly.normalize = poly) (hConstNe : poly.eval 0 ≠ 0)
    (side : Purelib.RootIsolation.Multiplicity.Side.Basic.SideResult poly opposite)
    (locations : SideLocations clearance side) (argument : SideArgument side locations)
    (rec : RootRecurrence.Side rows side locations argument) :
    (ofSide hPolyNorm hConstNe side locations argument rec).insideDegree =
      SideLocations.insideCount side locations := by
  cases side <;> rfl

/-- Build `CoreFactorization` directly from a retained `RootRecurrence` whose source has `poly.eval 0 ≠ 0`. -/
@[expose] def ofRecurrence {poly : CoefficientPolynomial} {clearance : Certificate poly}
    {inventory : Inventory clearance} {argument : inventory.Argument} {rows : Nat}
    (rec : RootRecurrence inventory argument rows) (hConstNe : poly.eval 0 ≠ 0) :
    CoreFactorization poly rows :=
  ofSide inventory.normalized hConstNe inventory.side inventory.locations argument rec

/-- The inside degree of `ofRecurrence` equals the independent inventory `insideCount`. -/
theorem ofRecurrence_insideDegree {poly : CoefficientPolynomial} {clearance : Certificate poly}
    {inventory : Inventory clearance} {argument : inventory.Argument} {rows : Nat}
    (rec : RootRecurrence inventory argument rows) (hConstNe : poly.eval 0 ≠ 0) :
    (ofRecurrence rec hConstNe).insideDegree = inventory.insideCount :=
  ofSide_insideDegree inventory.normalized hConstNe inventory.side inventory.locations argument rec

end CoreFactorization

/-! ## Complete finite Wiener–Hopf factorization for any boundary-clear scalar Laurent symbol -/

set_option genInjectivity false in
/-- Monic inside Wiener–Hopf polynomial factor `P_-(z) = z^{zeroMultiplicity} * P_{-,core}(z)`
together with its zero-root compensation and ordered nonzero-root inside blocks. -/
structure InsideFactor (extension : ScalarExtension) (zeroMultiplicity : Nat) where
  /-- Total inside multiplicity `m = insideCount` (including `zeroMultiplicity` zero roots). -/
  degree : Nat
  /-- Nonzero-root core inside multiplicity `m_core` (with `degree = zeroMultiplicity + m_core`). -/
  coreDegree : Nat
  /-- Exact zero-root compensation `degree = zeroMultiplicity + coreDegree`. -/
  zero_compensation_deg : degree = zeroMultiplicity + coreDegree
  /-- Ordered algebraic nonzero inside root blocks (from `normalized.core`). -/
  coreBlocks : List (Block extension.Scalar)
  /-- Monic nonzero-root core inside factor `P_{-,core}(z)`. -/
  corePoly : DensePolynomial extension.Scalar
  /-- `corePoly` is the exact product of `coreBlocks`. -/
  corePoly_eq : corePoly = Roots.product coreBlocks
  /-- `corePoly` is monic of degree `coreDegree`. -/
  corePoly_monic : IsMonic corePoly coreDegree
  /-- Full monic inside factor `P_-(z) = z^{zeroMultiplicity} * P_{-,core}(z)`. -/
  poly : DensePolynomial extension.Scalar
  /-- Zero-root shift relation `poly = shift zeroMultiplicity corePoly`. -/
  poly_shift : poly = DensePolynomial.shift zeroMultiplicity corePoly
  /-- `poly` is monic of exact degree `degree`. -/
  poly_monic : IsMonic poly degree

set_option genInjectivity false in
/-- Explicit finite Wiener–Hopf factorization `f(z) = z^w f_-(z) f_+(z)` of a boundary-clear
scalar Laurent symbol, retaining algebraic root blocks, zero-root compensation, an explicit
unit inverse of `f_+(0)`, and certified radial tail bounds. -/
structure Factorization {source : LaurentPolynomial} {normalized : Normalized source}
    {paths : Boundary.Substitutions normalized.polynomial} {clearance : Boundary.Clearance paths}
    (comparison : Toeplitz.Comparison normalized paths clearance) where
  /-- The retained finite splitting algebra and injective embedding from `Canonical`. -/
  extension : ScalarExtension
  /-- Winding integer `w = insideCount - poleOrder = -index`. -/
  winding : Int
  /-- `winding` equals the independent circle winding. -/
  winding_eq : winding = comparison.circle.reading.winding
  /-- Monic inside factor `P_-(z)` with zero-root compensation and nonzero-root blocks. -/
  inside : InsideFactor extension normalized.zeroMultiplicity
  /-- `inside.degree` equals the independent inventory `insideCount`. -/
  insideDegree_eq : inside.degree = comparison.circle.polynomial.inventory.insideCount
  /-- Outside factor `P_+(z)` with ordered outside root blocks and explicit unit inverse at `0`. -/
  outside : OutsideFactor extension normalized.core.leadingCoeff
  /-- Certified radial quadrance ceiling `< 1` and floor `> 1`. -/
  radial : RadialBounds
  /-- Exact normalized polynomial factorization `map embed normalized.polynomial = P_- * P_+`. -/
  poly_factor_eq : (Dense.Map.map extension.embed normalized.polynomial).normalize = inside.poly * outside.poly

namespace Factorization

variable {source : LaurentPolynomial} {normalized : Normalized source}
variable {paths : Boundary.Substitutions normalized.polynomial} {clearance : Boundary.Clearance paths}
variable {comparison : Toeplitz.Comparison normalized paths clearance}

/-- The Wiener–Hopf winding equals the negative of the Toeplitz recurrence boundary index. -/
theorem winding_eq_neg_index (wh : Factorization comparison) :
    wh.winding = -comparison.index := by
  rw [wh.winding_eq, comparison.index_eq_neg_winding]
  ring1

/-- The Wiener–Hopf minus factor `f_-(z) = z^{-m} P_-(z)` evaluated at a nonzero point `z : Canonical`,
a polynomial in `z⁻¹` with constant term `1` and all roots strictly inside `S¹`. -/
@[expose] def evalMinus (wh : Factorization comparison) (z : Canonical) : wh.extension.Scalar :=
  wh.extension.embed (z⁻¹ ^ wh.inside.degree) * wh.inside.poly.eval (wh.extension.embed z)

/-- The Wiener–Hopf plus factor `f_+(z) = P_+(z)` evaluated at `z : Canonical`,
a polynomial in `z` with all roots strictly outside `S¹`. -/
@[expose] def evalPlus (wh : Factorization comparison) (z : Canonical) : wh.extension.Scalar :=
  wh.outside.poly.eval (wh.extension.embed z)

/-- Pointwise polynomial factorization identity `P(z) = P_-(z) * P_+(z)` for all `z : wh.extension.Scalar`. -/
theorem poly_factor_eval (wh : Factorization comparison) (z : wh.extension.Scalar) :
    (Dense.Map.map wh.extension.embed normalized.polynomial).eval z =
      wh.inside.poly.eval z * wh.outside.poly.eval z := by
  have hNorm := congrArg (fun p : DensePolynomial wh.extension.Scalar => p.eval z) wh.poly_factor_eq
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_mul] at hNorm
  exact hNorm

/-- Forward-shift operator factorization `P(S) u = P_+(S) (P_-(S) u)` on every sequence `u`. -/
theorem applyPoly_factor (wh : Factorization comparison) (u : Nat → wh.extension.Scalar) (start : Nat) :
    applyPoly (Dense.Map.map wh.extension.embed normalized.polynomial) u start =
      applyPoly wh.outside.poly (applyPoly wh.inside.poly u) start := by
  rw [← applyPoly_normalize, wh.poly_factor_eq, densePoly_mul_comm, applyPoly_mul]

/-- Zero-root cancellation in `evalMinus`: `evalMinus z = z^{-m_core} * corePoly(z)` for `z ≠ 0`. -/
theorem evalMinus_zero_compensated (wh : Factorization comparison) {z : Canonical} (hz : z ≠ 0) :
    wh.evalMinus z =
      wh.extension.embed (z⁻¹ ^ wh.inside.coreDegree) * wh.inside.corePoly.eval (wh.extension.embed z) := by
  have hInv : z⁻¹ * z = 1 := (Gaussian.Basic.mul_comm _ _).trans (Canonical.mul_inv_cancel z hz)
  have hInvPow : ∀ k : Nat, (z⁻¹) ^ k * z ^ k = 1 := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul]
    | succ k ih =>
        rw [pow_succ, pow_succ]
        calc
          (z⁻¹) ^ k * z⁻¹ * (z ^ k * z) = ((z⁻¹) ^ k * z ^ k) * (z⁻¹ * z) := by ring1
          _ = 1 * 1 := by rw [ih, hInv]
          _ = 1 := one_mul 1
  unfold evalMinus
  rw [wh.inside.poly_shift, DensePolynomial.eval_shift, wh.inside.zero_compensation_deg, pow_add,
    wh.extension.embed_mul, ← wh.extension.embed_pow]
  calc
    wh.extension.embed (z⁻¹ ^ normalized.zeroMultiplicity) * wh.extension.embed (z⁻¹ ^ wh.inside.coreDegree) *
        (wh.inside.corePoly.eval (wh.extension.embed z) * wh.extension.embed (z ^ normalized.zeroMultiplicity)) =
      (wh.extension.embed (z⁻¹ ^ normalized.zeroMultiplicity) * wh.extension.embed (z ^ normalized.zeroMultiplicity)) *
        (wh.extension.embed (z⁻¹ ^ wh.inside.coreDegree) * wh.inside.corePoly.eval (wh.extension.embed z)) := by ring0
    _ = wh.extension.embed (z⁻¹ ^ normalized.zeroMultiplicity * z ^ normalized.zeroMultiplicity) *
        (wh.extension.embed (z⁻¹ ^ wh.inside.coreDegree) * wh.inside.corePoly.eval (wh.extension.embed z)) := by
          rw [wh.extension.embed_mul]
    _ = wh.extension.embed 1 *
        (wh.extension.embed (z⁻¹ ^ wh.inside.coreDegree) * wh.inside.corePoly.eval (wh.extension.embed z)) := by
          rw [hInvPow normalized.zeroMultiplicity]
    _ = wh.extension.embed (z⁻¹ ^ wh.inside.coreDegree) * wh.inside.corePoly.eval (wh.extension.embed z) := by
          rw [wh.extension.embed_one, one_mul]

/-- **Exact finite Wiener–Hopf Laurent factorization identity:**
for every `z : Canonical` with `z ≠ 0`,
`embed (f(z)) = embed (z ^ w) * f_-(z) * f_+(z)`. -/
theorem laurent_factor_eval (wh : Factorization comparison) {z : Canonical} (hz : z ≠ 0) :
    wh.extension.embed (source.eval z) =
      wh.extension.embed (zPow wh.winding z) * wh.evalMinus z * wh.evalPlus z := by
  have hPolyVal : normalized.polynomial.eval z = z ^ normalized.poleOrder * source.eval z :=
    normalized.polynomial_eval z (source.definedAt_of_nonzero hz)
  have hMapVal : (Dense.Map.map wh.extension.embed normalized.polynomial).eval (wh.extension.embed z) =
      wh.extension.embed (normalized.polynomial.eval z) :=
    (Dense.Map.map_eval wh.extension.embed wh.extension.embed_zero wh.extension.embed_add
      wh.extension.embed_mul normalized.polynomial z).symm
  have hProd : wh.extension.embed (z ^ normalized.poleOrder) * wh.extension.embed (source.eval z) =
      wh.inside.poly.eval (wh.extension.embed z) * wh.outside.poly.eval (wh.extension.embed z) := by
    rw [← wh.extension.embed_mul, ← hPolyVal, ← hMapVal, wh.poly_factor_eval]
  have hW : wh.winding = (wh.inside.degree : Int) - (normalized.poleOrder : Int) := by
    rw [wh.winding_eq, comparison.circle.winding_eq, wh.insideDegree_eq]
  have hBal : zPow wh.winding z * z⁻¹ ^ wh.inside.degree * z ^ normalized.poleOrder = 1 := by
    rw [hW]
    exact zPow_winding_balance wh.inside.degree normalized.poleOrder hz
  have hInv : z⁻¹ * z = 1 := (Gaussian.Basic.mul_comm _ _).trans (Canonical.mul_inv_cancel z hz)
  have hInvP : (z⁻¹) ^ normalized.poleOrder * z ^ normalized.poleOrder = 1 := by
    have aux : ∀ k : Nat, (z⁻¹) ^ k * z ^ k = 1 := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, one_mul]
      | succ k ih =>
          rw [pow_succ, pow_succ]
          calc
            (z⁻¹) ^ k * z⁻¹ * (z ^ k * z) = ((z⁻¹) ^ k * z ^ k) * (z⁻¹ * z) := by ring1
            _ = 1 * 1 := by rw [ih, hInv]
            _ = 1 := one_mul 1
    exact aux normalized.poleOrder
  unfold evalMinus evalPlus
  have hStep : wh.extension.embed (z ^ normalized.poleOrder) *
      (wh.extension.embed (zPow wh.winding z) *
        (wh.extension.embed (z⁻¹ ^ wh.inside.degree) * wh.inside.poly.eval (wh.extension.embed z)) *
        wh.outside.poly.eval (wh.extension.embed z)) =
      wh.extension.embed (z ^ normalized.poleOrder) * wh.extension.embed (source.eval z) := by
    calc
      wh.extension.embed (z ^ normalized.poleOrder) *
          (wh.extension.embed (zPow wh.winding z) *
            (wh.extension.embed (z⁻¹ ^ wh.inside.degree) * wh.inside.poly.eval (wh.extension.embed z)) *
            wh.outside.poly.eval (wh.extension.embed z)) =
        (wh.extension.embed (zPow wh.winding z) * wh.extension.embed (z⁻¹ ^ wh.inside.degree) *
            wh.extension.embed (z ^ normalized.poleOrder)) *
          (wh.inside.poly.eval (wh.extension.embed z) * wh.outside.poly.eval (wh.extension.embed z)) := by ring0
      _ = wh.extension.embed (zPow wh.winding z * z⁻¹ ^ wh.inside.degree * z ^ normalized.poleOrder) *
          (wh.inside.poly.eval (wh.extension.embed z) * wh.outside.poly.eval (wh.extension.embed z)) := by
            rw [wh.extension.embed_mul, wh.extension.embed_mul]
      _ = wh.extension.embed 1 *
          (wh.inside.poly.eval (wh.extension.embed z) * wh.outside.poly.eval (wh.extension.embed z)) := by
            rw [hBal]
      _ = wh.inside.poly.eval (wh.extension.embed z) * wh.outside.poly.eval (wh.extension.embed z) := by
            rw [wh.extension.embed_one, one_mul]
      _ = wh.extension.embed (z ^ normalized.poleOrder) * wh.extension.embed (source.eval z) := hProd.symm
  have hCancel := congrArg (fun x => wh.extension.embed ((z⁻¹) ^ normalized.poleOrder) * x) hStep
  have hLeft : wh.extension.embed ((z⁻¹) ^ normalized.poleOrder) * (wh.extension.embed (z ^ normalized.poleOrder) *
      (wh.extension.embed (zPow wh.winding z) *
        (wh.extension.embed (z⁻¹ ^ wh.inside.degree) * wh.inside.poly.eval (wh.extension.embed z)) *
        wh.outside.poly.eval (wh.extension.embed z))) =
      wh.extension.embed (zPow wh.winding z) *
        (wh.extension.embed (z⁻¹ ^ wh.inside.degree) * wh.inside.poly.eval (wh.extension.embed z)) *
        wh.outside.poly.eval (wh.extension.embed z) := by
    rw [← mul_assoc, ← wh.extension.embed_mul, hInvP, wh.extension.embed_one, one_mul]
  have hRight : wh.extension.embed ((z⁻¹) ^ normalized.poleOrder) *
      (wh.extension.embed (z ^ normalized.poleOrder) * wh.extension.embed (source.eval z)) =
      wh.extension.embed (source.eval z) := by
    rw [← mul_assoc, ← wh.extension.embed_mul, hInvP, wh.extension.embed_one, one_mul]
  rw [hLeft, hRight] at hCancel
  exact hCancel.symm

end Factorization

/-- Transport a whole-circle `Certificate` from `normalized.polynomial` down to `normalized.core`. -/
@[expose] def coreCertificate {source : LaurentPolynomial} (normalized : Normalized source)
    (margin : Certificate normalized.polynomial) : Certificate normalized.core where
  bound := margin.bound
  positive := margin.positive
  lower := by
    intro z hUnit
    have hEval : normalized.polynomial.eval z = normalized.core.eval z * z ^ normalized.zeroMultiplicity := by
      have hSpec := normalized.polynomial_spec
      rw [← normalized.zeroMultiplicity_spec] at hSpec
      rw [hSpec, DensePolynomial.eval_shift]
    have hNorm : Gaussian.Norm.Basic.normSq (normalized.polynomial.eval z) =
        Gaussian.Norm.Basic.normSq (normalized.core.eval z) := by
      rw [hEval, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow,
        Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow,
        Rat.Fraction.Field.mul_one_direct]
    rw [← hNorm]
    exact margin.lower z hUnit

/-- Comparing `insideCount` across an equality `p = DensePolynomial.shift k core`. -/
theorem insideCount_of_shift_eq {core p : CoefficientPolynomial} {k : Nat}
    (hEq : p = DensePolynomial.shift k core)
    {corePaths : Boundary.Substitutions core} {coreClearance : Boundary.Clearance corePaths}
    (coreComp : CircleComparison corePaths coreClearance)
    {pPaths : Boundary.Substitutions p} {pClearance : Boundary.Clearance pPaths}
    (pComp : CircleComparison pPaths pClearance) :
    pComp.inventory.insideCount = coreComp.inventory.insideCount + k := by
  subst hEq
  exact coreComp.shift_insideCount k pComp

/-- **Construct the finite Wiener–Hopf factorization** `f(z) = z^w f_-(z) f_+(z)` from any
boundary-clear scalar `Toeplitz.Comparison`.

When `normalized.zeroMultiplicity = 0` (always true whenever `poleOrder > 0`), the retained
`comparison.recurrence` splitting algebra and radial bounds are reused directly with zero extra
root isolation. When `normalized.zeroMultiplicity > 0`, the nonzero-constant core is factored
and shifted by `z^{zeroMultiplicity}` to compensate all zero roots while preserving an explicit
unit inverse of `f_+(0)`. -/
@[expose] def factor {source : LaurentPolynomial} {normalized : Normalized source}
    {paths : Boundary.Substitutions normalized.polynomial} {clearance : Boundary.Clearance paths}
    (comparison : Toeplitz.Comparison normalized paths clearance) : Factorization comparison :=
  if hZero : normalized.zeroMultiplicity = 0 then
    have hPolyCore : normalized.polynomial = normalized.core := by
      have hSpec := normalized.polynomial_spec
      rw [← normalized.zeroMultiplicity_spec, hZero, DensePolynomial.shift_zero_exponent,
        normalized.core_normalized] at hSpec
      exact hSpec
    have hConstNe : normalized.polynomial.eval 0 ≠ 0 := by
      rw [hPolyCore]
      exact normalized.core_eval_zero_nonzero
    let cf := CoreFactorization.ofRecurrence comparison.recurrence hConstNe
    have hInDeg : cf.insideDegree = comparison.circle.polynomial.inventory.insideCount :=
      CoreFactorization.ofRecurrence_insideDegree comparison.recurrence hConstNe
    have hShiftSelf : DensePolynomial.shift normalized.zeroMultiplicity cf.insidePoly = cf.insidePoly := by
      rw [hZero, DensePolynomial.shift_zero_exponent, cf.insidePoly_monic.normalize_eq cf.extension.one_ne_zero]
    { extension := cf.extension
      winding := comparison.circle.reading.winding
      winding_eq := rfl
      inside :=
        { degree := cf.insideDegree
          coreDegree := cf.insideDegree
          zero_compensation_deg := by rw [hZero, Nat.zero_add]
          coreBlocks := cf.insideBlocks
          corePoly := cf.insidePoly
          corePoly_eq := cf.insidePoly_eq
          corePoly_monic := cf.insidePoly_monic
          poly := cf.insidePoly
          poly_shift := hShiftSelf.symm
          poly_monic := cf.insidePoly_monic }
      insideDegree_eq := hInDeg
      outside :=
        { blocks := cf.outsideBlocks
          poly := cf.outsidePoly
          poly_eq := by rw [← hPolyCore]; exact cf.outsidePoly_eq
          constInv := cf.outsideConstInv
          const_unit := cf.outsideConst_unit }
      radial := cf.radial
      poly_factor_eq := cf.poly_factor_eq }
  else
    let corePaths := Boundary.Substitutions.prepare normalized.core
    let coreMargin := coreCertificate normalized comparison.circle.polynomial.margin.toCertificate
    let coreClearance := coreMargin.onBoundary corePaths
    let coreComp := CircleComparison.prepare corePaths coreClearance normalized.core_normalized
    let coreRec := RootRecurrence.prepare coreComp.inventory coreComp.argument 0
      (fun h => False.elim (Nat.not_lt_zero 0 h))
    let cf := CoreFactorization.ofRecurrence coreRec normalized.core_eval_zero_nonzero
    have hCoreInDeg : cf.insideDegree = coreComp.inventory.insideCount :=
      CoreFactorization.ofRecurrence_insideDegree coreRec normalized.core_eval_zero_nonzero
    have hPolyShiftCore : normalized.polynomial =
        DensePolynomial.shift normalized.zeroMultiplicity normalized.core := by
      have hSpec := normalized.polynomial_spec
      rw [← normalized.zeroMultiplicity_spec] at hSpec
      exact hSpec
    have hTotalIn : comparison.circle.polynomial.inventory.insideCount =
        coreComp.inventory.insideCount + normalized.zeroMultiplicity :=
      insideCount_of_shift_eq hPolyShiftCore coreComp comparison.circle.polynomial
    let fullInPoly := DensePolynomial.shift normalized.zeroMultiplicity cf.insidePoly
    have hFullMonic : IsMonic fullInPoly (normalized.zeroMultiplicity + cf.insideDegree) := by
      have hM := cf.insidePoly_monic.shift cf.extension.one_ne_zero normalized.zeroMultiplicity
      have hComm : cf.insideDegree + normalized.zeroMultiplicity =
          normalized.zeroMultiplicity + cf.insideDegree := Nat.add_comm _ _
      rw [hComm] at hM
      exact hM
    have hFullFactor :
        (Dense.Map.map cf.extension.embed normalized.polynomial).normalize = fullInPoly * cf.outsidePoly := by
      have hShiftMap : Dense.Map.map cf.extension.embed normalized.polynomial =
          DensePolynomial.shift normalized.zeroMultiplicity (Dense.Map.map cf.extension.embed normalized.core) := by
        rw [hPolyShiftCore]
        exact Dense.Map.map_shift cf.extension.embed cf.extension.embed_zero cf.extension.embed_injective
          normalized.zeroMultiplicity normalized.core
      rw [hShiftMap]
      have hShMul :
          (DensePolynomial.shift normalized.zeroMultiplicity
            (Dense.Map.map cf.extension.embed normalized.core)).normalize =
          (DensePolynomial.shift normalized.zeroMultiplicity cf.insidePoly * cf.outsidePoly).normalize := by
        apply Reflection.normalize_eq
        let left :=
          DensePolynomial.shift normalized.zeroMultiplicity (Dense.Map.map cf.extension.embed normalized.core)
        let right := DensePolynomial.shift normalized.zeroMultiplicity cf.insidePoly * cf.outsidePoly
        let dim := Nat.max left.coeffs.length right.coeffs.length + 1
        let cyc := Cyclic.shift cf.extension.Scalar dim (Nat.zero_lt_succ _)
        let fn := Element.scalar cyc
        let pt := Element.root cyc
        have hF0 := Element.scalar_zero cyc
        have hFInj : Function.Injective fn := fun _ _ eq => Element.scalar_injective cyc eq
        have hFAdd := Element.scalar_add cyc
        have hFMul := Element.scalar_mul cyc
        change (Dense.Map.map fn left).eval pt = (Dense.Map.map fn right).eval pt
        dsimp only [left, right]
        rw [Dense.Map.map_shift fn hF0 hFInj, Dense.Map.map_mul fn hF0 hFInj hFAdd hFMul,
          Dense.Map.map_shift fn hF0 hFInj, DensePolynomial.eval_shift, DensePolynomial.eval_mul,
          DensePolynomial.eval_shift]
        have hCoreMap :=
          congrArg (fun p : DensePolynomial cf.extension.Scalar => (Dense.Map.map fn p).eval pt) cf.poly_factor_eq
        rw [Dense.Map.map_normalize fn hF0 hFInj, DensePolynomial.eval_normalize,
          Dense.Map.map_mul fn hF0 hFInj hFAdd hFMul, DensePolynomial.eval_mul] at hCoreMap
        rw [hCoreMap]
        ring0
      exact hShMul.trans (DensePolynomial.normalize_mul _ _)
    { extension := cf.extension
      winding := comparison.circle.reading.winding
      winding_eq := rfl
      inside :=
        { degree := normalized.zeroMultiplicity + cf.insideDegree
          coreDegree := cf.insideDegree
          zero_compensation_deg := rfl
          coreBlocks := cf.insideBlocks
          corePoly := cf.insidePoly
          corePoly_eq := cf.insidePoly_eq
          corePoly_monic := cf.insidePoly_monic
          poly := fullInPoly
          poly_shift := rfl
          poly_monic := hFullMonic }
      insideDegree_eq := by dsimp only; rw [hCoreInDeg, hTotalIn, Nat.add_comm]
      outside :=
        { blocks := cf.outsideBlocks
          poly := cf.outsidePoly
          poly_eq := cf.outsidePoly_eq
          constInv := cf.outsideConstInv
          const_unit := cf.outsideConst_unit }
      radial := cf.radial
      poly_factor_eq := hFullFactor }

end Purelib.Polynomial.Laurent.WienerHopf

end
