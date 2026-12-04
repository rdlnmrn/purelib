module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Burau
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Closure.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-!
# General braid-closure Alexander polynomial and knot determinant

Computes the Alexander polynomial `Δ_L(t)` of an arbitrary braid closure `c : Braid.Closure`
from the reduced Burau representation `det(I - reducedBurau c.word)` by exact constructive
division by the cyclotomic polynomial `1 + t + ... + t^{n-1}` over `LaurentInt`. Provides both
canonical nonnegative-exponent normalization (`alexanderPoly`, starting at `t^0` with positive
constant term) and symmetric normalization (`alexanderSymmetric`), together with the knot
determinant `knotDet c = |Δ_c(-1)|`, universal exact cyclotomic divisibility
(`alexanderExact_eq_true`), and full Markov invariance (`alexanderPoly_markov`,
`alexanderSymmetric_markov`, `knotDet_markov`).
-/

namespace Purelib.Topology.Knot.Invariants.Alexander

open Purelib.Data.Int
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Burau
open Purelib.Topology.Knot.Braid.Markov

public section

/-! ## Cyclotomic denominator, normalization, Alexander polynomial, and knot determinant -/

/-- Cyclotomic sum `Φ_n(t) = 1 + t + ... + t^{n-1}` (for `n = 0`, returns `0`). -/
@[expose] def cyclotomicSum : Nat → LaurentInt
  | 0 => zero
  | k + 1 => add (cyclotomicSum k) (varPow (k : Int))

/-- Canonical normalization up to `±t^k`: shifts the minimum exponent to `0` and ensures
the constant term is strictly positive (returns `zero` for `zero`). -/
@[expose] def normalizePositive (p : LaurentInt) : LaurentInt :=
  match p.terms with
  | [] => zero
  | (e, c) :: _ =>
      let shifted := shift (-e) p
      if c < 0 then neg shifted else shifted

/-- Symmetric normalization up to `±t^k`: centers an even-span polynomial symmetrically
around exponent `0` with positive lowest-exponent coefficient (shifts odd-span polynomials
so `minExp = -(span / 2)`). -/
@[expose] def normalizeSymmetric (p : LaurentInt) : LaurentInt :=
  match p.terms, maxExp? p with
  | (e, c) :: _, some maxE =>
      let sp := maxE - e
      let targetMin := -(sp / 2)
      let shifted := shift (targetMin - e) p
      if c < 0 then neg shifted else shifted
  | _, _ => zero

/-- Unnormalized quotient of `burauPoly c` by `cyclotomicSum c.strands`.
For `c.strands = 0` returns `0`; for `c.strands = 1` returns `1`. -/
@[expose] def alexanderQuotRem (c : Closure) : LaurentInt × LaurentInt :=
  match c.strands with
  | 0 => (zero, zero)
  | 1 => (one, zero)
  | n => divMonic (burauPoly c) (cyclotomicSum n)

/-- Canonical Alexander polynomial `Δ_c(t)` of a braid closure `c : Closure`, normalized
with minimum exponent `0` and positive constant term (or `0` for split links). -/
@[expose] def alexanderPoly (c : Closure) : LaurentInt :=
  normalizePositive (alexanderQuotRem c).1

/-- Symmetrically centered Alexander polynomial of a braid closure `c : Closure`. -/
@[expose] def alexanderSymmetric (c : Closure) : LaurentInt :=
  normalizeSymmetric (alexanderQuotRem c).1

/-- Classical knot determinant `det(L) = |Δ_L(-1)|` of a braid closure `c`. -/
@[expose] def knotDet (c : Closure) : Nat :=
  (Integer.evalNegOne (alexanderPoly c)).natAbs

/-! ## Basic properties and Artin invariance -/

/-- Exactness check for the cyclotomic division of `burauPoly c`. -/
@[expose] def alexanderExact (c : Closure) : Bool :=
  (alexanderQuotRem c).2 == zero

/-- Artin-equivalent braid words produce identical `(quotient, remainder)` pairs. -/
theorem alexanderQuotRem_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    alexanderQuotRem ⟨n, w₁⟩ = alexanderQuotRem ⟨n, w₂⟩ := by
  unfold alexanderQuotRem
  cases n with
  | zero => rfl
  | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
          dsimp only
          rw [burauPoly_artin hEq]

/-- Artin invariance of the canonical Alexander polynomial `alexanderPoly`. -/
theorem alexanderPoly_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    alexanderPoly ⟨n, w₁⟩ = alexanderPoly ⟨n, w₂⟩ := by
  unfold alexanderPoly
  rw [alexanderQuotRem_artin hEq]

/-- Artin invariance of the symmetric Alexander polynomial `alexanderSymmetric`. -/
theorem alexanderSymmetric_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    alexanderSymmetric ⟨n, w₁⟩ = alexanderSymmetric ⟨n, w₂⟩ := by
  unfold alexanderSymmetric
  rw [alexanderQuotRem_artin hEq]

/-- Artin invariance of the knot determinant `knotDet`. -/
theorem knotDet_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    knotDet ⟨n, w₁⟩ = knotDet ⟨n, w₂⟩ := by
  unfold knotDet
  rw [alexanderPoly_artin hEq]

/-- `normalizePositive` preserves `|evalNegOne p|`. -/
theorem evalNegOne_normalizePositive_natAbs (p : LaurentInt) :
    (evalNegOne (normalizePositive p)).natAbs = (evalNegOne p).natAbs := by
  unfold normalizePositive
  cases hT : p.terms with
  | nil =>
      have hZero : p = zero := LaurentInt.ext_terms hT
      rw [hZero]
  | cons hd tl =>
      rcases hd with ⟨e, c⟩
      dsimp only
      have hShift : (evalNegOne (shift (-e) p)).natAbs = (evalNegOne p).natAbs := by
        rw [evalNegOne_shift]
        by_cases hm : (-e) % 2 = 0
        · rw [ite_eq_left hm]
        · rw [ite_eq_right hm, Arithmetic.natAbs_neg]
      by_cases hc : c < 0
      · rw [ite_eq_left hc, evalNegOne_neg, Arithmetic.natAbs_neg, hShift]
      · rw [ite_eq_right hc, hShift]

/-- `normalizeSymmetric` preserves `|evalNegOne p|`. -/
theorem evalNegOne_normalizeSymmetric_natAbs (p : LaurentInt) :
    (evalNegOne (normalizeSymmetric p)).natAbs = (evalNegOne p).natAbs := by
  unfold normalizeSymmetric maxExp?
  cases hT : p.terms with
  | nil =>
      have hZero : p = zero := LaurentInt.ext_terms hT
      rw [hZero]
  | cons hd tl =>
      rcases hd with ⟨e, c⟩
      rcases lastTerm?_cons_exists (e, c) tl with ⟨⟨maxE, maxC⟩, hLast⟩
      rw [hLast]
      dsimp only
      have hShift : (evalNegOne (shift (-((maxE - e) / 2) - e) p)).natAbs =
          (evalNegOne p).natAbs := by
        rw [evalNegOne_shift]
        by_cases hm : (-((maxE - e) / 2) - e) % 2 = 0
        · rw [ite_eq_left hm]
        · rw [ite_eq_right hm, Arithmetic.natAbs_neg]
      by_cases hc : c < 0
      · rw [ite_eq_left hc, evalNegOne_neg, Arithmetic.natAbs_neg, hShift]
      · rw [ite_eq_right hc, hShift]

/-- The knot determinant equals `|Δ_c^{sym}(-1)|` evaluated on the symmetric Alexander polynomial. -/
theorem knotDet_eq_evalNegOne_symmetric (c : Closure) :
    knotDet c = (evalNegOne (alexanderSymmetric c)).natAbs := by
  unfold knotDet alexanderPoly alexanderSymmetric
  rw [evalNegOne_normalizePositive_natAbs, evalNegOne_normalizeSymmetric_natAbs]

/-- The 1-strand empty braid closure (unknot) has Alexander polynomial `1`. -/
theorem alexanderPoly_unknot : alexanderPoly ⟨1, []⟩ = one := by
  decide

/-- The 1-strand empty braid closure (unknot) has knot determinant `1`. -/
theorem knotDet_unknot : knotDet ⟨1, []⟩ = 1 := by
  decide

/-! ## Exact cyclotomic division and full Markov invariance -/

private theorem cyclotomicSum_eq_burauCyclotomic : ∀ n : Nat, cyclotomicSum n = burauCyclotomic n
  | 0 => rfl
  | k + 1 => by
      change add (cyclotomicSum k) (varPow (k : Int)) = add (burauCyclotomic k) (varPow (k : Int))
      rw [cyclotomicSum_eq_burauCyclotomic k]

private theorem coeff_cyclotomicSum : ∀ (n : Nat) (k : Int),
    coeff (cyclotomicSum n) k = if 0 ≤ k ∧ k < (n : Int) then 1 else 0
  | 0, k => by
      have hNot : ¬(0 ≤ k ∧ k < ((0 : Nat) : Int)) := fun ⟨h1, h2⟩ => by omega0
      rw [ite_eq_right hNot]; rfl
  | n + 1, k => by
      change coeff (add (cyclotomicSum n) (varPow (n : Int))) k = _
      rw [coeff_add, coeff_cyclotomicSum n k, coeff_varPow]
      by_cases hEq : (n : Int) = k
      · have hIn1 : ¬(0 ≤ k ∧ k < (n : Int)) := fun ⟨_, h2⟩ => by omega0
        have hIn2 : 0 ≤ k ∧ k < ((n + 1 : Nat) : Int) := ⟨by omega0, by omega0⟩
        rw [ite_eq_left hEq, ite_eq_right hIn1, ite_eq_left hIn2]; rfl
      · rw [ite_eq_right hEq]
        by_cases hGe : 0 ≤ k
        · by_cases hLt : k < (n : Int)
          · have hIn1 : 0 ≤ k ∧ k < (n : Int) := ⟨hGe, hLt⟩
            have hLt' : k < ((n + 1 : Nat) : Int) := by clear hIn1; omega0
            have hIn2 : 0 ≤ k ∧ k < ((n + 1 : Nat) : Int) := ⟨hGe, hLt'⟩
            rw [ite_eq_left hIn1, ite_eq_left hIn2]; rfl
          · have hNotLt' : ¬(k < ((n + 1 : Nat) : Int)) := by omega0
            have hIn1 : ¬(0 ≤ k ∧ k < (n : Int)) := fun ⟨_, h2⟩ => hLt h2
            have hIn2 : ¬(0 ≤ k ∧ k < ((n + 1 : Nat) : Int)) := fun ⟨_, h2⟩ => hNotLt' h2
            rw [ite_eq_right hIn1, ite_eq_right hIn2]; rfl
        · have hIn1 : ¬(0 ≤ k ∧ k < (n : Int)) := fun ⟨h1, _⟩ => hGe h1
          have hIn2 : ¬(0 ≤ k ∧ k < ((n + 1 : Nat) : Int)) := fun ⟨h1, _⟩ => hGe h1
          rw [ite_eq_right hIn1, ite_eq_right hIn2]; rfl

private theorem mul_minCoeff {p q : LaurentInt} {e1 c1 e2 c2 : Int}
    (hc1 : c1 ≠ 0) (hAt1 : coeff p e1 = c1) (hLow1 : ∀ k, k < e1 → coeff p k = 0)
    (_hc2 : c2 ≠ 0) (hAt2 : coeff q e2 = c2) (hLow2 : ∀ k, k < e2 → coeff q k = 0) :
    coeff (mul p q) (e1 + e2) = c1 * c2 ∧ (∀ k, k < e1 + e2 → coeff (mul p q) k = 0) := by
  rcases terms_head_of_minCoeff hc1 hAt1 hLow1 with ⟨rest1, hT1⟩
  have hCan1 : isCanonical ((e1, c1) :: rest1) = true := by rw [← hT1]; exact p.canonical
  have ⟨_, hRest1⟩ := and_true_iff.mp hCan1
  constructor
  · rw [coeff_mul, hT1]
    change c1 * coeff q ((e1 + e2) - e1) + sumList (fun t => t.2 * coeff q ((e1 + e2) - t.1)) rest1 = c1 * c2
    have hSub : (e1 + e2) - e1 = e2 := by omega0
    rw [hSub, hAt2, sumList_eq_zero (fun t ht => by
      have hGt := isCanonicalFrom_mem_gt hRest1 t ht
      rw [hLow2 ((e1 + e2) - t.1) (by omega0), Int.mul_zero])]
    omega0
  · intro k hk
    rw [coeff_mul, hT1]
    change c1 * coeff q (k - e1) + sumList (fun t => t.2 * coeff q (k - t.1)) rest1 = 0
    rw [hLow2 (k - e1) (by omega0), Int.mul_zero, sumList_eq_zero (fun t ht => by
      have hGt := isCanonicalFrom_mem_gt hRest1 t ht
      rw [hLow2 (k - t.1) (by omega0), Int.mul_zero])]
    rfl

private theorem sumList_isCanonicalFrom_last :
    ∀ {prev : Int} {xs : List (Int × Int)} {E C : Int} {f : Int × Int → Int},
      isCanonicalFrom prev xs = true → lastTerm? xs = some (E, C) →
      (∀ t, t ∈ xs → t.1 < E → f t = 0) →
      sumList f xs = f (E, C)
  | _, [], _, _, _, _, hL, _ => by cases hL
  | _, [(e, c)], _, _, f, _, hL, _ => by
      cases hL; change f (e, c) + 0 = f (e, c); omega0
  | _, (e, c) :: y :: rest, E, C, f, hCan, hL, hZero => by
      have ⟨_, hRest⟩ := and_true_iff.mp hCan
      have hLast : lastTerm? (y :: rest) = some (E, C) := hL
      have ⟨_, _, _, hMem⟩ := lastTerm?_isCanonicalFrom_spec hRest hLast
      have ⟨h1y, _⟩ := and_true_iff.mp hRest
      have ⟨hLtY, _⟩ := and_true_iff.mp h1y
      have heLtY : e < y.1 := of_decide_eq_true hLtY
      have hyLeE : y.1 ≤ E := hMem y List.mem_cons_self
      change f (e, c) + sumList f (y :: rest) = f (E, C)
      rw [hZero (e, c) List.mem_cons_self (by omega0),
          sumList_isCanonicalFrom_last hRest hLast (fun t ht hLt => hZero t (List.mem_cons_of_mem _ ht) hLt)]
      omega0

private theorem sumList_isCanonical_last {xs : List (Int × Int)} {E C : Int} {f : Int × Int → Int}
    (hCan : isCanonical xs = true) (hL : lastTerm? xs = some (E, C))
    (hZero : ∀ t, t ∈ xs → t.1 < E → f t = 0) :
    sumList f xs = f (E, C) := by
  cases xs with
  | nil => cases hL
  | cons hd tl =>
      rcases hd with ⟨e, c⟩
      have ⟨_, hRest⟩ := and_true_iff.mp hCan
      cases tl with
      | nil => cases hL; change f (E, C) + 0 = f (E, C); omega0
      | cons y rest =>
          have hLast : lastTerm? (y :: rest) = some (E, C) := hL
          have ⟨_, _, _, hMem⟩ := lastTerm?_isCanonicalFrom_spec hRest hLast
          have ⟨h1y, _⟩ := and_true_iff.mp hRest
          have ⟨hLtY, _⟩ := and_true_iff.mp h1y
          have heLtY : e < y.1 := of_decide_eq_true hLtY
          have hyLeE : y.1 ≤ E := hMem y List.mem_cons_self
          change f (e, c) + sumList f (y :: rest) = f (E, C)
          rw [hZero (e, c) List.mem_cons_self (by omega0),
              sumList_isCanonicalFrom_last hRest hLast (fun t ht hLt => hZero t (List.mem_cons_of_mem _ ht) hLt)]
          omega0

private theorem mul_maxCoeff {p q : LaurentInt} {E1 C1 E2 C2 : Int}
    (hC1 : C1 ≠ 0) (hAt1 : coeff p E1 = C1) (hHigh1 : ∀ k, E1 < k → coeff p k = 0)
    (_hC2 : C2 ≠ 0) (hAt2 : coeff q E2 = C2) (hHigh2 : ∀ k, E2 < k → coeff q k = 0) :
    coeff (mul p q) (E1 + E2) = C1 * C2 ∧ (∀ k, E1 + E2 < k → coeff (mul p q) k = 0) := by
  have hL1 := lastTerm?_of_maxCoeff hC1 hAt1 hHigh1
  have ⟨_, _, _, hMem1⟩ := lastTerm?_isCanonical_spec p.canonical hL1
  constructor
  · rw [coeff_mul]
    rw [sumList_isCanonical_last p.canonical hL1 (fun t _ hLt => by
      rw [hHigh2 ((E1 + E2) - t.1) (by omega0), Int.mul_zero])]
    have hSub : (E1 + E2) - E1 = E2 := by omega0
    rw [hSub, hAt2]
  · intro k hk
    rw [coeff_mul]
    exact sumList_eq_zero (fun t ht => by
      have hLe := hMem1 t ht
      rw [hHigh2 (k - t.1) (by omega0), Int.mul_zero])

/-- Right cancellation in the integral domain `LaurentInt`. -/
private theorem laurent_mul_right_cancel {a b d : LaurentInt} (hd : d ≠ zero)
    (hEq : mul a d = mul b d) : a = b := by
  have hSubZero : mul (sub a b) d = zero := by
    rw [sub_eq_add_neg, add_mul, neg_mul, hEq, add_neg]
  cases hT1 : (sub a b).terms with
  | nil =>
      have hZ : sub a b = zero := LaurentInt.ext_terms hT1
      refine ext (fun e => ?_)
      have he := congrArg (fun p => coeff p e) hZ
      rw [coeff_sub, coeff_zero] at he; omega0
  | cons hd1 tl1 =>
      cases hT2 : d.terms with
      | nil => exact False.elim (hd (LaurentInt.ext_terms hT2))
      | cons hd2 tl2 =>
          rcases hd1 with ⟨e1, c1⟩
          rcases hd2 with ⟨e2, c2⟩
          have hCan1 : isCanonical ((e1, c1) :: tl1) = true := by rw [← hT1]; exact (sub a b).canonical
          have hCan2 : isCanonical ((e2, c2) :: tl2) = true := by rw [← hT2]; exact d.canonical
          have ⟨hc1, hAt1, hLow1⟩ := isCanonicalFrom_head_spec hCan1
          have ⟨hc2, hAt2, hLow2⟩ := isCanonicalFrom_head_spec hCan2
          have hProd := (mul_minCoeff (p := sub a b) (q := d)
            hc1 (by unfold coeff; rw [hT1]; exact hAt1)
            (fun k hk => by unfold coeff; rw [hT1]; exact hLow1 k hk)
            hc2 (by unfold coeff; rw [hT2]; exact hAt2)
            (fun k hk => by unfold coeff; rw [hT2]; exact hLow2 k hk)).1
          rw [hSubZero, coeff_zero] at hProd
          exact False.elim (Arithmetic.mul_ne_zero hc1 hc2 hProd.symm)

private theorem length_le_of_isCanonicalFrom :
    ∀ {prev : Int} {xs : List (Int × Int)} {E C : Int},
      isCanonicalFrom prev xs = true → lastTerm? xs = some (E, C) →
      (xs.length : Int) ≤ E - prev
  | _, [], _, _, _, hL => by cases hL
  | prev, [(e, _c)], _, _, hCan, hL => by
      cases hL
      have ⟨h1, _⟩ := and_true_iff.mp hCan
      have ⟨hLt, _⟩ := and_true_iff.mp h1
      have hp : prev < e := of_decide_eq_true hLt
      change (1 : Int) ≤ e - prev; omega0
  | prev, (e, c) :: y :: rest, E, C, hCan, hL => by
      have ⟨h1, hRest⟩ := and_true_iff.mp hCan
      have ⟨hLt, _⟩ := and_true_iff.mp h1
      have hp : prev < e := of_decide_eq_true hLt
      have ih := length_le_of_isCanonicalFrom hRest hL
      change (((y :: rest).length + 1 : Nat) : Int) ≤ E - prev
      omega0

private theorem int_add_zero_top (a : Int) : a + 0 = a := by omega0

private theorem int_mul_one_top (a : Int) : a * 1 = a := by
  cases a with
  | ofNat n => change Int.ofNat (n * 1) = Int.ofNat n; exact congrArg Int.ofNat (by omega0)
  | negSucc n => change Int.negSucc ((n + 1) * 1 - 1) = Int.negSucc n; exact congrArg Int.negSucc (by omega0)

private theorem nat_le_of_succ_le_succ_top {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b := by omega0

private theorem int_sub_self_top (a : Int) : a - a = 0 := by omega0

private theorem int_sub_zero_top (a : Int) : a - 0 = a := by omega0

private theorem int_add_sub_cancel_top (a b c : Int) : (a + b) + (c - b) = a + c := by
  omega0

private theorem divMonicLoop_mul_exact {d : LaurentInt}
    (hdAt : coeff d 0 = 1) (hdLow : ∀ k, k < 0 → coeff d k = 0) :
    ∀ (fuel : Nat) (acc q : LaurentInt),
      q.terms.length ≤ fuel →
      divMonicLoop d fuel acc (mul q d) = (add acc q, zero)
  | 0, acc, q, hLen => by
      cases hT : q.terms with
      | nil =>
          have hQ : q = zero := LaurentInt.ext_terms hT
          rw [hQ, add_zero, zero_mul]; rfl
      | cons _ _ =>
          rw [hT] at hLen; exact False.elim (by cases hLen)
  | fuel + 1, acc, q, hLen => by
      cases hT : q.terms with
      | nil =>
          have hQ : q = zero := LaurentInt.ext_terms hT
          rw [hQ, add_zero, zero_mul]; rfl
      | cons hd tl =>
          rcases hd with ⟨e0, c0⟩
          have hCan : isCanonical ((e0, c0) :: tl) = true := by rw [← hT]; exact q.canonical
          have ⟨hc0, hAt0, hLow0⟩ := isCanonicalFrom_head_spec hCan
          have hProdPair := mul_minCoeff (p := q) (q := d)
            hc0 (by unfold coeff; rw [hT]; exact hAt0)
            (fun k hk => by unfold coeff; rw [hT]; exact hLow0 k hk)
            (by decide : (1 : Int) ≠ 0) hdAt hdLow
          have hProdAt := hProdPair.1
          rw [int_add_zero_top, int_mul_one_top] at hProdAt
          have hProdLow : ∀ k, k < e0 → coeff (mul q d) k = 0 := fun k hk =>
            hProdPair.2 k (by rw [int_add_zero_top]; exact hk)
          rcases terms_head_of_minCoeff hc0 hProdAt hProdLow with ⟨remRest, hRemT⟩
          change (match (mul q d).terms with
            | [] => (acc, zero)
            | (e, c) :: _ =>
                divMonicLoop d fuel (add acc (monomial c e)) (sub (mul q d) (mul (monomial c e) d))) = _
          rw [hRemT]
          dsimp only
          let q' : LaurentInt := sub q (monomial c0 e0)
          have hQ'Terms : q'.terms = tl := by
            have hCanTl : isCanonical tl = true := by
              cases tl with
              | nil => rfl
              | cons y ys =>
                  have ⟨_, hR⟩ := and_true_iff.mp hCan
                  have ⟨h1y, hRy⟩ := and_true_iff.mp hR
                  have ⟨_, hNey⟩ := and_true_iff.mp h1y
                  exact and_true_iff.mpr ⟨hNey, hRy⟩
            refine terms_ext_of_coeffList q'.canonical hCanTl (fun k => ?_)
            change coeff q' k = coeffList k tl
            unfold q'; rw [coeff_sub, coeff_monomial]
            change coeffList k q.terms - (if e0 = k then c0 else 0) = coeffList k tl
            rw [hT]
            change (if e0 = k then c0 else coeffList k tl) - (if e0 = k then c0 else 0) = coeffList k tl
            by_cases hk : e0 = k
            · rw [ite_eq_left hk, ite_eq_left hk]
              have ⟨_, hR⟩ := and_true_iff.mp hCan
              rw [← hk, coeffList_eq_zero_of_isCanonicalFrom_le hR (Int.le_refl e0), int_sub_self_top]
            · rw [ite_eq_right hk, ite_eq_right hk, int_sub_zero_top]
          have hSubMul : sub (mul q d) (mul (monomial c0 e0) d) = mul q' d := by
            unfold q'; rw [sub_eq_add_neg, sub_eq_add_neg, add_mul, neg_mul]
          have hLen' : q'.terms.length ≤ fuel := by
            rw [hQ'Terms]; rw [hT] at hLen; exact nat_le_of_succ_le_succ_top hLen
          rw [hSubMul, divMonicLoop_mul_exact hdAt hdLow fuel (add acc (monomial c0 e0)) q' hLen']
          have hQEq : add (add acc (monomial c0 e0)) q' = add acc q := by
            refine ext (fun k => ?_)
            unfold q'
            rw [coeff_add, coeff_add, coeff_sub, coeff_add]
            exact int_add_sub_cancel_top _ _ _
          rw [hQEq]

private theorem divMonic_mul_cyclotomic {n : Nat} (hPos : 0 < n) (q : LaurentInt) :
    divMonic (mul q (cyclotomicSum n)) (cyclotomicSum n) = (q, zero) := by
  have hdAt : coeff (cyclotomicSum n) 0 = 1 := by
    rw [coeff_cyclotomicSum, ite_eq_left ⟨Int.le_refl 0, by omega0⟩]
  have hdLow : ∀ k, k < 0 → coeff (cyclotomicSum n) k = 0 := fun k hk => by
    rw [coeff_cyclotomicSum, ite_eq_right (fun ⟨h1, _⟩ => by omega0)]
  have hdMaxAt : coeff (cyclotomicSum n) ((n - 1 : Nat) : Int) = 1 := by
    rw [coeff_cyclotomicSum, ite_eq_left ⟨Int.natCast_nonneg _, by omega0⟩]
  have hdHigh : ∀ k, ((n - 1 : Nat) : Int) < k → coeff (cyclotomicSum n) k = 0 := fun k hk => by
    rw [coeff_cyclotomicSum, ite_eq_right (fun ⟨_, h2⟩ => by omega0)]
  unfold divMonic
  refine divMonicLoop_mul_exact hdAt hdLow (span (mul q (cyclotomicSum n)) + 1) zero q ?_ |>.trans (by
    rw [zero_add])
  cases hT : q.terms with
  | nil => exact Nat.zero_le _
  | cons hd tl =>
      rcases hd with ⟨e0, c0⟩
      rcases lastTerm?_cons_exists (e0, c0) tl with ⟨⟨eMax, cMax⟩, hLastQ⟩
      have hCan : isCanonical ((e0, c0) :: tl) = true := by rw [← hT]; exact q.canonical
      have ⟨hc0, hAt0, hLow0⟩ := isCanonicalFrom_head_spec hCan
      have ⟨hcMax, hAtMax, hHighMax, _⟩ := lastTerm?_isCanonical_spec hCan hLastQ
      have hMinPair := mul_minCoeff (p := q) (q := cyclotomicSum n)
        hc0 (by unfold coeff; rw [hT]; exact hAt0)
        (fun k hk => by unfold coeff; rw [hT]; exact hLow0 k hk)
        (by decide : (1 : Int) ≠ 0) hdAt hdLow
      have hMinAt := hMinPair.1
      rw [int_add_zero_top, int_mul_one_top] at hMinAt
      have hMinLow : ∀ k, k < e0 → coeff (mul q (cyclotomicSum n)) k = 0 := fun k hk =>
        hMinPair.2 k (by rw [int_add_zero_top]; exact hk)
      have hMaxPair := mul_maxCoeff (p := q) (q := cyclotomicSum n)
        hcMax (by unfold coeff; rw [hT]; exact hAtMax)
        (fun k hk => by unfold coeff; rw [hT]; exact hHighMax k hk)
        (by decide : (1 : Int) ≠ 0) hdMaxAt hdHigh
      have hMaxAt := hMaxPair.1
      have hMaxHigh := hMaxPair.2
      rw [int_mul_one_top] at hMaxAt
      rcases terms_head_of_minCoeff hc0 hMinAt hMinLow with ⟨pRest, hPT⟩
      have hPLast := lastTerm?_of_maxCoeff hcMax hMaxAt hMaxHigh
      have hSpan : span (mul q (cyclotomicSum n)) = ((eMax + ((n - 1 : Nat) : Int)) - e0).toNat := by
        unfold span minExp? maxExp?; rw [hPLast, hPT]
      rw [hSpan]
      have hLenLe : (tl.length : Int) ≤ eMax - e0 := by
        cases tl with
        | nil =>
            cases hLastQ; change (0 : Int) ≤ e0 - e0; omega0
        | cons y ys =>
            have ⟨_, hR⟩ := and_true_iff.mp hCan
            exact length_le_of_isCanonicalFrom hR hLastQ
      have hDiff : 0 ≤ (eMax + ((n - 1 : Nat) : Int)) - e0 := by omega0
      change tl.length + 1 ≤ (eMax + ((n - 1 : Nat) : Int) - e0).toNat + 1
      cases hD : (eMax + ((n - 1 : Nat) : Int) - e0) with
      | ofNat m =>
          change tl.length + 1 ≤ m + 1
          have hM : (m : Int) = eMax + ((n - 1 : Nat) : Int) - e0 := hD.symm
          omega0
      | negSucc _ => rw [hD] at hDiff; cases hDiff

/-- Universal exactness of cyclotomic division for every braid closure `c`:
`(alexanderQuotRem c).2 = zero` unconditionally. -/
theorem alexanderExact_eq_true (c : Closure) : alexanderExact c = true := by
  unfold alexanderExact alexanderQuotRem
  rcases c with ⟨n, w⟩
  dsimp only
  cases n with
  | zero => rfl
  | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
          rcases burauPoly_divisible_cyclotomic (Nat.zero_lt_succ (k + 1)) w with ⟨q, hq⟩
          rw [← cyclotomicSum_eq_burauCyclotomic] at hq
          change ((divMonic (burauPoly ⟨k + 2, w⟩) (cyclotomicSum (k + 2))).2 == zero) = true
          rw [hq, divMonic_mul_cyclotomic (Nat.zero_lt_succ (k + 1)) q]
          rfl

/-- Exact reconstruction identity: for every nonempty braid closure `c` (`0 < c.strands`),
`(alexanderQuotRem c).1 * cyclotomicSum c.strands = burauPoly c`. -/
theorem alexanderQuotRem_mul_cyclotomic {c : Closure} (hPos : 0 < c.strands) :
    mul (alexanderQuotRem c).1 (cyclotomicSum c.strands) = burauPoly c := by
  rcases c with ⟨n, w⟩
  dsimp only at hPos ⊢
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
          rcases burauPoly_divisible_cyclotomic (Nat.zero_lt_succ (k + 1)) w with ⟨q, hq⟩
          rw [← cyclotomicSum_eq_burauCyclotomic] at hq
          change mul (divMonic (burauPoly ⟨k + 2, w⟩) (cyclotomicSum (k + 2))).1 (cyclotomicSum (k + 2)) = _
          rw [hq, divMonic_mul_cyclotomic (Nat.zero_lt_succ (k + 1)) q]

private theorem cyclotomicSum_ne_zero {n : Nat} (hPos : 0 < n) : cyclotomicSum n ≠ zero := fun h => by
  have hc := congrArg (fun p => coeff p 0) h
  rw [coeff_cyclotomicSum, ite_eq_left ⟨Int.le_refl 0, by omega0⟩, coeff_zero] at hc
  cases hc

/-- Conjugation invariance of `alexanderQuotRem`. -/
theorem alexanderQuotRem_conjugate {n : Nat} (conj w : Word n) :
    alexanderQuotRem ⟨n, conj ++ w ++ conj.inverse⟩ = alexanderQuotRem ⟨n, w⟩ := by
  unfold alexanderQuotRem
  cases n with
  | zero => rfl
  | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
          dsimp only
          rw [burauPoly_conjugate]

/-- Stabilization law for the unnormalized Alexander quotient `(alexanderQuotRem c).1`:
positive stabilization leaves it unchanged; negative stabilization shifts exponents by `-1`. -/
theorem alexanderQuotRem_stabilize (c : Closure) (hPos : 0 < c.strands) (sign : CrossingSign) :
    (alexanderQuotRem (stabilize c hPos sign)).1 =
      match sign with
      | .positive => (alexanderQuotRem c).1
      | .negative => shift (-1) (alexanderQuotRem c).1 := by
  have hS := burauPoly_stabilize c hPos sign
  rw [← cyclotomicSum_eq_burauCyclotomic, ← cyclotomicSum_eq_burauCyclotomic] at hS
  have hQ1 := alexanderQuotRem_mul_cyclotomic (c := stabilize c hPos sign) (Nat.zero_lt_succ c.strands)
  have hQ0 := alexanderQuotRem_mul_cyclotomic hPos
  have hStabStrands : (stabilize c hPos sign).strands = c.strands + 1 := rfl
  rw [hStabStrands] at hQ1
  have hPhi0 : cyclotomicSum c.strands ≠ zero := cyclotomicSum_ne_zero hPos
  have hPhi1 : cyclotomicSum (c.strands + 1) ≠ zero := cyclotomicSum_ne_zero (Nat.zero_lt_succ c.strands)
  cases sign with
  | positive =>
      dsimp only at hS ⊢
      rw [one_mul, ← hQ1, ← hQ0, mul_assoc, mul_comm (cyclotomicSum (c.strands + 1)) (cyclotomicSum c.strands),
          ← mul_assoc] at hS
      exact laurent_mul_right_cancel hPhi0 (laurent_mul_right_cancel hPhi1 hS)
  | negative =>
      dsimp only at hS ⊢
      have hShift : mul (varPow (-1)) (alexanderQuotRem c).1 = shift (-1) (alexanderQuotRem c).1 := by
        have hV : varPow (-1) = monomial 1 (-1) := ext (fun _ => rfl)
        rw [hV, monomial_mul]; rfl
      rw [← hQ1, ← hQ0, ← mul_assoc, ← mul_assoc, hShift] at hS
      have hS' : mul (mul (alexanderQuotRem (stabilize c hPos .negative)).1 (cyclotomicSum (c.strands + 1)))
          (cyclotomicSum c.strands) =
        mul (mul (shift (-1) (alexanderQuotRem c).1) (cyclotomicSum (c.strands + 1)))
          (cyclotomicSum c.strands) := by
        rw [hS, mul_assoc (shift (-1) (alexanderQuotRem c).1),
            mul_comm (cyclotomicSum c.strands) (cyclotomicSum (c.strands + 1)),
            ← mul_assoc]
      exact laurent_mul_right_cancel hPhi1 (laurent_mul_right_cancel hPhi0 hS')

private theorem shift_shift (d1 d2 : Int) (p : LaurentInt) :
    shift d1 (shift d2 p) = shift (d1 + d2) p := by
  refine ext (fun k => ?_)
  rw [coeff_shift, coeff_shift, coeff_shift]
  exact congrArg (coeff p) (by omega0)

/-- `normalizePositive` is invariant under arbitrary exponent shifts `t ↦ t^d · p(t)`. -/
theorem normalizePositive_shift (d : Int) (p : LaurentInt) :
    normalizePositive (shift d p) = normalizePositive p := by
  unfold normalizePositive
  cases hT : p.terms with
  | nil =>
      have hZ : p = zero := LaurentInt.ext_terms hT
      have hSZ : shift d p = zero := by rw [hZ]; refine ext (fun k => by rw [coeff_shift, coeff_zero, coeff_zero])
      rw [hSZ]; rfl
  | cons hd tl =>
      rcases hd with ⟨e, c⟩
      have hCan : isCanonical ((e, c) :: tl) = true := by rw [← hT]; exact p.canonical
      have ⟨hc, hAt, hLow⟩ := isCanonicalFrom_head_spec hCan
      have hSAt : coeff (shift d p) (d + e) = c := by
        rw [coeff_shift]
        have hSub : d + e - d = e := by omega0
        rw [hSub]; unfold coeff; rw [hT]; exact hAt
      have hSLow : ∀ k, k < d + e → coeff (shift d p) k = 0 := fun k hk => by
        rw [coeff_shift]; unfold coeff; rw [hT]; exact hLow (k - d) (by omega0)
      rcases terms_head_of_minCoeff hc hSAt hSLow with ⟨sRest, hST⟩
      rw [hST]; dsimp only
      rw [shift_shift]
      have hExp : -(d + e) + d = -e := by omega0
      rw [hExp]

/-- `normalizeSymmetric` is invariant under arbitrary exponent shifts `t ↦ t^d · p(t)`. -/
theorem normalizeSymmetric_shift (d : Int) (p : LaurentInt) :
    normalizeSymmetric (shift d p) = normalizeSymmetric p := by
  unfold normalizeSymmetric maxExp?
  cases hT : p.terms with
  | nil =>
      have hZ : p = zero := LaurentInt.ext_terms hT
      have hSZ : shift d p = zero := by rw [hZ]; refine ext (fun k => by rw [coeff_shift, coeff_zero, coeff_zero])
      rw [hSZ]; rfl
  | cons hd tl =>
      rcases hd with ⟨e, c⟩
      rcases lastTerm?_cons_exists (e, c) tl with ⟨⟨maxE, maxC⟩, hLast⟩
      have hCan : isCanonical ((e, c) :: tl) = true := by rw [← hT]; exact p.canonical
      have ⟨hc, hAt, hLow⟩ := isCanonicalFrom_head_spec hCan
      have ⟨hMaxC, hMaxAt, hMaxHigh, _⟩ := lastTerm?_isCanonical_spec hCan hLast
      have hSAt : coeff (shift d p) (d + e) = c := by
        rw [coeff_shift]
        have hSub : d + e - d = e := by omega0
        rw [hSub]; unfold coeff; rw [hT]; exact hAt
      have hSLow : ∀ k, k < d + e → coeff (shift d p) k = 0 := fun k hk => by
        rw [coeff_shift]; unfold coeff; rw [hT]; exact hLow (k - d) (by omega0)
      have hSMaxAt : coeff (shift d p) (d + maxE) = maxC := by
        rw [coeff_shift]
        have hSub : d + maxE - d = maxE := by omega0
        rw [hSub]; unfold coeff; rw [hT]; exact hMaxAt
      have hSMaxHigh : ∀ k, d + maxE < k → coeff (shift d p) k = 0 := fun k hk => by
        rw [coeff_shift]; unfold coeff; rw [hT]; exact hMaxHigh (k - d) (by omega0)
      rcases terms_head_of_minCoeff hc hSAt hSLow with ⟨sRest, hST⟩
      have hSLast := lastTerm?_of_maxCoeff hMaxC hSMaxAt hSMaxHigh
      rw [hSLast, hST, hLast]; dsimp only
      rw [shift_shift]
      have hDiff : d + maxE - (d + e) = maxE - e := by omega0
      rw [hDiff]
      have hExp : -((maxE - e) / 2) - (d + e) + d = -((maxE - e) / 2) - e := by omega0
      rw [hExp]

/-- Full Markov invariance of the canonical Alexander polynomial `alexanderPoly`. -/
theorem alexanderPoly_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    alexanderPoly c₁ = alexanderPoly c₂ := by
  induction hEq with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step move =>
      cases move with
      | artin hA => exact alexanderPoly_artin hA
      | conjugate conj w =>
          unfold alexanderPoly
          rw [alexanderQuotRem_conjugate]
      | stabilize _ hPos sign =>
          unfold alexanderPoly
          rw [alexanderQuotRem_stabilize _ hPos sign]
          cases sign with
          | positive => rfl
          | negative => exact (normalizePositive_shift (-1) (alexanderQuotRem _).1).symm

/-- Full Markov invariance of the symmetric Alexander polynomial `alexanderSymmetric`. -/
theorem alexanderSymmetric_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    alexanderSymmetric c₁ = alexanderSymmetric c₂ := by
  induction hEq with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step move =>
      cases move with
      | artin hA => exact alexanderSymmetric_artin hA
      | conjugate conj w =>
          unfold alexanderSymmetric
          rw [alexanderQuotRem_conjugate]
      | stabilize _ hPos sign =>
          unfold alexanderSymmetric
          rw [alexanderQuotRem_stabilize _ hPos sign]
          cases sign with
          | positive => rfl
          | negative => exact (normalizeSymmetric_shift (-1) (alexanderQuotRem _).1).symm

/-- Full Markov invariance of the knot determinant `knotDet`. -/
theorem knotDet_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    knotDet c₁ = knotDet c₂ := by
  unfold knotDet
  rw [alexanderPoly_markov hEq]

end

end Purelib.Topology.Knot.Invariants.Alexander
