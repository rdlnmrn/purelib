module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.Inertia
public import Purelib.Data.Relation.Fibre
public import Purelib.Data.Relation.Selection
public import Purelib.LinearAlgebra.SpectralFlow.Algebra
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Pointwise Hermitian eigenvalue fibres via constructive inertia enclosures

Constructs pointwise eigenvalue fibres `EigenvalueFibre A hA` instantiating
`Purelib.Data.Relation.Fibre` from certified Hermitian inertia jumps,
proves total-multiplicity conservation (`∑ m_i = n`), constructs an executable
inertia-bisection builder `EigenvalueFibre.prepare`, and provides `Selected`
and `AlignedSelection` views for isolated and ordinal-indexed eigenvalues.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Basic (le_antisymm)
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Fraction.Cast.Order
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Relation
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Multiplication
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.SpectralFlow.Crossings

/-! ## 0. Natural-number finite sum over `Fin m` -/

/-- Sum a `Nat`-valued family over `Fin m`. -/
@[expose] def sumFinNat : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinNat (fun i => f i.succ)

/-- Pointwise equality preserves `sumFinNat`. -/
theorem sumFinNat_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    sumFinNat f = sumFinNat g := by
  induction m with
  | zero => rfl
  | succ k ih =>
      unfold sumFinNat
      rw [h 0, ih (fun i => h i.succ)]

/-- `sumFinNat` of the constant zero family is `0`. -/
theorem sumFinNat_zero {m : Nat} : sumFinNat (fun _ : Fin m => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
      unfold sumFinNat
      rw [ih]

/-- Counting indices `j : Fin m` satisfying `j.val < c` (for `c ≤ m`) equals `c`. -/
theorem sumFinNat_count_lt (m c : Nat) (hc : c ≤ m) :
    sumFinNat (fun j : Fin m => if j.val < c then 1 else 0) = c := by
  induction m generalizing c with
  | zero =>
      have hc0 : c = 0 := Nat.eq_zero_of_le_zero hc
      subst hc0; rfl
  | succ k ih =>
      cases c with
      | zero =>
          change (if (0 : Nat) < 0 then 1 else 0) +
              sumFinNat (fun i : Fin k => if i.succ.val < 0 then 1 else 0) = 0
          rw [ite_eq_right (Nat.lt_irrefl 0)]
          have hTail : sumFinNat (fun j : Fin k => if j.succ.val < 0 then 1 else 0) = 0 :=
            (sumFinNat_congr fun j => ite_eq_right (Nat.not_lt_zero _)).trans sumFinNat_zero
          rw [hTail]
      | succ c' =>
          change (if (0 : Nat) < c' + 1 then 1 else 0) +
              sumFinNat (fun i : Fin k => if i.succ.val < c' + 1 then 1 else 0) = c' + 1
          rw [ite_eq_left (Nat.succ_pos c')]
          have hTail : sumFinNat (fun j : Fin k => if j.succ.val < c' + 1 then 1 else 0) =
              sumFinNat (fun j : Fin k => if j.val < c' then 1 else 0) := by
            apply sumFinNat_congr
            intro j
            match Nat.lt_or_ge j.val c' with
            | Or.inl hlt =>
                have hs : j.succ.val < c' + 1 := by change j.val + 1 < c' + 1; omega0
                rw [ite_eq_left hs, ite_eq_left hlt]
            | Or.inr hge =>
                have hs : ¬ j.succ.val < c' + 1 := by change ¬ j.val + 1 < c' + 1; omega0
                rw [ite_eq_right hs, ite_eq_right (Nat.not_lt.mpr hge)]
          rw [hTail, ih c' (Nat.le_of_succ_le_succ hc)]
          omega0

/-- Helper: dividing by a positive rational preserves `<`. -/
private theorem rat_div_lt_div_right {a b c : Rational} (h : a < b) (hc : 0 < c) :
    a / c < b / c := by
  apply (div_lt_iff_pos hc).mpr
  have hMul : (b / c) * c = b := Rat.Fraction.Field.div_mul_cancel_of_ne b c (ne_of_gt hc)
  rw [hMul]
  exact h

/-! ## 3. Guaranteed clear-cut finder inside any rational interval -/

/-- The `k`-th interior grid point `lo + (k + 1) * (hi - lo) / (n + 2)` in `(lo, hi)`. -/
@[expose] def gridPoint (lo hi : Rational) (n k : Nat) : Rational :=
  lo + ((k + 1 : Nat) : Rational) * (hi - lo) / ((n + 2 : Nat) : Rational)

/-- `gridPoint` is strictly increasing in `k`. -/
private theorem gridPoint_strictMono {lo hi : Rational} (hLt : lo < hi) (n : Nat) {j k : Nat}
    (hjk : j < k) : gridPoint lo hi n j < gridPoint lo hi n k := by
  unfold gridPoint
  have hDiffPos : 0 < hi - lo := sub_pos_direct hLt
  have hDenPos : (0 : Rational) < ((n + 2 : Nat) : Rational) :=
    natCast_lt_direct (Nat.succ_pos _)
  have hNumLt : ((j + 1 : Nat) : Rational) < ((k + 1 : Nat) : Rational) :=
    natCast_lt_direct (Nat.succ_lt_succ hjk)
  have hMulLt : ((j + 1 : Nat) : Rational) * (hi - lo) < ((k + 1 : Nat) : Rational) * (hi - lo) :=
    mul_lt_mul_of_pos_right_direct hNumLt hDiffPos
  have hDivLt := rat_div_lt_div_right hMulLt hDenPos
  exact add_lt_add_left_direct hDivLt lo

/-- Every `gridPoint lo hi n k` for `k ≤ n` lies strictly inside `(lo, hi)`. -/
theorem gridPoint_between {lo hi : Rational} (hLt : lo < hi) {n k : Nat} (hk : k ≤ n) :
    lo < gridPoint lo hi n k ∧ gridPoint lo hi n k < hi := by
  unfold gridPoint
  have hDiffPos : 0 < hi - lo := sub_pos_direct hLt
  have hDenPos : (0 : Rational) < ((n + 2 : Nat) : Rational) :=
    natCast_lt_direct (Nat.succ_pos _)
  have hNumPos : (0 : Rational) < ((k + 1 : Nat) : Rational) :=
    natCast_lt_direct (Nat.succ_pos k)
  constructor
  · have hPos : 0 < ((k + 1 : Nat) : Rational) * (hi - lo) / ((n + 2 : Nat) : Rational) :=
      div_pos_direct (mul_pos_direct hNumPos hDiffPos) hDenPos
    have h := add_lt_add_left_direct hPos lo
    rw [add_zero] at h
    exact h
  · have hNumLt : ((k + 1 : Nat) : Rational) < ((n + 2 : Nat) : Rational) :=
      natCast_lt_direct (by omega0)
    have hFracLt : ((k + 1 : Nat) : Rational) * (hi - lo) / ((n + 2 : Nat) : Rational) < hi - lo := by
      apply (div_lt_iff_pos hDenPos).mpr
      have hMul := mul_lt_mul_of_pos_right_direct hNumLt hDiffPos
      have hR : (hi - lo) * ((n + 2 : Nat) : Rational) = ((n + 2 : Nat) : Rational) * (hi - lo) := by ring1
      rw [hR]
      exact hMul
    have h := add_lt_add_left_direct hFracLt lo
    have hR : lo + (hi - lo) = hi := by ring1
    rw [hR] at h
    exact h

/-- If every grid point `j < m` has nonzero nullity, then `m ≤ negInertiaAt (gridPoint m)`. -/
private theorem gridPoint_negInertia_ge {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    {lo hi : Rational} (hLt : lo < hi) (m : Nat)
    (hNonclear : ∀ j, j < m → zeroInertiaAt A hA (gridPoint lo hi n j) ≠ 0) :
    m ≤ negInertiaAt A hA (gridPoint lo hi n m) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hPrev : k ≤ negInertiaAt A hA (gridPoint lo hi n k) :=
        ih (fun j hj => hNonclear j (Nat.lt_succ_of_lt hj))
      have hStep : negInertiaAt A hA (gridPoint lo hi n k) + zeroInertiaAt A hA (gridPoint lo hi n k) ≤
          negInertiaAt A hA (gridPoint lo hi n (k + 1)) :=
        negInertiaAt_add_zero_le A hA (gridPoint_strictMono hLt n (Nat.lt_succ_self k))
      have hPos : 1 ≤ zeroInertiaAt A hA (gridPoint lo hi n k) :=
        Nat.pos_of_ne_zero (hNonclear k (Nat.lt_succ_self k))
      exact Nat.le_trans (Nat.add_le_add hPrev hPos) hStep

/-- Scan `gridPoint lo hi n k` downward from `k` to find a clear cut. -/
@[expose] def scanClearGrid {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (lo hi : Rational) (hLt : lo < hi) :
    (k : Nat) → k ≤ n →
    (∀ j, k < j → j ≤ n → zeroInertiaAt A hA (gridPoint lo hi n j) ≠ 0) →
    { μ : Rational // lo < μ ∧ μ < hi ∧ zeroInertiaAt A hA μ = 0 }
  | 0, hk, hAbove =>
      if hZ : zeroInertiaAt A hA (gridPoint lo hi n 0) = 0 then
        ⟨gridPoint lo hi n 0, (gridPoint_between hLt hk).1, (gridPoint_between hLt hk).2, hZ⟩
      else
        False.elim (by
          have hAll : ∀ j, j < n + 1 → zeroInertiaAt A hA (gridPoint lo hi n j) ≠ 0 := by
            intro j hj
            cases j with
            | zero => exact hZ
            | succ j' => exact hAbove (j' + 1) (Nat.succ_pos j') (by omega0)
          have hGe := gridPoint_negInertia_ge A hA hLt (n + 1) hAll
          have hTot := inertiaAt_total A hA (gridPoint lo hi n (n + 1))
          omega0)
  | k + 1, hk, hAbove =>
      if hZ : zeroInertiaAt A hA (gridPoint lo hi n (k + 1)) = 0 then
        ⟨gridPoint lo hi n (k + 1), (gridPoint_between hLt hk).1, (gridPoint_between hLt hk).2, hZ⟩
      else
        scanClearGrid A hA lo hi hLt k (by omega0) fun j hj hjn => by
          by_cases hEq : j = k + 1
          · rw [hEq]; exact hZ
          · exact hAbove j (by omega0) hjn

/-- Find a guaranteed clear rational cut strictly inside `(lo, hi)` (fast-path midpoint first). -/
@[expose] def findClearCut {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (lo hi : Rational) (hLt : lo < hi) :
    { μ : Rational // lo < μ ∧ μ < hi ∧ zeroInertiaAt A hA μ = 0 } :=
  let mid := (lo + hi) / 2
  if hZ : zeroInertiaAt A hA mid = 0 then
    ⟨mid, by
      have h2Pos : (0 : Rational) < 2 := by decide +kernel
      apply (lt_div_iff_pos h2Pos).mpr
      have h := add_lt_add_left_direct hLt lo
      have hL : lo * 2 = lo + lo := by ring1
      rw [hL]; exact h,
     by
      have h2Pos : (0 : Rational) < 2 := by decide +kernel
      apply (div_lt_iff_pos h2Pos).mpr
      have h := add_lt_add_right_direct hLt hi
      have hR : hi * 2 = hi + hi := by ring1
      rw [hR]; exact h,
     hZ⟩
  else
    scanClearGrid A hA lo hi hLt n (Nat.le_refl n) (fun _ hGt hLe => (Nat.not_lt.mpr hLe hGt).elim)

/-! ## 4. Eigenvalue candidates, witnesses, separation, and `EigenvalueFibre` -/

set_option genInjectivity false in
/-- A certified rational eigenvalue enclosure interval `[lower, upper]` with multiplicity `m`. -/
structure EigenvalueCandidate where
  /-- Certified clear lower rational endpoint. -/
  lower : Rational
  /-- Certified clear upper rational endpoint. -/
  upper : Rational
  /-- Certified number of eigenvalues (counted with multiplicity) strictly in `(lower, upper)`. -/
  multiplicity : Nat
deriving @[expose] DecidableEq

constructive_injectivity EigenvalueCandidate

set_option genInjectivity false in
/-- Constructive Hermitian inertia certificate for one eigenvalue enclosure candidate. -/
structure EigenvalueWitness {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (cand : EigenvalueCandidate) : Type where
  /-- The enclosure interval has positive width. -/
  ordered : cand.lower < cand.upper
  /-- The enclosure contains at least one eigenvalue. -/
  multiplicity_pos : 0 < cand.multiplicity
  /-- The lower endpoint is clear (`det(A - lower I) ≠ 0`). -/
  lowerClear : zeroInertiaAt A hA cand.lower = 0
  /-- The upper endpoint is clear (`det(A - upper I) ≠ 0`). -/
  upperClear : zeroInertiaAt A hA cand.upper = 0
  /-- The inertia jump across `(lower, upper)` equals the displayed multiplicity. -/
  count_eq : negInertiaAt A hA cand.upper - negInertiaAt A hA cand.lower = cand.multiplicity

constructive_injectivity EigenvalueWitness

namespace EigenvalueWitness

/-- `windowCount` across a certified candidate equals its multiplicity. -/
theorem windowCount_eq {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (w : EigenvalueWitness A hA cand) :
    windowCount A hA cand.lower cand.upper = (cand.multiplicity : Int) := by
  rw [windowCount_eq_negInertiaAt_sub]
  have hMono := negInertiaAt_mono A hA w.ordered.le
  have hCnt := w.count_eq
  omega0

/-- Lower endpoint clearance gives nonvanishing characteristic determinant at `cand.lower`. -/
theorem lower_det_ne_zero {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (w : EigenvalueWitness A hA cand) :
    SquareMatrix.Determinant.Laplace.scalarDeterminant n (shiftHermitian A cand.lower) ≠ 0 :=
  scalarDeterminant_ne_zero_of_zero_eq_zero
    (Diagonalization.build (shiftHermitian A cand.lower) (isHermitian_shiftHermitian hA cand.lower))
    w.lowerClear

/-- Upper endpoint clearance gives nonvanishing characteristic determinant at `cand.upper`. -/
theorem upper_det_ne_zero {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (w : EigenvalueWitness A hA cand) :
    SquareMatrix.Determinant.Laplace.scalarDeterminant n (shiftHermitian A cand.upper) ≠ 0 :=
  scalarDeterminant_ne_zero_of_zero_eq_zero
    (Diagonalization.build (shiftHermitian A cand.upper) (isHermitian_shiftHermitian hA cand.upper))
    w.upperClear

/-- Obtain an explicit `EndpointClear` certificate at the lower endpoint. -/
@[expose] def endpointClearLower {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (w : EigenvalueWitness A hA cand) :
    Diagonalization.EndpointClear
      (Diagonalization.build (shiftHermitian A cand.lower) (isHermitian_shiftHermitian hA cand.lower)) :=
  endpointClearOfZeroNullity
    (Diagonalization.build (shiftHermitian A cand.lower) (isHermitian_shiftHermitian hA cand.lower))
    w.lowerClear

/-- Obtain an explicit `EndpointClear` certificate at the upper endpoint. -/
@[expose] def endpointClearUpper {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (w : EigenvalueWitness A hA cand) :
    Diagonalization.EndpointClear
      (Diagonalization.build (shiftHermitian A cand.upper) (isHermitian_shiftHermitian hA cand.upper)) :=
  endpointClearOfZeroNullity
    (Diagonalization.build (shiftHermitian A cand.upper) (isHermitian_shiftHermitian hA cand.upper))
    w.upperClear

end EigenvalueWitness

set_option genInjectivity false in
/-- Constructive separation witness between two eigenvalue enclosure candidates via an explicit
clear rational separator `μ` (`zeroInertiaAt A hA μ = 0`). -/
structure EigenvalueSeparated {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (left right : EigenvalueCandidate) : Type where
  /-- Rational threshold separating the two eigenvalue enclosures. -/
  separator : Rational
  /-- The separator is not an eigenvalue of `A`. -/
  separatorClear : zeroInertiaAt A hA separator = 0
  /-- The two enclosures lie on opposite sides of `separator`. -/
  disjoint : (left.upper ≤ separator ∧ separator ≤ right.lower) ∨
    (right.upper ≤ separator ∧ separator ≤ left.lower)

constructive_injectivity EigenvalueSeparated

/-- Pointwise Hermitian eigenvalue fibre instantiating `Purelib.Data.Relation.Fibre`. -/
abbrev EigenvalueFibre {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) :=
  Fibre EigenvalueCandidate (EigenvalueSeparated A hA) (EigenvalueWitness A hA)

/-! ## 5. Ordered spectral partitions and total-multiplicity conservation -/

set_option genInjectivity false in
/-- One certified eigenvalue window pairing a candidate with its inertia witness. -/
structure CertifiedWindow {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) : Type where
  /-- The eigenvalue enclosure interval and multiplicity. -/
  candidate : EigenvalueCandidate
  /-- Its inertia and endpoint-clearance witness. -/
  witness : EigenvalueWitness A hA candidate

constructive_injectivity CertifiedWindow

/-- Sum of multiplicities over a list of certified windows. -/
@[expose] def windowListMultiplicity {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A} :
    List (CertifiedWindow A hA) → Nat
  | [] => 0
  | w :: ws => w.candidate.multiplicity + windowListMultiplicity ws

/-- Multiplicity sum distributes over list append. -/
theorem windowListMultiplicity_append {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (xs ys : List (CertifiedWindow A hA)) :
    windowListMultiplicity (xs ++ ys) = windowListMultiplicity xs + windowListMultiplicity ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
      change x.candidate.multiplicity + windowListMultiplicity (xs ++ ys) =
        x.candidate.multiplicity + windowListMultiplicity xs + windowListMultiplicity ys
      rw [ih]
      omega0

/-- A list of certified windows is ordered strictly left-to-right inside `[lo, hi]`. -/
@[expose] def OrderedInBounds {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (lo hi : Rational) : List (CertifiedWindow A hA) → Prop
  | [] => lo ≤ hi
  | w :: ws => lo ≤ w.candidate.lower ∧ OrderedInBounds w.candidate.upper hi ws

/-- Widening the outer bounds preserves `OrderedInBounds`. -/
theorem orderedInBounds_widen {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {lo lo' hi hi' : Rational} (hLo : lo' ≤ lo) (hHi : hi ≤ hi') :
    {ws : List (CertifiedWindow A hA)} → OrderedInBounds lo hi ws → OrderedInBounds lo' hi' ws
  | [], h => (hLo.trans h).trans hHi
  | w :: _, ⟨h1, h2⟩ => ⟨hLo.trans h1, orderedInBounds_widen (_root_.le_refl w.candidate.upper) hHi h2⟩

/-- Appending two ordered window lists across a shared cut `mid` preserves `OrderedInBounds`. -/
theorem orderedInBounds_append {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {lo mid hi : Rational} {xs ys : List (CertifiedWindow A hA)}
    (hxs : OrderedInBounds lo mid xs) (hys : OrderedInBounds mid hi ys) :
    OrderedInBounds lo hi (xs ++ ys) := by
  induction xs generalizing lo with
  | nil => exact orderedInBounds_widen hxs (_root_.le_refl hi) hys
  | cons x xs ih =>
      exact ⟨hxs.1, ih hxs.2⟩

/-- Indexed lookup monotonicity for any `OrderedInBounds` window list. -/
theorem orderedInBounds_get_le {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {lo hi : Rational} {ws : List (CertifiedWindow A hA)} (hOrd : OrderedInBounds lo hi ws)
    (i : Fin ws.length) :
    lo ≤ (ws[i.val]).candidate.lower ∧ (ws[i.val]).candidate.upper ≤ hi := by
  induction ws generalizing lo with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
      rcases i with ⟨idx, hIdx⟩
      cases idx with
      | zero =>
          constructor
          · exact hOrd.1
          · have hRec : ∀ {l r : Rational} (xs : List (CertifiedWindow A hA)),
                OrderedInBounds l r xs → l ≤ r := by
              intro l r xs
              induction xs generalizing l with
              | nil => intro h; exact h
              | cons u us ihu =>
                  intro ⟨h1, h2⟩
                  exact (h1.trans u.witness.ordered.le).trans (ihu h2)
            exact hRec ws hOrd.2
      | succ k =>
          have hSub := ih hOrd.2 ⟨k, Nat.lt_of_succ_lt_succ hIdx⟩
          exact ⟨(hOrd.1.trans w.witness.ordered.le).trans hSub.1, hSub.2⟩

/-- Any two indices `i < j` in an `OrderedInBounds` list satisfy `ws[i].upper ≤ ws[j].lower`. -/
theorem orderedInBounds_get_lt {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {lo hi : Rational} {ws : List (CertifiedWindow A hA)} (hOrd : OrderedInBounds lo hi ws)
    {i j : Fin ws.length} (hLt : i.val < j.val) :
    (ws[i.val]).candidate.upper ≤ (ws[j.val]).candidate.lower := by
  induction ws generalizing lo with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
      rcases i with ⟨iv, hi'⟩
      rcases j with ⟨jv, hj'⟩
      cases iv with
      | zero =>
          cases jv with
          | zero => exact (Nat.lt_irrefl 0 hLt).elim
          | succ j' =>
              exact (orderedInBounds_get_le hOrd.2 ⟨j', Nat.lt_of_succ_lt_succ hj'⟩).1
      | succ i' =>
          cases jv with
          | zero => exact (Nat.not_lt_zero _ hLt).elim
          | succ j' =>
              exact ih hOrd.2 (i := ⟨i', Nat.lt_of_succ_lt_succ hi'⟩)
                (j := ⟨j', Nat.lt_of_succ_lt_succ hj'⟩) (Nat.lt_of_succ_lt_succ hLt)

/-- `sumFinNat` over `Fin ws.length` equals `windowListMultiplicity ws`. -/
theorem sumFinNat_windowListMultiplicity {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (ws : List (CertifiedWindow A hA)) :
    sumFinNat (fun i : Fin ws.length => (ws[i.val]).candidate.multiplicity) = windowListMultiplicity ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      change w.candidate.multiplicity +
          sumFinNat (fun i : Fin ws.length => ((w :: ws)[i.succ.val]).candidate.multiplicity) =
        w.candidate.multiplicity + windowListMultiplicity ws
      have hTail : sumFinNat (fun i : Fin ws.length => ((w :: ws)[i.succ.val]).candidate.multiplicity) =
          sumFinNat (fun i : Fin ws.length => (ws[i.val]).candidate.multiplicity) :=
        sumFinNat_congr fun _ => rfl
      rw [hTail, ih]

/-- Prefix multiplicity sum of an indexed window list. -/
@[expose] def prefixMultiplicity {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (ws : List (CertifiedWindow A hA)) (idx : Nat) : Nat :=
  sumFinNat (fun j : Fin ws.length => if j.val < idx then (ws[j.val]).candidate.multiplicity else 0)

set_option genInjectivity false in
/-- Complete ordered spectral partition of a Hermitian matrix `A`:
disjoint certified eigenvalue windows covering all `n` eigenvalues in ascending order. -/
structure SpectralPartition {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) : Type where
  /-- Outer lower spectral bound (strictly below all eigenvalues). -/
  outerLower : Rational
  /-- Outer upper spectral bound (strictly above all eigenvalues). -/
  outerUpper : Rational
  /-- Ordered list of certified eigenvalue windows. -/
  windows : List (CertifiedWindow A hA)
  /-- Windows are strictly ordered inside `[outerLower, outerUpper]`. -/
  ordered : OrderedInBounds outerLower outerUpper windows
  /-- Total-multiplicity conservation: window multiplicities sum to `n`. -/
  totalMultiplicity : windowListMultiplicity windows = n
  /-- Exact cumulative accounting: every eigenvalue lies inside one of the windows
  (no missing eigenvalues in gaps between windows). -/
  gapFree : ∀ i : Fin windows.length,
    negInertiaAt A hA (windows[i.val]).candidate.lower = prefixMultiplicity windows i.val

constructive_injectivity SpectralPartition

namespace SpectralPartition

/-- Every pair of distinct windows in a `SpectralPartition` is `EigenvalueSeparated`. -/
@[expose] def separatedOfNe {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (part : SpectralPartition A hA) (l r : Fin part.windows.length) (hNe : l ≠ r) :
    EigenvalueSeparated A hA (part.windows[l.val]).candidate (part.windows[r.val]).candidate :=
  if hLt : l.val < r.val then
    { separator := (part.windows[l.val]).candidate.upper
      separatorClear := (part.windows[l.val]).witness.upperClear
      disjoint := Or.inl ⟨_root_.le_refl _, orderedInBounds_get_lt part.ordered hLt⟩ }
  else
    have hGt : r.val < l.val := by
      have hNeVal : l.val ≠ r.val := fun h => hNe (Fin.ext h)
      omega0
    { separator := (part.windows[r.val]).candidate.upper
      separatorClear := (part.windows[r.val]).witness.upperClear
      disjoint := Or.inr ⟨_root_.le_refl _, orderedInBounds_get_lt part.ordered hGt⟩ }

/-- Instantiate `Purelib.Data.Relation.Fibre` from a `SpectralPartition`. -/
@[expose] def toFibre {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (part : SpectralPartition A hA) : EigenvalueFibre A hA :=
  Fibre.ofPairwiseSeparated part.windows.length
    (fun i => (part.windows[i.val]).candidate)
    (fun i => (part.windows[i.val]).witness)
    (fun l r hNe => part.separatedOfNe l r hNe)

/-- Total-multiplicity conservation on the `Relation.Fibre` interface: `∑ m_i = n`. -/
theorem totalMultiplicity_fibre {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (part : SpectralPartition A hA) :
    sumFinNat (fun i : Fin part.toFibre.count => (part.toFibre.candidate i).multiplicity) = n :=
  (sumFinNat_windowListMultiplicity part.windows).trans part.totalMultiplicity

/-- Select any isolated candidate label as a `Relation.Selection.Selected`. -/
@[expose] def select {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (part : SpectralPartition A hA) (label : Fin part.toFibre.count) :
    Selection.Selected part.toFibre where
  label := label
  isolation := ⟨fun other hNe => part.separatedOfNe label other (fun h => hNe h.symm)⟩

end SpectralPartition

/-! ## 6. Executable inertia-bisection builder `SpectralPartition.prepare` -/

/-- Bisect one certified eigenvalue window for `depth` steps, returning an ordered list
of sub-windows inside `[w.lower, w.upper]` with preserved total multiplicity and gap-free coverage. -/
@[expose] def bisectWindow {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) :
    Nat → (w : CertifiedWindow A hA) → List (CertifiedWindow A hA)
  | 0, w => [w]
  | depth + 1, w =>
      let cut := findClearCut A hA w.candidate.lower w.candidate.upper w.witness.ordered
      let μ := cut.val
      let hLoμ := cut.property.1
      let hμHi := cut.property.2.1
      let hμClear := cut.property.2.2
      let negLo := negInertiaAt A hA w.candidate.lower
      let negMid := negInertiaAt A hA μ
      let negHi := negInertiaAt A hA w.candidate.upper
      let cL := negMid - negLo
      let cR := negHi - negMid
      if hL : cL = 0 then
        have hRPos : 0 < cR := by
          have h1 : negLo ≤ negMid := negInertiaAt_mono A hA hLoμ.le
          have h2 : negMid ≤ negHi := negInertiaAt_mono A hA hμHi.le
          have hCnt : negHi - negLo = w.candidate.multiplicity := w.witness.count_eq
          have hPos := w.witness.multiplicity_pos
          dsimp only [cL, cR] at hL ⊢
          omega0
        bisectWindow A hA depth ⟨⟨μ, w.candidate.upper, cR⟩, ⟨hμHi, hRPos, hμClear, w.witness.upperClear, rfl⟩⟩
      else if hR : cR = 0 then
        have hLPos : 0 < cL := Nat.pos_of_ne_zero hL
        bisectWindow A hA depth ⟨⟨w.candidate.lower, μ, cL⟩, ⟨hLoμ, hLPos, w.witness.lowerClear, hμClear, rfl⟩⟩
      else
        have hLPos : 0 < cL := Nat.pos_of_ne_zero hL
        have hRPos : 0 < cR := Nat.pos_of_ne_zero hR
        bisectWindow A hA depth ⟨⟨w.candidate.lower, μ, cL⟩, ⟨hLoμ, hLPos, w.witness.lowerClear, hμClear, rfl⟩⟩ ++
        bisectWindow A hA depth ⟨⟨μ, w.candidate.upper, cR⟩, ⟨hμHi, hRPos, hμClear, w.witness.upperClear, rfl⟩⟩

/-- `bisectWindow` produces windows ordered inside `[w.lower, w.upper]`. -/
theorem bisectWindow_ordered {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (depth : Nat) (w : CertifiedWindow A hA) :
    OrderedInBounds w.candidate.lower w.candidate.upper (bisectWindow A hA depth w) := by
  induction depth generalizing w with
  | zero => exact ⟨_root_.le_refl _, _root_.le_refl _⟩
  | succ d ih =>
      let cut := findClearCut A hA w.candidate.lower w.candidate.upper w.witness.ordered
      have h1 : negInertiaAt A hA w.candidate.lower ≤ negInertiaAt A hA cut.val :=
        negInertiaAt_mono A hA cut.property.1.le
      have h2 : negInertiaAt A hA cut.val ≤ negInertiaAt A hA w.candidate.upper :=
        negInertiaAt_mono A hA cut.property.2.1.le
      have hCnt : negInertiaAt A hA w.candidate.upper - negInertiaAt A hA w.candidate.lower =
          w.candidate.multiplicity := w.witness.count_eq
      have hPos := w.witness.multiplicity_pos
      change OrderedInBounds w.candidate.lower w.candidate.upper
        (if hL : negInertiaAt A hA cut.val - negInertiaAt A hA w.candidate.lower = 0 then
          bisectWindow A hA d ⟨⟨cut.val, w.candidate.upper,
              negInertiaAt A hA w.candidate.upper - negInertiaAt A hA cut.val⟩,
            ⟨cut.property.2.1,
              by rw [Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hL) h1, hCnt]; exact hPos,
              cut.property.2.2, w.witness.upperClear, rfl⟩⟩
        else if hR : negInertiaAt A hA w.candidate.upper - negInertiaAt A hA cut.val = 0 then
          bisectWindow A hA d ⟨⟨w.candidate.lower, cut.val,
              negInertiaAt A hA cut.val - negInertiaAt A hA w.candidate.lower⟩,
            ⟨cut.property.1, Nat.pos_of_ne_zero hL, w.witness.lowerClear, cut.property.2.2, rfl⟩⟩
        else
          bisectWindow A hA d ⟨⟨w.candidate.lower, cut.val,
              negInertiaAt A hA cut.val - negInertiaAt A hA w.candidate.lower⟩,
            ⟨cut.property.1, Nat.pos_of_ne_zero hL, w.witness.lowerClear, cut.property.2.2, rfl⟩⟩ ++
          bisectWindow A hA d ⟨⟨cut.val, w.candidate.upper,
              negInertiaAt A hA w.candidate.upper - negInertiaAt A hA cut.val⟩,
            ⟨cut.property.2.1, Nat.pos_of_ne_zero hR, cut.property.2.2, w.witness.upperClear, rfl⟩⟩)
      by_cases hL : negInertiaAt A hA cut.val - negInertiaAt A hA w.candidate.lower = 0
      · rw [dite_eq_left hL]
        have hSub := ih ⟨⟨cut.val, w.candidate.upper,
            negInertiaAt A hA w.candidate.upper - negInertiaAt A hA cut.val⟩,
          ⟨cut.property.2.1,
            by rw [Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hL) h1, hCnt]; exact hPos,
            cut.property.2.2, w.witness.upperClear, rfl⟩⟩
        exact orderedInBounds_widen cut.property.1.le (_root_.le_refl _) hSub
      · rw [dite_eq_right hL]
        by_cases hR : negInertiaAt A hA w.candidate.upper - negInertiaAt A hA cut.val = 0
        · rw [dite_eq_left hR]
          have hSub := ih ⟨⟨w.candidate.lower, cut.val,
              negInertiaAt A hA cut.val - negInertiaAt A hA w.candidate.lower⟩,
            ⟨cut.property.1, Nat.pos_of_ne_zero hL, w.witness.lowerClear, cut.property.2.2, rfl⟩⟩
          exact orderedInBounds_widen (_root_.le_refl _) cut.property.2.1.le hSub
        · rw [dite_eq_right hR]
          have hSubL := ih ⟨⟨w.candidate.lower, cut.val,
              negInertiaAt A hA cut.val - negInertiaAt A hA w.candidate.lower⟩,
            ⟨cut.property.1, Nat.pos_of_ne_zero hL, w.witness.lowerClear, cut.property.2.2, rfl⟩⟩
          have hSubR := ih ⟨⟨cut.val, w.candidate.upper,
              negInertiaAt A hA w.candidate.upper - negInertiaAt A hA cut.val⟩,
            ⟨cut.property.2.1, Nat.pos_of_ne_zero hR, cut.property.2.2, w.witness.upperClear, rfl⟩⟩
          exact orderedInBounds_append hSubL hSubR

/-- `bisectWindow` preserves the exact multiplicity of the parent window. -/
theorem bisectWindow_multiplicity {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (depth : Nat) (w : CertifiedWindow A hA) :
    windowListMultiplicity (bisectWindow A hA depth w) = w.candidate.multiplicity := by
  induction depth generalizing w with
  | zero => exact Nat.add_zero _
  | succ d ih =>
      unfold bisectWindow
      dsimp only
      let cut := findClearCut A hA w.candidate.lower w.candidate.upper w.witness.ordered
      let μ := cut.val
      have h1 : negInertiaAt A hA w.candidate.lower ≤ negInertiaAt A hA μ :=
        negInertiaAt_mono A hA cut.property.1.le
      have h2 : negInertiaAt A hA μ ≤ negInertiaAt A hA w.candidate.upper :=
        negInertiaAt_mono A hA cut.property.2.1.le
      have hCnt : negInertiaAt A hA w.candidate.upper - negInertiaAt A hA w.candidate.lower =
          w.candidate.multiplicity := w.witness.count_eq
      by_cases hL : negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower = 0
      · rw [dite_eq_left hL, ih]
        change negInertiaAt A hA w.candidate.upper - negInertiaAt A hA μ = w.candidate.multiplicity
        omega0
      · rw [dite_eq_right hL]
        by_cases hR : negInertiaAt A hA w.candidate.upper - negInertiaAt A hA μ = 0
        · rw [dite_eq_left hR, ih]
          change negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower = w.candidate.multiplicity
          omega0
        · rw [dite_eq_right hR, windowListMultiplicity_append, ih, ih]
          change (negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower) +
              (negInertiaAt A hA w.candidate.upper - negInertiaAt A hA μ) = w.candidate.multiplicity
          omega0

/-- `prefixMultiplicity` for `idx ≥ ws.length` equals `windowListMultiplicity ws`. -/
theorem prefixMultiplicity_ge_length {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (ws : List (CertifiedWindow A hA)) {idx : Nat} (hGe : ws.length ≤ idx) :
    prefixMultiplicity ws idx = windowListMultiplicity ws := by
  unfold prefixMultiplicity
  rw [← sumFinNat_windowListMultiplicity ws]
  apply sumFinNat_congr
  intro j
  rw [ite_eq_left (Nat.lt_of_lt_of_le j.isLt hGe)]

/-- `prefixMultiplicity` over `xs ++ ys` splits cleanly at `xs.length`. -/
theorem prefixMultiplicity_append_left {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (xs ys : List (CertifiedWindow A hA)) {idx : Nat} (hLt : idx < xs.length) :
    prefixMultiplicity (xs ++ ys) idx = prefixMultiplicity xs idx := by
  induction xs generalizing idx with
  | nil => exact (Nat.not_lt_zero _ hLt).elim
  | cons x xs ih =>
      unfold prefixMultiplicity
      cases idx with
      | zero =>
          have hL : sumFinNat (fun j : Fin (x :: xs ++ ys).length =>
              if j.val < 0 then ((x :: xs ++ ys)[j.val]).candidate.multiplicity else 0) = 0 :=
            (sumFinNat_congr fun j => ite_eq_right (Nat.not_lt_zero _)).trans sumFinNat_zero
          have hR : sumFinNat (fun j : Fin (x :: xs).length =>
              if j.val < 0 then ((x :: xs)[j.val]).candidate.multiplicity else 0) = 0 :=
            (sumFinNat_congr fun j => ite_eq_right (Nat.not_lt_zero _)).trans sumFinNat_zero
          rw [hL, hR]
      | succ k =>
          have hSub := ih (idx := k) (Nat.lt_of_succ_lt_succ hLt)
          change (if 0 < k + 1 then x.candidate.multiplicity else 0) +
              sumFinNat (fun j : Fin (xs ++ ys).length =>
                if j.succ.val < k + 1 then ((x :: (xs ++ ys))[j.succ.val]).candidate.multiplicity else 0) =
            (if 0 < k + 1 then x.candidate.multiplicity else 0) +
              sumFinNat (fun j : Fin xs.length =>
                if j.succ.val < k + 1 then ((x :: xs)[j.succ.val]).candidate.multiplicity else 0)
          congr 1
          have h1 : sumFinNat (fun j : Fin (xs ++ ys).length =>
              if j.succ.val < k + 1 then ((x :: (xs ++ ys))[j.succ.val]).candidate.multiplicity else 0) =
              prefixMultiplicity (xs ++ ys) k := by
            unfold prefixMultiplicity
            apply sumFinNat_congr
            intro j
            by_cases h : j.val < k
            · rw [ite_eq_left (by change j.val + 1 < k + 1; omega0), ite_eq_left h]; rfl
            · rw [ite_eq_right (by change ¬ j.val + 1 < k + 1; omega0), ite_eq_right h]
          have h2 : sumFinNat (fun j : Fin xs.length =>
              if j.succ.val < k + 1 then ((x :: xs)[j.succ.val]).candidate.multiplicity else 0) =
              prefixMultiplicity xs k := by
            unfold prefixMultiplicity
            apply sumFinNat_congr
            intro j
            by_cases h : j.val < k
            · rw [ite_eq_left (by change j.val + 1 < k + 1; omega0), ite_eq_left h]; rfl
            · rw [ite_eq_right (by change ¬ j.val + 1 < k + 1; omega0), ite_eq_right h]
          rw [h1, h2, hSub]

/-- `prefixMultiplicity` in the right half of `xs ++ ys` adds `windowListMultiplicity xs`. -/
theorem prefixMultiplicity_append_right {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (xs ys : List (CertifiedWindow A hA)) (k : Nat) :
    prefixMultiplicity (xs ++ ys) (xs.length + k) =
      windowListMultiplicity xs + prefixMultiplicity ys k := by
  induction xs with
  | nil =>
      change prefixMultiplicity ys (0 + k) = 0 + prefixMultiplicity ys k
      rw [Nat.zero_add, Nat.zero_add]
  | cons x xs ih =>
      unfold prefixMultiplicity
      change (if 0 < xs.length + 1 + k then x.candidate.multiplicity else 0) +
          sumFinNat (fun j : Fin (xs ++ ys).length =>
            if j.succ.val < xs.length + 1 + k then
              ((x :: (xs ++ ys))[j.succ.val]).candidate.multiplicity else 0) =
        x.candidate.multiplicity + windowListMultiplicity xs + prefixMultiplicity ys k
      have hPos : 0 < xs.length + 1 + k := by omega0
      rw [ite_eq_left hPos]
      have hTail : sumFinNat (fun j : Fin (xs ++ ys).length =>
          if j.succ.val < xs.length + 1 + k then
            ((x :: (xs ++ ys))[j.succ.val]).candidate.multiplicity else 0) =
          prefixMultiplicity (xs ++ ys) (xs.length + k) := by
        unfold prefixMultiplicity
        apply sumFinNat_congr
        intro j
        by_cases h : j.val < xs.length + k
        · rw [ite_eq_left (by change j.val + 1 < xs.length + 1 + k; omega0), ite_eq_left h]; rfl
        · rw [ite_eq_right (by change ¬ j.val + 1 < xs.length + 1 + k; omega0), ite_eq_right h]
      rw [hTail, ih]
      omega0

/-- Axiom-free `getElem` on the left half of `xs ++ ys`. -/
theorem listGetElem_append_left {α : Type u} (xs ys : List α) {i : Nat}
    (hLeft : i < xs.length) (hAll : i < (xs ++ ys).length) :
    (xs ++ ys)[i]'hAll = xs[i]'hLeft := by
  induction xs generalizing i with
  | nil => exact (Nat.not_lt_zero _ hLeft).elim
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ k => exact ih (Nat.lt_of_succ_lt_succ hLeft) (Nat.lt_of_succ_lt_succ hAll)

/-- Axiom-free `getElem` on the right half of `xs ++ ys`. -/
theorem listGetElem_append_right {α : Type u} (xs ys : List α) {i : Nat}
    (hGe : xs.length ≤ i) (hAll : i < (xs ++ ys).length) (hRight : i - xs.length < ys.length) :
    (xs ++ ys)[i]'hAll = ys[i - xs.length]'hRight := by
  induction xs generalizing i with
  | nil =>
      change ys[i]'hAll = ys[i - 0]'hRight
      congr 1
  | cons x xs ih =>
      cases i with
      | zero => exact (Nat.not_succ_le_zero _ hGe).elim
      | succ k =>
          have hGe' : xs.length ≤ k := Nat.le_of_succ_le_succ hGe
          have hAll' : k < (xs ++ ys).length := Nat.lt_of_succ_lt_succ hAll
          have hRight' : k - xs.length < ys.length := by
            have hSub : k + 1 - (xs.length + 1) = k - xs.length := Nat.succ_sub_succ k xs.length
            exact hSub ▸ hRight
          exact (ih hGe' hAll' hRight').trans (by congr 1; exact (Nat.succ_sub_succ k xs.length).symm)

/-- Transport the gap-free cumulative inertia property along a list equality. -/
private theorem gapFree_of_list_eq {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {xs ys : List (CertifiedWindow A hA)} (hEq : xs = ys) {base : Nat}
    (hY : ∀ j : Fin ys.length,
      negInertiaAt A hA (ys[j.val]).candidate.lower = base + prefixMultiplicity ys j.val)
    (i : Fin xs.length) :
    negInertiaAt A hA (xs[i.val]).candidate.lower = base + prefixMultiplicity xs i.val := by
  subst hEq
  exact hY i

/-- Gap-free cumulative inertia invariant for `bisectWindow`. -/
theorem bisectWindow_gapFree {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (depth : Nat) (w : CertifiedWindow A hA) (i : Fin (bisectWindow A hA depth w).length) :
    negInertiaAt A hA ((bisectWindow A hA depth w)[i.val]).candidate.lower =
      negInertiaAt A hA w.candidate.lower + prefixMultiplicity (bisectWindow A hA depth w) i.val := by
  induction depth generalizing w with
  | zero =>
      rcases i with ⟨iv, hiv⟩
      have hEq0 : iv = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hiv)
      subst hEq0
      unfold prefixMultiplicity
      change negInertiaAt A hA w.candidate.lower =
        negInertiaAt A hA w.candidate.lower +
          sumFinNat (fun j : Fin 1 => if j.val < 0 then ([w][j.val]).candidate.multiplicity else 0)
      have hZ : sumFinNat (fun j : Fin 1 => if j.val < 0 then ([w][j.val]).candidate.multiplicity else 0) = 0 :=
        (sumFinNat_congr fun j => ite_eq_right (Nat.not_lt_zero _)).trans sumFinNat_zero
      rw [hZ, Nat.add_zero]
  | succ d ih =>
      let cut := findClearCut A hA w.candidate.lower w.candidate.upper w.witness.ordered
      let μ := cut.val
      have hMono1 : negInertiaAt A hA w.candidate.lower ≤ negInertiaAt A hA μ :=
        negInertiaAt_mono A hA cut.property.1.le
      have hMono2 : negInertiaAt A hA μ ≤ negInertiaAt A hA w.candidate.upper :=
        negInertiaAt_mono A hA cut.property.2.1.le
      have hCnt : negInertiaAt A hA w.candidate.upper - negInertiaAt A hA w.candidate.lower =
          w.candidate.multiplicity := w.witness.count_eq
      have hPos := w.witness.multiplicity_pos
      by_cases hL : negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower = 0
      · have hEqNeg : negInertiaAt A hA μ = negInertiaAt A hA w.candidate.lower := by omega0
        have hRPos : 0 < negInertiaAt A hA w.candidate.upper - negInertiaAt A hA μ := by omega0
        let wR : CertifiedWindow A hA :=
          ⟨⟨μ, w.candidate.upper, negInertiaAt A hA w.candidate.upper - negInertiaAt A hA μ⟩,
            ⟨cut.property.2.1, hRPos, cut.property.2.2, w.witness.upperClear, rfl⟩⟩
        have hDef : bisectWindow A hA (d + 1) w = bisectWindow A hA d wR := by
          conv_lhs => unfold bisectWindow
          dsimp only
          rw [dite_eq_left hL]
        exact gapFree_of_list_eq hDef (fun j => by rw [← hEqNeg]; exact ih wR j) i
      · by_cases hR : negInertiaAt A hA w.candidate.upper - negInertiaAt A hA μ = 0
        · have hLPos : 0 < negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower :=
            Nat.pos_of_ne_zero hL
          let wL : CertifiedWindow A hA :=
            ⟨⟨w.candidate.lower, μ, negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower⟩,
              ⟨cut.property.1, hLPos, w.witness.lowerClear, cut.property.2.2, rfl⟩⟩
          have hDef : bisectWindow A hA (d + 1) w = bisectWindow A hA d wL := by
            conv_lhs => unfold bisectWindow
            dsimp only
            rw [dite_eq_right hL, dite_eq_left hR]
          exact gapFree_of_list_eq hDef (fun j => ih wL j) i
        · have hLPos : 0 < negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower :=
            Nat.pos_of_ne_zero hL
          have hRPos : 0 < negInertiaAt A hA w.candidate.upper - negInertiaAt A hA μ :=
            Nat.pos_of_ne_zero hR
          let wL : CertifiedWindow A hA :=
            ⟨⟨w.candidate.lower, μ, negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower⟩,
              ⟨cut.property.1, hLPos, w.witness.lowerClear, cut.property.2.2, rfl⟩⟩
          let wR : CertifiedWindow A hA :=
            ⟨⟨μ, w.candidate.upper, negInertiaAt A hA w.candidate.upper - negInertiaAt A hA μ⟩,
              ⟨cut.property.2.1, hRPos, cut.property.2.2, w.witness.upperClear, rfl⟩⟩
          have hDef : bisectWindow A hA (d + 1) w =
              bisectWindow A hA d wL ++ bisectWindow A hA d wR := by
            conv_lhs => unfold bisectWindow
            dsimp only
            rw [dite_eq_right hL, dite_eq_right hR]
          let xs := bisectWindow A hA d wL
          let ys := bisectWindow A hA d wR
          refine gapFree_of_list_eq hDef (fun j => ?_) i
          by_cases hLeft : j.val < xs.length
          · have hGetL : (xs ++ ys)[j.val]'j.isLt = xs[j.val]'hLeft :=
              listGetElem_append_left xs ys hLeft j.isLt
            rw [hGetL, prefixMultiplicity_append_left xs ys hLeft]
            exact ih wL ⟨j.val, hLeft⟩
          · have hGe : xs.length ≤ j.val := Nat.le_of_not_lt hLeft
            have hk : j.val - xs.length < ys.length := by
              have hj : j.val < xs.length + ys.length := List.length_append ▸ j.isLt
              omega0
            have hGetR : (xs ++ ys)[j.val]'j.isLt = ys[j.val - xs.length]'hk :=
              listGetElem_append_right xs ys hGe j.isLt hk
            have hIdxEq : j.val = xs.length + (j.val - xs.length) := by omega0
            rw [hGetR]
            conv_rhs => rw [hIdxEq]
            rw [prefixMultiplicity_append_right xs ys (j.val - xs.length)]
            have hSub := ih wR ⟨j.val - xs.length, hk⟩
            have hMultL : windowListMultiplicity xs =
                negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower :=
              bisectWindow_multiplicity A hA d wL
            change negInertiaAt A hA (ys[j.val - xs.length]'hk).candidate.lower = _
            rw [hSub, hMultL]
            change negInertiaAt A hA μ + prefixMultiplicity ys (j.val - xs.length) =
              negInertiaAt A hA w.candidate.lower +
                ((negInertiaAt A hA μ - negInertiaAt A hA w.candidate.lower) +
                  prefixMultiplicity ys (j.val - xs.length))
            omega0

/-- Executable builder for a complete ordered `SpectralPartition A hA` at bisection `depth`. -/
@[expose] def SpectralPartition.prepare {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (depth : Nat) : SpectralPartition A hA :=
  let R := strictSpectralRadius A
  have hRPos := strictSpectralRadius_pos A
  have hNeg := inertiaAt_neg_strictRadius A hA
  have hPos := inertiaAt_pos_strictRadius A hA
  have hLt : -R < R := by
    have hNegLt0 : -R < 0 := by
      have h := neg_lt_neg_direct hRPos
      rw [neg_zero] at h
      exact h
    exact lt_trans hNegLt0 hRPos
  if hn : n = 0 then
    { outerLower := -R
      outerUpper := R
      windows := []
      ordered := hLt.le
      totalMultiplicity := hn.symm
      gapFree := fun i => Fin.elim0 i }
  else
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    let rootWin : CertifiedWindow A hA :=
      ⟨⟨-R, R, n⟩, ⟨hLt, hnPos, hNeg.2, hPos.2, by rw [hPos.1, hNeg.1, Nat.sub_zero]⟩⟩
    { outerLower := -R
      outerUpper := R
      windows := bisectWindow A hA depth rootWin
      ordered := bisectWindow_ordered A hA depth rootWin
      totalMultiplicity := bisectWindow_multiplicity A hA depth rootWin
      gapFree := fun i => by
        have hG := bisectWindow_gapFree A hA depth rootWin i
        change negInertiaAt A hA _ = negInertiaAt A hA (-R) + _ at hG
        rw [hNeg.1, Nat.zero_add] at hG
        exact hG }

/-- Executable builder for the pointwise Hermitian `EigenvalueFibre A hA` at bisection `depth`. -/
@[expose] def EigenvalueFibre.prepare {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (depth : Nat) : EigenvalueFibre A hA :=
  (SpectralPartition.prepare A hA depth).toFibre

/-- Total-multiplicity conservation for `EigenvalueFibre.prepare A hA depth`. -/
theorem EigenvalueFibre.totalMultiplicity_prepare {n : Nat} (A : SquareMatrix Canonical n)
    (hA : IsHermitian A) (depth : Nat) :
    sumFinNat (fun i : Fin (EigenvalueFibre.prepare A hA depth).count =>
      ((EigenvalueFibre.prepare A hA depth).candidate i).multiplicity) = n :=
  (SpectralPartition.prepare A hA depth).totalMultiplicity_fibre

/-! ## 7. Ordinal alignment and `Selection.AlignedSelection` -/

set_option genInjectivity false in
/-- Alignment witness proving that an eigenvalue candidate contains the `k`-th ordered
eigenvalue `λ_k(A)` (0-indexed: `negInertiaAt lower ≤ k < negInertiaAt upper`). -/
structure ContainsOrdinal {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (cand : EigenvalueCandidate) (k : Fin n) : Type where
  /-- The ordinal `k` lies at or above the count of eigenvalues below `cand.lower`. -/
  lower_le : negInertiaAt A hA cand.lower ≤ k.val
  /-- The ordinal `k` lies strictly below the count of eigenvalues below `cand.upper`. -/
  lt_upper : k.val < negInertiaAt A hA cand.upper

constructive_injectivity ContainsOrdinal

/-- Scan an ordered window list to find the index whose cumulative multiplicity interval
contains `k`. -/
@[expose] def findOrdinalIndex {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A} :
    (ws : List (CertifiedWindow A hA)) → (offset k : Nat) →
    offset ≤ k → k < offset + windowListMultiplicity ws →
    { idx : Fin ws.length //
      offset + prefixMultiplicity ws idx.val ≤ k ∧
      k < offset + prefixMultiplicity ws idx.val + (ws[idx.val]).candidate.multiplicity }
  | [], _, _, _, hHi => False.elim (by change _ < _ + 0 at hHi; omega0)
  | w :: ws, offset, k, hLo, hHi =>
      if hIn : k < offset + w.candidate.multiplicity then
        ⟨⟨0, Nat.succ_pos _⟩, by
          have hPref0 : prefixMultiplicity (w :: ws) 0 = 0 := by
            unfold prefixMultiplicity
            exact (sumFinNat_congr fun j => ite_eq_right (Nat.not_lt_zero _)).trans sumFinNat_zero
          rw [hPref0, Nat.add_zero]
          exact ⟨hLo, hIn⟩⟩
      else
        have hGe : offset + w.candidate.multiplicity ≤ k := Nat.le_of_not_lt hIn
        have hHi' : k < (offset + w.candidate.multiplicity) + windowListMultiplicity ws := by
          change k < offset + (w.candidate.multiplicity + windowListMultiplicity ws) at hHi
          omega0
        let sub := findOrdinalIndex ws (offset + w.candidate.multiplicity) k hGe hHi'
        ⟨⟨sub.val.val + 1, Nat.succ_lt_succ sub.val.isLt⟩, by
          have hPrefSucc : prefixMultiplicity (w :: ws) (sub.val.val + 1) =
              w.candidate.multiplicity + prefixMultiplicity ws sub.val.val := by
            unfold prefixMultiplicity
            change (if 0 < sub.val.val + 1 then w.candidate.multiplicity else 0) +
                sumFinNat (fun j : Fin ws.length =>
                  if j.succ.val < sub.val.val + 1 then
                    ((w :: ws)[j.succ.val]).candidate.multiplicity else 0) =
              w.candidate.multiplicity +
                sumFinNat (fun j : Fin ws.length =>
                  if j.val < sub.val.val then (ws[j.val]).candidate.multiplicity else 0)
            rw [ite_eq_left (Nat.succ_pos _)]
            congr 1
            apply sumFinNat_congr
            intro j
            match Nat.lt_or_ge j.val sub.val.val with
            | Or.inl h =>
                have hs : j.succ.val < sub.val.val + 1 := Nat.succ_lt_succ h
                rw [ite_eq_left hs, ite_eq_left h]; rfl
            | Or.inr h =>
                have hs : ¬ j.succ.val < sub.val.val + 1 := Nat.not_lt.mpr (Nat.succ_le_succ h)
                rw [ite_eq_right hs, ite_eq_right (Nat.not_lt.mpr h)]
          rw [hPrefSucc]
          have h1 := sub.property.1
          have h2 := sub.property.2
          have hAssoc : offset + w.candidate.multiplicity + prefixMultiplicity ws sub.val.val =
              offset + (w.candidate.multiplicity + prefixMultiplicity ws sub.val.val) :=
            Nat.add_assoc offset w.candidate.multiplicity (prefixMultiplicity ws sub.val.val)
          exact ⟨hAssoc ▸ h1, hAssoc ▸ h2⟩⟩

/-- Construct a `Relation.Selection.AlignedSelection` picking the unique candidate in `part`
containing the `k`-th ordered eigenvalue `λ_k(A)`. -/
@[expose] def SpectralPartition.selectOrdinal {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} (part : SpectralPartition A hA) (k : Fin n) :
    Selection.AlignedSelection (ContainsOrdinal A hA) part.toFibre :=
  let found := findOrdinalIndex part.windows 0 k.val (Nat.zero_le _)
    (by rw [Nat.zero_add, part.totalMultiplicity]; exact k.isLt)
  { label := found.val
    reference := k
    aligned :=
      { lower_le := by
          have hGap := part.gapFree found.val
          have h1 := found.property.1
          rw [Nat.zero_add] at h1
          exact hGap ▸ h1
        lt_upper := by
          have hGap := part.gapFree found.val
          have h2 := found.property.2
          rw [Nat.zero_add] at h2
          have hCnt := (part.windows[found.val.val]).witness.count_eq
          have hMono := negInertiaAt_mono A hA (part.windows[found.val.val]).witness.ordered.le
          change k.val < prefixMultiplicity part.windows found.val.val +
            (part.windows[found.val.val]).candidate.multiplicity at h2
          have hGap' : negInertiaAt A hA (part.windows[found.val.val]).candidate.lower =
              prefixMultiplicity part.windows found.val.val := hGap
          change k.val < negInertiaAt A hA (part.windows[found.val.val]).candidate.upper
          omega0 } }

end Purelib.LinearAlgebra.SpectralFlow.Branches
