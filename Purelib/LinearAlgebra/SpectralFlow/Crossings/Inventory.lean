module

public import Purelib.LinearAlgebra.SpectralFlow.Crossings.Search
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute
public import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.List.Nodup
import Purelib.Data.List.Range.Basic
import Purelib.Data.List.Range.Nodup
import Purelib.Data.List.Map
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Certified crossing-event inventories, join deduplication, completeness and local telescoping. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Crossings

open Purelib.Data
open Purelib.Algebra.Field (ExplicitField)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical)
open Purelib.Data.Fin (Bijection)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Inverse.Scaled
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Derivative (derivative)

set_option genInjectivity false in
/-- One certified interior transverse zero crossing on `[lower, upper]` of an original piece. -/
structure InteriorCrossing {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece) where
  /-- Left boundary of the isolating crossing cell. -/
  lower : Rational
  /-- Right boundary of the isolating crossing cell. -/
  upper : Rational
  /-- Ordering of the isolating cell boundaries. -/
  ordered : lower ≤ upper
  /-- Certified principal-block transverse crossing model on `[lower, upper]`. -/
  model : TransverseModel piece hermitian lower upper ordered
  /-- Strict positivity of `δ` throughout `[lower, upper]`. -/
  scalarPos : RealPolyPos model.invData.scalar lower upper ordered
  /-- Strict monotonicity of the real factor `q` throughout `[lower, upper]`. -/
  factorMonotone :
    if model.factorRising then RealPolyPos (derivative model.factor) lower upper ordered
    else RealPolyPos (-derivative model.factor) lower upper ordered

constructive_injectivity InteriorCrossing

/-- At every point inside a certified interior crossing cell, `det(H(t)) = 0` implies `q(t) = 0`. -/
theorem InteriorCrossing.factor_zero_of_det_zero {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} (event : InteriorCrossing piece hermitian)
    (t : Rational) (inside : event.lower ≤ t ∧ t ≤ event.upper)
    (detZero : Laplace.scalarDeterminant n (piece.eval t) = 0) :
    event.model.factor.eval ⟨t, 0⟩ = 0 := by
  have dPos := event.scalarPos.pos_at t inside
  have dNe : event.model.invData.scalar.eval ⟨t, 0⟩ ≠ 0 := by
    intro eq0
    have re0 : (event.model.invData.scalar.eval ⟨t, 0⟩).re = 0 := by rw [eq0]; rfl
    rw [re0] at dPos
    exact (by decide : ¬ (0 : Rational) < 0) dPos
  have fact := eval_determinant_factor event.model.bijection event.model.dim_eq piece.entries
    event.model.invData event.model.invProducts event.model.exactDiv ⟨t, 0⟩ dNe
  change (event.model.invData.scalar.eval ⟨t, 0⟩) ^ event.model.multiplicity *
      Laplace.scalarDeterminant n (piece.eval t) = _ at fact
  rw [detZero, mul_zero] at fact
  have rDetNe : Laplace.scalarDeterminant event.model.multiplicity
      (Evaluation.evalMatrix ⟨t, 0⟩ event.model.reduced) ≠ 0 :=
    event.model.reducedClear.determinant_ne_zero_at t inside
  have dDetNe : Laplace.scalarDeterminant event.model.complement
      (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute event.model.bijection piece.entries))) ≠ 0 :=
    event.model.complementClear.determinant_ne_zero_at t inside
  have prodNe : Laplace.scalarDeterminant event.model.multiplicity
      (Evaluation.evalMatrix ⟨t, 0⟩ event.model.reduced) *
      Laplace.scalarDeterminant event.model.complement
        (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute event.model.bijection piece.entries))) ≠ 0 :=
    ExplicitField.mul_ne_zero rDetNe dDetNe
  have qPowZero : (event.model.factor.eval ⟨t, 0⟩) ^ event.model.multiplicity = 0 := by
    have prodZero : (event.model.factor.eval ⟨t, 0⟩) ^ event.model.multiplicity *
        (Laplace.scalarDeterminant event.model.multiplicity
          (Evaluation.evalMatrix ⟨t, 0⟩ event.model.reduced) *
        Laplace.scalarDeterminant event.model.complement
          (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute event.model.bijection piece.entries)))) = 0 := by
      rw [← mul_assoc]
      exact fact.symm
    by_cases hq : (event.model.factor.eval ⟨t, 0⟩) ^ event.model.multiplicity = 0
    · exact hq
    · exact (ExplicitField.mul_ne_zero hq prodNe prodZero).elim
  by_cases hq0 : event.model.factor.eval ⟨t, 0⟩ = 0
  · exact hq0
  · exact (ExplicitField.pow_ne_zero_of_ne_zero hq0 event.model.multiplicity qPowZero).elim

set_option genInjectivity false in
/-- Complete contiguous partition of `[lower, upper]` into gap-clear cells and certified transverse crossing cells. -/
inductive PieceSegment {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece) :
    (lower upper : Rational) → lower ≤ upper → Type where
  /-- A certified gap-clear subinterval containing no zero crossings. -/
  | clear {lower upper : Rational} (ordered : lower ≤ upper)
      (cert : IntervalClearance piece hermitian lower upper ordered) :
      PieceSegment piece hermitian lower upper ordered
  /-- A certified isolating cell containing a transverse zero crossing. -/
  | crossing {lower upper : Rational} (ordered : lower ≤ upper)
      (event : InteriorCrossing piece hermitian)
      (lower_eq : event.lower = lower) (upper_eq : event.upper = upper) :
      PieceSegment piece hermitian lower upper ordered
  /-- Concatenation of two adjacent certified segments sharing a rational boundary `mid`. -/
  | append {lower mid upper : Rational} (ordered : lower ≤ upper)
      (leftOrdered : lower ≤ mid) (rightOrdered : mid ≤ upper)
      (left : PieceSegment piece hermitian lower mid leftOrdered)
      (right : PieceSegment piece hermitian mid upper rightOrdered) :
      PieceSegment piece hermitian lower upper ordered

constructive_injectivity PieceSegment

namespace PieceSegment

/-- Collect all certified interior crossing events in ascending parameter order. -/
@[expose] def events {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    PieceSegment piece hermitian lower upper ordered → List (InteriorCrossing piece hermitian)
  | _, _, _, .clear _ _ => []
  | _, _, _, .crossing _ event _ _ => [event]
  | _, _, _, .append _ _ _ left right => left.events ++ right.events

/-- Collect all certified gap-clear cells covering the complement of crossing events. -/
@[expose] def clearCells {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    PieceSegment piece hermitian lower upper ordered → List (Rational × Rational)
  | _, _, _, .clear _ cert => cert.cells
  | _, _, _, .crossing _ _ _ _ => []
  | _, _, _, .append _ _ _ left right => left.clearCells ++ right.clearCells

/-- Signed spectral flow summed over all certified events in the segment. -/
@[expose] def signedFlow {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    PieceSegment piece hermitian lower upper ordered → Int
  | _, _, _, .clear _ _ => 0
  | _, _, _, .crossing _ event _ _ => event.model.signedJump
  | _, _, _, .append _ _ _ left right => left.signedFlow + right.signedFlow

/-- The segment signed flow equals the sum of `signedJump` over its ordered `events` list. -/
theorem signedFlow_eq_events_sum {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : PieceSegment piece hermitian lower upper ordered) :
    seg.signedFlow = (seg.events.map fun e => e.model.signedJump).foldl (· + ·) 0 := by
  have foldAdd : ∀ (xs : List Int) (a : Int), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => intro a; change a = a + 0; omega0
    | cons h t ih =>
        intro a
        change t.foldl (· + ·) (a + h) = a + t.foldl (· + ·) (0 + h)
        rw [ih (a + h), ih (0 + h)]
        omega0
  have foldAppend : ∀ (xs ys : List Int),
      (xs ++ ys).foldl (· + ·) 0 = xs.foldl (· + ·) 0 + ys.foldl (· + ·) 0 := by
    intro xs ys
    rw [Purelib.Data.List.Fold.foldl_append, foldAdd ys]
  induction seg with
  | clear _ _ => rfl
  | crossing _ event _ _ =>
      change event.model.signedJump = 0 + event.model.signedJump
      omega0
  | append _ _ _ left right ihLeft ihRight =>
      change left.signedFlow + right.signedFlow =
        ((left.events ++ right.events).map fun e => e.model.signedJump).foldl (· + ·) 0
      rw [Purelib.Data.List.Map.map_append, foldAppend, ← ihLeft, ← ihRight]

/-- Telescoping law: `seg.signedFlow = negInertia(H(lower)) - negInertia(H(upper))`. -/
theorem signedFlow_eq_inertia_diff {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : PieceSegment piece hermitian lower upper ordered) :
    seg.signedFlow =
      ((Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.negative : Int) -
        ((Diagonalization.build (piece.eval upper)
          (piece.eval_hermitian hermitian upper)).signCounts.negative : Int) := by
  induction seg with
  | @clear l u ord cert =>
      have eqCounts := cert.signCounts_endpoints
      change (0 : Int) = _
      rw [eqCounts]
      omega0
  | @crossing l u ord event lEq uEq =>
      subst lEq
      subst uEq
      exact event.model.local_jump.symm
  | @append l m u ord _ _ left right ihLeft ihRight =>
      change left.signedFlow + right.signedFlow = _
      rw [ihLeft, ihRight]
      omega0

/-- Completeness: every singular point `t ∈ [lower, upper]` belongs to a listed event and zeros its factor. -/
theorem completeness {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : PieceSegment piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper)
    (detZero : Laplace.scalarDeterminant n (piece.eval t) = 0) :
    ∃ event ∈ seg.events, event.lower ≤ t ∧ t ≤ event.upper ∧ event.model.factor.eval ⟨t, 0⟩ = 0 := by
  induction seg with
  | @clear l u ord cert =>
      exact (cert.determinant_ne_zero_at t inside detZero).elim
  | @crossing l u ord event lEq uEq =>
      have tIn : event.lower ≤ t ∧ t ≤ event.upper := by
        rw [lEq, uEq]; exact inside
      exact ⟨event, List.Mem.head _, tIn.1, tIn.2, event.factor_zero_of_det_zero t tIn detZero⟩
  | @append l m u ord _ _ left right ihLeft ihRight =>
      have memLeft : ∀ {α : Type _} {a : α} {xs ys : List α}, a ∈ xs → a ∈ xs ++ ys := by
        intro α a xs ys h
        induction xs with
        | nil => cases h
        | cons x tx ih =>
            cases h with
            | head => exact List.Mem.head _
            | tail _ ht => exact List.Mem.tail _ (ih ht)
      have memRight : ∀ {α : Type _} {a : α} {xs ys : List α}, a ∈ ys → a ∈ xs ++ ys := by
        intro α a xs ys h
        induction xs with
        | nil => exact h
        | cons _ tx ih => exact List.Mem.tail _ ih
      by_cases hLeft : t ≤ m
      · obtain ⟨ev, mem, b1, b2, hq⟩ := ihLeft ⟨inside.1, hLeft⟩
        exact ⟨ev, memLeft mem, b1, b2, hq⟩
      · obtain ⟨ev, mem, b1, b2, hq⟩ := ihRight ⟨(lt_of_not_ge_direct hLeft).le, inside.2⟩
        exact ⟨ev, memRight mem, b1, b2, hq⟩

/-- Every certified `PieceSegment` has zero Hermitian nullity at its left endpoint. -/
theorem start_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : PieceSegment piece hermitian lower upper ordered) :
    (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.zero = 0 := by
  induction seg with
  | @clear l u ord cert => exact cert.zero_count_at l ⟨Basic.le_refl _, ord⟩
  | @crossing l u ord event lEq uEq =>
      subst lEq; subst uEq
      exact event.model.lower_zero_eq_zero
  | @append l m u ord _ _ left _ ihLeft _ => exact ihLeft

/-- Every certified `PieceSegment` has zero Hermitian nullity at its right endpoint. -/
theorem stop_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : PieceSegment piece hermitian lower upper ordered) :
    (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.zero = 0 := by
  induction seg with
  | @clear l u ord cert => exact cert.zero_count_at u ⟨ord, Basic.le_refl _⟩
  | @crossing l u ord event lEq uEq =>
      subst lEq; subst uEq
      exact event.model.upper_zero_eq_zero
  | @append l m u ord _ _ _ right _ ihRight => exact ihRight

end PieceSegment

/-- Linear polynomial `X - c` with real root at rational `c`. -/
@[expose] def linearRealFactor (c : Rational) : Poly :=
  ⟨[(1 : Canonical), ⟨-c, 0⟩]⟩

/-- Evaluating `linearRealFactor c` at `z` yields `z - ⟨c, 0⟩`. -/
theorem eval_linearRealFactor (c : Rational) (z : Canonical) :
    (linearRealFactor c).eval z = z - ⟨c, 0⟩ := by
  unfold linearRealFactor DensePolynomial.eval
  change ((0 * z + 1) * z + ⟨-c, 0⟩) = z - ⟨c, 0⟩
  apply Gaussian.Basic.ext
  · change ((0 * z.re - 0 * z.im + 1) * z.re - (0 * z.im + 0 * z.re + 0) * z.im) + -c = z.re - c
    ring1
  · change ((0 * z.re - 0 * z.im + 1) * z.im + (0 * z.im + 0 * z.re + 0) * z.re) + 0 = z.im - 0
    ring1

/-- `linearRealFactor c` is real-valued on the real line. -/
theorem isRealPoly_linearRealFactor (c : Rational) : IsRealPoly (linearRealFactor c) := by
  unfold IsRealPoly linearRealFactor Conjugate.polynomial
  have conj1 : Canonical.conj (1 : Canonical) = 1 := by decide +kernel
  have conjC : Canonical.conj (⟨-c, 0⟩ : Canonical) = ⟨-c, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · exact neg_zero
  change (({ coeffs := [1, ⟨-c, 0⟩] } : Poly) -
    ({ coeffs := [Canonical.conj 1, Canonical.conj ⟨-c, 0⟩] } : Poly)).isZero = true
  rw [conj1, conjC]
  have addNeg1 : (1 : Canonical) + -(1 : Canonical) = 0 := add_neg_cancel _
  have addNeg2 : (⟨-c, 0⟩ : Canonical) + -(⟨-c, 0⟩ : Canonical) = 0 := add_neg_cancel _
  change (DensePolynomial.normalize ⟨[(1 : Canonical) + -(1 : Canonical),
    (⟨-c, 0⟩ : Canonical) + -(⟨-c, 0⟩ : Canonical)]⟩).isZero = true
  rw [addNeg1, addNeg2]
  rfl

set_option genInjectivity false in
/-- One certified deduplicated transverse zero crossing at a piece join `t_join = leftPiece.stop = rightPiece.start`.

Retains BOTH original incident pieces (`leftPiece`, `rightPiece`), a shared principal-block decomposition
`(k, d, bijection)` valid at the common singular matrix `H_L(t_join) = H_R(t_join)`, certified left/right
Schur reductions by `X - t_join` on `[leftCut, t_join]` and `[t_join, rightCut]`, and proved exact kernel-derivative
agreement `δ_R(t_join) R_L(t_join) = δ_L(t_join) R_R(t_join)`. -/
structure JoinCrossingModel {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ row column, leftPiece.eval leftPiece.stop row column =
      rightPiece.eval rightPiece.start row column) where
  /-- Left isolating cut inside `leftPiece`. -/
  leftCut : Rational
  /-- Right isolating cut inside `rightPiece`. -/
  rightCut : Rational
  /-- Ordering on the left piece: `leftPiece.start ≤ leftCut < leftPiece.stop`. -/
  leftCut_ge : leftPiece.start ≤ leftCut
  /-- Strict separation before the join. -/
  leftCut_lt : leftCut < leftPiece.stop
  /-- Strict separation after the join. -/
  rightCut_gt : rightPiece.start < rightCut
  /-- Ordering on the right piece: `rightCut ≤ rightPiece.stop`. -/
  rightCut_le : rightCut ≤ rightPiece.stop
  /-- Shared crossing multiplicity `k > 0`. -/
  multiplicity : Nat
  /-- Positive multiplicity proof. -/
  multiplicity_pos : 0 < multiplicity
  /-- Shared complementary invertible block dimension `d`. -/
  complement : Nat
  /-- Partition dimension equality `k + d = n`. -/
  dim_eq : multiplicity + complement = n
  /-- Shared index bijection placing the vanishing block first on both pieces. -/
  bijection : Bijection (multiplicity + complement) n
  /-- Left complementary scaled inverse `(δ_L, M_L)`. -/
  leftInvData : Basic.ScaledInverseData Canonical complement
  /-- Left complementary scaled inverse certificate. -/
  leftInvProducts : Coefficients.Products (blockBB (polyPermute bijection leftPiece.entries)) leftInvData
  /-- Real-valued scalar polynomial proof for `δ_L`. -/
  leftScalarReal : IsRealPoly leftInvData.scalar
  /-- Strict positivity of `δ_L` throughout `[leftCut, leftPiece.stop]`. -/
  leftScalarPos : RealPolyPos leftInvData.scalar leftCut leftPiece.stop leftCut_lt.le
  /-- Left reduced crossing matrix `R_L` satisfying `N_L = (X - t_join) * R_L`. -/
  leftReduced : PolyMatrix multiplicity
  /-- Exact division proof on the left piece. -/
  leftExactDiv : ExactPolyMatrixDiv
    (polySchurNumerator (polyPermute bijection leftPiece.entries) leftInvData)
    (linearRealFactor leftPiece.stop) leftReduced
  /-- Hermitian certificate for `R_L`. -/
  leftReducedHermitian : CoefficientHermitian ⟨leftPiece.start, leftPiece.stop, leftReduced⟩
  /-- Constant-inertia clearance of `D_L` on `[leftCut, leftPiece.stop]`. -/
  leftComplementClear : IntervalClearance
    ⟨leftPiece.start, leftPiece.stop, blockBB (polyPermute bijection leftPiece.entries)⟩
    (blockBB_hermitian (polyPermute_hermitian bijection leftHerm)) leftCut leftPiece.stop leftCut_lt.le
  /-- Constant-inertia clearance of `R_L` on `[leftCut, leftPiece.stop]`. -/
  leftReducedClear : IntervalClearance
    ⟨leftPiece.start, leftPiece.stop, leftReduced⟩ leftReducedHermitian leftCut leftPiece.stop leftCut_lt.le
  /-- Right complementary scaled inverse `(δ_R, M_R)`. -/
  rightInvData : Basic.ScaledInverseData Canonical complement
  /-- Right complementary scaled inverse certificate. -/
  rightInvProducts : Coefficients.Products (blockBB (polyPermute bijection rightPiece.entries)) rightInvData
  /-- Real-valued scalar polynomial proof for `δ_R`. -/
  rightScalarReal : IsRealPoly rightInvData.scalar
  /-- Strict positivity of `δ_R` throughout `[rightPiece.start, rightCut]`. -/
  rightScalarPos : RealPolyPos rightInvData.scalar rightPiece.start rightCut rightCut_gt.le
  /-- Right reduced crossing matrix `R_R` satisfying `N_R = (X - t_join) * R_R`. -/
  rightReduced : PolyMatrix multiplicity
  /-- Exact division proof on the right piece. -/
  rightExactDiv : ExactPolyMatrixDiv
    (polySchurNumerator (polyPermute bijection rightPiece.entries) rightInvData)
    (linearRealFactor rightPiece.start) rightReduced
  /-- Hermitian certificate for `R_R`. -/
  rightReducedHermitian : CoefficientHermitian ⟨rightPiece.start, rightPiece.stop, rightReduced⟩
  /-- Constant-inertia clearance of `D_R` on `[rightPiece.start, rightCut]`. -/
  rightComplementClear : IntervalClearance
    ⟨rightPiece.start, rightPiece.stop, blockBB (polyPermute bijection rightPiece.entries)⟩
    (blockBB_hermitian (polyPermute_hermitian bijection rightHerm)) rightPiece.start rightCut rightCut_gt.le
  /-- Constant-inertia clearance of `R_R` on `[rightPiece.start, rightCut]`. -/
  rightReducedClear : IntervalClearance
    ⟨rightPiece.start, rightPiece.stop, rightReduced⟩ rightReducedHermitian rightPiece.start rightCut rightCut_gt.le
  /-- Exact normalized kernel-derivative crossing-form agreement at the join:
  `δ_R(t_join) R_L(t_join) = δ_L(t_join) R_R(t_join)`. -/
  kernelDerivativeAgrees :
    SquareMatrix.Arithmetic.scale (rightInvData.scalar.eval ⟨rightPiece.start, 0⟩)
      (Evaluation.evalMatrix ⟨leftPiece.stop, 0⟩ leftReduced) =
    SquareMatrix.Arithmetic.scale (leftInvData.scalar.eval ⟨leftPiece.stop, 0⟩)
      (Evaluation.evalMatrix ⟨rightPiece.start, 0⟩ rightReduced)

constructive_injectivity JoinCrossingModel

namespace JoinCrossingModel

/-- Retained Hermitian diagonalization of the right reduced crossing matrix `R_R` at the join. -/
@[expose] def reducedDiag {n : Nat} {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries) :
    Diagonalization (RawPiece.eval ⟨rightPiece.start, rightPiece.stop, model.rightReduced⟩ rightPiece.start) :=
  Diagonalization.build _ (RawPiece.eval_hermitian _ model.rightReducedHermitian rightPiece.start)

/-- Upward crossing count at the join (`pos(R_R(t_join))`). -/
@[expose] def upward {n : Nat} {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries) : Nat :=
  model.reducedDiag.signCounts.positive

/-- Downward crossing count at the join (`neg(R_R(t_join))`). -/
@[expose] def downward {n : Nat} {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries) : Nat :=
  model.reducedDiag.signCounts.negative

/-- Signed spectral flow jump across the join (`upward - downward`). -/
@[expose] def signedJump {n : Nat} {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries) : Int :=
  (model.upward : Int) - (model.downward : Int)

/-- Upward and downward counts at the join sum to the crossing multiplicity `k`. -/
theorem upward_add_downward {n : Nat} {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries) :
    model.upward + model.downward = model.multiplicity := by
  have zeroEq : model.reducedDiag.signCounts.zero = 0 :=
    model.rightReducedClear.zero_count_at rightPiece.start ⟨Basic.le_refl _, model.rightCut_gt.le⟩
  have total := model.reducedDiag.signCounts_total
  unfold upward downward
  omega0

/-- Local inertia jump across the join: `neg(H_L(leftCut)) - neg(H_R(rightCut)) = upward - downward`. -/
theorem local_jump {n : Nat} {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries) :
    ((Diagonalization.build (leftPiece.eval model.leftCut)
        (leftPiece.eval_hermitian leftHerm model.leftCut)).signCounts.negative : Int) -
      ((Diagonalization.build (rightPiece.eval model.rightCut)
        (rightPiece.eval_hermitian rightHerm model.rightCut)).signCounts.negative : Int) =
      model.signedJump := by
  -- Helper: decompose signCounts of a piece at a point `t` with `δ(t) > 0` and `q(t) < 0` or `q(t) > 0`
  have auxDecomp : ∀ (p : RawPiece n) (hP : CoefficientHermitian p)
      (invD : Basic.ScaledInverseData Canonical model.complement)
      (invP : Coefficients.Products (blockBB (polyPermute model.bijection p.entries)) invD)
      (sReal : IsRealPoly invD.scalar) (q : Poly) (qReal : IsRealPoly q)
      (red : PolyMatrix model.multiplicity)
      (div : ExactPolyMatrixDiv (polySchurNumerator (polyPermute model.bijection p.entries) invD) q red)
      (rHerm : CoefficientHermitian ⟨p.start, p.stop, red⟩) (t : Rational)
      (dPos : 0 < (invD.scalar.eval ⟨t, 0⟩).re),
      let dPiece : RawPiece model.complement :=
        ⟨p.start, p.stop, blockBB (polyPermute model.bijection p.entries)⟩
      let dHerm := blockBB_hermitian (polyPermute_hermitian model.bijection hP)
      let rPiece : RawPiece model.multiplicity := ⟨p.start, p.stop, red⟩
      let hD := Diagonalization.build (p.eval t) (p.eval_hermitian hP t)
      let dD := Diagonalization.build (dPiece.eval t) (dPiece.eval_hermitian dHerm t)
      let rD := Diagonalization.build (rPiece.eval t) (rPiece.eval_hermitian rHerm t)
      (0 < (q.eval ⟨t, 0⟩).re → hD.signCounts = SignCounts.add rD.signCounts dD.signCounts) ∧
      ((q.eval ⟨t, 0⟩).re < 0 → hD.signCounts = SignCounts.add
        ⟨rD.signCounts.negative, rD.signCounts.positive, rD.signCounts.zero⟩ dD.signCounts) := by
    intro p hP invD invP sReal q qReal red div rHerm t dPos
    -- Construct a single-point TransverseModel? No, reuse the exact same Schur proof directly!
    let permPiece : RawPiece (model.multiplicity + model.complement) :=
      ⟨p.start, p.stop, polyPermute model.bijection p.entries⟩
    let permHerm := polyPermute_hermitian model.bijection hP
    let dPiece : RawPiece model.complement := ⟨p.start, p.stop, blockBB permPiece.entries⟩
    let dHerm := blockBB_hermitian permHerm
    let rPiece : RawPiece model.multiplicity := ⟨p.start, p.stop, red⟩
    let hD := Diagonalization.build (p.eval t) (p.eval_hermitian hP t)
    let dD := Diagonalization.build (dPiece.eval t) (dPiece.eval_hermitian dHerm t)
    let rD := Diagonalization.build (rPiece.eval t) (rPiece.eval_hermitian rHerm t)
    have deltaEq : invD.scalar.eval ⟨t, 0⟩ = ⟨(invD.scalar.eval ⟨t, 0⟩).re, 0⟩ := sReal.eval_eq_real t
    have deltaNe : invD.scalar.eval ⟨t, 0⟩ ≠ 0 := by
      intro eq0; have re0 : (invD.scalar.eval ⟨t, 0⟩).re = 0 := by rw [eq0]; rfl
      rw [re0] at dPos; exact (by decide : ¬ (0 : Rational) < 0) dPos
    have qEq : q.eval ⟨t, 0⟩ = ⟨(q.eval ⟨t, 0⟩).re, 0⟩ := qReal.eval_eq_real t
    let spec := invP.specializations ⟨t, 0⟩
    let scaledInv : Matrix.Inverse.Scaled.Basic.ScaledInverse (dPiece.eval t) :=
      ⟨invD.scalar.eval ⟨t, 0⟩, Evaluation.evalMatrix ⟨t, 0⟩ invD.inverse, spec.1, spec.2⟩
    let unitInv := scaledInv.normalize deltaNe
    let aaMat := Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permPiece.entries)
    let abMat := evalRect ⟨t, 0⟩ (blockAB permPiece.entries)
    let schurMat : SquareMatrix Canonical model.multiplicity :=
      Rectangular.ofFn fun i j =>
        aaMat i j - Rectangular.mul abMat (Rectangular.mul unitInv.inverse (rectangularAdjoint abMat)) i j
    have aaHerm : IsHermitian aaMat :=
      RawPiece.eval_hermitian ⟨p.start, p.stop, blockAA permPiece.entries⟩ (blockAA_hermitian permHerm) t
    have schurHerm : IsHermitian schurMat :=
      blockSchur_hermitian aaMat abMat (dPiece.eval t) aaHerm (dPiece.eval_hermitian dHerm t) unitInv rfl
    let schurDiag := Diagonalization.build schurMat schurHerm
    have permEq : permPiece.eval t = permuteMatrix model.bijection (p.eval t) :=
      evalMatrix_polyPermute model.bijection p.entries ⟨t, 0⟩
    have permBlocks : permPiece.eval t = Blocks.block aaMat abMat (rectangularAdjoint abMat) (dPiece.eval t) := by
      have b := evalMatrix_blocks ⟨t, 0⟩ permPiece.entries
      rw [eval_blockBA_eq_adjoint_blockAB permHerm t] at b
      exact b
    let permDiag := Diagonalization.build (Blocks.block aaMat abMat (rectangularAdjoint abMat) (dPiece.eval t))
      (permBlocks ▸ permPiece.eval_hermitian permHerm t)
    have hPermCounts : hD.signCounts = permDiag.signCounts := by
      have pEq : permuteMatrix model.bijection (p.eval t) =
          Blocks.block aaMat abMat (rectangularAdjoint abMat) (dPiece.eval t) := permEq.symm.trans permBlocks
      have c1 := Diagonalization.signCounts_permute model.bijection model.dim_eq
        (p.eval_hermitian hP t) hD (pEq.symm ▸ permDiag)
      have transp : ∀ {A B : SquareMatrix Canonical (model.multiplicity + model.complement)}
          (eq : A = B) (d : Diagonalization A), (eq ▸ d).signCounts = d.signCounts := by
        intro A B eq d; cases eq; rfl
      rw [transp pEq.symm permDiag] at c1
      exact c1.symm
    have schurSplit : permDiag.signCounts = SignCounts.add schurDiag.signCounts dD.signCounts :=
      Diagonalization.signCounts_blockSchur aaMat abMat (dPiece.eval t) aaHerm
        (dPiece.eval_hermitian dHerm t) unitInv rfl permDiag schurDiag dD
    have scaleRel : SquareMatrix.Arithmetic.scale (⟨(invD.scalar.eval ⟨t, 0⟩).re, 0⟩ : Canonical) schurMat =
        SquareMatrix.Arithmetic.scale (⟨(q.eval ⟨t, 0⟩).re, 0⟩ : Canonical) (rPiece.eval t) := by
      have s1 := eval_polySchurNumerator permPiece.entries invD invP ⟨t, 0⟩ deltaNe
      rw [eval_blockBA_eq_adjoint_blockAB permHerm t] at s1
      have s2 := div.eval_eq ⟨t, 0⟩
      rw [← deltaEq, ← qEq]
      exact s1.symm.trans s2
    have schurCountEq := Diagonalization.signCounts_scale_pos schurHerm dPos schurDiag
      (Diagonalization.build _ (isHermitian_scale_real schurHerm (invD.scalar.eval ⟨t, 0⟩).re))
    have sameScaled : ∀ (hA : IsHermitian _) (hB : IsHermitian _),
        (Diagonalization.build
          (SquareMatrix.Arithmetic.scale (⟨(invD.scalar.eval ⟨t, 0⟩).re, 0⟩ : Canonical) schurMat) hA).signCounts =
        (Diagonalization.build
          (SquareMatrix.Arithmetic.scale (⟨(q.eval ⟨t, 0⟩).re, 0⟩ : Canonical) (rPiece.eval t)) hB).signCounts :=
      fun hA hB => signCounts_eq_of_matrix_eq scaleRel hA hB
    constructor
    · intro qPos
      have rScale := Diagonalization.signCounts_scale_pos (rPiece.eval_hermitian rHerm t) qPos rD
        (Diagonalization.build _ (isHermitian_scale_real (rPiece.eval_hermitian rHerm t) _))
      rw [hPermCounts, schurSplit, ← schurCountEq,
        sameScaled (isHermitian_scale_real schurHerm _) (isHermitian_scale_real (rPiece.eval_hermitian rHerm t) _),
        rScale]
    · intro qNeg
      have rScale := Diagonalization.signCounts_scale_neg (rPiece.eval_hermitian rHerm t) qNeg rD
        (Diagonalization.build _ (isHermitian_scale_real (rPiece.eval_hermitian rHerm t) _))
      rw [hPermCounts, schurSplit, ← schurCountEq,
        sameScaled (isHermitian_scale_real schurHerm _) (isHermitian_scale_real (rPiece.eval_hermitian rHerm t) _),
        rScale]
  -- Left decomposition at `leftCut` where `leftCut - leftPiece.stop < 0`:
  have leftQNeg : ((linearRealFactor leftPiece.stop).eval ⟨model.leftCut, 0⟩).re < 0 := by
    rw [eval_linearRealFactor]
    change model.leftCut - leftPiece.stop < 0
    have h := sub_lt_sub_right_direct model.leftCut_lt leftPiece.stop
    rw [sub_self] at h
    exact h
  have leftDecomp := (auxDecomp leftPiece leftHerm model.leftInvData model.leftInvProducts model.leftScalarReal
    (linearRealFactor leftPiece.stop) (isRealPoly_linearRealFactor leftPiece.stop) model.leftReduced
    model.leftExactDiv model.leftReducedHermitian model.leftCut
    (model.leftScalarPos.pos_at model.leftCut ⟨Basic.le_refl _, model.leftCut_lt.le⟩)).2 leftQNeg
  -- Right decomposition at `rightCut` where `rightCut - rightPiece.start > 0`:
  have rightQPos : 0 < ((linearRealFactor rightPiece.start).eval ⟨model.rightCut, 0⟩).re := by
    rw [eval_linearRealFactor]
    change 0 < model.rightCut - rightPiece.start
    exact sub_pos_direct model.rightCut_gt
  have rightDecomp := (auxDecomp rightPiece rightHerm model.rightInvData model.rightInvProducts model.rightScalarReal
    (linearRealFactor rightPiece.start) (isRealPoly_linearRealFactor rightPiece.start) model.rightReduced
    model.rightExactDiv model.rightReducedHermitian model.rightCut
    (model.rightScalarPos.pos_at model.rightCut ⟨model.rightCut_gt.le, Basic.le_refl _⟩)).1 rightQPos
  -- Constant inertia of D_L on [leftCut, leftPiece.stop] and D_R on [rightPiece.start, rightCut]
  have dLConst := model.leftComplementClear.signCounts_endpoints
  have dRConst := model.rightComplementClear.signCounts_endpoints
  -- At the join, D_L(leftPiece.stop) = D_R(rightPiece.start)
  have dJoinEq :
      (RawPiece.eval ⟨leftPiece.start, leftPiece.stop,
          blockBB (polyPermute model.bijection leftPiece.entries)⟩ leftPiece.stop) =
      (RawPiece.eval ⟨rightPiece.start, rightPiece.stop,
          blockBB (polyPermute model.bijection rightPiece.entries)⟩ rightPiece.start) := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [RawPiece.eval, RawPiece.eval, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply,
      blockBB, blockBB, SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply,
      polyPermute, polyPermute, SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
    have je := joinEntries (model.bijection.forward (Fin.natAdd model.multiplicity r))
      (model.bijection.forward (Fin.natAdd model.multiplicity c))
    rw [RawPiece.eval, RawPiece.eval, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply] at je
    exact je
  have dJoinCounts :
      (Diagonalization.build
        (RawPiece.eval ⟨leftPiece.start, leftPiece.stop,
          blockBB (polyPermute model.bijection leftPiece.entries)⟩ leftPiece.stop)
        (RawPiece.eval_hermitian _ (blockBB_hermitian (polyPermute_hermitian model.bijection leftHerm))
          leftPiece.stop)).signCounts =
      (Diagonalization.build
        (RawPiece.eval ⟨rightPiece.start, rightPiece.stop,
          blockBB (polyPermute model.bijection rightPiece.entries)⟩ rightPiece.start)
        (RawPiece.eval_hermitian _ (blockBB_hermitian (polyPermute_hermitian model.bijection rightHerm))
          rightPiece.start)).signCounts :=
    signCounts_eq_of_matrix_eq dJoinEq _ _
  -- Constant inertia of R_L and R_R, and equality at the join via `kernelDerivativeAgrees`!
  have rLConst := model.leftReducedClear.signCounts_endpoints
  have rRConst := model.rightReducedClear.signCounts_endpoints
  have rJoinCounts :
      (Diagonalization.build
        (RawPiece.eval ⟨leftPiece.start, leftPiece.stop, model.leftReduced⟩ leftPiece.stop)
        (RawPiece.eval_hermitian _ model.leftReducedHermitian leftPiece.stop)).signCounts =
      (Diagonalization.build
        (RawPiece.eval ⟨rightPiece.start, rightPiece.stop, model.rightReduced⟩ rightPiece.start)
        (RawPiece.eval_hermitian _ model.rightReducedHermitian rightPiece.start)).signCounts := by
    have dLPos := model.leftScalarPos.pos_at leftPiece.stop ⟨model.leftCut_lt.le, Basic.le_refl _⟩
    have dRPos := model.rightScalarPos.pos_at rightPiece.start ⟨Basic.le_refl _, model.rightCut_gt.le⟩
    have dLEq := model.leftScalarReal.eval_eq_real leftPiece.stop
    have dREq := model.rightScalarReal.eval_eq_real rightPiece.start
    have kAgree := model.kernelDerivativeAgrees
    rw [dLEq, dREq] at kAgree
    have hRL := RawPiece.eval_hermitian ⟨leftPiece.start, leftPiece.stop, model.leftReduced⟩
      model.leftReducedHermitian leftPiece.stop
    have hRR := RawPiece.eval_hermitian ⟨rightPiece.start, rightPiece.stop, model.rightReduced⟩
      model.rightReducedHermitian rightPiece.start
    have sL := Diagonalization.signCounts_scale_pos hRL dRPos
      (Diagonalization.build _ hRL)
      (Diagonalization.build _ (isHermitian_scale_real hRL _))
    have sR := Diagonalization.signCounts_scale_pos hRR dLPos
      (Diagonalization.build _ hRR)
      (Diagonalization.build _ (isHermitian_scale_real hRR _))
    exact sL.symm.trans ((signCounts_eq_of_matrix_eq kAgree _ _).trans sR)
  rw [leftDecomp, rightDecomp]
  unfold SignCounts.add signedJump upward downward reducedDiag
  dsimp only
  rw [← dLConst, dJoinCounts, ← dRConst, ← rLConst, rJoinCounts, ← rRConst]
  omega0

/-- Inside `[leftCut, leftPiece.stop]`, the only singular point of `leftPiece` is the join itself. -/
theorem left_only_join_singular {n : Nat} {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
    (t : Rational) (inside : model.leftCut ≤ t ∧ t ≤ leftPiece.stop)
    (detZero : Laplace.scalarDeterminant n (leftPiece.eval t) = 0) :
    t = leftPiece.stop := by
  have dPos := model.leftScalarPos.pos_at t inside
  have dNe : model.leftInvData.scalar.eval ⟨t, 0⟩ ≠ 0 := by
    intro eq0; have re0 : (model.leftInvData.scalar.eval ⟨t, 0⟩).re = 0 := by rw [eq0]; rfl
    rw [re0] at dPos; exact (by decide : ¬ (0 : Rational) < 0) dPos
  have fact := eval_determinant_factor model.bijection model.dim_eq leftPiece.entries
    model.leftInvData model.leftInvProducts model.leftExactDiv ⟨t, 0⟩ dNe
  change (model.leftInvData.scalar.eval ⟨t, 0⟩) ^ model.multiplicity *
      Laplace.scalarDeterminant n (leftPiece.eval t) = _ at fact
  rw [detZero, mul_zero] at fact
  have rDetNe := model.leftReducedClear.determinant_ne_zero_at t inside
  have dDetNe := model.leftComplementClear.determinant_ne_zero_at t inside
  have prodNe := ExplicitField.mul_ne_zero rDetNe dDetNe
  have qZero : (linearRealFactor leftPiece.stop).eval ⟨t, 0⟩ = 0 := by
    by_cases hq : (linearRealFactor leftPiece.stop).eval ⟨t, 0⟩ = 0
    · exact hq
    · have powNe := ExplicitField.pow_ne_zero_of_ne_zero hq model.multiplicity
      have prodZero : (linearRealFactor leftPiece.stop).eval ⟨t, 0⟩ ^ model.multiplicity *
          (Laplace.scalarDeterminant model.multiplicity (Evaluation.evalMatrix ⟨t, 0⟩ model.leftReduced) *
          Laplace.scalarDeterminant model.complement
            (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute model.bijection leftPiece.entries)))) = 0 := by
        rw [← mul_assoc]; exact fact.symm
      exact (ExplicitField.mul_ne_zero powNe prodNe prodZero).elim
  rw [eval_linearRealFactor] at qZero
  have reZero := congrArg Canonical.re qZero
  change t - leftPiece.stop = 0 at reZero
  calc
    t = (t - leftPiece.stop) + leftPiece.stop := by ring1
    _ = 0 + leftPiece.stop := by rw [reZero]
    _ = leftPiece.stop := zero_add _

/-- Inside `[rightPiece.start, rightCut]`, the only singular point of `rightPiece` is the join itself. -/
theorem right_only_join_singular {n : Nat} {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
    (t : Rational) (inside : rightPiece.start ≤ t ∧ t ≤ model.rightCut)
    (detZero : Laplace.scalarDeterminant n (rightPiece.eval t) = 0) :
    t = rightPiece.start := by
  have dPos := model.rightScalarPos.pos_at t inside
  have dNe : model.rightInvData.scalar.eval ⟨t, 0⟩ ≠ 0 := by
    intro eq0; have re0 : (model.rightInvData.scalar.eval ⟨t, 0⟩).re = 0 := by rw [eq0]; rfl
    rw [re0] at dPos; exact (by decide : ¬ (0 : Rational) < 0) dPos
  have fact := eval_determinant_factor model.bijection model.dim_eq rightPiece.entries
    model.rightInvData model.rightInvProducts model.rightExactDiv ⟨t, 0⟩ dNe
  change (model.rightInvData.scalar.eval ⟨t, 0⟩) ^ model.multiplicity *
      Laplace.scalarDeterminant n (rightPiece.eval t) = _ at fact
  rw [detZero, mul_zero] at fact
  have rDetNe := model.rightReducedClear.determinant_ne_zero_at t inside
  have dDetNe := model.rightComplementClear.determinant_ne_zero_at t inside
  have prodNe := ExplicitField.mul_ne_zero rDetNe dDetNe
  have qZero : (linearRealFactor rightPiece.start).eval ⟨t, 0⟩ = 0 := by
    by_cases hq : (linearRealFactor rightPiece.start).eval ⟨t, 0⟩ = 0
    · exact hq
    · have powNe := ExplicitField.pow_ne_zero_of_ne_zero hq model.multiplicity
      have prodZero : (linearRealFactor rightPiece.start).eval ⟨t, 0⟩ ^ model.multiplicity *
          (Laplace.scalarDeterminant model.multiplicity (Evaluation.evalMatrix ⟨t, 0⟩ model.rightReduced) *
          Laplace.scalarDeterminant model.complement
            (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute model.bijection rightPiece.entries)))) = 0 := by
        rw [← mul_assoc]; exact fact.symm
      exact (ExplicitField.mul_ne_zero powNe prodNe prodZero).elim
  rw [eval_linearRealFactor] at qZero
  have reZero := congrArg Canonical.re qZero
  change t - rightPiece.start = 0 at reZero
  calc
    t = (t - rightPiece.start) + rightPiece.start := by ring1
    _ = 0 + rightPiece.start := by rw [reZero]
    _ = rightPiece.start := zero_add _

end JoinCrossingModel

/-- Compute the gcd of a polynomial `q` with every entry of a polynomial matrix `N`. -/
def polyMatrixGcd {k : Nat} (q : Poly) (matrix : PolyMatrix k) : Poly :=
  let entries : List Poly := (List.ofFn fun r : Fin k => List.ofFn fun c : Fin k => matrix r c).flatten
  entries.foldl (fun acc entry => (GCD.extendedGCD acc entry).gcd) q

/-- Extract real-valued squarefree candidate factors of a nonzero determinant polynomial. -/
def extractRealSquarefreeFactors (detPoly : Poly) : List Poly :=
  match Squarefree.Decomposition.Compute.preprocess detPoly with
  | .zero _ => []
  | .constant _ _ => []
  | .positive prep =>
      prep.decomposition.factors.map fun f => f.polynomial

/-- Recursive search loop for `findClearCut`: tests `lower + (upper - lower) / (step + 2)` for `remaining` steps. -/
private def findClearCutGo (detPoly : Poly) (lower upper : Rational) (lt : lower < upper) :
    Nat → Nat → Option {mid : Rational // lower < mid ∧ mid < upper ∧ detPoly.eval ⟨mid, 0⟩ ≠ 0}
  | _, 0 => none
  | step, rem + 1 =>
      let denom : Rational := ((step + 2 : Nat) : Rational)
      let mid : Rational := lower + (upper - lower) / denom
      have denomPos : (0 : Rational) < denom :=
        Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
      have denomGtOne : (1 : Rational) < denom := by
        change ((1 : Nat) : Rational) < ((step + 2 : Nat) : Rational)
        exact Rat.Fraction.Cast.Order.natCast_lt_direct (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      have diffPos : 0 < upper - lower := sub_pos_direct lt
      have stepPos : 0 < (upper - lower) / denom := div_pos_direct diffPos denomPos
      have lowerLtMid : lower < mid := by
        have h := add_lt_add_left_direct stepPos lower
        rw [add_zero] at h
        exact h
      have stepLtDiff : (upper - lower) / denom < upper - lower := by
        have invLt : denom⁻¹ < 1 := by
          have h := mul_lt_mul_of_pos_right_direct denomGtOne (inv_pos_direct denomPos)
          rw [one_mul, Rat.Fraction.Field.mul_inv_cancel denom denomPos.ne.symm] at h
          exact h
        have h := mul_lt_mul_of_pos_left_direct diffPos invLt
        rw [mul_one, ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h
        exact h
      have midLtUpper : mid < upper := by
        have h := add_lt_add_left_direct stepLtDiff lower
        exact h.trans_eq (by ring1)
      if hNe : detPoly.eval ⟨mid, 0⟩ ≠ 0 then
        some ⟨mid, lowerLtMid, midLtUpper, hNe⟩
      else
        findClearCutGo detPoly lower upper lt (step + 1) rem

/-- Find an interior rational point strictly between `lower` and `upper` where `detPoly` does not vanish. -/
def findClearCut (detPoly : Poly) (lower upper : Rational) (lt : lower < upper) :
    Option {mid : Rational // lower < mid ∧ mid < upper ∧ detPoly.eval ⟨mid, 0⟩ ≠ 0} :=
  findClearCutGo detPoly lower upper lt 0 (detPoly.natDegree + 3)

/-- If `findClearCutGo` returns `none`, then `detPoly` vanishes at every tested candidate `step + j` for `j < rem`. -/
private theorem findClearCutGo_none_zeros (detPoly : Poly) (lower upper : Rational) (lt : lower < upper) :
    ∀ (step rem : Nat), findClearCutGo detPoly lower upper lt step rem = none →
      ∀ j : Nat, j < rem →
        detPoly.eval ⟨lower + (upper - lower) / (((step + j) + 2 : Nat) : Rational), 0⟩ = 0
  | _, 0, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | step, rem + 1, hNone, j, hj => by
      unfold findClearCutGo at hNone
      dsimp only at hNone
      by_cases hNe : detPoly.eval ⟨lower + (upper - lower) / ((step + 2 : Nat) : Rational), 0⟩ ≠ 0
      · rw [dite_eq_left hNe] at hNone
        cases hNone
      · rw [dite_eq_right hNe] at hNone
        cases j with
        | zero =>
            by_cases h0 : detPoly.eval ⟨lower + (upper - lower) / ((step + 2 : Nat) : Rational), 0⟩ = 0
            · exact h0
            · exact (hNe h0).elim
        | succ k =>
            have hk : k < rem := Nat.lt_of_succ_lt_succ hj
            have ih := findClearCutGo_none_zeros detPoly lower upper lt (step + 1) rem hNone k hk
            have idxEq : step + 1 + k = step + (k + 1) := by omega0
            rw [idxEq] at ih
            exact ih

/-- Any `some` returned by `findClearCutGo` has `mid = lower + (upper - lower) / (k + 2)` with
`step ≤ k < step + rem`. -/
private theorem findClearCutGo_some_index (detPoly : Poly) (lower upper : Rational) (lt : lower < upper) :
    ∀ (step rem : Nat) (res : {mid : Rational // lower < mid ∧ mid < upper ∧ detPoly.eval ⟨mid, 0⟩ ≠ 0}),
      findClearCutGo detPoly lower upper lt step rem = some res →
      ∃ k : Nat, step ≤ k ∧ k < step + rem ∧
        res.1 = lower + (upper - lower) / ((k + 2 : Nat) : Rational)
  | _, 0, _, hSome => by cases hSome
  | step, rem + 1, res, hSome => by
      unfold findClearCutGo at hSome
      dsimp only at hSome
      by_cases hNe : detPoly.eval ⟨lower + (upper - lower) / ((step + 2 : Nat) : Rational), 0⟩ ≠ 0
      · rw [dite_eq_left hNe] at hSome
        have eqRes := Option.some.inj hSome
        rw [← eqRes]
        exact ⟨step, Nat.le_refl _, by omega0, rfl⟩
      · rw [dite_eq_right hNe] at hSome
        obtain ⟨k, hGe, hLt, hEq⟩ := findClearCutGo_some_index detPoly lower upper lt (step + 1) rem res hSome
        exact ⟨k, by omega0, by omega0, hEq⟩

/-- Every nonzero determinant polynomial admits a clear interior cut on `(lower, upper)`, bounded strictly away
from both endpoints: `lower + (upper - lower) / (deg + 4) ≤ mid ≤ lower + (upper - lower) / 2`. -/
theorem findClearCut_eq_some_of_nonzero (detPoly : Poly) (nonzero : detPoly.isZero = false)
    (lower upper : Rational) (lt : lower < upper) :
    ∃ res : {mid : Rational // lower < mid ∧ mid < upper ∧ detPoly.eval ⟨mid, 0⟩ ≠ 0},
      findClearCut detPoly lower upper lt = some res ∧
      lower + (upper - lower) / ((detPoly.natDegree + 4 : Nat) : Rational) ≤ res.1 ∧
      res.1 ≤ lower + (upper - lower) / 2 := by
  have hNotNone : findClearCut detPoly lower upper lt ≠ none := by
    intro hNone
    let probe : Nat → Canonical := fun j => ⟨lower + (upper - lower) / ((j + 2 : Nat) : Rational), 0⟩
    let pts : List Canonical := List.map probe (List.range (detPoly.natDegree + 3))
    have ptsNodup : pts.Nodup := by
      apply Data.List.Nodup.nodup_map_of_injective
      · intro i j hEq
        have reEq := congrArg Canonical.re hEq
        change lower + (upper - lower) / ((i + 2 : Nat) : Rational) =
          lower + (upper - lower) / ((j + 2 : Nat) : Rational) at reEq
        have divEq : (upper - lower) / ((i + 2 : Nat) : Rational) =
            (upper - lower) / ((j + 2 : Nat) : Rational) := by
          have h := congrArg (· - lower) reEq
          calc
            (upper - lower) / ((i + 2 : Nat) : Rational) =
                (lower + (upper - lower) / ((i + 2 : Nat) : Rational)) - lower := by ring1
            _ = (lower + (upper - lower) / ((j + 2 : Nat) : Rational)) - lower := h
            _ = (upper - lower) / ((j + 2 : Nat) : Rational) := by ring1
        have diffNe : upper - lower ≠ 0 := (sub_pos_direct lt).ne.symm
        have invEq : (((i + 2 : Nat) : Rational))⁻¹ = (((j + 2 : Nat) : Rational))⁻¹ := by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct] at divEq
          have h := congrArg ((upper - lower)⁻¹ * ·) divEq
          rw [← mul_assoc, ← mul_assoc,
            Rat.Fraction.Field.inv_mul_cancel (upper - lower) diffNe, one_mul, one_mul] at h
          exact h
        have iPos : (0 : Rational) < ((i + 2 : Nat) : Rational) :=
          Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
        have jPos : (0 : Rational) < ((j + 2 : Nat) : Rational) :=
          Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
        have castEq : ((i + 2 : Nat) : Rational) = ((j + 2 : Nat) : Rational) := by
          have h := congrArg (fun x => ((i + 2 : Nat) : Rational) * (x * ((j + 2 : Nat) : Rational))) invEq
          have hL : ((i + 2 : Nat) : Rational) * ((((i + 2 : Nat) : Rational))⁻¹ * ((j + 2 : Nat) : Rational)) =
              ((j + 2 : Nat) : Rational) := by
            rw [← mul_assoc, Rat.Fraction.Field.mul_inv_cancel _ iPos.ne.symm, one_mul]
          have hR : ((i + 2 : Nat) : Rational) * ((((j + 2 : Nat) : Rational))⁻¹ * ((j + 2 : Nat) : Rational)) =
              ((i + 2 : Nat) : Rational) := by
            rw [Rat.Fraction.Field.inv_mul_cancel _ jPos.ne.symm, mul_one]
          rw [hL, hR] at h
          exact h.symm
        have natEq := Rat.Fraction.Cast.Compatibility.natCast_injective_direct castEq
        omega0
      · exact Data.List.Range.Nodup.range_nodup _
    have allZeros : ∀ z ∈ pts, detPoly.eval z = 0 := by
      intro z hz
      have hMem := (Data.List.Map.mem_map).mp hz
      obtain ⟨j, hjRange, rfl⟩ := hMem
      have hjLt : j < detPoly.natDegree + 3 := (Data.List.Range.Basic.mem_range).mp hjRange
      have h0 := findClearCutGo_none_zeros detPoly lower upper lt 0 (detPoly.natDegree + 3) hNone j hjLt
      simpa only [Nat.zero_add] using h0
    have tooMany := Purelib.Polynomial.Dense.RootBound.Extensionality.nodup_zeros_length_lt_degreeCount
      detPoly nonzero pts ptsNodup allZeros
    have ptsLen : pts.length = detPoly.natDegree + 3 :=
      (Data.List.Map.length_map probe _).trans (Data.List.Range.Basic.length_range _)
    have degCount := DensePolynomial.natDegree_add_one_eq_degreeCount nonzero
    omega0
  match hCut : findClearCut detPoly lower upper lt with
  | none => exact (hNotNone hCut).elim
  | some res =>
      obtain ⟨k, _, hkLt, hEq⟩ := findClearCutGo_some_index detPoly lower upper lt 0 (detPoly.natDegree + 3) res hCut
      have diffPos : 0 < upper - lower := sub_pos_direct lt
      have kPos : (0 : Rational) < ((k + 2 : Nat) : Rational) :=
        Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
      have maxPos : (0 : Rational) < ((detPoly.natDegree + 4 : Nat) : Rational) :=
        Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
      have twoPos : (0 : Rational) < 2 := by decide
      have kLeMax : ((k + 2 : Nat) : Rational) ≤ ((detPoly.natDegree + 4 : Nat) : Rational) :=
        Rat.Fraction.Cast.Order.natCast_le_direct (by omega0)
      have twoLeK : (2 : Rational) ≤ ((k + 2 : Nat) : Rational) := by
        change ((2 : Nat) : Rational) ≤ ((k + 2 : Nat) : Rational)
        exact Rat.Fraction.Cast.Order.natCast_le_direct (by omega0)
      have invLe1 : (((detPoly.natDegree + 4 : Nat) : Rational))⁻¹ ≤ (((k + 2 : Nat) : Rational))⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_right_direct kLeMax (inv_pos_direct kPos).le
        rw [Rat.Fraction.Field.mul_inv_cancel _ kPos.ne.symm] at h1
        have h2 := mul_le_mul_of_nonneg_left_direct h1 (inv_pos_direct maxPos).le
        rw [mul_one, ← mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ maxPos.ne.symm, one_mul] at h2
        exact h2
      have invLe2 : (((k + 2 : Nat) : Rational))⁻¹ ≤ (2 : Rational)⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_right_direct twoLeK (inv_pos_direct twoPos).le
        rw [Rat.Fraction.Field.mul_inv_cancel _ twoPos.ne.symm] at h1
        have h2 := mul_le_mul_of_nonneg_left_direct h1 (inv_pos_direct kPos).le
        rw [mul_one, ← mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ kPos.ne.symm, one_mul] at h2
        exact h2
      have hLow : lower + (upper - lower) / ((detPoly.natDegree + 4 : Nat) : Rational) ≤ res.1 := by
        rw [hEq, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        exact add_le_add_direct (Basic.le_refl _) (mul_le_mul_of_nonneg_left_direct invLe1 diffPos.le)
      have hHigh : res.1 ≤ lower + (upper - lower) / 2 := by
        rw [hEq, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        exact add_le_add_direct (Basic.le_refl _) (mul_le_mul_of_nonneg_left_direct invLe2 diffPos.le)
      exact ⟨res, rfl, hLow, hHigh⟩

set_option genInjectivity false in
/-- Typed outcome of resolving a piece subinterval `[lower, upper]` into a certified `PieceSegment`. -/
inductive SegmentOutcome {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) where
  /-- The entire interval is resolved into gap-clear and transverse crossing cells. -/
  | certified (segment : PieceSegment piece hermitian lower upper ordered)
  /-- A proved nontransverse obstruction was discovered on a subinterval `[subLower, subUpper]`. -/
  | obstructed (subLower subUpper : Rational) (subOrdered : subLower ≤ subUpper)
      (subIn : lower ≤ subLower ∧ subUpper ≤ upper) (factor : Poly)
      (obstruction : NontransverseObstruction piece hermitian subLower subUpper subOrdered factor)
  /-- Finite budget exhausted, retaining all unresolved subintervals and stopping reason. -/
  | inconclusive (unresolved : List (Rational × Rational)) (budget : Nat) (reason : SearchStopReason)

constructive_injectivity SegmentOutcome

/-- Try to certify `[lower, upper]` as a single interior crossing using one real candidate factor `q`. -/
def tryFactorOnInterval {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (clearanceBudget : Nat) (q : Poly) :
    LocalModelOutcome piece hermitian lower upper ordered q :=
  if hReal : IsRealPoly q then
    let vL := (q.eval ⟨lower, 0⟩).re
    let vU := (q.eval ⟨upper, 0⟩).re
    if hRise : vL < 0 ∧ 0 < vU then
      searchMasks piece hermitian lower upper ordered q hReal true hRise clearanceBudget
    else if hFall : 0 < vL ∧ vU < 0 then
      searchMasks piece hermitian lower upper ordered q hReal false hFall clearanceBudget
    else
      .inconclusive [(lower, upper)] clearanceBudget .noPrincipalBlockResolved
  else
    .inconclusive [(lower, upper)] clearanceBudget .noPrincipalBlockResolved

/-- Collect nontrivial monic proper GCD splits `(g, q / g)` of a candidate factor `q` against every
admissible principal-block Schur numerator on `[lower, upper]`. -/
def schurGcdRefinements {n : Nat} (piece : RawPiece n) (lower upper : Rational) (q : Poly) :
    List Poly :=
  if q.natDegree ≤ 1 then []
  else
    (orderedNonemptyMasks n).flatMap fun mask =>
      match subsetSplit mask with
      | ⟨k, _, _, bijection⟩ =>
          if 0 < k then
            match preparePositiveScaledInverse (blockBB (polyPermute bijection piece.entries)) lower upper with
            | none => []
            | some ⟨invData, _, _, _, _⟩ =>
                let num := polySchurNumerator (polyPermute bijection piece.entries) invData
                let g := (polyMatrixGcd q num).normalize
                if 0 < g.natDegree && g.natDegree < q.natDegree then
                  let gMonic := (DensePolynomial.constant g.leadingCoeff⁻¹ * g).normalize
                  let cofactor := (q.divMod gMonic).quotient.normalize
                  [gMonic, cofactor]
                else []
          else []

/-- Try one single candidate real factor `q` on `[lower, upper]`, certifying scalar positivity and monotonicity. -/
private def trySingleFactorOnInterval {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (clearanceBudget : Nat) (q : Poly) :
    SegmentOutcome piece hermitian lower upper ordered :=
  match tryFactorOnInterval piece hermitian lower upper ordered clearanceBudget q with
  | .obstructed obs => .obstructed lower upper ordered ⟨Basic.le_refl _, Basic.le_refl _⟩ q obs
  | .transverse model _ =>
      match certifyRealPolyPos model.invData.scalar clearanceBudget lower upper ordered with
      | none => .inconclusive [(lower, upper)] clearanceBudget .noPrincipalBlockResolved
      | some sPos =>
          match hRise : model.factorRising with
          | true =>
              match certifyRealPolyPos (derivative model.factor) clearanceBudget lower upper ordered with
              | some mPos =>
                  let ev : InteriorCrossing piece hermitian :=
                    ⟨lower, upper, ordered, model, sPos, by rw [hRise]; exact mPos⟩
                  .certified (.crossing ordered ev rfl rfl)
              | none => .inconclusive [(lower, upper)] clearanceBudget .noPrincipalBlockResolved
          | false =>
              match certifyRealPolyPos (-derivative model.factor) clearanceBudget lower upper ordered with
              | some mPos =>
                  let ev : InteriorCrossing piece hermitian :=
                    ⟨lower, upper, ordered, model, sPos, by rw [hRise]; exact mPos⟩
                  .certified (.crossing ordered ev rfl rfl)
              | none => .inconclusive [(lower, upper)] clearanceBudget .noPrincipalBlockResolved
  | .inconclusive _ _ _ => .inconclusive [(lower, upper)] clearanceBudget .noPrincipalBlockResolved

/-- Run `attempt` over a finite list of candidate factors, returning the first certified or obstructed outcome. -/
private def firstResolvedOutcome {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper} (clearanceBudget : Nat)
    (attempt : Poly → SegmentOutcome piece hermitian lower upper ordered) :
    List Poly → SegmentOutcome piece hermitian lower upper ordered
  | [] => .inconclusive [(lower, upper)] clearanceBudget .noPrincipalBlockResolved
  | sub :: subs =>
      match attempt sub with
      | .certified seg => .certified seg
      | .obstructed sL sU sOrd sIn f obs => .obstructed sL sU sOrd sIn f obs
      | .inconclusive _ _ _ => firstResolvedOutcome clearanceBudget attempt subs

/-- Try a candidate real factor `q` directly, and if inconclusive refine `q` recursively via `polyMatrixGcd`
against admissible principal-block Schur numerators (bounded structurally by `fuel`). -/
private def tryFactorWithGcdSplits {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (clearanceBudget : Nat) :
    Nat → Poly → SegmentOutcome piece hermitian lower upper ordered
  | 0, q => trySingleFactorOnInterval piece hermitian lower upper ordered clearanceBudget q
  | fuel + 1, q =>
      match trySingleFactorOnInterval piece hermitian lower upper ordered clearanceBudget q with
      | .certified seg => .certified seg
      | .obstructed sL sU sOrd sIn f obs => .obstructed sL sU sOrd sIn f obs
      | .inconclusive _ _ _ =>
          firstResolvedOutcome clearanceBudget
            (tryFactorWithGcdSplits piece hermitian lower upper ordered clearanceBudget fuel)
            (schurGcdRefinements piece lower upper q)

/-- Try a list of candidate real factors (and per-mask Schur GCD refinements) on `[lower, upper]`. -/
def tryFactorsOnInterval {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (clearanceBudget : Nat) (factors : List Poly) :
    SegmentOutcome piece hermitian lower upper ordered :=
  let rec go : List Poly → SegmentOutcome piece hermitian lower upper ordered
    | [] => .inconclusive [(lower, upper)] clearanceBudget .noPrincipalBlockResolved
    | q :: rest =>
        match tryFactorWithGcdSplits piece hermitian lower upper ordered clearanceBudget q.natDegree q with
        | .certified seg => .certified seg
        | .obstructed sL sU sOrd sIn f obs => .obstructed sL sU sOrd sIn f obs
        | .inconclusive _ _ _ => go rest
  go factors

/-- Recursively partition `[lower, upper]` into gap-clear cells and isolated transverse crossing cells. -/
def resolvePieceSegment {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (detPoly : Poly) (factors : List Poly) (clearanceBudget : Nat) :
    (depth : Nat) → (lower upper : Rational) → (ordered : lower ≤ upper) →
    SegmentOutcome piece hermitian lower upper ordered
  | 0, lower, upper, ordered =>
      match certifyIntervalClearance piece hermitian 0 lower upper ordered with
      | .certified cert => .certified (.clear ordered cert)
      | _ =>
          match tryFactorsOnInterval piece hermitian lower upper ordered clearanceBudget factors with
          | .certified seg => .certified seg
          | .obstructed sL sU sOrd sIn f obs => .obstructed sL sU sOrd sIn f obs
          | .inconclusive _ _ _ =>
              match certifyIntervalClearance piece hermitian clearanceBudget lower upper ordered with
              | .certified cert => .certified (.clear ordered cert)
              | _ => .inconclusive [(lower, upper)] clearanceBudget .refinementBudgetExhausted
  | nextDepth + 1, lower, upper, ordered =>
      match certifyIntervalClearance piece hermitian 0 lower upper ordered with
      | .certified cert => .certified (.clear ordered cert)
      | _ =>
          match tryFactorsOnInterval piece hermitian lower upper ordered clearanceBudget factors with
          | .certified seg => .certified seg
          | .obstructed sL sU sOrd sIn f obs => .obstructed sL sU sOrd sIn f obs
          | .inconclusive _ _ _ =>
              if hLt : lower < upper then
                match findClearCut detPoly lower upper hLt with
                | none => .inconclusive [(lower, upper)] clearanceBudget .refinementBudgetExhausted
                | some ⟨mid, lLt, mLt, _⟩ =>
                    match resolvePieceSegment piece hermitian detPoly factors clearanceBudget
                        nextDepth lower mid lLt.le with
                    | .obstructed sL sU sOrd sIn f obs =>
                        .obstructed sL sU sOrd ⟨sIn.1, sIn.2.trans mLt.le⟩ f obs
                    | .inconclusive leftUnres _ reason =>
                        match resolvePieceSegment piece hermitian detPoly factors clearanceBudget
                            nextDepth mid upper mLt.le with
                        | .obstructed sL sU sOrd sIn f obs =>
                            .obstructed sL sU sOrd ⟨lLt.le.trans sIn.1, sIn.2⟩ f obs
                        | .inconclusive rightUnres _ _ =>
                            .inconclusive (leftUnres ++ rightUnres) clearanceBudget reason
                        | .certified _ =>
                            .inconclusive leftUnres clearanceBudget reason
                    | .certified leftSeg =>
                        match resolvePieceSegment piece hermitian detPoly factors clearanceBudget
                            nextDepth mid upper mLt.le with
                        | .obstructed sL sU sOrd sIn f obs =>
                            .obstructed sL sU sOrd ⟨lLt.le.trans sIn.1, sIn.2⟩ f obs
                        | .inconclusive rightUnres _ reason =>
                            .inconclusive rightUnres clearanceBudget reason
                        | .certified rightSeg =>
                            .certified (.append ordered lLt.le mLt.le leftSeg rightSeg)
              else
                match certifyIntervalClearance piece hermitian clearanceBudget lower upper ordered with
                | .certified cert => .certified (.clear ordered cert)
                | _ => .inconclusive [(lower, upper)] clearanceBudget .clearanceBudgetExhausted

/-- If zero-budget direct clearance certifies `[lower, upper]`, `resolvePieceSegment` immediately returns
`.certified (.clear ordered cert)` at any depth. -/
theorem resolvePieceSegment_eq_certified_of_clear0 {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (detPoly : Poly) (factors : List Poly)
    (clearanceBudget depth : Nat) (lower upper : Rational) (ordered : lower ≤ upper)
    (cert : IntervalClearance piece hermitian lower upper ordered)
    (hClear : certifyIntervalClearance piece hermitian 0 lower upper ordered = .certified cert) :
    resolvePieceSegment piece hermitian detPoly factors clearanceBudget depth lower upper ordered =
      .certified (.clear ordered cert) := by
  cases depth with
  | zero => unfold resolvePieceSegment; rw [hClear]
  | succ nextDepth => unfold resolvePieceSegment; rw [hClear]

/-- If direct clearance does not certify `[lower, upper]` and `tryFactorsOnInterval` certifies `seg`,
`resolvePieceSegment` returns `.certified seg` at any depth. -/
theorem resolvePieceSegment_eq_certified_of_factors {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (detPoly : Poly) (factors : List Poly)
    (clearanceBudget depth : Nat) (lower upper : Rational) (ordered : lower ≤ upper)
    (hNotClear : ∀ cert, certifyIntervalClearance piece hermitian 0 lower upper ordered ≠ .certified cert)
    (seg : PieceSegment piece hermitian lower upper ordered)
    (hFac : tryFactorsOnInterval piece hermitian lower upper ordered clearanceBudget factors = .certified seg) :
    resolvePieceSegment piece hermitian detPoly factors clearanceBudget depth lower upper ordered =
      .certified seg := by
  cases depth with
  | zero =>
      unfold resolvePieceSegment
      cases hC : certifyIntervalClearance piece hermitian 0 lower upper ordered with
      | certified cert => exact (hNotClear cert hC).elim
      | singular _ _ _ _ _ _ => rw [hFac]
      | inconclusive _ _ => rw [hFac]
  | succ nextDepth =>
      unfold resolvePieceSegment
      cases hC : certifyIntervalClearance piece hermitian 0 lower upper ordered with
      | certified cert => exact (hNotClear cert hC).elim
      | singular _ _ _ _ _ _ => rw [hFac]
      | inconclusive _ _ => rw [hFac]

/-- Inductive subdivision step for `resolvePieceSegment` at positive depth `nextDepth + 1` on a nondegenerate
interval `lower < upper` with a clear cut `mid`. -/
theorem resolvePieceSegment_step_subdivide {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (detPoly : Poly) (factors : List Poly)
    (clearanceBudget nextDepth : Nat) (lower upper : Rational) (lt : lower < upper)
    (hNoObs : ∀ sL sU sOrd sIn f obs,
      tryFactorsOnInterval piece hermitian lower upper lt.le clearanceBudget factors ≠
        .obstructed sL sU sOrd sIn f obs)
    (mid : Rational) (lLt : lower < mid) (mLt : mid < upper) (hMidNe : detPoly.eval ⟨mid, 0⟩ ≠ 0)
    (hCut : findClearCut detPoly lower upper lt = some ⟨mid, lLt, mLt, hMidNe⟩)
    (leftSeg : PieceSegment piece hermitian lower mid lLt.le)
    (rightSeg : PieceSegment piece hermitian mid upper mLt.le)
    (hLeft : resolvePieceSegment piece hermitian detPoly factors clearanceBudget nextDepth lower mid lLt.le =
      .certified leftSeg)
    (hRight : resolvePieceSegment piece hermitian detPoly factors clearanceBudget nextDepth mid upper mLt.le =
      .certified rightSeg) :
    ∃ seg : PieceSegment piece hermitian lower upper lt.le,
      resolvePieceSegment piece hermitian detPoly factors clearanceBudget (nextDepth + 1) lower upper lt.le =
        .certified seg :=
  match hC : certifyIntervalClearance piece hermitian 0 lower upper lt.le with
  | .certified cert =>
      ⟨.clear lt.le cert,
        resolvePieceSegment_eq_certified_of_clear0 piece hermitian detPoly factors clearanceBudget
          (nextDepth + 1) lower upper lt.le cert hC⟩
  | .singular _ _ _ _ _ _ =>
      match hF : tryFactorsOnInterval piece hermitian lower upper lt.le clearanceBudget factors with
      | .certified seg =>
          ⟨seg, by unfold resolvePieceSegment; rw [hC]; dsimp only; rw [hF]⟩
      | .obstructed sL sU sOrd sIn f obs =>
          (hNoObs sL sU sOrd sIn f obs hF).elim
      | .inconclusive _ _ _ =>
          ⟨.append lt.le lLt.le mLt.le leftSeg rightSeg, by
            unfold resolvePieceSegment
            rw [hC]; dsimp only; rw [hF]; dsimp only
            rw [dite_eq_left lt, hCut]; dsimp only; rw [hLeft, hRight]⟩
  | .inconclusive _ _ =>
      match hF : tryFactorsOnInterval piece hermitian lower upper lt.le clearanceBudget factors with
      | .certified seg =>
          ⟨seg, by unfold resolvePieceSegment; rw [hC]; dsimp only; rw [hF]⟩
      | .obstructed sL sU sOrd sIn f obs =>
          (hNoObs sL sU sOrd sIn f obs hF).elim
      | .inconclusive _ _ _ =>
          ⟨.append lt.le lLt.le mLt.le leftSeg rightSeg, by
            unfold resolvePieceSegment
            rw [hC]; dsimp only; rw [hF]; dsimp only
            rw [dite_eq_left lt, hCut]; dsimp only; rw [hLeft, hRight]⟩

/-- Point-interval resolution (`lower = upper`): if zero-budget or budgeted clearance certifies `[t, t]`,
`resolvePieceSegment` certifies `[t, t]` at any depth. -/
theorem resolvePieceSegment_eq_certified_of_point {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (detPoly : Poly) (factors : List Poly)
    (clearanceBudget depth : Nat) (t : Rational)
    (cert : IntervalClearance piece hermitian t t (Basic.le_refl t))
    (hClear : certifyIntervalClearance piece hermitian 0 t t (Basic.le_refl t) = .certified cert) :
    resolvePieceSegment piece hermitian detPoly factors clearanceBudget depth t t (Basic.le_refl t) =
      .certified (.clear (Basic.le_refl t) cert) :=
  resolvePieceSegment_eq_certified_of_clear0 piece hermitian detPoly factors clearanceBudget depth t t
    (Basic.le_refl t) cert hClear

end Purelib.LinearAlgebra.SpectralFlow.Crossings
