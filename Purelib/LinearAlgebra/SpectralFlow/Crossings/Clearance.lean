module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Variation
public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
public import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Certified gap-clear and constant-inertia intervals for Hermitian polynomial matrices. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Crossings

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_mul_left sumFin_mul_right sumFin_sub sumFin_swap sumFin_ite_eq sumFin_zero sumFin_succ)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-- Every diagonal entry of a Hermitian diagonalization with zero nullity is nonzero. -/
private theorem diagonal_ne_zero_of_zero_eq_zero {n : Nat} {matrix : SquareMatrix Canonical n}
    (diag : Diagonalization matrix) (zeroCount : diag.signCounts.zero = 0) :
    ∀ i : Fin n, diag.diagonal i i ≠ 0 := by
  intro i eqZero
  have reZero : (diag.diagonal i i).re = 0 := by rw [eqZero]; rfl
  have posZero : 0 < diag.signCounts.zero := by
    have aux : ∀ {k : Nat} (f : Fin k → Rational) (idx : Fin k),
        f idx = 0 → 0 < (SignCounts.ofFamily f).zero := by
      intro k f idx hZero
      induction k with
      | zero => exact Fin.elim0 idx
      | succ k ih =>
          revert hZero
          refine Fin.cases_induction ?_ (fun idx' => ?_) idx
          · intro hZero
            change f 0 = 0 at hZero
            change 0 < (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).zero
            have notNeg : ¬ f 0 < 0 := by rw [hZero]; decide
            have notPos : ¬ 0 < f 0 := by rw [hZero]; decide
            rw [ite_eq_right notNeg, ite_eq_right notPos]
            exact Nat.zero_lt_succ _
          · intro hZero
            change 0 < (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).zero
            have hTail := ih (fun j => f j.succ) idx' hZero
            by_cases neg0 : f 0 < 0
            · rw [ite_eq_left neg0]; exact hTail
            · rw [ite_eq_right neg0]
              by_cases pos0 : 0 < f 0
              · rw [ite_eq_left pos0]; exact hTail
              · rw [ite_eq_right pos0]; exact Nat.lt_trans hTail (Nat.lt_succ_self _)
    exact aux (fun j => (diag.diagonal j j).re) i reZero
  rw [zeroCount] at posZero
  exact Nat.lt_irrefl 0 posZero

/-- A matrix with zero nullity in its Hermitian diagonalization has nonzero determinant. -/
theorem scalarDeterminant_ne_zero_of_zero_eq_zero {n : Nat} {matrix : SquareMatrix Canonical n}
    (diag : Diagonalization matrix) (zeroCount : diag.signCounts.zero = 0) :
    Laplace.scalarDeterminant n matrix ≠ 0 := by
  have clear := diag.prepareClear (diagonal_ne_zero_of_zero_eq_zero diag zeroCount)
  intro detZero
  have unitDet := congrArg (Laplace.scalarDeterminant n)
    (clear.inverse.val.left_identity.trans (by rw [clear.inverse.property]))
  rw [Laplace.scalarDeterminant_mul, detZero, mul_zero, Laplace.scalarDeterminant_scaleIdentity, one_pow] at unitDet
  have oneNeZero : (1 : Canonical) ≠ 0 := by decide
  exact oneNeZero unitDet.symm

/-- A clear Hermitian diagonalization has zero nullity. -/
theorem clearInverse_signCounts_zero_eq_zero {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (hermitian : IsHermitian matrix)
    (clear : Diagonalization.ClearInverse result) :
    result.signCounts.zero = 0 := by
  have aux : ∀ {k : Nat} (f : Fin k → Rational),
      (∀ i, f i ≠ 0) → (SignCounts.ofFamily f).zero = 0 := by
    intro k f nz
    induction k with
    | zero => rfl
    | succ k ih =>
        change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).zero = 0
        by_cases neg0 : f 0 < 0
        · rw [ite_eq_left neg0]; exact ih (fun i => f i.succ) (fun i => nz i.succ)
        · rw [ite_eq_right neg0]
          by_cases pos0 : 0 < f 0
          · rw [ite_eq_left pos0]; exact ih (fun i => f i.succ) (fun i => nz i.succ)
          · exact (nz 0 (SignCounts.eq_zero_of_neither _ neg0 pos0)).elim
  apply aux
  intro i reZero
  apply clear.nonzero i
  apply Gaussian.Basic.ext
  · exact reZero
  · exact result.diagonal_entry_im_zero hermitian i

/-- Construct an `EndpointClear` certificate directly from zero Hermitian nullity. -/
def endpointClearOfZeroNullity {n : Nat} {matrix : SquareMatrix Canonical n}
    (diag : Diagonalization matrix) (zeroCount : diag.signCounts.zero = 0) :
    Diagonalization.EndpointClear diag :=
  let inv := diag.prepareClear (diagonal_ne_zero_of_zero_eq_zero diag zeroCount)
  ⟨inv, inv.shiftRadiusSq, rfl⟩

/-- Conjugating a real Gaussian rational `⟨q, 0⟩` leaves it unchanged. -/
theorem conj_real (q : Rational) : Gaussian.Basic.conj (⟨q, 0⟩ : Canonical) = ⟨q, 0⟩ :=
  Gaussian.Basic.ext rfl neg_zero

/-- Two equal Hermitian matrices have identical `Diagonalization.build` sign counts regardless of
the supplied Hermiticity proofs. -/
theorem signCounts_eq_of_matrix_eq {n : Nat} {A B : SquareMatrix Canonical n}
    (eq : A = B) (hA : IsHermitian A) (hB : IsHermitian B) :
    (Diagonalization.build A hA).signCounts = (Diagonalization.build B hB).signCounts := by
  subst eq
  exact Diagonalization.signCounts_eq hA _ _

/-- Transport an `EndpointClear` certificate across a Hermitian matrix equality. -/
def endpointClearOfEq {n : Nat} {A B : SquareMatrix Canonical n}
    (eq : A = B) {hA : IsHermitian A} {hB : IsHermitian B}
    (clearA : Diagonalization.EndpointClear (Diagonalization.build A hA)) :
    Diagonalization.EndpointClear (Diagonalization.build B hB) :=
  endpointClearOfZeroNullity (Diagonalization.build B hB) <| by
    rw [← signCounts_eq_of_matrix_eq eq hA hB]
    exact clearInverse_signCounts_zero_eq_zero hA clearA.inverse

/-- Any Hermitian matrix with a positive action lower bound admits a certified `ClearInverse`. -/
def clearInverseOfActionGap {n : Nat} {matrix : SquareMatrix Canonical n}
    (diag : Diagonalization matrix) (g : Rational) (gPos : 0 < g)
    (gap : ∀ v, g * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (Matrix.Multiplication.matrixVector matrix v)) :
    Diagonalization.ClearInverse diag :=
  diag.prepareClear fun index zero => by
    let v := diag.coordinateVector index
    have hNe : v ≠ Data.Vector.Basic.vectorOfFn (fun _ => 0) := diag.coordinateVector_ne_zero index
    have hZero : Matrix.Multiplication.matrixVector matrix v = Data.Vector.Basic.vectorOfFn (fun _ => 0) :=
      diag.matrix_coordinateVector_zero index zero
    have hPosV : 0 < Gaussian.Norm.vector v := by
      cases Matrix.Pivot.scanRow (fun i => v i) with
      | zero allZero =>
          exact (hNe (Data.Vector.Basic.vector_ext fun i => by
            rw [Data.Vector.Basic.vectorOfFn_apply]; exact allZero i)).elim
      | found i nz =>
          exact (Gaussian.Norm.Basic.normSq_pos nz).trans_le (Gaussian.Norm.coordinate_le_vector v i)
    have hZeroNorm : Gaussian.Norm.vector (Data.Vector.Basic.vectorOfFn (n := n) fun _ => (0 : Canonical)) = 0 := by
      unfold Gaussian.Norm.vector
      have hTerm : ∀ i : Fin n,
          Gaussian.Norm.Basic.normSq (Data.Vector.Basic.vectorOfFn (n := n) (fun _ => (0 : Canonical)) i) = 0 := by
        intro i
        rw [Data.Vector.Basic.vectorOfFn_apply, Gaussian.Norm.Basic.normSq_zero]
      rw [sumFin_congr hTerm]
      exact sumFin_zero
    have hBound := gap v
    rw [hZero, hZeroNorm] at hBound
    exact (not_lt_of_ge hBound (mul_pos_direct gPos hPosV)).elim

/-- Squared displacement between any two points of `[lower, upper]` is at most `(upper - lower)^2`. -/
private theorem any_displacement_le {lower upper anchor value : Rational}
    (anchorIn : lower ≤ anchor ∧ anchor ≤ upper) (valueIn : lower ≤ value ∧ value ≤ upper) :
    Gaussian.Norm.Basic.normSq ((⟨anchor, 0⟩ : Canonical) - ⟨value, 0⟩) ≤ (upper - lower) ^ 2 := by
  have hDiffEq : Gaussian.Norm.Basic.normSq ((⟨anchor, 0⟩ : Canonical) - ⟨value, 0⟩) =
      (anchor - value) ^ 2 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (anchor - value) * (anchor - value) + (0 - 0) * (0 - 0) = (anchor - value) ^ 2
    ring1
  rw [hDiffEq]
  by_cases hPos : 0 ≤ anchor - value
  · have hLe : anchor - value ≤ upper - lower := by
      have hNeg := neg_le_neg_direct valueIn.1
      have hAdd := add_le_add_direct anchorIn.2 hNeg
      exact (show anchor - value = anchor + -value by ring1).trans_le
        (hAdd.trans_eq (by ring1))
    exact pow_le_pow_direct hPos hLe 2
  · have hNegPos : 0 ≤ value - anchor := by
      have hLt : anchor - value < 0 := lt_of_not_ge_direct hPos
      have hNeg := neg_lt_neg_direct hLt
      rw [neg_zero] at hNeg
      exact (hNeg.le).trans_eq (by ring1)
    have hLe : value - anchor ≤ upper - lower := by
      have hNeg := neg_le_neg_direct anchorIn.1
      have hAdd := add_le_add_direct valueIn.2 hNeg
      exact (show value - anchor = value + -anchor by ring1).trans_le
        (hAdd.trans_eq (by ring1))
    have hSqEq : (anchor - value) ^ 2 = (value - anchor) ^ 2 := by ring1
    rw [hSqEq]
    exact pow_le_pow_direct hNegPos hLe 2

/-- Uniform matrix variation bound anchored at any point `anchor ∈ [lower, upper]`. -/
private theorem variationMatrix_le_any {n : Nat} (piece : RawPiece n)
    {lower upper anchor value : Rational} (ordered : lower ≤ upper)
    (anchorIn : lower ≤ anchor ∧ anchor ≤ upper) (valueIn : lower ≤ value ∧ value ≤ upper) :
    Gaussian.Norm.matrix (piece.variationMatrix anchor value) ≤
      piece.variationSlope (parameterBox lower upper ordered) * (upper - lower) ^ 2 := by
  let box := parameterBox lower upper ordered
  have anchorBox : box.Contains (⟨anchor, 0⟩ : Canonical) :=
    ⟨anchorIn.1, anchorIn.2, Basic.le_refl _, Basic.le_refl _⟩
  have valueBox : box.Contains (⟨value, 0⟩ : Canonical) :=
    ⟨valueIn.1, valueIn.2, Basic.le_refl _, Basic.le_refl _⟩
  have distance := any_displacement_le anchorIn valueIn
  unfold Gaussian.Norm.matrix Gaussian.Norm.vector RawPiece.variationMatrix RawPiece.variationSlope
  calc
    _ ≤ sumFin (fun row : Fin n => sumFin fun column : Fin n =>
          denseLipschitzBound (piece.entries row column) box * (upper - lower) ^ 2) := by
      apply sumFin_le
      intro row
      apply sumFin_le
      intro column
      rw [SquareMatrix.matrixOfFn, Data.Vector.Basic.vectorOfFn_apply,
        Data.Vector.Basic.vectorOfFn_apply]
      change Gaussian.Norm.Basic.normSq
        (Evaluation.evalMatrix ⟨anchor, 0⟩ piece.entries row column -
         Evaluation.evalMatrix ⟨value, 0⟩ piece.entries row column) ≤ _
      rw [Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
      exact (normSq_eval_sub_eval_le_denseLipschitzBound _ anchorBox valueBox).trans
        (mul_le_mul_of_nonneg_left_direct distance (denseLipschitzBound_pos _ _).le)
    _ = sumFin (fun row : Fin n =>
        (sumFin fun column : Fin n => denseLipschitzBound (piece.entries row column) box) *
          (upper - lower) ^ 2) := by
      apply sumFin_congr
      intro row
      exact sumFin_mul_right _ _
    _ = _ := sumFin_mul_right _ _

set_option genInjectivity false in
/-- A finite recursive tree certifying that a Hermitian polynomial piece is clear throughout `[lower, upper]`. -/
inductive IntervalClearance {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece) :
    (lower upper : Rational) → lower ≤ upper → Type where
  /-- One cell anchored at a clear point `anchor ∈ [lower, upper]` whose variation stays inside its inertia radius. -/
  | direct {lower upper : Rational} (ordered : lower ≤ upper)
      (anchor : Rational) (anchorIn : lower ≤ anchor ∧ anchor ≤ upper)
      (endpoint : Diagonalization.EndpointPreparation (piece.eval anchor) (piece.eval_hermitian hermitian anchor))
      (clear : Diagonalization.EndpointClear endpoint.diagonalization)
      (outcome_eq : endpoint.outcome = .clear clear)
      (bound_lt : piece.variationSlope (parameterBox lower upper ordered) * (upper - lower) ^ 2 <
        clear.inverse.inertiaRadiusSq) :
      IntervalClearance piece hermitian lower upper ordered
  /-- Bisection into two certified adjacent cells sharing an interior midpoint. -/
  | split {lower mid upper : Rational} (ordered : lower ≤ upper)
      (leftOrdered : lower ≤ mid) (rightOrdered : mid ≤ upper)
      (left : IntervalClearance piece hermitian lower mid leftOrdered)
      (right : IntervalClearance piece hermitian mid upper rightOrdered) :
      IntervalClearance piece hermitian lower upper ordered

constructive_injectivity IntervalClearance

namespace IntervalClearance

/-- Every point of a certified clear interval has the exact same Hermitian inertia as its left endpoint. -/
theorem signCounts_at {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : IntervalClearance piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    (Diagonalization.build (piece.eval t) (piece.eval_hermitian hermitian t)).signCounts =
      (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts := by
  induction cert generalizing t with
  | @direct l u ord anchor anchorIn endpoint clear _ bound_lt =>
      have eqAnchor : ∀ (x : Rational), (l ≤ x ∧ x ≤ u) →
          (Diagonalization.build (piece.eval x) (piece.eval_hermitian hermitian x)).signCounts =
            endpoint.diagonalization.signCounts := by
        intro x xIn
        have varLe := variationMatrix_le_any piece ord anchorIn xIn
        have small : Gaussian.Norm.matrix (piece.variationMatrix anchor x) < clear.inverse.inertiaRadiusSq :=
          varLe.trans_lt bound_lt
        have splitEq : piece.eval anchor = SquareMatrix.add (piece.eval x) (piece.variationMatrix anchor x) := by
          apply SquareMatrix.matrix_ext
          intro row column
          rw [SquareMatrix.add_apply, RawPiece.variationMatrix, SquareMatrix.matrixOfFn_apply]
          let v1 := piece.eval anchor row column
          let v2 := piece.eval x row column
          change v1 = v2 + (v1 - v2)
          ring1
        exact clear.inverse.signCounts_perturbation (piece.eval_hermitian hermitian anchor)
          (piece.eval x) (piece.variationMatrix anchor x) (piece.eval_hermitian hermitian x)
          splitEq small (Diagonalization.build (piece.eval x) (piece.eval_hermitian hermitian x))
      exact (eqAnchor t inside).trans (eqAnchor l ⟨Basic.le_refl _, ord⟩).symm
  | @split l m u ord leftOrdered rightOrdered left right ihLeft ihRight =>
      by_cases hLeft : t ≤ m
      · exact ihLeft t ⟨inside.1, hLeft⟩
      · have hRight : m ≤ t := (lt_of_not_ge_direct hLeft).le
        have atMid := ihLeft m ⟨leftOrdered, Basic.le_refl _⟩
        exact (ihRight t ⟨hRight, inside.2⟩).trans atMid

/-- Both endpoints of a certified clear interval have equal Hermitian inertia. -/
theorem signCounts_endpoints {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : IntervalClearance piece hermitian lower upper ordered) :
    (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts =
      (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts :=
  cert.signCounts_at upper ⟨ordered, Basic.le_refl _⟩

/-- Every point of a certified clear interval has zero Hermitian nullity. -/
theorem zero_count_at {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : IntervalClearance piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    (Diagonalization.build (piece.eval t) (piece.eval_hermitian hermitian t)).signCounts.zero = 0 := by
  rw [cert.signCounts_at t inside]
  clear inside t
  induction cert with
  | @direct l u ord anchor anchorIn endpoint clear _ bound_lt =>
      have varLe := variationMatrix_le_any piece ord anchorIn ⟨Basic.le_refl _, ord⟩
      have small : Gaussian.Norm.matrix (piece.variationMatrix anchor l) < clear.inverse.inertiaRadiusSq :=
        varLe.trans_lt bound_lt
      have splitEq : piece.eval anchor = SquareMatrix.add (piece.eval l) (piece.variationMatrix anchor l) := by
        apply SquareMatrix.matrix_ext
        intro row column
        rw [SquareMatrix.add_apply, RawPiece.variationMatrix, SquareMatrix.matrixOfFn_apply]
        let v1 := piece.eval anchor row column
        let v2 := piece.eval l row column
        change v1 = v2 + (v1 - v2)
        ring1
      have hAtL := clear.inverse.signCounts_perturbation (piece.eval_hermitian hermitian anchor)
        (piece.eval l) (piece.variationMatrix anchor l) (piece.eval_hermitian hermitian l)
        splitEq small (Diagonalization.build (piece.eval l) (piece.eval_hermitian hermitian l))
      rw [hAtL]
      exact clearInverse_signCounts_zero_eq_zero (piece.eval_hermitian hermitian anchor) clear.inverse
  | @split l m u ord leftOrdered _ left _ ihLeft _ =>
      exact ihLeft

/-- Every point of a certified clear interval has nonzero matrix determinant. -/
theorem determinant_ne_zero_at {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : IntervalClearance piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    Laplace.scalarDeterminant n (piece.eval t) ≠ 0 :=
  scalarDeterminant_ne_zero_of_zero_eq_zero _ (cert.zero_count_at t inside)

/-- Sesquilinear inner product `∑ conj (a i) * b i` on `ℚ(i)ⁿ`. -/
private def sesquiDot {n : Nat} (a b : Data.Vector Canonical n) : Canonical :=
  sumFin fun i => Gaussian.Basic.conj (a i) * b i

/-- Real part squared is bounded by Gaussian quadrance: `q.re ^ 2 ≤ normSq q`. -/
private theorem re_sq_le_normSq (q : Canonical) : q.re ^ 2 ≤ Gaussian.Norm.Basic.normSq q := by
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  change q.re ^ 2 ≤ q.re * q.re + q.im * q.im
  have hNN : 0 ≤ q.im * q.im := by have h := sq_nonneg_direct q.im; rwa [pow_two] at h
  have hAdd := add_le_add_direct (Basic.le_refl (q.re * q.re)) hNN
  rw [add_zero] at hAdd
  exact (pow_two q.re).trans_le hAdd

/-- Cauchy-Schwarz bound for the sesquilinear inner product: `normSq (sesquiDot a b) ≤ n * ‖a‖² * ‖b‖²`. -/
private theorem normSq_sesquiDot_le {n : Nat} (a b : Data.Vector Canonical n) :
    Gaussian.Norm.Basic.normSq (sesquiDot a b) ≤
      (n : Rational) * Gaussian.Norm.vector a * Gaussian.Norm.vector b := by
  unfold sesquiDot
  have termBound (i : Fin n) :
      Gaussian.Norm.Basic.normSq (Gaussian.Basic.conj (a i) * b i) ≤
        Gaussian.Norm.vector a * Gaussian.Norm.Basic.normSq (b i) := by
    rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_conj]
    exact mul_le_mul_of_nonneg_right_direct (Gaussian.Norm.coordinate_le_vector a i)
      (Gaussian.Norm.Basic.normSq_nonneg _)
  have hSum := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
    (fun i => Gaussian.Basic.conj (a i) * b i)
    (fun i => Gaussian.Norm.vector a * Gaussian.Norm.Basic.normSq (b i))
    termBound
  rw [sumFin_mul_left] at hSum
  exact hSum.trans_eq (by rw [← mul_assoc]; rfl)

/-- Adjoint identity for sesquilinear inner products: `sesquiDot (P x) y = sesquiDot x (P* y)`. -/
private theorem sesquiDot_matrixVector_left {n : Nat} (P : SquareMatrix Canonical n)
    (x y : Data.Vector Canonical n) :
    sesquiDot (Matrix.Multiplication.matrixVector P x) y =
      sesquiDot x (Matrix.Multiplication.matrixVector (adjoint P) y) := by
  unfold sesquiDot
  have hL : sumFin (fun i => Gaussian.Basic.conj (Matrix.Multiplication.matrixVector P x i) * y i) =
      sumFin (fun i => sumFin (fun j => Gaussian.Basic.conj (x j) * (adjoint P j i * y i))) := by
    apply sumFin_congr; intro i
    rw [Matrix.Multiplication.matrixVector_apply, Purelib.Algebra.FiniteSum.Gaussian.conj_sumFin, ← sumFin_mul_right]
    apply sumFin_congr; intro j
    rw [Gaussian.Basic.conj_mul, adjoint_apply]
    ring1
  have hR : sumFin (fun j => Gaussian.Basic.conj (x j) * Matrix.Multiplication.matrixVector (adjoint P) y j) =
      sumFin (fun j => sumFin (fun i => Gaussian.Basic.conj (x j) * (adjoint P j i * y i))) := by
    apply sumFin_congr; intro j
    rw [Matrix.Multiplication.matrixVector_apply, ← sumFin_mul_left]
  rw [hL, hR, sumFin_swap]

/-- Real part of a sum of Gaussian rationals equals the sum of their real parts. -/
private theorem sumFin_re {n : Nat} (f : Fin n → Canonical) :
    (sumFin f).re = sumFin (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [sumFin_succ, sumFin_succ]
      change (f 0).re + (sumFin (fun i : Fin k => f i.succ)).re = _
      rw [ih]

/-- Nonnegativity of `(n : Rational)` for any `n : Nat`. -/
private theorem nat_cast_nonneg_rat : ∀ n : Nat, (0 : Rational) ≤ (n : Rational)
  | 0 => Basic.le_refl 0
  | k + 1 => by
      have ih := nat_cast_nonneg_rat k
      have h1 : (0 : Rational) ≤ 1 := by decide
      have hAdd := add_le_add_direct ih h1
      rw [add_zero] at hAdd
      have hEq : ((k + 1 : Nat) : Rational) = (k : Rational) + 1 := Nat.cast_succ k
      rwa [← hEq] at hAdd

/-- Pure rational elimination step turning lower/upper inner-product bounds into an explicit action gap. -/
private theorem rational_gap_combine
    {nRat pNorm m r eNorm uNorm vNorm wNorm euNorm buNorm dotARe dotERe dotBRe : Rational}
    (nNN : 0 ≤ nRat) (pNN : 0 ≤ pNorm) (mPos : 0 < m) (rNN : 0 ≤ r) (eNN : 0 ≤ eNorm) (eLeR : eNorm ≤ r)
    (rLt : r < m ^ 2 / (nRat ^ 4 * pNorm ^ 2 + 1))
    (vPos : 0 < vNorm) (euNN : 0 ≤ euNorm) (buNN : 0 ≤ buNorm)
    (hULe : uNorm ≤ nRat * pNorm * vNorm)
    (hWLe : wNorm ≤ nRat * pNorm * vNorm)
    (hEuLe : euNorm ≤ nRat * eNorm * uNorm)
    (hDotA : m * vNorm ≤ dotARe)
    (hDotESq : dotERe ^ 2 ≤ nRat * wNorm * euNorm)
    (hDotBSq : dotBRe ^ 2 ≤ nRat * wNorm * buNorm)
    (hDotSub : dotBRe = dotARe - dotERe) :
    let den := nRat ^ 4 * pNorm ^ 2 + 1
    let δ := m ^ 2 - den * r
    let η := δ / (2 * m)
    let c1 := nRat * pNorm + 1
    let c2 := nRat ^ 2 * pNorm + 1
    (η ^ 2 / (c1 * c2)) * uNorm ≤ buNorm := by
  intro den δ η c1 c2
  have denPos : 0 < den := by
    have hNN : 0 ≤ nRat ^ 4 * pNorm ^ 2 := mul_nonneg_direct (pow_nonneg_direct nNN 4) (sq_nonneg_direct pNorm)
    have hSh := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (nRat ^ 4 * pNorm ^ 2)
    rw [add_zero] at hSh; exact hNN.trans_lt hSh
  have hDenRad : den * (m ^ 2 / den) = m ^ 2 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_comm (m ^ 2), ← _root_.mul_assoc,
      Rat.Fraction.Field.mul_inv_cancel den denPos.ne.symm, one_mul]
  have δPos : 0 < δ := sub_pos_direct ((mul_lt_mul_of_pos_left_direct denPos rLt).trans_eq hDenRad)
  have δLeMSq : δ ≤ m ^ 2 := by
    have hNeg := neg_le_neg_direct (mul_nonneg_direct denPos.le rNN)
    rw [neg_zero] at hNeg
    have hAdd := add_le_add_direct (Basic.le_refl (m ^ 2)) hNeg
    rw [add_zero] at hAdd
    exact (show δ = m ^ 2 + -(den * r) by dsimp only [δ]; ring1).trans_le hAdd
  have twoMPos : 0 < 2 * m := mul_pos_direct (by decide : (0 : Rational) < 2) mPos
  have ηPos : 0 < η := div_pos_direct δPos twoMPos
  have twoMη : 2 * m * η = δ := by
    dsimp only [η]
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_comm δ, ← _root_.mul_assoc,
      Rat.Fraction.Field.mul_inv_cancel _ twoMPos.ne.symm, one_mul]
  have ηLeM : η ≤ m := by
    apply (div_le_iff_pos twoMPos).mpr
    have hSq := mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 2) (pow_pos_direct mPos 2).le
    rw [one_mul] at hSq
    exact δLeMSq.trans (hSq.trans_eq (by ring1))
  have c1Pos : 0 < c1 := by
    have hSh := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (nRat * pNorm)
    rw [add_zero] at hSh; exact (mul_nonneg_direct nNN pNN).trans_lt hSh
  have c2Pos : 0 < c2 := by
    have hSh := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (nRat ^ 2 * pNorm)
    rw [add_zero] at hSh; exact (mul_nonneg_direct (pow_nonneg_direct nNN 2) pNN).trans_lt hSh
  have hEuLeV : euNorm ≤ nRat * eNorm * (nRat * pNorm * vNorm) :=
    hEuLe.trans (mul_le_mul_of_nonneg_left_direct hULe (mul_nonneg_direct nNN eNN))
  have hProd : nRat * wNorm * euNorm ≤ (nRat ^ 4 * pNorm ^ 2 * eNorm) * vNorm ^ 2 := by
    have h1 : nRat * wNorm ≤ nRat * (nRat * pNorm * vNorm) := mul_le_mul_of_nonneg_left_direct hWLe nNN
    have h2 : nRat * wNorm * euNorm ≤
        nRat * (nRat * pNorm * vNorm) * (nRat * eNorm * (nRat * pNorm * vNorm)) :=
      mul_le_mul_direct h1 hEuLeV euNN (mul_nonneg_direct nNN (mul_nonneg_direct (mul_nonneg_direct nNN pNN) vPos.le))
    exact h2.trans_eq (by ring1)
  have hCoef : nRat ^ 4 * pNorm ^ 2 * eNorm ≤ m ^ 2 - δ := by
    have hStep1 : nRat ^ 4 * pNorm ^ 2 ≤ den := by
      have h := add_le_add_direct (Basic.le_refl (nRat ^ 4 * pNorm ^ 2)) (by decide : (0 : Rational) ≤ 1)
      rwa [add_zero] at h
    have hStep2 := mul_le_mul_direct hStep1 eLeR eNN denPos.le
    exact hStep2.trans_eq (by dsimp only [δ]; ring1)
  have hMSub : m ^ 2 - δ ≤ (m - η) ^ 2 := by
    have hDiff : (m - η) ^ 2 = (m ^ 2 - δ) + η ^ 2 := by
      calc (m - η) ^ 2 = m ^ 2 - 2 * m * η + η ^ 2 := by ring1
        _ = (m ^ 2 - δ) + η ^ 2 := by rw [twoMη]
    rw [hDiff]
    have h := add_le_add_direct (Basic.le_refl (m ^ 2 - δ)) (sq_nonneg_direct η)
    rwa [add_zero] at h
  have hDotESq2 : dotERe ^ 2 ≤ ((m - η) * vNorm) ^ 2 := by
    calc dotERe ^ 2 ≤ nRat * wNorm * euNorm := hDotESq
      _ ≤ (nRat ^ 4 * pNorm ^ 2 * eNorm) * vNorm ^ 2 := hProd
      _ ≤ (m ^ 2 - δ) * vNorm ^ 2 := mul_le_mul_of_nonneg_right_direct hCoef (sq_nonneg_direct vNorm)
      _ ≤ (m - η) ^ 2 * vNorm ^ 2 := mul_le_mul_of_nonneg_right_direct hMSub (sq_nonneg_direct vNorm)
      _ = ((m - η) * vNorm) ^ 2 := by ring1
  have hDotELe : dotERe ≤ (m - η) * vNorm := by
    have hRhsNN : 0 ≤ (m - η) * vNorm := mul_nonneg_direct (sub_nonneg_direct ηLeM) vPos.le
    by_cases hGt : (m - η) * vNorm < dotERe
    · exfalso
      have hSq1 := mul_le_mul_of_nonneg_left_direct hGt.le hRhsNN
      have hSq2 := mul_lt_mul_of_pos_right_direct hGt (hRhsNN.trans_lt hGt)
      have hSq := hSq1.trans_lt hSq2
      rw [← pow_two, ← pow_two] at hSq
      exact not_lt_of_ge hDotESq2 hSq
    · exact le_of_not_gt_direct hGt
  have hDotB : η * vNorm ≤ dotBRe := by
    rw [hDotSub]
    have hAdd := add_le_add_direct hDotA (neg_le_neg_direct hDotELe)
    exact (show η * vNorm = m * vNorm + -((m - η) * vNorm) by ring1).trans_le (hAdd.trans_eq (by ring1))
  have hDotBSq2 : (η * vNorm) ^ 2 ≤ c2 * vNorm * buNorm := by
    have h1 := pow_le_pow_direct (mul_nonneg_direct ηPos.le vPos.le) hDotB 2
    have hNW : nRat * wNorm ≤ c2 * vNorm := by
      have hA1 := mul_le_mul_of_nonneg_left_direct hWLe nNN
      have hLeC2 : nRat ^ 2 * pNorm ≤ c2 := by
        have h := add_le_add_direct (Basic.le_refl (nRat ^ 2 * pNorm)) (by decide : (0 : Rational) ≤ 1)
        rwa [add_zero] at h
      exact (hA1.trans_eq (by ring1)).trans (mul_le_mul_of_nonneg_right_direct hLeC2 vPos.le)
    exact h1.trans (hDotBSq.trans (mul_le_mul_of_nonneg_right_direct hNW buNN))
  have hVBound : η ^ 2 * vNorm ≤ c2 * buNorm := by
    have hScaled := mul_le_mul_of_nonneg_right_direct hDotBSq2 (inv_pos_direct vPos).le
    have hL : (η * vNorm) ^ 2 * vNorm⁻¹ = η ^ 2 * vNorm := by
      calc (η * vNorm) ^ 2 * vNorm⁻¹ = η ^ 2 * vNorm * (vNorm * vNorm⁻¹) := by ring1
        _ = η ^ 2 * vNorm * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel vNorm vPos.ne.symm]
        _ = η ^ 2 * vNorm := mul_one _
    have hR : c2 * vNorm * buNorm * vNorm⁻¹ = c2 * buNorm := by
      calc c2 * vNorm * buNorm * vNorm⁻¹ = c2 * buNorm * (vNorm * vNorm⁻¹) := by ring1
        _ = c2 * buNorm * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel vNorm vPos.ne.symm]
        _ = c2 * buNorm := mul_one _
    rwa [hL, hR] at hScaled
  have hUC1 : uNorm ≤ c1 * vNorm := by
    have hLeC1 : nRat * pNorm ≤ c1 := by
      have h := add_le_add_direct (Basic.le_refl (nRat * pNorm)) (by decide : (0 : Rational) ≤ 1)
      rwa [add_zero] at h
    exact hULe.trans (mul_le_mul_of_nonneg_right_direct hLeC1 vPos.le)
  have hUBound : η ^ 2 * uNorm ≤ (c1 * c2) * buNorm := by
    have h1 := mul_le_mul_of_nonneg_left_direct hUC1 (pow_pos_direct ηPos 2).le
    have h2 := mul_le_mul_of_nonneg_left_direct hVBound c1Pos.le
    exact (h1.trans_eq (by ring1)).trans (h2.trans_eq (by ring1))
  have hDenPos : 0 < c1 * c2 := mul_pos_direct c1Pos c2Pos
  have hDiv := mul_le_mul_of_nonneg_right_direct hUBound (inv_pos_direct hDenPos).le
  have hL : η ^ 2 * uNorm * (c1 * c2)⁻¹ = η ^ 2 / (c1 * c2) * uNorm := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
  have hR : c1 * c2 * buNorm * (c1 * c2)⁻¹ = buNorm := by
    calc c1 * c2 * buNorm * (c1 * c2)⁻¹ = buNorm * ((c1 * c2) * (c1 * c2)⁻¹) := by ring1
      _ = buNorm * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ hDenPos.ne.symm]
      _ = buNorm := mul_one _
  rwa [hL, hR] at hDiv

/-- Action-gap lower bound for any Hermitian perturbation `B = A - E` with `‖E‖_F² ≤ r < clear.inertiaRadiusSq`. -/
private theorem actionGap_of_perturbation {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) {result : Diagonalization A} (clear : Diagonalization.ClearInverse result)
    {r : Rational} (rNonneg : 0 ≤ r) (rLt : r < clear.inertiaRadiusSq)
    {B E : SquareMatrix Canonical n} (hSplit : ∀ row col, B row col = A row col - E row col)
    (hELe : Gaussian.Norm.matrix E ≤ r) (u : Data.Vector Canonical n) :
    let m := clear.minAbsDiagonal
    let pNorm := Gaussian.Norm.matrix result.basis
    let den : Rational := (n : Rational) ^ 4 * pNorm ^ 2 + 1
    let δ : Rational := m ^ 2 - den * r
    let η : Rational := δ / (2 * m)
    let c1 : Rational := (n : Rational) * pNorm + 1
    let c2 : Rational := (n : Rational) ^ 2 * pNorm + 1
    (η ^ 2 / (c1 * c2)) * Gaussian.Norm.vector u ≤
      Gaussian.Norm.vector (Matrix.Multiplication.matrixVector B u) := by
  intro m pNorm den δ η c1 c2
  let P := result.basis
  let v := Matrix.Multiplication.matrixVector result.basisInverse.inverse u
  have hPv : Matrix.Multiplication.matrixVector P v = u := by
    dsimp only [v, P]
    rw [← Matrix.Multiplication.matrixVector_mul, result.basisInverse.right_identity,
      result.basisInverse_scalar, Matrix.Multiplication.matrixVector_scaleIdentity]
    apply Data.Vector.Basic.vector_ext; intro i
    rw [Data.Vector.Basic.vectorOfFn_apply, one_mul]
  have hULe : Gaussian.Norm.vector u ≤ (n : Rational) * pNorm * Gaussian.Norm.vector v := by
    have h := Gaussian.Norm.matrixVector_le P v
    rwa [hPv] at h
  by_cases hVPos : 0 < Gaussian.Norm.vector v
  · let D := result.diagonal
    let vSign : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun i =>
      if 0 < (D i i).re then v i else -(v i)
    have hVSignNorm : Gaussian.Norm.vector vSign = Gaussian.Norm.vector v := by
      unfold Gaussian.Norm.vector
      apply sumFin_congr; intro i
      dsimp only [vSign]; rw [Data.Vector.Basic.vectorOfFn_apply]
      by_cases h : 0 < (D i i).re
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, Gaussian.Norm.Basic.normSq_neg]
    let w := Matrix.Multiplication.matrixVector P vSign
    have hWLe : Gaussian.Norm.vector w ≤ (n : Rational) * pNorm * Gaussian.Norm.vector v := by
      have h := Gaussian.Norm.matrixVector_le P vSign; rwa [hVSignNorm] at h
    have hDHerm : IsHermitian D := by
      have hEq : D = Matrix.Multiplication.mul (Matrix.Multiplication.mul (adjoint P) A) P := result.congruence.symm
      rw [hEq]
      exact (isHermitian_iff_adjoint _).mpr (by
        rw [adjoint_mul, adjoint_mul, adjoint_adjoint, (isHermitian_iff_adjoint A).mp hA,
          Matrix.Multiplication.mul_assoc])
    have hDotA : m * Gaussian.Norm.vector v ≤ (sesquiDot w (Matrix.Multiplication.matrixVector A u)).re := by
      have hEqDot : sesquiDot w (Matrix.Multiplication.matrixVector A u) =
          sesquiDot vSign (Matrix.Multiplication.matrixVector D v) := by
        dsimp only [w]
        rw [sesquiDot_matrixVector_left, ← hPv, ← Matrix.Multiplication.matrixVector_mul,
          ← Matrix.Multiplication.matrixVector_mul, result.congruence]
      rw [hEqDot]; unfold sesquiDot; rw [sumFin_re]; unfold Gaussian.Norm.vector; rw [← sumFin_mul_left]
      apply sumFin_le; intro i
      have hDv : Matrix.Multiplication.matrixVector D v i = D i i * v i := by
        rw [Matrix.Multiplication.matrixVector_apply]
        have hEq : sumFin (fun j => D i j * v j) = sumFin (fun j => if j = i then D i i * v i else 0) := by
          apply sumFin_congr; intro j
          by_cases hj : j = i
          · subst hj; rw [ite_eq_left rfl]
          · rw [ite_eq_right hj, result.diagonal_valid i j (Ne.symm hj), zero_mul]
        rw [hEq, sumFin_ite_eq]
      rw [hDv]
      have hIm : (D i i).im = 0 := by
        have hEq := congrArg Canonical.im (hDHerm i i)
        change (D i i).im = -((D i i).im) at hEq
        have h2 : (2 : Rational) * (D i i).im = 0 := by
          calc (2 : Rational) * (D i i).im = (D i i).im + (D i i).im := by ring1
            _ = (D i i).im + -((D i i).im) := by rw [← hEq]
            _ = 0 := by ring1
        exact Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left (by decide : (2 : Rational) ≠ 0) h2
      dsimp only [vSign]; rw [Data.Vector.Basic.vectorOfFn_apply]
      have hTermEq : (Gaussian.Basic.conj (if 0 < (D i i).re then v i else -(v i)) * (D i i * v i)).re =
          Rat.Fraction.abs (D i i).re * Gaussian.Norm.Basic.normSq (v i) := by
        have hNorm : Gaussian.Norm.Basic.normSq (v i) = (v i).re * (v i).re + (v i).im * (v i).im := by
          rw [Gaussian.Norm.Basic.normSq_eq_canonical]; rfl
        by_cases hPos : 0 < (D i i).re
        · rw [ite_eq_left hPos]
          have hAbs : Rat.Fraction.abs (D i i).re = (D i i).re := by
            unfold Rat.Fraction.abs
            have hNegLe : -((D i i).re) ≤ (D i i).re :=
              ((neg_le_neg_direct hPos.le).trans_eq neg_zero).trans hPos.le
            exact Basic.le_antisymm _ _ (Basic.max_le (Basic.le_refl _) hNegLe) (Basic.le_max_left _ _)
          rw [hAbs, hNorm]
          change (v i).re * ((D i i).re * (v i).re - (D i i).im * (v i).im) -
              -(v i).im * ((D i i).re * (v i).im + (D i i).im * (v i).re) = _
          rw [hIm]; ring1
        · have hLe0 : (D i i).re ≤ 0 := le_of_not_gt_direct hPos
          rw [ite_eq_right hPos]
          have hAbs : Rat.Fraction.abs (D i i).re = -(D i i).re := by
            unfold Rat.Fraction.abs
            have hGeNeg : (D i i).re ≤ -((D i i).re) :=
              hLe0.trans ((neg_le_neg_direct hLe0).trans_eq' neg_zero.symm)
            exact Basic.le_antisymm _ _ (Basic.max_le hGeNeg (Basic.le_refl _)) (Basic.le_max_right _ _)
          rw [hAbs, hNorm]
          change (-(v i).re) * ((D i i).re * (v i).re - (D i i).im * (v i).im) -
              (-(-(v i).im)) * ((D i i).re * (v i).im + (D i i).im * (v i).re) = _
          rw [hIm]; ring1
      rw [hTermEq]
      exact mul_le_mul_of_nonneg_right_direct (clear.minAbsDiagonal_le i) (Gaussian.Norm.Basic.normSq_nonneg _)
    have hDotSplit : sesquiDot w (Matrix.Multiplication.matrixVector B u) =
        sesquiDot w (Matrix.Multiplication.matrixVector A u) -
          sesquiDot w (Matrix.Multiplication.matrixVector E u) := by
      unfold sesquiDot; rw [← sumFin_sub]
      apply sumFin_congr; intro i
      rw [← mul_sub]
      congr 1
      rw [Matrix.Multiplication.matrixVector_apply, Matrix.Multiplication.matrixVector_apply,
        Matrix.Multiplication.matrixVector_apply, ← sumFin_sub]
      apply sumFin_congr; intro j; rw [hSplit i j]; ring1
    have hReSub : (sesquiDot w (Matrix.Multiplication.matrixVector B u)).re =
        (sesquiDot w (Matrix.Multiplication.matrixVector A u)).re -
          (sesquiDot w (Matrix.Multiplication.matrixVector E u)).re := by rw [hDotSplit]; rfl
    exact rational_gap_combine (nat_cast_nonneg_rat n) (Gaussian.Norm.matrix_nonnegative P)
      (clear.minAbsDiagonal_pos hA) rNonneg (Gaussian.Norm.matrix_nonnegative E) hELe rLt
      hVPos (Gaussian.Norm.vector_nonnegative _) (Gaussian.Norm.vector_nonnegative _)
      hULe hWLe (Gaussian.Norm.matrixVector_le E u) hDotA
      ((re_sq_le_normSq _).trans (normSq_sesquiDot_le w _))
      ((re_sq_le_normSq _).trans (normSq_sesquiDot_le w _))
      hReSub
  · have hVZero : Gaussian.Norm.vector v = 0 :=
      Basic.le_antisymm _ _ (le_of_not_gt_direct hVPos) (Gaussian.Norm.vector_nonnegative v)
    have hUZero : Gaussian.Norm.vector u = 0 := by
      have h := hULe
      rw [hVZero, mul_zero] at h
      exact Basic.le_antisymm _ _ h (Gaussian.Norm.vector_nonnegative u)
    rw [hUZero, mul_zero]; exact Gaussian.Norm.vector_nonnegative _

/-- Positivity of the explicit rational gap constant built from `r < m^2 / (n^4 p^2 + 1)`. -/
private theorem rational_gap_const_pos {nRat pNorm m r : Rational}
    (nNN : 0 ≤ nRat) (pNN : 0 ≤ pNorm) (mPos : 0 < m)
    (rLt : r < m ^ 2 / (nRat ^ 4 * pNorm ^ 2 + 1)) :
    let den := nRat ^ 4 * pNorm ^ 2 + 1
    let δ := m ^ 2 - den * r
    let η := δ / (2 * m)
    let c1 := nRat * pNorm + 1
    let c2 := nRat ^ 2 * pNorm + 1
    0 < η ^ 2 / (c1 * c2) := by
  intro den δ η c1 c2
  have denPos : 0 < den := by
    have hSh := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (nRat ^ 4 * pNorm ^ 2)
    rw [add_zero] at hSh; exact (mul_nonneg_direct (pow_nonneg_direct nNN 4) (sq_nonneg_direct pNorm)).trans_lt hSh
  have hDenRad : den * (m ^ 2 / den) = m ^ 2 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_comm (m ^ 2), ← _root_.mul_assoc,
      Rat.Fraction.Field.mul_inv_cancel den denPos.ne.symm, one_mul]
  have δPos : 0 < δ := sub_pos_direct ((mul_lt_mul_of_pos_left_direct denPos rLt).trans_eq hDenRad)
  have ηPos : 0 < η := div_pos_direct δPos (mul_pos_direct (by decide) mPos)
  have c1Pos : 0 < c1 := by
    have hSh := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (nRat * pNorm)
    rw [add_zero] at hSh; exact (mul_nonneg_direct nNN pNN).trans_lt hSh
  have c2Pos : 0 < c2 := by
    have hSh := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (nRat ^ 2 * pNorm)
    rw [add_zero] at hSh; exact (mul_nonneg_direct (pow_nonneg_direct nNN 2) pNN).trans_lt hSh
  exact div_pos_direct (pow_pos_direct ηPos 2) (mul_pos_direct c1Pos c2Pos)

/-- Every certified `IntervalClearance` yields a uniform positive rational action gap `g > 0`
holding at every `t ∈ [lower, upper]` and every vector `v`. -/
theorem uniformActionGap {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : IntervalClearance piece hermitian lower upper ordered) :
    ∃ g : Rational, 0 < g ∧ ∀ t, lower ≤ t → t ≤ upper → ∀ v : Data.Vector Canonical n,
      g * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (Matrix.Multiplication.matrixVector (piece.eval t) v) := by
  induction cert with
  | @direct l u ord anchor anchorIn endpoint clear _ bound_lt =>
      have hA : IsHermitian (piece.eval anchor) := piece.eval_hermitian hermitian anchor
      have rNN : 0 ≤ piece.variationSlope (parameterBox l u ord) * (u - l) ^ 2 :=
        (Gaussian.Norm.matrix_nonnegative (piece.variationMatrix anchor anchor)).trans
          (variationMatrix_le_any piece ord anchorIn anchorIn)
      refine ⟨_, rational_gap_const_pos (nat_cast_nonneg_rat n)
          (Gaussian.Norm.matrix_nonnegative endpoint.diagonalization.basis)
          (clear.inverse.minAbsDiagonal_pos hA) bound_lt, fun t hLt hUt v => ?_⟩
      exact actionGap_of_perturbation hA clear.inverse rNN bound_lt
        (fun row col => by
          rw [RawPiece.variationMatrix, SquareMatrix.matrixOfFn_apply]
          ring1)
        (variationMatrix_le_any piece ord anchorIn ⟨hLt, hUt⟩) v
  | @split l m u ord _ _ _ _ ihL ihR =>
      obtain ⟨gL, gLPos, hL⟩ := ihL
      obtain ⟨gR, gRPos, hR⟩ := ihR
      refine ⟨min gL gR, Basic.lt_min gLPos gRPos, fun t hLt hUt v => ?_⟩
      cases Basic.le_total t m with
      | inl hLe =>
          exact (mul_le_mul_of_nonneg_right_direct (Basic.min_le_left gL gR)
            (Gaussian.Norm.vector_nonnegative v)).trans (hL t hLt hLe v)
      | inr hGe =>
          exact (mul_le_mul_of_nonneg_right_direct (Basic.min_le_right gL gR)
            (Gaussian.Norm.vector_nonnegative v)).trans (hR t hGe hUt v)

/-- Collect all leaf cell intervals covered by a clearance tree. -/
@[expose] def cells {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    IntervalClearance piece hermitian lower upper ordered → List (Rational × Rational)
  | lower, upper, _, .direct _ _ _ _ _ _ _ => [(lower, upper)]
  | _, _, _, .split _ _ _ left right => left.cells ++ right.cells

end IntervalClearance

set_option genInjectivity false in
/-- Typed outcome of attempting to certify constant inertia on `[lower, upper]` within a finite bisection budget. -/
inductive IntervalClearanceOutcome {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (budget : Nat) where
  /-- The entire interval is certified gap-clear with constant Hermitian inertia. -/
  | certified (tree : IntervalClearance piece hermitian lower upper ordered)
  /-- A concrete rational sample inside the interval was found to be singular. -/
  | singular (point : Rational) (inside : lower ≤ point ∧ point ≤ upper)
      (endpoint : Diagonalization.EndpointPreparation (piece.eval point) (piece.eval_hermitian hermitian point))
      (index : Fin n) (zero : endpoint.diagonalization.diagonal index index = 0)
      (outcome_eq : endpoint.outcome = .singular index zero)
  /-- The finite bisection budget was exhausted, retaining all unresolved subintervals and stopping depth. -/
  | inconclusive (unresolved : List (Rational × Rational)) (depth : Nat)

constructive_injectivity IntervalClearanceOutcome

/-- Midpoint of an ordered rational interval stays between both endpoints. -/
theorem midpoint_between {lower upper : Rational} (ordered : lower ≤ upper) :
    lower ≤ (lower + upper) / 2 ∧ (lower + upper) / 2 ≤ upper := by
  have twoPos : (0 : Rational) < 2 := by decide
  have twoNe : (2 : Rational) ≠ 0 := by decide
  have twoLeL : lower * 2 ≤ lower + upper := by
    have h := add_le_add_direct (Basic.le_refl lower) ordered
    exact (show lower * 2 = lower + lower by ring1).trans_le h
  have twoLeU : lower + upper ≤ upper * 2 := by
    have h := add_le_add_direct ordered (Basic.le_refl upper)
    exact h.trans_eq (by ring1)
  have invPos : (0 : Rational) < (2 : Rational)⁻¹ := inv_pos_direct twoPos
  constructor
  · have scaled := mul_le_mul_of_nonneg_right_direct twoLeL invPos.le
    rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
      ← Rat.Fraction.Field.div_eq_mul_inv_direct] at scaled
    exact scaled
  · have scaled := mul_le_mul_of_nonneg_right_direct twoLeU invPos.le
    rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
      ← Rat.Fraction.Field.div_eq_mul_inv_direct] at scaled
    exact scaled

/-- Try the three direct anchor points (`lower`, `upper`, `mid`) for a clear leaf cell before bisecting. -/
private def tryClearanceAnchors {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (budget : Nat) (lower upper : Rational) (ordered : lower ≤ upper) :
    IntervalClearanceOutcome piece hermitian lower upper ordered budget :=
  let variation := piece.variationSlope (parameterBox lower upper ordered) * (upper - lower) ^ 2
  let epL := piece.prepareAt hermitian lower
  match hOutL : epL.outcome with
  | .singular index zero =>
      .singular lower ⟨Basic.le_refl _, ordered⟩ epL index zero hOutL
  | .clear clearL =>
      if hBoundL : variation < clearL.inverse.inertiaRadiusSq then
        .certified (.direct ordered lower ⟨Basic.le_refl _, ordered⟩ epL clearL hOutL hBoundL)
      else
        let epU := piece.prepareAt hermitian upper
        match hOutU : epU.outcome with
        | .singular index zero =>
            .singular upper ⟨ordered, Basic.le_refl _⟩ epU index zero hOutU
        | .clear clearU =>
            if hBoundU : variation < clearU.inverse.inertiaRadiusSq then
              .certified (.direct ordered upper ⟨ordered, Basic.le_refl _⟩ epU clearU hOutU hBoundU)
            else
              let mid := (lower + upper) / 2
              let bounds := midpoint_between ordered
              let epM := piece.prepareAt hermitian mid
              match hOutM : epM.outcome with
              | .singular index zero =>
                  .singular mid bounds epM index zero hOutM
              | .clear clearM =>
                  if hBoundM : variation < clearM.inverse.inertiaRadiusSq then
                    .certified (.direct ordered mid bounds epM clearM hOutM hBoundM)
                  else
                    .inconclusive [(lower, upper)] 0

/-- Attempt to certify that a Hermitian polynomial piece is clear on `[lower, upper]` by recursive bisection,
trying `lower`, `upper`, and midpoint anchors before splitting. -/
def certifyIntervalClearance {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece) :
    (budget : Nat) → (lower upper : Rational) → (ordered : lower ≤ upper) →
    IntervalClearanceOutcome piece hermitian lower upper ordered budget
  | 0, lower, upper, ordered =>
      tryClearanceAnchors piece hermitian 0 lower upper ordered
  | nextBudget + 1, lower, upper, ordered =>
      match tryClearanceAnchors piece hermitian (nextBudget + 1) lower upper ordered with
      | .certified tree => .certified tree
      | .singular point inside ep idx zero outEq => .singular point inside ep idx zero outEq
      | .inconclusive _ _ =>
          let mid := (lower + upper) / 2
          let bounds := midpoint_between ordered
          match certifyIntervalClearance piece hermitian nextBudget lower mid bounds.1 with
          | .singular point inside ep idx zero outEq =>
              .singular point ⟨inside.1, inside.2.trans bounds.2⟩ ep idx zero outEq
          | .inconclusive leftUnres _ =>
              match certifyIntervalClearance piece hermitian nextBudget mid upper bounds.2 with
              | .singular point inside ep idx zero outEq =>
                  .singular point ⟨bounds.1.trans inside.1, inside.2⟩ ep idx zero outEq
              | .inconclusive rightUnres _ =>
                  .inconclusive (leftUnres ++ rightUnres) (nextBudget + 1)
              | .certified _ =>
                  .inconclusive leftUnres (nextBudget + 1)
          | .certified leftTree =>
              match certifyIntervalClearance piece hermitian nextBudget mid upper bounds.2 with
              | .singular point inside ep idx zero outEq =>
                  .singular point ⟨bounds.1.trans inside.1, inside.2⟩ ep idx zero outEq
              | .inconclusive rightUnres _ =>
                  .inconclusive rightUnres (nextBudget + 1)
              | .certified rightTree =>
                  .certified (.split ordered bounds.1 bounds.2 leftTree rightTree)

/-- Direct left-anchor certification equation for `certifyIntervalClearance` at any budget. -/
theorem certifyIntervalClearance_eq_direct_left {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (budget : Nat)
    (lower upper : Rational) (ordered : lower ≤ upper)
    (clearL : Diagonalization.EndpointClear (piece.prepareAt hermitian lower).diagonalization)
    (hOutL : (piece.prepareAt hermitian lower).outcome = .clear clearL)
    (hBoundL : piece.variationSlope (parameterBox lower upper ordered) * (upper - lower) ^ 2 <
      clearL.inverse.inertiaRadiusSq) :
    certifyIntervalClearance piece hermitian budget lower upper ordered =
      .certified (.direct ordered lower ⟨Basic.le_refl _, ordered⟩
        (piece.prepareAt hermitian lower) clearL hOutL hBoundL) := by
  have hAnchor : tryClearanceAnchors piece hermitian budget lower upper ordered =
      .certified (.direct ordered lower ⟨Basic.le_refl _, ordered⟩
        (piece.prepareAt hermitian lower) clearL hOutL hBoundL) := by
    unfold tryClearanceAnchors
    dsimp only
    split
    · next _ _ hS => rw [hOutL] at hS; cases hS
    · next clearL' hC =>
        have hEq : clearL' = clearL := Diagonalization.EndpointOutcome.clear.inj (hC.symm.trans hOutL)
        subst hEq
        rw [dite_eq_left hBoundL]
  cases budget with
  | zero => exact hAnchor
  | succ nextBudget =>
      unfold certifyIntervalClearance
      rw [hAnchor]

set_option genInjectivity false in
/-- Certified constant strict sign of a real-valued Gaussian polynomial on `[lower, upper]`. -/
inductive RealPolyPos (p : DensePolynomial Canonical) : (lower upper : Rational) → lower ≤ upper → Type where
  /-- One cell whose left evaluation is positive and whose Lipschitz variation stays strictly smaller. -/
  | direct {lower upper : Rational} (ordered : lower ≤ upper)
      (posLower : 0 < (p.eval ⟨lower, 0⟩).re)
      (bound_lt : denseLipschitzBound p (parameterBox lower upper ordered) * (upper - lower) ^ 2 <
        ((p.eval ⟨lower, 0⟩).re) ^ 2) :
      RealPolyPos p lower upper ordered
  /-- Bisection into two certified positive subintervals. -/
  | split {lower mid upper : Rational} (ordered : lower ≤ upper)
      (leftOrdered : lower ≤ mid) (rightOrdered : mid ≤ upper)
      (left : RealPolyPos p lower mid leftOrdered)
      (right : RealPolyPos p mid upper rightOrdered) :
      RealPolyPos p lower upper ordered

constructive_injectivity RealPolyPos

/-- A certified positive polynomial has strictly positive real part at every point of `[lower, upper]`. -/
theorem RealPolyPos.pos_at {p : DensePolynomial Canonical} {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : RealPolyPos p lower upper ordered) (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    0 < (p.eval ⟨t, 0⟩).re := by
  induction cert with
  | @direct l u ord posLower bound_lt =>
      let box := parameterBox l u ord
      have lIn : box.Contains (⟨l, 0⟩ : Canonical) := ⟨Basic.le_refl _, ord, Basic.le_refl _, Basic.le_refl _⟩
      have tIn : box.Contains (⟨t, 0⟩ : Canonical) := ⟨inside.1, inside.2, Basic.le_refl _, Basic.le_refl _⟩
      have dist := parameter_displacement_le l u t inside
      have lip := (normSq_eval_sub_eval_le_denseLipschitzBound p lIn tIn).trans
        (mul_le_mul_of_nonneg_left_direct dist (denseLipschitzBound_pos p box).le)
      have diffNormLt : Gaussian.Norm.Basic.normSq (p.eval ⟨l, 0⟩ - p.eval ⟨t, 0⟩) <
          ((p.eval ⟨l, 0⟩).re) ^ 2 := lip.trans_lt bound_lt
      have reSqLe : ((p.eval ⟨l, 0⟩).re - (p.eval ⟨t, 0⟩).re) ^ 2 ≤
          Gaussian.Norm.Basic.normSq (p.eval ⟨l, 0⟩ - p.eval ⟨t, 0⟩) := by
        let d := p.eval ⟨l, 0⟩ - p.eval ⟨t, 0⟩
        change d.re ^ 2 ≤ Gaussian.Norm.Basic.normSq d
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        change d.re ^ 2 ≤ d.re * d.re + d.im * d.im
        have nonneg : 0 ≤ d.im * d.im := by
          have h := sq_nonneg_direct d.im; rw [pow_two] at h; exact h
        calc
          d.re ^ 2 = d.re * d.re + 0 := by ring1
          _ ≤ d.re * d.re + d.im * d.im := add_le_add_direct (Basic.le_refl _) nonneg
      have diffSqLt : ((p.eval ⟨l, 0⟩).re - (p.eval ⟨t, 0⟩).re) ^ 2 < ((p.eval ⟨l, 0⟩).re) ^ 2 :=
        reSqLe.trans_lt diffNormLt
      by_cases hPos : 0 < (p.eval ⟨t, 0⟩).re
      · exact hPos
      · have leZero : (p.eval ⟨t, 0⟩).re ≤ 0 := le_of_not_gt_direct hPos
        have geLower : (p.eval ⟨l, 0⟩).re ≤ (p.eval ⟨l, 0⟩).re - (p.eval ⟨t, 0⟩).re := by
          have negNonneg : 0 ≤ -(p.eval ⟨t, 0⟩).re := by
            have h := neg_le_neg_direct leZero
            rw [neg_zero] at h
            exact h
          have shifted := add_le_add_direct (Basic.le_refl (p.eval ⟨l, 0⟩).re) negNonneg
          rw [add_zero] at shifted
          exact shifted.trans_eq (by ring1)
        have sqGe := pow_le_pow_direct posLower.le geLower 2
        exact (not_lt_of_ge sqGe diffSqLt).elim
  | @split l m u ord leftOrdered rightOrdered left right ihLeft ihRight =>
      by_cases hLeft : t ≤ m
      · exact ihLeft ⟨inside.1, hLeft⟩
      · exact ihRight ⟨(lt_of_not_ge_direct hLeft).le, inside.2⟩

/-- Attempt to certify `0 < (p.eval ⟨t, 0⟩).re` throughout `[lower, upper]` within a finite bisection budget. -/
def certifyRealPolyPos (p : DensePolynomial Canonical) :
    (budget : Nat) → (lower upper : Rational) → (ordered : lower ≤ upper) →
    Option (RealPolyPos p lower upper ordered)
  | budget, lower, upper, ordered =>
      if hPos : 0 < (p.eval ⟨lower, 0⟩).re then
        let variation := denseLipschitzBound p (parameterBox lower upper ordered) * (upper - lower) ^ 2
        if hBound : variation < ((p.eval ⟨lower, 0⟩).re) ^ 2 then
          some (.direct ordered hPos hBound)
        else
          match budget with
          | 0 => none
          | nextBudget + 1 =>
              let mid := (lower + upper) / 2
              let bounds := midpoint_between ordered
              match certifyRealPolyPos p nextBudget lower mid bounds.1,
                  certifyRealPolyPos p nextBudget mid upper bounds.2 with
              | some leftTree, some rightTree =>
                  some (.split ordered bounds.1 bounds.2 leftTree rightTree)
              | _, _ => none
      else
        none

end Purelib.LinearAlgebra.SpectralFlow.Crossings
