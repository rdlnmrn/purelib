module

public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Determinant
public import Purelib.RootIsolation.Sturm.Count.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.RootIsolation.Sturm.Count.Clearance
import Purelib.LinearAlgebra.Matrix.Determinant.Adjugate
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Variation
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Interval.UniformLocalEquality
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.QuotientFreeOmega
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.ActionGap
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring

/-! Uniform rational estimates on Hermitian pieces over determinant-clear cells. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebraic

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sq_le_normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Multiplication (matrixVector)
open Determinant.Laplace Hermitian.Path
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.RootIsolation.Sturm.Count

private def cofactor {n : Nat} (piece : RawPiece n) (i j : Fin n) : DensePolynomial Canonical :=
  PolynomialMatrix.Determinant.determinant n (replaceColumn piece.entries i
    (fun k => DensePolynomial.constant (if k = j then 1 else 0)))

private theorem cofactor_eval {n : Nat} (piece : RawPiece n) (t : Rational) (i j : Fin n) :
    (cofactor piece i j).eval ⟨t, 0⟩ = adjugate (piece.eval t) i j := by
  rw [cofactor, PolynomialMatrix.Determinant.eval_determinant, adjugate_apply]
  apply scalarDeterminant_congr
  intro row column
  rw [matrixOfFn_apply]
  by_cases same : column = i
  · subst column
    rw [replaceColumn_same, replaceColumn_same, DensePolynomial.eval_constant]
  · rw [replaceColumn_other _ _ _ _ _ same, replaceColumn_other _ _ _ _ _ same,
      RawPiece.eval, PolynomialMatrix.Evaluation.evalMatrix_apply]

private theorem vector_det_scale {n : Nat} (A : SquareMatrix Canonical n) (v : Purelib.Data.Vector Canonical n) :
    Gaussian.Norm.vector (matrixVector (adjugate A) (matrixVector A v)) =
      normSq (scalarDeterminant n A) * Gaussian.Norm.vector v := by
  rw [← Multiplication.matrixVector_mul, adjugate_mul, Multiplication.matrixVector_scaleIdentity]
  rw [Gaussian.Norm.vector_ofFn]
  exact (sumFin_congr (fun i => normSq_mul _ (v i))).trans (sumFin_mul_left _ _)

/-- A displayed lower bound on the squared Gaussian determinant bounds inverse amplification
on the entire parameter cell. The polynomial matrix may be non-Hermitian. -/
def inverseBoundOfDetNormSq {n : Nat} (piece : RawPiece n) (cell : Interval.Proper.Cell)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ t, cell.interval.Contains t → floor ≤ normSq (scalarDeterminant n (piece.eval t))) :
    {M : Rational // 0 < M ∧ ∀ t, cell.interval.Contains t → ∀ v : Purelib.Data.Vector Canonical n,
      Gaussian.Norm.vector v ≤ M * Gaussian.Norm.vector (matrixVector (piece.eval t) v)} := by
  let box := parameterBox cell.interval.lower cell.interval.upper cell.proper.le
  let bound := sumFin fun i => sumFin fun j => denseEvalNormBound (cofactor piece i j) box
  let scaled := (n : Rational) * bound / floor
  refine ⟨max 1 scaled, (by decide : (0 : Rational) < 1).trans_le (Fraction.Order.Basic.le_max_left _ _), ?_⟩
  intro t inside v
  let A := piece.eval t
  have boxInside : box.Contains (⟨t, 0⟩ : Canonical) := ⟨inside.1, inside.2, le_rfl, le_rfl⟩
  have adjBound : Gaussian.Norm.matrix (adjugate A) ≤ bound := by
    apply sumFin_le
    intro i
    apply sumFin_le
    intro j
    exact (congrArg normSq (cofactor_eval piece t i j).symm).trans_le
      (normSq_eval_le_denseEvalNormBound _ boxInside)
  let y := Gaussian.Norm.vector (matrixVector A v)
  have yNonneg := Gaussian.Norm.vector_nonnegative (matrixVector A v)
  have estimate := Gaussian.Norm.matrixVector_le (adjugate A) (matrixVector A v)
  rw [vector_det_scale] at estimate
  have scaledBound : Gaussian.Norm.vector v * floor ≤ (n : Rational) * bound * y := by
    rw [mul_comm (Gaussian.Norm.vector v)]
    exact (mul_le_mul_of_nonneg_right_direct (lower t inside)
      (Gaussian.Norm.vector_nonnegative v)).trans (estimate.trans (mul_le_mul_of_nonneg_right_direct
        (mul_le_mul_of_nonneg_left_direct adjBound (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n))) yNonneg))
  apply LE.le.trans _ (mul_le_mul_of_nonneg_right_direct (Fraction.Order.Basic.le_max_right 1 scaled) yNonneg)
  apply le_of_mul_le_mul_right_direct _ positive
  exact scaledBound.trans_eq (by
    change _ = ((n : Rational) * bound / floor * y) * floor
    rw [mul_right_comm _ y, Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'])

/-- A single positive rational bounds inverse amplification at every rational parameter in the cell.

The estimate uses squared vector norms. Each polynomial cofactor is bounded on the whole parameter
box. A positive magnitude floor for the real part of the determinant bounds its squared norm from below. -/
theorem inverse_bound_of_det_clear {n : Nat} (piece : RawPiece n)
    (cell : Interval.Proper.Cell)
    (clear : (detPoly piece).eval cell.interval.lower ≠ 0 ∨ (detPoly piece).eval cell.interval.upper ≠ 0)
    (zero : Basic.cellCount2 (detPoly piece) cell = 0) :
    ∃ M : Rational, 0 < M ∧ ∀ t, cell.interval.Contains t →
      scalarDeterminant n (piece.eval t) ≠ 0 ∧ ∀ v : Purelib.Data.Vector Canonical n,
        Gaussian.Norm.vector v ≤ M * Gaussian.Norm.vector (matrixVector (piece.eval t) v) := by
  let floor := magnitudeFloorOfCountZero (detPoly piece) cell clear zero
  have lower (t : Rational) (inside : cell.interval.Contains t) :
      floor.val ^ 2 ≤ normSq (scalarDeterminant n (piece.eval t)) := by
    have h := pow_le_pow_direct floor.property.1.le (floor.property.2 t inside) 2
    rw [Bounds.Abs.abs_sq_direct, detPoly_eval] at h
    exact h.trans (re_sq_le_normSq _)
  have pos := pow_pos_direct floor.property.1 2
  let bound := inverseBoundOfDetNormSq piece cell _ pos lower
  refine ⟨bound.val, bound.property.1, fun t inside => ⟨?_, bound.property.2 t inside⟩⟩
  intro zero
  have h := pos.trans_le (lower t inside)
  rw [zero, Purelib.Data.Gaussian.Norm.Basic.normSq_zero] at h
  exact (lt_irrefl _) h

private theorem form_bounds {n : Nat} (A : SquareMatrix Canonical n) {k : Rational}
    (positive : 0 ≤ k) (bound : (n : Rational) ^ 2 * Gaussian.Norm.matrix A ≤ k ^ 2)
    (v : Purelib.Data.Vector Canonical n) :
    -(k * Gaussian.Norm.vector v) ≤ (Hermitian.quadraticForm A v).re ∧
      (Hermitian.quadraticForm A v).re ≤ k * Gaussian.Norm.vector v := by
  let q := Hermitian.quadraticForm A v
  apply Bounds.Square.signed_bounds_of_sq_le_sq (mul_nonneg_direct positive (Gaussian.Norm.vector_nonnegative v))
  exact (re_sq_le_normSq q).trans ((Hermitian.Diagonalization.normSq_quadraticForm_le A v).trans
    ((mul_le_mul_of_nonneg_right_direct bound (sq_nonneg_direct _)).trans_eq (by ring1)))

private theorem form_difference {n : Nat} (piece : RawPiece n) (x y : Rational) (v : Purelib.Data.Vector Canonical n) :
    (Hermitian.quadraticForm (piece.eval x) v).re =
      (Hermitian.quadraticForm (piece.eval y) v).re + (Hermitian.quadraticForm (piece.variationMatrix x y) v).re := by
  have eqn : Hermitian.quadraticForm (piece.eval x) v =
      Hermitian.quadraticForm (piece.eval y) v + Hermitian.quadraticForm (piece.variationMatrix x y) v := by
    unfold Hermitian.quadraticForm Purelib.LinearAlgebra.Vector.Dot.dot
    rw [← Purelib.Algebra.FiniteSum.Fin.sumFin_add]
    apply sumFin_congr
    intro i
    rw [← mul_add, Multiplication.matrixVector_apply, Multiplication.matrixVector_apply,
      Multiplication.matrixVector_apply, ← Purelib.Algebra.FiniteSum.Fin.sumFin_add]
    apply congrArg (_ * ·)
    apply sumFin_congr
    intro j
    rw [RawPiece.variationMatrix, matrixOfFn_apply]
    ring1
  exact (congrArg Canonical.re eqn).trans (Purelib.Data.Gaussian.Basic.add_re _ _)

/-- Positive, negative and zero inertia agree at any two rational parameters in a cell whose signed
determinant has zero Sturm count and one regular endpoint.

A uniform inverse-action estimate and a coefficient slope give one positive squared step radius.
Finite midpoint subdivision transports the comparison of positive directions across the cell. -/
theorem inertia_eq_of_det_count_zero_on {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece)
    (cell : Interval.Proper.Cell)
    (clear : (detPoly piece).eval cell.interval.lower ≠ 0 ∨ (detPoly piece).eval cell.interval.upper ≠ 0)
    (zero : Basic.cellCount2 (detPoly piece) cell = 0)
    {x y : Rational} (hx : cell.interval.Contains x) (hy : cell.interval.Contains y) :
    (piece.prepareAt h x).diagonalization.signCounts =
      (piece.prepareAt h y).diagonalization.signCounts := by
  obtain ⟨M, mPos, inverse⟩ := inverse_bound_of_det_clear piece cell clear zero
  let box := parameterBox cell.interval.lower cell.interval.upper cell.proper.le
  have inside {t : Rational} (ht : cell.interval.Contains t) : box.Contains (⟨t, 0⟩ : Canonical) :=
    ⟨ht.1, ht.2, le_rfl, le_rfl⟩
  let coeff := sumFin fun i => sumFin fun j => denseEvalNormBound (piece.entries i j) box
  let K := max 1 ((n : Rational) ^ 2 * coeff)
  let slope := (n : Rational) ^ 2 * piece.variationSlope box
  let L := max 1 slope
  have onePos : (0 : Rational) < 1 := by decide
  have kPos : 0 < K := onePos.trans_le (Fraction.Order.Basic.le_max_left _ _)
  have lPos : 0 < L := onePos.trans_le (Fraction.Order.Basic.le_max_left _ _)
  let step := 1 / K
  let delta := step / M
  have sPos : 0 < step := Fraction.Order.Field.div_pos_direct onePos kPos
  have dPos : 0 < delta := Fraction.Order.Field.div_pos_direct sPos mPos
  have stepK : step * K = 1 := Fraction.Field.div_mul_cancel_of_ne _ _ kPos.ne'
  have deltaM : delta * M = step := Fraction.Field.div_mul_cancel_of_ne _ _ mPos.ne'
  let radius := delta ^ 2 / L
  have rPos : 0 < radius := Fraction.Order.Field.div_pos_direct (pow_pos_direct dPos 2) lPos
  let counts := fun t => (piece.prepareAt h t).diagonalization
  have compare {u v : Rational} (hu : cell.interval.Contains u) (hv : cell.interval.Contains v)
      (small : (u - v) ^ 2 ≤ radius) : (counts u).signCounts.positive ≤ (counts v).signCounts.positive := by
    apply Hermitian.Diagonalization.positiveCount_le_of_action_bound
      (piece.eval_hermitian h u) (piece.eval_hermitian h v) _ _ sPos
    · intro w
      have entries : Gaussian.Norm.matrix (piece.eval v) ≤ coeff := by
        apply sumFin_le
        intro i
        apply sumFin_le
        intro j
        change normSq (PolynomialMatrix.Evaluation.evalMatrix ⟨v, 0⟩ piece.entries i j) ≤ _
        rw [PolynomialMatrix.Evaluation.evalMatrix_apply]
        exact normSq_eval_le_denseEvalNormBound _ (inside hv)
      have kSq : K ≤ K ^ 2 := (one_mul K).symm.trans_le
        ((mul_le_mul_of_nonneg_right_direct (Fraction.Order.Basic.le_max_left _ _) kPos.le).trans_eq (by ring1))
      have bound := form_bounds (piece.eval v) kPos.le
        ((mul_le_mul_of_nonneg_left_direct entries (sq_nonneg_direct (n : Rational))).trans
          ((Fraction.Order.Basic.le_max_right _ _).trans kSq)) w
      apply LE.le.trans _ (mul_le_mul_of_nonneg_left_direct bound.1 sPos.le)
      exact (show -(Gaussian.Norm.vector w) = step * -(K * Gaussian.Norm.vector w) by
        calc
          _ = -((step * K) * Gaussian.Norm.vector w) := by rw [stepK, one_mul]
          _ = _ := by ring1).le
    · intro w
      have variation := piece.variationMatrix_le_displacement (inside hu) (inside hv)
      have dist : normSq ((⟨u, 0⟩ : Canonical) - ⟨v, 0⟩) = (u - v) ^ 2 := by
        change (u - v) ^ 2 + (0 - 0 : Rational) ^ 2 = _
        ring1
      rw [dist] at variation
      have errorBound : (n : Rational) ^ 2 * Gaussian.Norm.matrix (piece.variationMatrix u v) ≤ delta ^ 2 := calc
        _ ≤ (n : Rational) ^ 2 * (piece.variationSlope box * (u - v) ^ 2) :=
          mul_le_mul_of_nonneg_left_direct variation (sq_nonneg_direct _)
        _ = slope * (u - v) ^ 2 := by dsimp only [slope]; ring1
        _ ≤ L * (u - v) ^ 2 :=
          mul_le_mul_of_nonneg_right_direct (Fraction.Order.Basic.le_max_right _ _) (sq_nonneg_direct _)
        _ = (u - v) ^ 2 * L := mul_comm _ _
        _ ≤ _ := (Fraction.Order.Field.le_div_iff_pos lPos).mp small
      have err := (form_bounds _ dPos.le errorBound w).2
      rw [form_difference piece u v w]
      apply add_le_add_direct le_rfl
      exact err.trans ((mul_le_mul_of_nonneg_left_direct ((inverse v hv).2 w) dPos.le).trans_eq
        (by rw [← mul_assoc, deltaM]))
  have posEq := cell.interval.eq_of_uniform_local (fun t => (counts t).signCounts.positive) rPos
    (fun hu hv close => Nat.le_antisymm (compare hu hv close) (compare hv hu
      ((show (_ - _) ^ 2 = (_ - _) ^ 2 by ring1).trans_le close))) hx hy
  have regular {t} (ht : cell.interval.Contains t) :=
    Hermitian.Diagonalization.zeroCount_eq_zero_of_det_ne_zero (piece.eval_hermitian h t) (counts t) (inverse t ht).1
  have zx := regular hx
  have zy := regular hy
  have tx := (counts x).signCounts_total
  have ty := (counts y).signCounts_total
  have negEq : (counts x).signCounts.negative = (counts y).signCounts.negative := by omega0
  change Hermitian.SignCounts.mk (counts x).signCounts.positive (counts x).signCounts.negative
    (counts x).signCounts.zero = _
  rw [posEq, negEq, zx.trans zy.symm]

/-- The inertia at the two endpoints of a determinant-clear cell agrees. -/
theorem inertia_eq_of_det_count_zero {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece)
    (cell : Interval.Proper.Cell)
    (clear : (detPoly piece).eval cell.interval.lower ≠ 0 ∨ (detPoly piece).eval cell.interval.upper ≠ 0)
    (zero : Basic.cellCount2 (detPoly piece) cell = 0) :
    (piece.prepareAt h cell.interval.lower).diagonalization.signCounts =
      (piece.prepareAt h cell.interval.upper).diagonalization.signCounts :=
  inertia_eq_of_det_count_zero_on piece h cell clear zero ⟨le_rfl, cell.proper.le⟩ ⟨cell.proper.le, le_rfl⟩

/-- The endpoint comparison also covers a gap of width zero between adjacent event cuts. -/
theorem inertia_eq_of_sturm_count_zero {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece)
    {a b : Rational} (le : a ≤ b) (clear : (detPoly piece).eval a ≠ 0 ∨ (detPoly piece).eval b ≠ 0)
    (zero : Basic.sturmRootCount2 (detPoly piece) a b = 0) :
    (piece.prepareAt h a).diagonalization.signCounts =
      (piece.prepareAt h b).diagonalization.signCounts := by
  by_cases same : a = b
  · rw [same]
  · exact inertia_eq_of_det_count_zero piece h ⟨⟨a, b, le⟩, lt_of_le_of_ne le same⟩ clear zero

end Purelib.LinearAlgebra.SpectralFlow.Algebraic

end
