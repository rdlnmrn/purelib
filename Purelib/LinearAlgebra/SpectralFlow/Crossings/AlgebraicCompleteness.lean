module

public import Purelib.LinearAlgebra.SpectralFlow.Crossings.Inventory
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.Components
public import Purelib.Polynomial.Winding.Path
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Data.Gaussian.Norm.Weighted
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Polynomial.Dense.Gaussian.Substitution.Affine
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Complex-strip clearance, algebraic-root completeness, polynomial monotonicity, and single-root uniqueness. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Crossings

open Purelib.Data
open Purelib.Data.Rat
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Gaussian.Sign.CauchyComparison (vertexHomotopyCorrection2)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
open Purelib.Polynomial.Dense.Gaussian.Components (realPart imagPart eval_realPart eval_imagPart)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Winding.Path
open Purelib.Geometry.Rational (Box)

/-! ## 1. Complex-strip determinant clearance around clear intervals -/

/-- Sum of two strictly positive rationals is strictly positive. -/
private theorem rat_add_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add_direct ha hb
  rwa [zero_add] at h

/-- Strict irreflexivity for rationals. -/
private theorem rat_lt_irrefl {a : Rational} (h : a < a) : False :=
  not_lt_of_ge (Basic.le_refl a) h

/-- Strict inequality from `a ≤ b` and `a ≠ b`. -/
private theorem rat_lt_of_le_of_ne {a b : Rational} (hLe : a ≤ b) (hNe : a ≠ b) : a < b := by
  by_cases h : a < b
  · exact h
  · exact (hNe (Basic.le_antisymm a b hLe (le_of_not_gt_direct h))).elim

/-- Nonnegativity of a natural cast into `Rational`. -/
private theorem rat_natCast_nonneg (n : Nat) : (0 : Rational) ≤ (n : Rational) :=
  Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)

/-- Half of a strictly negative rational is strictly negative. -/
private theorem rat_div_two_neg {x : Rational} (hx : x < 0) : x / 2 < 0 := by
  have hNeg : 0 < -x := by have h := neg_lt_neg_direct hx; rwa [neg_zero] at h
  have hPos : 0 < (-x) / 2 := div_pos_direct hNeg (by decide : (0 : Rational) < 2)
  have hN := neg_lt_neg_direct hPos
  rw [neg_zero] at hN
  have hEq : -((-x) / 2) = x / 2 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rwa [hEq] at hN

/-- Closed complex strip box `[lower, upper] × [-eta, eta]` in the Gaussian rational plane. -/
@[expose] def complexStripBox (lower upper eta : Rational) (ordered : lower ≤ upper) (etaNonneg : 0 ≤ eta) : Box where
  xLower := lower
  xUpper := upper
  yLower := -eta
  yUpper := eta
  x_valid := ordered
  y_valid := by
    have hNeg : -eta ≤ 0 := by
      have h := neg_le_neg_direct etaNonneg
      rwa [neg_zero] at h
    exact hNeg.trans etaNonneg

/-- Squared displacement from a real anchor `anchor ∈ [lower, upper]` to any point in `[lower, upper] × [-eta, eta]`. -/
theorem strip_displacement_le {lower upper eta anchor : Rational}
    (ordered : lower ≤ upper) (etaNonneg : 0 ≤ eta)
    (anchorIn : lower ≤ anchor ∧ anchor ≤ upper)
    {z : Canonical} (zIn : (complexStripBox lower upper eta ordered etaNonneg).Contains z) :
    normSq ((⟨anchor, 0⟩ : Canonical) - z) ≤ (upper - lower) ^ 2 + eta ^ 2 := by
  dsimp only [Box.Contains, complexStripBox] at zIn
  have reBound : (anchor - z.re) ^ 2 ≤ (upper - lower) ^ 2 := by
    by_cases hPos : 0 ≤ anchor - z.re
    · have hLe : anchor - z.re ≤ upper - lower := by
        have hNeg := neg_le_neg_direct zIn.1
        have hAdd := add_le_add_direct anchorIn.2 hNeg
        exact (show anchor - z.re = anchor + -z.re by ring1).trans_le (hAdd.trans_eq (by ring1))
      exact pow_le_pow_direct hPos hLe 2
    · have hNegPos : 0 ≤ z.re - anchor := by
        have hLt := lt_of_not_ge_direct hPos
        have hNeg := neg_lt_neg_direct hLt
        rw [neg_zero] at hNeg
        exact hNeg.le.trans_eq (by ring1)
      have hLe : z.re - anchor ≤ upper - lower := by
        have hNeg := neg_le_neg_direct anchorIn.1
        have hAdd := add_le_add_direct zIn.2.1 hNeg
        exact (show z.re - anchor = z.re + -anchor by ring1).trans_le (hAdd.trans_eq (by ring1))
      have hSq : (anchor - z.re) ^ 2 = (z.re - anchor) ^ 2 := by ring1
      rw [hSq]
      exact pow_le_pow_direct hNegPos hLe 2
  have imBound : (0 - z.im) ^ 2 ≤ eta ^ 2 := by
    have hEq : (0 - z.im) ^ 2 = z.im ^ 2 := by ring1
    rw [hEq]
    by_cases hPos : 0 ≤ z.im
    · exact pow_le_pow_direct hPos zIn.2.2.2 2
    · have hNegPos : 0 ≤ -z.im := by
        have hLt := lt_of_not_ge_direct hPos
        have hNeg := neg_lt_neg_direct hLt
        rw [neg_zero] at hNeg
        exact hNeg.le
      have hLe : -z.im ≤ eta := by
        have h := neg_le_neg_direct zIn.2.2.1
        rwa [neg_neg] at h
      have hSq : z.im ^ 2 = (-z.im) ^ 2 := by ring1
      rw [hSq]
      exact pow_le_pow_direct hNegPos hLe 2
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  change (anchor - z.re) * (anchor - z.re) + (0 - z.im) * (0 - z.im) ≤ _
  have eqSq : (anchor - z.re) * (anchor - z.re) + (0 - z.im) * (0 - z.im) =
      (anchor - z.re) ^ 2 + (0 - z.im) ^ 2 := by ring1
  rw [eqSq]
  exact add_le_add_direct reBound imBound

/-- Complex matrix difference `H(anchor) - H(z)` for any Gaussian point `z`. -/
@[expose] def complexVariationMatrix {n : Nat} (piece : RawPiece n) (anchor : Rational) (z : Canonical) :
    SquareMatrix Canonical n :=
  matrixOfFn fun row column => piece.eval anchor row column - Evaluation.evalMatrix z piece.entries row column

/-- Uniform Frobenius norm bound on `H(anchor) - H(z)` over the complex strip `[lower, upper] × [-eta, eta]`. -/
theorem complexVariationMatrix_norm_le {n : Nat} (piece : RawPiece n)
    {lower upper eta anchor : Rational} (ordered : lower ≤ upper) (etaNonneg : 0 ≤ eta)
    (anchorIn : lower ≤ anchor ∧ anchor ≤ upper)
    {z : Canonical} (zIn : (complexStripBox lower upper eta ordered etaNonneg).Contains z) :
    Gaussian.Norm.matrix (complexVariationMatrix piece anchor z) ≤
      piece.variationSlope (complexStripBox lower upper eta ordered etaNonneg) * ((upper - lower) ^ 2 + eta ^ 2) := by
  let box := complexStripBox lower upper eta ordered etaNonneg
  have anchorInBox : box.Contains (⟨anchor, 0⟩ : Canonical) := by
    have hNeg : -eta ≤ 0 := by
      have h := neg_le_neg_direct etaNonneg; rwa [neg_zero] at h
    exact ⟨anchorIn.1, anchorIn.2, hNeg, etaNonneg⟩
  have dist := strip_displacement_le ordered etaNonneg anchorIn zIn
  unfold Gaussian.Norm.matrix Gaussian.Norm.vector complexVariationMatrix RawPiece.variationSlope
  calc
    _ ≤ sumFin (fun row : Fin n => sumFin fun column : Fin n =>
          denseLipschitzBound (piece.entries row column) box * ((upper - lower) ^ 2 + eta ^ 2)) := by
      apply sumFin_le
      intro row
      apply sumFin_le
      intro column
      rw [SquareMatrix.matrixOfFn, Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]
      change normSq (Evaluation.evalMatrix ⟨anchor, 0⟩ piece.entries row column -
        Evaluation.evalMatrix z piece.entries row column) ≤ _
      rw [Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
      exact (normSq_eval_sub_eval_le_denseLipschitzBound _ anchorInBox zIn).trans
        (mul_le_mul_of_nonneg_left_direct dist (denseLipschitzBound_pos _ _).le)
    _ = sumFin (fun row : Fin n =>
        (sumFin fun column : Fin n => denseLipschitzBound (piece.entries row column) box) *
          ((upper - lower) ^ 2 + eta ^ 2)) := by
      apply sumFin_congr; intro row; exact sumFin_mul_right _ _
    _ = _ := sumFin_mul_right _ _

/-- Vector quadrance triangle inequality `‖u + v‖² ≤ 2 ‖u‖² + 2 ‖v‖²`. -/
private theorem vector_norm_add_le_two {n : Nat} (u v : Data.Vector Canonical n) :
    Gaussian.Norm.vector (Data.Vector.Basic.vectorOfFn fun i => u i + v i) ≤
      2 * Gaussian.Norm.vector u + 2 * Gaussian.Norm.vector v := by
  unfold Gaussian.Norm.vector
  have term : ∀ i : Fin n, normSq ((Data.Vector.Basic.vectorOfFn fun j => u j + v j) i) ≤
      2 * normSq (u i) + 2 * normSq (v i) := by
    intro i
    rw [Data.Vector.Basic.vectorOfFn_apply]
    have h := Gaussian.Norm.Weighted.normSq_add_le_parameter (1 : Rational) (by decide : (0 : Rational) < 1) (u i) (v i)
    have c1 : (1 : Rational) + 1 = 2 := by decide
    have c2 : (2 : Rational) / 1 = 2 := by decide
    rw [c1, c2] at h
    exact h
  have summed := sumFin_le term
  rw [Purelib.Algebra.FiniteSum.Fin.sumFin_add] at summed
  have hL : (sumFin fun i : Fin n => 2 * normSq (u i)) = 2 * sumFin (fun i : Fin n => normSq (u i)) :=
    Purelib.Algebra.FiniteSum.Fin.sumFin_mul_left (2 : Rational) _
  have hR : (sumFin fun i : Fin n => 2 * normSq (v i)) = 2 * sumFin (fun i : Fin n => normSq (v i)) :=
    Purelib.Algebra.FiniteSum.Fin.sumFin_mul_left (2 : Rational) _
  rw [hL, hR] at summed
  exact summed

/-- Complex perturbation coercivity: if `A` has action gap `g > 0` and an arbitrary complex matrix `B`
satisfies `2 * n * ‖A - B‖_F² < g`, then `B` has positive determinant quadrance
`((g - 2 * n * ‖A - B‖_F²) / 2)^n` and therefore `scalarDeterminant n B ≠ 0`. -/
theorem scalarDeterminant_ne_zero_of_complex_perturbation {n : Nat}
    (A B : SquareMatrix Canonical n) {g : Rational}
    (gapA : ∀ v : Data.Vector Canonical n, g * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (matrixVector A v))
    (small : 2 * (n : Rational) * Gaussian.Norm.matrix (matrixOfFn fun r c => A r c - B r c) < g) :
    Laplace.scalarDeterminant n B ≠ 0 := by
  let E : SquareMatrix Canonical n := matrixOfFn fun r c => A r c - B r c
  let c : Rational := (g - 2 * (n : Rational) * Gaussian.Norm.matrix E) / 2
  have cPos : 0 < c := div_pos_direct (sub_pos_direct small) (by decide : (0 : Rational) < 2)
  have gapB : ∀ v : Data.Vector Canonical n, c * Gaussian.Norm.vector v ≤ (quadraticForm (gram B) v).re := by
    intro v
    rw [quadraticForm_gram_re]
    have splitVec : matrixVector A v =
        Data.Vector.Basic.vectorOfFn fun i => matrixVector B v i + matrixVector E v i := by
      apply Data.Vector.Basic.vector_ext
      intro i
      rw [Data.Vector.Basic.vectorOfFn_apply, Multiplication.matrixVector_apply,
        Multiplication.matrixVector_apply, Multiplication.matrixVector_apply,
        ← Purelib.Algebra.FiniteSum.Fin.sumFin_add]
      apply sumFin_congr
      intro j
      change A i j * v j = B i j * v j + (matrixOfFn fun r col => A r col - B r col) i j * v j
      rw [matrixOfFn_apply]
      ring1
    have hTri := vector_norm_add_le_two (matrixVector B v) (matrixVector E v)
    rw [← splitVec] at hTri
    have hE : Gaussian.Norm.vector (matrixVector E v) ≤
        (n : Rational) * Gaussian.Norm.matrix E * Gaussian.Norm.vector v :=
      Gaussian.Norm.matrixVector_le E v
    have hStep : g * Gaussian.Norm.vector v ≤
        2 * Gaussian.Norm.vector (matrixVector B v) +
          2 * ((n : Rational) * Gaussian.Norm.matrix E * Gaussian.Norm.vector v) := by
      exact (gapA v).trans (hTri.trans (add_le_add_direct (Basic.le_refl _)
        (mul_le_mul_of_nonneg_left_direct hE (by decide : (0 : Rational) ≤ 2))))
    have hSub : (g - 2 * (n : Rational) * Gaussian.Norm.matrix E) * Gaussian.Norm.vector v ≤
        2 * Gaussian.Norm.vector (matrixVector B v) := by
      have hNeg := neg_le_neg_direct
        (Basic.le_refl (2 * ((n : Rational) * Gaussian.Norm.matrix E * Gaussian.Norm.vector v)))
      have hAdd := add_le_add_direct hStep hNeg
      exact (show (g - 2 * (n : Rational) * Gaussian.Norm.matrix E) * Gaussian.Norm.vector v =
          g * Gaussian.Norm.vector v +
            -(2 * ((n : Rational) * Gaussian.Norm.matrix E * Gaussian.Norm.vector v)) by ring1).trans_le
        (hAdd.trans_eq (by ring1))
    have invPos : (0 : Rational) < (2 : Rational)⁻¹ := inv_pos_direct (by decide : (0 : Rational) < 2)
    have scaled := mul_le_mul_of_nonneg_right_direct hSub invPos.le
    have lhsEq : (g - 2 * (n : Rational) * Gaussian.Norm.matrix E) * Gaussian.Norm.vector v * (2 : Rational)⁻¹ =
        c * Gaussian.Norm.vector v := by
      unfold c
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
    have rhsEq : 2 * Gaussian.Norm.vector (matrixVector B v) * (2 : Rational)⁻¹ =
        Gaussian.Norm.vector (matrixVector B v) := by
      calc
        2 * Gaussian.Norm.vector (matrixVector B v) * (2 : Rational)⁻¹ =
            Gaussian.Norm.vector (matrixVector B v) * (2 * (2 : Rational)⁻¹) := by ring1
        _ = Gaussian.Norm.vector (matrixVector B v) * 1 := by
            rw [Rat.Fraction.Field.mul_inv_cancel 2 (by decide)]
        _ = Gaussian.Norm.vector (matrixVector B v) := mul_one _
    rw [lhsEq, rhsEq] at scaled
    exact scaled
  have gramHerm : IsHermitian (gram B) := by
    apply (isHermitian_iff_adjoint _).mpr
    unfold gram
    rw [adjoint_mul, adjoint_adjoint]
  have detLower := coercive_determinant_lower c cPos (gram B) gramHerm gapB
  rw [scalarDeterminant_gram_re] at detLower
  intro detZero
  rw [detZero, Gaussian.Norm.Basic.normSq_zero] at detLower
  exact not_lt_of_ge detLower (pow_pos_direct cPos n)

set_option genInjectivity false in
/-- Complex-strip clearance tree certifying `det(H(z)) ≠ 0` throughout a complex strip around `[lower, upper]`. -/
inductive StripClearance {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece) :
    (lower upper : Rational) → lower ≤ upper → Type where
  /-- One complex strip cell `[lower, upper] × [-eta, eta]` anchored at `anchor ∈ [lower, upper]` whose
  complex Frobenius variation stays strictly below `actionGap / (2 * n)`. -/
  | direct {lower upper : Rational} (ordered : lower ≤ upper)
      (eta : Rational) (etaPos : 0 < eta)
      (anchor : Rational) (anchorIn : lower ≤ anchor ∧ anchor ≤ upper)
      (endpoint : Diagonalization.EndpointPreparation (piece.eval anchor) (piece.eval_hermitian hermitian anchor))
      (clear : Diagonalization.EndpointClear endpoint.diagonalization)
      (outcome_eq : endpoint.outcome = .clear clear)
      (bound_lt : 2 * (n : Rational) * (piece.variationSlope (complexStripBox lower upper eta ordered etaPos.le) *
        ((upper - lower) ^ 2 + eta ^ 2)) < clear.inverse.actionGap) :
      StripClearance piece hermitian lower upper ordered
  /-- Bisection into two certified adjacent complex-strip cells sharing `mid`. -/
  | split {lower mid upper : Rational} (ordered : lower ≤ upper)
      (leftOrdered : lower ≤ mid) (rightOrdered : mid ≤ upper)
      (left : StripClearance piece hermitian lower mid leftOrdered)
      (right : StripClearance piece hermitian mid upper rightOrdered) :
      StripClearance piece hermitian lower upper ordered

constructive_injectivity StripClearance

namespace StripClearance

/-- Minimum strip half-height `η > 0` across all cells of a `StripClearance` tree. -/
@[expose] def minHeight {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    StripClearance piece hermitian lower upper ordered → Rational
  | _, _, _, .direct _ eta _ _ _ _ _ _ _ => eta
  | _, _, _, .split _ _ _ left right => min left.minHeight right.minHeight

/-- The minimum strip half-height is strictly positive. -/
theorem minHeight_pos {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : StripClearance piece hermitian lower upper ordered) : 0 < cert.minHeight := by
  induction cert with
  | direct _ _ etaPos _ _ _ _ _ _ => exact etaPos
  | split _ _ _ _ _ ihL ihR => exact Basic.lt_min ihL ihR

/-- Every Gaussian rational point `z ∈ [lower, upper] × [-cert.minHeight, cert.minHeight]`
has nonzero matrix determinant `det(H(z)) ≠ 0`. -/
theorem determinant_ne_zero_at {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : StripClearance piece hermitian lower upper ordered)
    (z : Canonical)
    (inside : (complexStripBox lower upper cert.minHeight ordered cert.minHeight_pos.le).Contains z) :
    Laplace.scalarDeterminant n (Evaluation.evalMatrix z piece.entries) ≠ 0 := by
  induction cert with
  | @direct l u ord eta etaPos anchor anchorIn endpoint clear _ bound_lt =>
      have varLe := complexVariationMatrix_norm_le piece ord etaPos.le anchorIn inside
      have coeffNonneg : (0 : Rational) ≤ 2 * (n : Rational) :=
        mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (rat_natCast_nonneg n)
      have small : 2 * (n : Rational) * Gaussian.Norm.matrix (complexVariationMatrix piece anchor z) <
          clear.inverse.actionGap :=
        (mul_le_mul_of_nonneg_left_direct varLe coeffNonneg).trans_lt bound_lt
      exact scalarDeterminant_ne_zero_of_complex_perturbation (piece.eval anchor)
        (Evaluation.evalMatrix z piece.entries) clear.inverse.actionGap_lower small
  | @split l m u ord lOrd rOrd left right ihL ihR =>
      have hMinL : min left.minHeight right.minHeight ≤ left.minHeight := Basic.min_le_left _ _
      have hMinR : min left.minHeight right.minHeight ≤ right.minHeight := Basic.min_le_right _ _
      by_cases hLeft : z.re ≤ m
      · exact ihL ⟨inside.1, hLeft, (neg_le_neg_direct hMinL).trans inside.2.2.1, inside.2.2.2.trans hMinL⟩
      · exact ihR ⟨(lt_of_not_ge_direct hLeft).le, inside.2.1,
          (neg_le_neg_direct hMinR).trans inside.2.2.1, inside.2.2.2.trans hMinR⟩

end StripClearance

/-- Check if a single complex-strip half-height `eta > 0` certifies a clear leaf cell. -/
private def findStripHeight {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper)
    (anchor : Rational) (anchorIn : lower ≤ anchor ∧ anchor ≤ upper)
    (endpoint : Diagonalization.EndpointPreparation (piece.eval anchor) (piece.eval_hermitian hermitian anchor))
    (clear : Diagonalization.EndpointClear endpoint.diagonalization) (outcome_eq : endpoint.outcome = .clear clear) :
    Nat → Rational → Option (StripClearance piece hermitian lower upper ordered)
  | 0, _ => none
  | fuel + 1, eta =>
      if hPos : 0 < eta then
        if hBound : 2 * (n : Rational) * (piece.variationSlope (complexStripBox lower upper eta ordered hPos.le) *
            ((upper - lower) ^ 2 + eta ^ 2)) < clear.inverse.actionGap then
          some (.direct ordered eta hPos anchor anchorIn endpoint clear outcome_eq hBound)
        else
          findStripHeight piece hermitian lower upper ordered anchor anchorIn endpoint clear outcome_eq
            fuel (eta / 2)
      else
        none

/-- Executable complex-strip clearance certificate builder via recursive bisection and halving `η`. -/
def certifyStripClearance {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece) :
    (budget etaSteps : Nat) → (lower upper : Rational) → (ordered : lower ≤ upper) →
    Option (StripClearance piece hermitian lower upper ordered)
  | budget, etaSteps, lower, upper, ordered =>
      let epL := piece.prepareAt hermitian lower
      match hOutL : epL.outcome with
      | .singular _ _ => none
      | .clear clearL =>
          match findStripHeight piece hermitian lower upper ordered lower ⟨Basic.le_refl _, ordered⟩
              epL clearL hOutL etaSteps ((upper - lower) / 2 + (1 : Rational) / 16) with
          | some cert => some cert
          | none =>
              match budget with
              | 0 => none
              | nextBudget + 1 =>
                  let mid := (lower + upper) / 2
                  let bounds := midpoint_between ordered
                  match certifyStripClearance piece hermitian nextBudget etaSteps lower mid bounds.1,
                      certifyStripClearance piece hermitian nextBudget etaSteps mid upper bounds.2 with
                  | some lCert, some rCert => some (.split ordered bounds.1 bounds.2 lCert rCert)
                  | _, _ => none

/-! ## 2. Uniform positive lower margin from `RealPolyPos` and constructive polynomial monotonicity -/

/-- Exact rational uniform positive lower bound extracted from a `RealPolyPos` tree (no square roots). -/
@[expose] def RealPolyPos.minMargin {p : Poly} :
    {lower upper : Rational} → {ordered : lower ≤ upper} → RealPolyPos p lower upper ordered → Rational
  | lower, upper, ordered, .direct _ _ _ =>
      let r := (p.eval ⟨lower, 0⟩).re
      let v := denseLipschitzBound p (parameterBox lower upper ordered) * (upper - lower) ^ 2
      (r ^ 2 - v) / (2 * r)
  | _, _, _, .split _ _ _ left right => min left.minMargin right.minMargin

/-- The extracted rational margin `cert.minMargin` is strictly positive. -/
theorem RealPolyPos.minMargin_pos {p : Poly} {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : RealPolyPos p lower upper ordered) : 0 < cert.minMargin := by
  induction cert with
  | @direct l u ord posLower bound_lt =>
      unfold minMargin
      exact div_pos_direct (sub_pos_direct bound_lt)
        (mul_pos_direct (by decide : (0 : Rational) < 2) posLower)
  | split _ _ _ _ _ ihL ihR => exact Basic.lt_min ihL ihR

/-- Every point `t ∈ [lower, upper]` satisfies `cert.minMargin ≤ (p.eval ⟨t, 0⟩).re`. -/
theorem RealPolyPos.minMargin_le {p : Poly} {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : RealPolyPos p lower upper ordered) (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    cert.minMargin ≤ (p.eval ⟨t, 0⟩).re := by
  induction cert with
  | @direct l u ord posLower bound_lt =>
      let box := parameterBox l u ord
      let r := (p.eval ⟨l, 0⟩).re
      let v := denseLipschitzBound p box * (u - l) ^ 2
      let m := (r ^ 2 - v) / (2 * r)
      have lIn : box.Contains (⟨l, 0⟩ : Canonical) := ⟨Basic.le_refl _, ord, Basic.le_refl _, Basic.le_refl _⟩
      have tIn : box.Contains (⟨t, 0⟩ : Canonical) := ⟨inside.1, inside.2, Basic.le_refl _, Basic.le_refl _⟩
      have dist := parameter_displacement_le l u t inside
      have lip : normSq (p.eval ⟨l, 0⟩ - p.eval ⟨t, 0⟩) ≤ v :=
        (normSq_eval_sub_eval_le_denseLipschitzBound p lIn tIn).trans
          (mul_le_mul_of_nonneg_left_direct dist (denseLipschitzBound_pos p box).le)
      have reSqLe : (r - (p.eval ⟨t, 0⟩).re) ^ 2 ≤ normSq (p.eval ⟨l, 0⟩ - p.eval ⟨t, 0⟩) := by
        let d := p.eval ⟨l, 0⟩ - p.eval ⟨t, 0⟩
        change d.re ^ 2 ≤ normSq d
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        change d.re ^ 2 ≤ d.re * d.re + d.im * d.im
        have nonneg : 0 ≤ d.im * d.im := by have h := sq_nonneg_direct d.im; rw [pow_two] at h; exact h
        calc
          d.re ^ 2 = d.re * d.re + 0 := by ring1
          _ ≤ d.re * d.re + d.im * d.im := add_le_add_direct (Basic.le_refl _) nonneg
      have diffLe : (r - (p.eval ⟨t, 0⟩).re) ^ 2 ≤ v := reSqLe.trans lip
      by_cases hGe : m ≤ (p.eval ⟨t, 0⟩).re
      · exact hGe
      · have hLt : (p.eval ⟨t, 0⟩).re < m := lt_of_not_ge_direct hGe
        have rNe : r ≠ 0 := posLower.ne.symm
        have twoRPos : 0 < 2 * r := mul_pos_direct (by decide : (0 : Rational) < 2) posLower
        have twoRNe : 2 * r ≠ 0 := twoRPos.ne.symm
        have rSubM : r - m = (r ^ 2 + v) / (2 * r) := by
          unfold m
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          have hMul : (r - (r ^ 2 - v) * (2 * r)⁻¹) * (2 * r) = r ^ 2 + v := by
            calc
              (r - (r ^ 2 - v) * (2 * r)⁻¹) * (2 * r) =
                  r * (2 * r) - (r ^ 2 - v) * ((2 * r)⁻¹ * (2 * r)) := by ring1
              _ = r * (2 * r) - (r ^ 2 - v) * 1 := by rw [Rat.Fraction.Field.inv_mul_cancel (2 * r) twoRNe]
              _ = r ^ 2 + v := by ring1
          calc
            r - (r ^ 2 - v) * (2 * r)⁻¹ = (r - (r ^ 2 - v) * (2 * r)⁻¹) * ((2 * r) * (2 * r)⁻¹) := by
                rw [Rat.Fraction.Field.mul_inv_cancel (2 * r) twoRNe, mul_one]
            _ = ((r - (r ^ 2 - v) * (2 * r)⁻¹) * (2 * r)) * (2 * r)⁻¹ := by ring1
            _ = (r ^ 2 + v) * (2 * r)⁻¹ := by rw [hMul]
        have vNonneg : 0 ≤ v := mul_nonneg_direct (denseLipschitzBound_pos p box).le (sq_nonneg_direct (u - l))
        have rSubMPos : 0 < r - m := by
          rw [rSubM]
          exact div_pos_direct (add_pos_of_pos_of_nonneg_direct (pow_pos_direct posLower 2) vNonneg) twoRPos
        have gtRSubM : r - m < r - (p.eval ⟨t, 0⟩).re := by
          have h := add_lt_add_left_direct (neg_lt_neg_direct hLt) r
          exact (show r - m = r + -m by ring1).trans_lt (h.trans_eq (by ring1))
        have sqGt : (r - m) ^ 2 < (r - (p.eval ⟨t, 0⟩).re) ^ 2 := by
          rw [pow_two, pow_two]
          have h1 : (r - m) * (r - m) < (r - m) * (r - (p.eval ⟨t, 0⟩).re) :=
            mul_lt_mul_of_pos_left_direct rSubMPos gtRSubM
          have h2 : (r - m) * (r - (p.eval ⟨t, 0⟩).re) < (r - (p.eval ⟨t, 0⟩).re) * (r - (p.eval ⟨t, 0⟩).re) :=
            mul_lt_mul_of_pos_right_direct gtRSubM (rSubMPos.trans gtRSubM)
          exact h1.trans h2
        have rSubMSqGtV : v < (r - m) ^ 2 := by
          rw [rSubM, Rat.Fraction.Field.div_eq_mul_inv_direct]
          have diffSqPos : 0 < (r ^ 2 - v) ^ 2 := pow_pos_direct (sub_pos_direct bound_lt) 2
          have denomSqPos : 0 < (2 * r) ^ 2 := pow_pos_direct twoRPos 2
          have idEq : ((r ^ 2 + v) * (2 * r)⁻¹) ^ 2 = v + (r ^ 2 - v) ^ 2 * ((2 * r)⁻¹) ^ 2 := by
            have invSq : (2 * r) ^ 2 * ((2 * r)⁻¹) ^ 2 = 1 := by
              calc
                (2 * r) ^ 2 * ((2 * r)⁻¹) ^ 2 = ((2 * r) * (2 * r)⁻¹) * ((2 * r) * (2 * r)⁻¹) := by ring1
                _ = 1 * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel (2 * r) twoRNe]
                _ = 1 := by ring1
            calc
              ((r ^ 2 + v) * (2 * r)⁻¹) ^ 2 =
                  ((2 * r) ^ 2 * v + (r ^ 2 - v) ^ 2) * ((2 * r)⁻¹) ^ 2 := by ring1
              _ = v * ((2 * r) ^ 2 * ((2 * r)⁻¹) ^ 2) + (r ^ 2 - v) ^ 2 * ((2 * r)⁻¹) ^ 2 := by ring1
              _ = v * 1 + (r ^ 2 - v) ^ 2 * ((2 * r)⁻¹) ^ 2 := by rw [invSq]
              _ = v + (r ^ 2 - v) ^ 2 * ((2 * r)⁻¹) ^ 2 := by ring1
          rw [idEq]
          have extraPos : 0 < (r ^ 2 - v) ^ 2 * ((2 * r)⁻¹) ^ 2 :=
            mul_pos_direct diffSqPos (pow_pos_direct (inv_pos_direct twoRPos) 2)
          have h := add_lt_add_left_direct extraPos v
          rwa [add_zero] at h
        exact (not_lt_of_ge diffLe (rSubMSqGtV.trans sqGt)).elim
  | @split l m u ord _ _ left right ihL ihR =>
      by_cases hLeft : t ≤ m
      · exact (Basic.min_le_left _ _).trans (ihL ⟨inside.1, hLeft⟩)
      · exact (Basic.min_le_right _ _).trans (ihR ⟨(lt_of_not_ge_direct hLeft).le, inside.2⟩)

/-- Local Taylor monotonicity step: for any polynomial `q` with `m ≤ Re(q'(u))` on `[lower, upper]`,
any sufficiently small positive step `v - u` gives `Re(q(u)) < Re(q(v))`. -/
private theorem real_poly_step_lt {q : Poly}
    {lower upper m : Rational} (ordered : lower ≤ upper) (mPos : 0 < m)
    (derivGe : ∀ t : Rational, lower ≤ t ∧ t ≤ upper → m ≤ ((derivative q).eval ⟨t, 0⟩).re)
    {u v : Rational} (uIn : lower ≤ u ∧ u ≤ upper) (vIn : lower ≤ v ∧ v ≤ upper)
    (uLtV : u < v)
    (smallStep : denseTaylorRemainderBound q (parameterBox lower upper ordered) * (v - u) ^ 2 < m ^ 2) :
    (q.eval ⟨u, 0⟩).re < (q.eval ⟨v, 0⟩).re := by
  let box := parameterBox lower upper ordered
  have uBox : box.Contains (⟨u, 0⟩ : Canonical) := ⟨uIn.1, uIn.2, Basic.le_refl _, Basic.le_refl _⟩
  have vBox : box.Contains (⟨v, 0⟩ : Canonical) := ⟨vIn.1, vIn.2, Basic.le_refl _, Basic.le_refl _⟩
  have hTaylor := normSq_dense_taylor_remainder_le q vBox uBox
  have hDiffNorm : normSq ((⟨v, 0⟩ : Canonical) - ⟨u, 0⟩) = (v - u) ^ 2 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (v - u) * (v - u) + (0 - 0) * (0 - 0) = (v - u) ^ 2
    ring1
  have hRemLe : denseEvalTaylorRemainderBound q box ≤ denseTaylorRemainderBound q box :=
    Basic.le_max_right _ _
  have hRemBound : normSq (q.eval ⟨v, 0⟩ - q.eval ⟨u, 0⟩ - (derivative q).eval ⟨u, 0⟩ * (⟨v, 0⟩ - ⟨u, 0⟩)) ≤
      denseTaylorRemainderBound q box * ((v - u) ^ 2) ^ 2 := by
    have h1 : normSq (q.eval ⟨v, 0⟩ - q.eval ⟨u, 0⟩ - (GCD.derivative q).eval ⟨u, 0⟩ * (⟨v, 0⟩ - ⟨u, 0⟩)) ≤
        denseTaylorRemainderBound q box * normSq ((⟨v, 0⟩ : Canonical) - ⟨u, 0⟩) ^ 2 :=
      hTaylor.trans (mul_le_mul_of_nonneg_right_direct hRemLe (sq_nonneg_direct _))
    rw [hDiffNorm] at h1
    exact h1
  have hReSqLe : ((q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re - ((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 ≤
      normSq (q.eval ⟨v, 0⟩ - q.eval ⟨u, 0⟩ - (derivative q).eval ⟨u, 0⟩ * (⟨v, 0⟩ - ⟨u, 0⟩)) := by
    let err := q.eval ⟨v, 0⟩ - q.eval ⟨u, 0⟩ - (derivative q).eval ⟨u, 0⟩ * (⟨v, 0⟩ - ⟨u, 0⟩)
    have errRe : err.re = (q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re - ((derivative q).eval ⟨u, 0⟩).re * (v - u) := by
      dsimp only [err]
      change (q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re -
        (((derivative q).eval ⟨u, 0⟩).re * (v - u) - ((derivative q).eval ⟨u, 0⟩).im * (0 - 0)) = _
      ring1
    rw [← errRe, Gaussian.Norm.Basic.normSq_eq_canonical]
    have nonneg : 0 ≤ err.im * err.im := by have h := sq_nonneg_direct err.im; rw [pow_two] at h; exact h
    calc
      err.re ^ 2 = err.re * err.re + 0 := by ring1
      _ ≤ err.re * err.re + err.im * err.im := add_le_add_direct (Basic.le_refl _) nonneg
  have hStepPos : 0 < v - u := sub_pos_direct uLtV
  have hStepSqPos : 0 < (v - u) ^ 2 := pow_pos_direct hStepPos 2
  have hErrLt : ((q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re - ((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 <
      (((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 := by
    have hDGe : m ≤ ((derivative q).eval ⟨u, 0⟩).re := derivGe u uIn
    have hDSq : m ^ 2 ≤ ((derivative q).eval ⟨u, 0⟩).re ^ 2 := pow_le_pow_direct mPos.le hDGe 2
    have hMul := mul_lt_mul_of_pos_right_direct smallStep hStepSqPos
    have hBound2 : denseTaylorRemainderBound q box * ((v - u) ^ 2) ^ 2 <
        (((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 := by
      calc
        denseTaylorRemainderBound q box * ((v - u) ^ 2) ^ 2 =
            denseTaylorRemainderBound q box * (v - u) ^ 2 * (v - u) ^ 2 := by ring1
        _ < m ^ 2 * (v - u) ^ 2 := hMul
        _ ≤ ((derivative q).eval ⟨u, 0⟩).re ^ 2 * (v - u) ^ 2 :=
            mul_le_mul_of_nonneg_right_direct hDSq hStepSqPos.le
        _ = (((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 := by ring1
    exact (hReSqLe.trans hRemBound).trans_lt hBound2
  by_cases hLt : (q.eval ⟨u, 0⟩).re < (q.eval ⟨v, 0⟩).re
  · exact hLt
  · have hLe : (q.eval ⟨v, 0⟩).re ≤ (q.eval ⟨u, 0⟩).re := le_of_not_gt_direct hLt
    have hDiffNonpos : (q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re ≤ 0 := by
      have h := add_le_add_direct hLe (Basic.le_refl (-(q.eval ⟨u, 0⟩).re))
      exact (show (q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re = (q.eval ⟨v, 0⟩).re + -(q.eval ⟨u, 0⟩).re by ring1).trans_le
        (h.trans_eq (by ring1))
    have hNegNonneg : 0 ≤ -((q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re) := by
      have h := neg_le_neg_direct hDiffNonpos; rwa [neg_zero] at h
    have hDerivPos : 0 < ((derivative q).eval ⟨u, 0⟩).re * (v - u) :=
      mul_pos_direct (mPos.trans_le (derivGe u uIn)) hStepPos
    have hGe : ((derivative q).eval ⟨u, 0⟩).re * (v - u) ≤
        ((derivative q).eval ⟨u, 0⟩).re * (v - u) - ((q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re) := by
      have h := add_le_add_direct (Basic.le_refl (((derivative q).eval ⟨u, 0⟩).re * (v - u))) hNegNonneg
      rw [add_zero] at h
      exact h.trans_eq (by ring1)
    have hSqGe := pow_le_pow_direct hDerivPos.le hGe 2
    have hFlip : (((derivative q).eval ⟨u, 0⟩).re * (v - u) - ((q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re)) ^ 2 =
        ((q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re - ((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 := by ring1
    rw [hFlip] at hSqGe
    exact (not_lt_of_ge hSqGe hErrLt).elim

/-- Constructive polynomial strict monotonicity on `[lower, upper]` directly from `RealPolyPos (derivative q)`. -/
theorem strictMono_of_realPolyPos_derivative {q : Poly}
    {lower upper : Rational} (ordered : lower ≤ upper)
    (derivPos : RealPolyPos (derivative q) lower upper ordered)
    {x y : Rational} (xIn : lower ≤ x ∧ x ≤ upper) (yIn : lower ≤ y ∧ y ≤ upper) (xLtY : x < y) :
    (q.eval ⟨x, 0⟩).re < (q.eval ⟨y, 0⟩).re := by
  let m := derivPos.minMargin
  have mPos : 0 < m := derivPos.minMargin_pos
  let R := denseTaylorRemainderBound q (parameterBox lower upper ordered)
  have RPos : 0 < R := denseTaylorRemainderBound_pos q _
  let ratio : Rational := R * (y - x) ^ 2 / m ^ 2
  let N : Nat := Rounding.Floor.ceilNat ratio + 1
  have NPos : 0 < N := Nat.zero_lt_succ _
  have NRatPos : (0 : Rational) < (N : Rational) := Rat.Fraction.Cast.Order.natCast_pos_direct NPos
  have NRatNe : (N : Rational) ≠ 0 := NRatPos.ne.symm
  have NGeOne : (1 : Rational) ≤ (N : Rational) :=
    Rat.Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_succ (Nat.zero_le _))
  have ratioNonneg : 0 ≤ ratio :=
    div_nonneg_direct (mul_nonneg_direct RPos.le (sq_nonneg_direct (y - x))) (pow_pos_direct mPos 2).le
  have ratioLtN : ratio < (N : Rational) := by
    have hLe : ratio ≤ (Rounding.Floor.ceilNat ratio : Rational) :=
      Rounding.Floor.le_natCast_ceilNat_of_nonneg ratioNonneg
    have hLt : (Rounding.Floor.ceilNat ratio : Rational) < (N : Rational) :=
      Rat.Fraction.Cast.Order.natCast_lt_direct (Nat.lt_succ_self _)
    exact hLe.trans_lt hLt
  have ratioLtNSq : ratio < (N : Rational) ^ 2 := by
    have hNLeNSq : (N : Rational) ≤ (N : Rational) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left_direct NGeOne NRatPos.le
      rw [mul_one] at h
      exact h.trans_eq (by ring1)
    exact ratioLtN.trans_le hNLeNSq
  let h : Rational := (y - x) / (N : Rational)
  have hPos : 0 < h := div_pos_direct (sub_pos_direct xLtY) NRatPos
  have smallStep : R * h ^ 2 < m ^ 2 := by
    have mSqPos : 0 < m ^ 2 := pow_pos_direct mPos 2
    have NSqPos : 0 < (N : Rational) ^ 2 := pow_pos_direct NRatPos 2
    have h1 := mul_lt_mul_of_pos_right_direct ratioLtNSq mSqPos
    unfold ratio at h1
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
      Rat.Fraction.Field.inv_mul_cancel (m ^ 2) mSqPos.ne.symm, mul_one] at h1
    have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct NSqPos)
    have lhsEq : R * (y - x) ^ 2 * ((N : Rational) ^ 2)⁻¹ = R * h ^ 2 := by
      unfold h
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have invSq : ((N : Rational) ^ 2)⁻¹ = ((N : Rational)⁻¹) ^ 2 := by
        have hP : (N : Rational) ^ 2 * ((N : Rational)⁻¹) ^ 2 = 1 := by
          calc
            (N : Rational) ^ 2 * ((N : Rational)⁻¹) ^ 2 =
                ((N : Rational) * (N : Rational)⁻¹) * ((N : Rational) * (N : Rational)⁻¹) := by ring1
            _ = 1 * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel (N : Rational) NRatNe]
            _ = 1 := by ring1
        calc
          ((N : Rational) ^ 2)⁻¹ = ((N : Rational) ^ 2)⁻¹ * ((N : Rational) ^ 2 * ((N : Rational)⁻¹) ^ 2) := by
              rw [hP, mul_one]
          _ = (((N : Rational) ^ 2)⁻¹ * (N : Rational) ^ 2) * ((N : Rational)⁻¹) ^ 2 := by ring1
          _ = 1 * ((N : Rational)⁻¹) ^ 2 := by rw [Rat.Fraction.Field.inv_mul_cancel _ NSqPos.ne.symm]
          _ = ((N : Rational)⁻¹) ^ 2 := one_mul _
      rw [invSq]; ring1
    have rhsEq : (N : Rational) ^ 2 * m ^ 2 * ((N : Rational) ^ 2)⁻¹ = m ^ 2 := by
      calc
        (N : Rational) ^ 2 * m ^ 2 * ((N : Rational) ^ 2)⁻¹ =
            m ^ 2 * ((N : Rational) ^ 2 * ((N : Rational) ^ 2)⁻¹) := by ring1
        _ = m ^ 2 * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ NSqPos.ne.symm]
        _ = m ^ 2 := mul_one _
    rw [lhsEq, rhsEq] at h2
    exact h2
  have gridIn : ∀ k : Nat, k ≤ N → lower ≤ x + (k : Rational) * h ∧ x + (k : Rational) * h ≤ upper := by
    intro k hk
    have kNonneg : (0 : Rational) ≤ (k : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)
    have kLeN : (k : Rational) ≤ (N : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct hk
    constructor
    · have khNonneg : 0 ≤ (k : Rational) * h := mul_nonneg_direct kNonneg hPos.le
      have h1 := add_le_add_direct xIn.1 khNonneg
      rwa [add_zero] at h1
    · have khLe : (k : Rational) * h ≤ y - x := by
        have h1 := mul_le_mul_of_nonneg_right_direct kLeN hPos.le
        have nhEq : (N : Rational) * h = y - x := by
          unfold h
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
          calc
            (N : Rational) * ((y - x) * (N : Rational)⁻¹) = (y - x) * ((N : Rational) * (N : Rational)⁻¹) := by ring1
            _ = (y - x) * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ NRatNe]
            _ = y - x := mul_one _
        exact h1.trans_eq nhEq
      have h2 := add_le_add_direct (Basic.le_refl x) khLe
      exact (h2.trans_eq (by ring1)).trans yIn.2
  have stepChain : ∀ k : Nat, k ≤ N → (k = 0 → (q.eval ⟨x, 0⟩).re ≤ (q.eval ⟨x + (k : Rational) * h, 0⟩).re) ∧
      (0 < k → (q.eval ⟨x, 0⟩).re < (q.eval ⟨x + (k : Rational) * h, 0⟩).re) := by
    intro k hk
    induction k with
    | zero =>
        constructor
        · intro _
          have h0 : x + ((0 : Nat) : Rational) * h = x := by
            change x + 0 * h = x; ring1
          rw [h0]
        · intro hPos0; exact (Nat.lt_irrefl 0 hPos0).elim
    | succ j ih =>
        have jLe : j ≤ N := Nat.le_of_succ_le hk
        have prev := ih jLe
        have uIn := gridIn j jLe
        have vIn := gridIn (j + 1) hk
        have diffEq : (x + ((j + 1 : Nat) : Rational) * h) - (x + (j : Rational) * h) = h := by
          rw [Rat.Fraction.Cast.natCast_add_direct j 1]
          change (x + ((j : Rational) + 1) * h) - (x + (j : Rational) * h) = h
          ring1
        have uLtV : x + (j : Rational) * h < x + ((j + 1 : Nat) : Rational) * h := by
          have h1 := add_lt_add_left_direct hPos (x + (j : Rational) * h)
          rw [add_zero] at h1
          exact h1.trans_eq (by
            rw [Rat.Fraction.Cast.natCast_add_direct j 1]
            change x + (j : Rational) * h + h = x + ((j : Rational) + 1) * h
            ring1)
        have hStep := real_poly_step_lt ordered mPos (fun t ht => derivPos.minMargin_le t ht)
          uIn vIn uLtV (by rw [diffEq]; exact smallStep)
        constructor
        · intro hEq; exact (Nat.succ_ne_zero j hEq).elim
        · intro _
          cases j with
          | zero => exact (prev.1 rfl).trans_lt hStep
          | succ j' => exact (prev.2 (Nat.zero_lt_succ j')).trans hStep
  have finalStep := (stepChain N (Nat.le_refl N)).2 NPos
  have endEq : x + (N : Rational) * h = y := by
    unfold h
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    calc
      x + (N : Rational) * ((y - x) * (N : Rational)⁻¹) =
          x + (y - x) * ((N : Rational) * (N : Rational)⁻¹) := by ring1
      _ = x + (y - x) * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ NRatNe]
      _ = y := by ring1
  rw [endEq] at finalStep
  exact finalStep

/-- Local Taylor antitonicity step: for `Re(q'(u)) ≤ -m < 0` on `[lower, upper]`,
any sufficiently small positive step gives `Re(q(v)) < Re(q(u))`. -/
private theorem real_poly_step_gt {q : Poly}
    {lower upper m : Rational} (ordered : lower ≤ upper) (mPos : 0 < m)
    (derivLe : ∀ t : Rational, lower ≤ t ∧ t ≤ upper → m ≤ -((derivative q).eval ⟨t, 0⟩).re)
    {u v : Rational} (uIn : lower ≤ u ∧ u ≤ upper) (vIn : lower ≤ v ∧ v ≤ upper)
    (uLtV : u < v)
    (smallStep : denseTaylorRemainderBound q (parameterBox lower upper ordered) * (v - u) ^ 2 < m ^ 2) :
    (q.eval ⟨v, 0⟩).re < (q.eval ⟨u, 0⟩).re := by
  let box := parameterBox lower upper ordered
  have uBox : box.Contains (⟨u, 0⟩ : Canonical) := ⟨uIn.1, uIn.2, Basic.le_refl _, Basic.le_refl _⟩
  have vBox : box.Contains (⟨v, 0⟩ : Canonical) := ⟨vIn.1, vIn.2, Basic.le_refl _, Basic.le_refl _⟩
  have hTaylor := normSq_dense_taylor_remainder_le q vBox uBox
  have hDiffNorm : normSq ((⟨v, 0⟩ : Canonical) - ⟨u, 0⟩) = (v - u) ^ 2 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (v - u) * (v - u) + (0 - 0) * (0 - 0) = (v - u) ^ 2
    ring1
  have hRemLe : denseEvalTaylorRemainderBound q box ≤ denseTaylorRemainderBound q box :=
    Basic.le_max_right _ _
  have hRemBound : normSq (q.eval ⟨v, 0⟩ - q.eval ⟨u, 0⟩ - (derivative q).eval ⟨u, 0⟩ * (⟨v, 0⟩ - ⟨u, 0⟩)) ≤
      denseTaylorRemainderBound q box * ((v - u) ^ 2) ^ 2 := by
    have h1 : normSq (q.eval ⟨v, 0⟩ - q.eval ⟨u, 0⟩ - (GCD.derivative q).eval ⟨u, 0⟩ * (⟨v, 0⟩ - ⟨u, 0⟩)) ≤
        denseTaylorRemainderBound q box * normSq ((⟨v, 0⟩ : Canonical) - ⟨u, 0⟩) ^ 2 :=
      hTaylor.trans (mul_le_mul_of_nonneg_right_direct hRemLe (sq_nonneg_direct _))
    rw [hDiffNorm] at h1
    exact h1
  have hReSqLe : ((q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re - ((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 ≤
      normSq (q.eval ⟨v, 0⟩ - q.eval ⟨u, 0⟩ - (derivative q).eval ⟨u, 0⟩ * (⟨v, 0⟩ - ⟨u, 0⟩)) := by
    let err := q.eval ⟨v, 0⟩ - q.eval ⟨u, 0⟩ - (derivative q).eval ⟨u, 0⟩ * (⟨v, 0⟩ - ⟨u, 0⟩)
    have errRe : err.re = (q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re - ((derivative q).eval ⟨u, 0⟩).re * (v - u) := by
      dsimp only [err]
      change (q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re -
        (((derivative q).eval ⟨u, 0⟩).re * (v - u) - ((derivative q).eval ⟨u, 0⟩).im * (0 - 0)) = _
      ring1
    rw [← errRe, Gaussian.Norm.Basic.normSq_eq_canonical]
    have nonneg : 0 ≤ err.im * err.im := by have h := sq_nonneg_direct err.im; rw [pow_two] at h; exact h
    calc
      err.re ^ 2 = err.re * err.re + 0 := by ring1
      _ ≤ err.re * err.re + err.im * err.im := add_le_add_direct (Basic.le_refl _) nonneg
  have hStepPos : 0 < v - u := sub_pos_direct uLtV
  have hStepSqPos : 0 < (v - u) ^ 2 := pow_pos_direct hStepPos 2
  have hNegDGe : m ≤ -((derivative q).eval ⟨u, 0⟩).re := derivLe u uIn
  have hErrLt : ((q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re - ((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 <
      (-((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 := by
    have hDSq : m ^ 2 ≤ (-((derivative q).eval ⟨u, 0⟩).re) ^ 2 := pow_le_pow_direct mPos.le hNegDGe 2
    have hMul := mul_lt_mul_of_pos_right_direct smallStep hStepSqPos
    have hBound2 : denseTaylorRemainderBound q box * ((v - u) ^ 2) ^ 2 <
        (-((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 := by
      calc
        denseTaylorRemainderBound q box * ((v - u) ^ 2) ^ 2 =
            denseTaylorRemainderBound q box * (v - u) ^ 2 * (v - u) ^ 2 := by ring1
        _ < m ^ 2 * (v - u) ^ 2 := hMul
        _ ≤ (-((derivative q).eval ⟨u, 0⟩).re) ^ 2 * (v - u) ^ 2 :=
            mul_le_mul_of_nonneg_right_direct hDSq hStepSqPos.le
        _ = (-((derivative q).eval ⟨u, 0⟩).re * (v - u)) ^ 2 := by ring1
    exact (hReSqLe.trans hRemBound).trans_lt hBound2
  by_cases hLt : (q.eval ⟨v, 0⟩).re < (q.eval ⟨u, 0⟩).re
  · exact hLt
  · have hLe : (q.eval ⟨u, 0⟩).re ≤ (q.eval ⟨v, 0⟩).re := le_of_not_gt_direct hLt
    have hDiffNonneg : 0 ≤ (q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re := sub_nonneg_direct hLe
    have hNegDPos : 0 < -((derivative q).eval ⟨u, 0⟩).re * (v - u) :=
      mul_pos_direct (mPos.trans_le hNegDGe) hStepPos
    have hGe : -((derivative q).eval ⟨u, 0⟩).re * (v - u) ≤
        ((q.eval ⟨v, 0⟩).re - (q.eval ⟨u, 0⟩).re) - ((derivative q).eval ⟨u, 0⟩).re * (v - u) := by
      have h := add_le_add_direct hDiffNonneg (Basic.le_refl (-((derivative q).eval ⟨u, 0⟩).re * (v - u)))
      rw [zero_add] at h
      exact h.trans_eq (by ring1)
    have hSqGe := pow_le_pow_direct hNegDPos.le hGe 2
    exact (not_lt_of_ge hSqGe hErrLt).elim

/-- Constructive polynomial strict antitonicity on `[lower, upper]` directly from `RealPolyPos (-derivative q)`. -/
theorem strictAnti_of_realPolyPos_neg_derivative {q : Poly}
    {lower upper : Rational} (ordered : lower ≤ upper)
    (negDerivPos : RealPolyPos (-derivative q) lower upper ordered)
    {x y : Rational} (xIn : lower ≤ x ∧ x ≤ upper) (yIn : lower ≤ y ∧ y ≤ upper) (xLtY : x < y) :
    (q.eval ⟨y, 0⟩).re < (q.eval ⟨x, 0⟩).re := by
  let m := negDerivPos.minMargin
  have mPos : 0 < m := negDerivPos.minMargin_pos
  let R := denseTaylorRemainderBound q (parameterBox lower upper ordered)
  let ratio : Rational := R * (y - x) ^ 2 / m ^ 2
  let N : Nat := Rounding.Floor.ceilNat ratio + 1
  have NPos : 0 < N := Nat.zero_lt_succ _
  have NRatPos : (0 : Rational) < (N : Rational) := Rat.Fraction.Cast.Order.natCast_pos_direct NPos
  have NRatNe : (N : Rational) ≠ 0 := NRatPos.ne.symm
  have NGeOne : (1 : Rational) ≤ (N : Rational) :=
    Rat.Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_succ (Nat.zero_le _))
  have ratioNonneg : 0 ≤ ratio :=
    div_nonneg_direct (mul_nonneg_direct (denseTaylorRemainderBound_pos q _).le (sq_nonneg_direct (y - x)))
      (pow_pos_direct mPos 2).le
  have ratioLtNSq : ratio < (N : Rational) ^ 2 := by
    have hLe : ratio ≤ (Rounding.Floor.ceilNat ratio : Rational) :=
      Rounding.Floor.le_natCast_ceilNat_of_nonneg ratioNonneg
    have hLt : (Rounding.Floor.ceilNat ratio : Rational) < (N : Rational) :=
      Rat.Fraction.Cast.Order.natCast_lt_direct (Nat.lt_succ_self _)
    have hNLeNSq : (N : Rational) ≤ (N : Rational) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left_direct NGeOne NRatPos.le
      rw [mul_one] at h; exact h.trans_eq (by ring1)
    exact (hLe.trans_lt hLt).trans_le hNLeNSq
  let h : Rational := (y - x) / (N : Rational)
  have hPos : 0 < h := div_pos_direct (sub_pos_direct xLtY) NRatPos
  have smallStep : R * h ^ 2 < m ^ 2 := by
    have mSqPos : 0 < m ^ 2 := pow_pos_direct mPos 2
    have NSqPos : 0 < (N : Rational) ^ 2 := pow_pos_direct NRatPos 2
    have h1 := mul_lt_mul_of_pos_right_direct ratioLtNSq mSqPos
    unfold ratio at h1
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
      Rat.Fraction.Field.inv_mul_cancel (m ^ 2) mSqPos.ne.symm, mul_one] at h1
    have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct NSqPos)
    have lhsEq : R * (y - x) ^ 2 * ((N : Rational) ^ 2)⁻¹ = R * h ^ 2 := by
      unfold h; rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have invSq : ((N : Rational) ^ 2)⁻¹ = ((N : Rational)⁻¹) ^ 2 := by
        have hP : (N : Rational) ^ 2 * ((N : Rational)⁻¹) ^ 2 = 1 := by
          calc
            (N : Rational) ^ 2 * ((N : Rational)⁻¹) ^ 2 =
                ((N : Rational) * (N : Rational)⁻¹) * ((N : Rational) * (N : Rational)⁻¹) := by ring1
            _ = 1 * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel (N : Rational) NRatNe]
            _ = 1 := by ring1
        calc
          ((N : Rational) ^ 2)⁻¹ = ((N : Rational) ^ 2)⁻¹ * ((N : Rational) ^ 2 * ((N : Rational)⁻¹) ^ 2) := by
              rw [hP, mul_one]
          _ = (((N : Rational) ^ 2)⁻¹ * (N : Rational) ^ 2) * ((N : Rational)⁻¹) ^ 2 := by ring1
          _ = 1 * ((N : Rational)⁻¹) ^ 2 := by rw [Rat.Fraction.Field.inv_mul_cancel _ NSqPos.ne.symm]
          _ = ((N : Rational)⁻¹) ^ 2 := one_mul _
      rw [invSq]; ring1
    have rhsEq : (N : Rational) ^ 2 * m ^ 2 * ((N : Rational) ^ 2)⁻¹ = m ^ 2 := by
      calc
        (N : Rational) ^ 2 * m ^ 2 * ((N : Rational) ^ 2)⁻¹ =
            m ^ 2 * ((N : Rational) ^ 2 * ((N : Rational) ^ 2)⁻¹) := by ring1
        _ = m ^ 2 * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ NSqPos.ne.symm]
        _ = m ^ 2 := mul_one _
    rw [lhsEq, rhsEq] at h2
    exact h2
  have gridIn : ∀ k : Nat, k ≤ N → lower ≤ x + (k : Rational) * h ∧ x + (k : Rational) * h ≤ upper := by
    intro k hk
    have kNonneg : (0 : Rational) ≤ (k : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)
    have kLeN : (k : Rational) ≤ (N : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct hk
    constructor
    · have khNonneg : 0 ≤ (k : Rational) * h := mul_nonneg_direct kNonneg hPos.le
      have h1 := add_le_add_direct xIn.1 khNonneg
      rwa [add_zero] at h1
    · have khLe : (k : Rational) * h ≤ y - x := by
        have h1 := mul_le_mul_of_nonneg_right_direct kLeN hPos.le
        have nhEq : (N : Rational) * h = y - x := by
          unfold h; rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
          calc
            (N : Rational) * ((y - x) * (N : Rational)⁻¹) = (y - x) * ((N : Rational) * (N : Rational)⁻¹) := by ring1
            _ = (y - x) * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ NRatNe]
            _ = y - x := mul_one _
        exact h1.trans_eq nhEq
      have h2 := add_le_add_direct (Basic.le_refl x) khLe
      exact (h2.trans_eq (by ring1)).trans yIn.2
  have derivLe : ∀ t : Rational, lower ≤ t ∧ t ≤ upper → m ≤ -((derivative q).eval ⟨t, 0⟩).re := by
    intro t ht
    have hM := negDerivPos.minMargin_le t ht
    rw [DensePolynomial.eval_neg] at hM
    exact hM
  have stepChain : ∀ k : Nat, k ≤ N →
      (k = 0 → (q.eval ⟨x + (k : Rational) * h, 0⟩).re ≤ (q.eval ⟨x, 0⟩).re) ∧
      (0 < k → (q.eval ⟨x + (k : Rational) * h, 0⟩).re < (q.eval ⟨x, 0⟩).re) := by
    intro k hk
    induction k with
    | zero =>
        constructor
        · intro _
          have h0 : x + ((0 : Nat) : Rational) * h = x := by change x + 0 * h = x; ring1
          rw [h0]
        · intro hPos0; exact (Nat.lt_irrefl 0 hPos0).elim
    | succ j ih =>
        have jLe : j ≤ N := Nat.le_of_succ_le hk
        have prev := ih jLe
        have uIn := gridIn j jLe
        have vIn := gridIn (j + 1) hk
        have diffEq : (x + ((j + 1 : Nat) : Rational) * h) - (x + (j : Rational) * h) = h := by
          rw [Rat.Fraction.Cast.natCast_add_direct j 1]
          change (x + ((j : Rational) + 1) * h) - (x + (j : Rational) * h) = h; ring1
        have uLtV : x + (j : Rational) * h < x + ((j + 1 : Nat) : Rational) * h := by
          have h1 := add_lt_add_left_direct hPos (x + (j : Rational) * h)
          rw [add_zero] at h1
          exact h1.trans_eq (by
            rw [Rat.Fraction.Cast.natCast_add_direct j 1]
            change x + (j : Rational) * h + h = x + ((j : Rational) + 1) * h; ring1)
        have hStep := real_poly_step_gt ordered mPos derivLe uIn vIn uLtV (by rw [diffEq]; exact smallStep)
        constructor
        · intro hEq; exact (Nat.succ_ne_zero j hEq).elim
        · intro _
          cases j with
          | zero => exact hStep.trans_le (prev.1 rfl)
          | succ j' => exact hStep.trans (prev.2 (Nat.zero_lt_succ j'))
  have finalStep := (stepChain N (Nat.le_refl N)).2 NPos
  have endEq : x + (N : Rational) * h = y := by
    unfold h; rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    calc
      x + (N : Rational) * ((y - x) * (N : Rational)⁻¹) =
          x + (y - x) * ((N : Rational) * (N : Rational)⁻¹) := by ring1
      _ = x + (y - x) * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ NRatNe]
      _ = y := by ring1
  rw [endEq] at finalStep
  exact finalStep

/-! ## 3. Root uniqueness and algebraic completeness for `InteriorCrossing` and `PieceSegment` -/

namespace InteriorCrossing

/-- Strict monotonicity of the factor `q` when `event.model.crossing.factorRising = true`. -/
theorem factor_strictMono {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) (rising : event.model.crossing.factorRising = true)
    {x y : Rational} (xIn : event.lower ≤ x ∧ x ≤ event.upper)
    (yIn : event.lower ≤ y ∧ y ≤ event.upper) (xLtY : x < y) :
    (event.model.crossing.factor.eval ⟨x, 0⟩).re < (event.model.crossing.factor.eval ⟨y, 0⟩).re := by
  have hm := event.factorMonotone
  rw [rising, ite_eq_left rfl] at hm
  exact strictMono_of_realPolyPos_derivative event.ordered hm xIn yIn xLtY

/-- Strict antitonicity of the factor `q` when `event.model.crossing.factorRising = false`. -/
theorem factor_strictAnti {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) (falling : event.model.crossing.factorRising = false)
    {x y : Rational} (xIn : event.lower ≤ x ∧ x ≤ event.upper)
    (yIn : event.lower ≤ y ∧ y ≤ event.upper) (xLtY : x < y) :
    (event.model.crossing.factor.eval ⟨y, 0⟩).re < (event.model.crossing.factor.eval ⟨x, 0⟩).re := by
  have hm := event.factorMonotone
  rw [falling, ite_eq_right (by decide : ¬false = true)] at hm
  exact strictAnti_of_realPolyPos_neg_derivative event.ordered hm xIn yIn xLtY

/-- Root uniqueness inside any certified `InteriorCrossing` cell:
any two rational roots of `q` in `[event.lower, event.upper]` are equal. -/
theorem unique_rational_root {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian)
    {x y : Rational} (xIn : event.lower ≤ x ∧ x ≤ event.upper)
    (yIn : event.lower ≤ y ∧ y ≤ event.upper)
    (hx : event.model.crossing.factor.eval ⟨x, 0⟩ = 0) (hy : event.model.crossing.factor.eval ⟨y, 0⟩ = 0) :
    x = y := by
  have hReEq : (event.model.crossing.factor.eval ⟨x, 0⟩).re = (event.model.crossing.factor.eval ⟨y, 0⟩).re := by
    rw [hx, hy]
  cases Basic.le_total x y with
  | inl xLeY =>
      by_cases hEq : x = y
      · exact hEq
      · have xLtY : x < y := rat_lt_of_le_of_ne xLeY hEq
        cases hR : event.model.crossing.factorRising with
        | true =>
            have hLt := event.factor_strictMono hR xIn yIn xLtY
            rw [hReEq] at hLt
            exact (rat_lt_irrefl hLt).elim
        | false =>
            have hLt := event.factor_strictAnti hR xIn yIn xLtY
            rw [hReEq] at hLt
            exact (rat_lt_irrefl hLt).elim
  | inr yLeX =>
      by_cases hEq : y = x
      · exact hEq.symm
      · have yLtX : y < x := rat_lt_of_le_of_ne yLeX hEq
        cases hR : event.model.crossing.factorRising with
        | true =>
            have hLt := event.factor_strictMono hR yIn xIn yLtX
            rw [hReEq] at hLt
            exact (rat_lt_irrefl hLt).elim
        | false =>
            have hLt := event.factor_strictAnti hR yIn xIn yLtX
            rw [hReEq] at hLt
            exact (rat_lt_irrefl hLt).elim

/-- Any two singular rational points of `piece` inside a certified `InteriorCrossing` cell coincide. -/
theorem unique_singular_point {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian)
    {x y : Rational} (xIn : event.lower ≤ x ∧ x ≤ event.upper)
    (yIn : event.lower ≤ y ∧ y ≤ event.upper)
    (hx : Laplace.scalarDeterminant n (piece.eval x) = 0)
    (hy : Laplace.scalarDeterminant n (piece.eval y) = 0) :
    x = y :=
  event.unique_rational_root xIn yIn
    (event.factor_zero_of_det_zero x xIn hx)
    (event.factor_zero_of_det_zero y yIn hy)

/-- Strict ordering `event.lower < event.upper` deduced from opposite endpoint signs of `q`. -/
theorem lower_lt_upper {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) : event.lower < event.upper := by
  by_cases hEq : event.lower = event.upper
  · have hEvalEq :
        event.model.crossing.factor.eval ⟨event.lower, 0⟩ = event.model.crossing.factor.eval ⟨event.upper, 0⟩ :=
      congrArg (fun t => event.model.crossing.factor.eval ⟨t, 0⟩) hEq
    cases hR : event.model.crossing.factorRising with
    | true =>
        have hs := event.model.crossing.factorSigns
        rw [hR, ite_eq_left rfl] at hs
        have h1 := hs.1; have h2 := hs.2
        rw [hEvalEq] at h1
        exact (rat_lt_irrefl (h1.trans h2)).elim
    | false =>
        have hs := event.model.crossing.factorSigns
        rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
        have h1 := hs.1; have h2 := hs.2
        rw [hEvalEq] at h1
        exact (rat_lt_irrefl (h2.trans h1)).elim
  · exact rat_lt_of_le_of_ne event.ordered hEq

/-- Positive derivative margin of `event.model.crossing.factor` on `[event.lower, event.upper]`. -/
@[expose] def derivMargin {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) : Rational :=
  match hR : event.model.crossing.factorRising with
  | true =>
      let hm : RealPolyPos (derivative event.model.crossing.factor) event.lower event.upper event.ordered := by
        have h := event.factorMonotone; rw [hR, ite_eq_left rfl] at h; exact h
      hm.minMargin
  | false =>
      let hm : RealPolyPos (-derivative event.model.crossing.factor) event.lower event.upper event.ordered := by
        have h := event.factorMonotone; rw [hR, ite_eq_right (by decide : ¬false = true)] at h; exact h
      hm.minMargin

/-- Positivity of `event.derivMargin`. -/
theorem derivMargin_pos {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) : 0 < event.derivMargin := by
  unfold derivMargin
  split
  · exact RealPolyPos.minMargin_pos _
  · exact RealPolyPos.minMargin_pos _

/-- Uniform derivative bound on `[event.lower, event.upper]` from `event.derivMargin`. -/
theorem derivMargin_spec {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) (t : Rational) (inside : event.lower ≤ t ∧ t ≤ event.upper) :
    (event.model.crossing.factorRising = true →
      event.derivMargin ≤ ((derivative event.model.crossing.factor).eval ⟨t, 0⟩).re) ∧
    (event.model.crossing.factorRising = false →
      event.derivMargin ≤ -((derivative event.model.crossing.factor).eval ⟨t, 0⟩).re) := by
  constructor
  · intro hR
    unfold derivMargin
    split
    · next hR' =>
        let hm : RealPolyPos (derivative event.model.crossing.factor) event.lower event.upper event.ordered := by
          have h := event.factorMonotone; rw [hR', ite_eq_left rfl] at h; exact h
        exact hm.minMargin_le t inside
    · next hF => rw [hR] at hF; exact Bool.noConfusion hF
  · intro hF
    unfold derivMargin
    split
    · next hR => rw [hF] at hR; exact Bool.noConfusion hR
    · next hF' =>
        let hm : RealPolyPos (-derivative event.model.crossing.factor) event.lower event.upper event.ordered := by
          have h := event.factorMonotone; rw [hF', ite_eq_right (by decide : ¬false = true)] at h; exact h
        have h := hm.minMargin_le t inside
        rw [DensePolynomial.eval_neg] at h
        exact h

/-- Explicit positive rational half-height `η > 0` for the enclosing box `[lower, upper] × [-η, η]` around
an `InteriorCrossing`, guaranteeing strict half-plane separation on all four boundary edges. -/
@[expose] def enclosingHeight {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) : Rational :=
  let q := event.model.crossing.factor
  let box1 := complexStripBox event.lower event.upper 1 event.ordered (by decide : (0 : Rational) ≤ 1)
  let R := denseTaylorRemainderBound q box1
  let L := denseLipschitzBound q box1
  let m := event.derivMargin
  let eMin := min (((q.eval ⟨event.lower, 0⟩).re) ^ 2) (((q.eval ⟨event.upper, 0⟩).re) ^ 2)
  min 1 (min (m ^ 2 / (8 * R + 1)) (eMin / (8 * L + 1)))

/-- Positivity of `event.enclosingHeight` (and `≤ 1`). -/
theorem enclosingHeight_pos_and_le_one {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) :
    0 < event.enclosingHeight ∧ event.enclosingHeight ≤ 1 := by
  unfold enclosingHeight
  dsimp only
  let q := event.model.crossing.factor
  let box1 := complexStripBox event.lower event.upper 1 event.ordered (by decide : (0 : Rational) ≤ 1)
  have hR : 0 < denseTaylorRemainderBound q box1 := denseTaylorRemainderBound_pos q box1
  have hL : 0 < denseLipschitzBound q box1 := denseLipschitzBound_pos q box1
  have hM : 0 < event.derivMargin ^ 2 := pow_pos_direct event.derivMargin_pos 2
  have hEL : 0 < ((q.eval ⟨event.lower, 0⟩).re) ^ 2 := by
    cases hR : event.model.crossing.factorRising with
    | true =>
        have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
        have hNeg : 0 < -(q.eval ⟨event.lower, 0⟩).re := by
          have h := neg_lt_neg_direct hs.1; rwa [neg_zero] at h
        exact (pow_pos_direct hNeg 2).trans_eq (by ring1)
    | false =>
        have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
        exact pow_pos_direct hs.1 2
  have hEU : 0 < ((q.eval ⟨event.upper, 0⟩).re) ^ 2 := by
    cases hR : event.model.crossing.factorRising with
    | true =>
        have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
        exact pow_pos_direct hs.2 2
    | false =>
        have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
        have hNeg : 0 < -(q.eval ⟨event.upper, 0⟩).re := by
          have h := neg_lt_neg_direct hs.2; rwa [neg_zero] at h
        exact (pow_pos_direct hNeg 2).trans_eq (by ring1)
  have hEMin : 0 < min (((q.eval ⟨event.lower, 0⟩).re) ^ 2) (((q.eval ⟨event.upper, 0⟩).re) ^ 2) :=
    Basic.lt_min hEL hEU
  have h8R : (0 : Rational) < 8 * denseTaylorRemainderBound q box1 + 1 :=
    rat_add_pos (mul_pos_direct (by decide : (0 : Rational) < 8) hR) (by decide : (0 : Rational) < 1)
  have h8L : (0 : Rational) < 8 * denseLipschitzBound q box1 + 1 :=
    rat_add_pos (mul_pos_direct (by decide : (0 : Rational) < 8) hL) (by decide : (0 : Rational) < 1)
  exact ⟨Basic.lt_min (by decide : (0 : Rational) < 1)
    (Basic.lt_min (div_pos_direct hM h8R) (div_pos_direct hEMin h8L)), Basic.min_le_left _ _⟩

/-- Helper: `signJump 1 x = 0` for `0 < x`, `1` for `x = 0`, and `2` for `x < 0`. -/
private theorem signJump_one_of_pos {x : Rational} (hx : 0 < x) :
    Data.Rat.Sign.Jump.signJump 1 x = 0 := by
  unfold Data.Rat.Sign.Jump.signJump
  have h1 : Data.Rat.Sign.Basic.sign 1 = 1 := by decide
  have h2 : Data.Rat.Sign.Basic.sign x = 1 := by
    unfold Data.Rat.Sign.Basic.sign
    rw [ite_eq_right (not_lt_of_ge hx.le), ite_eq_right hx.ne.symm]
  rw [h1, h2]
  rfl

private theorem signJump_one_of_neg {x : Rational} (hx : x < 0) :
    Data.Rat.Sign.Jump.signJump 1 x = 2 := by
  unfold Data.Rat.Sign.Jump.signJump
  have h1 : Data.Rat.Sign.Basic.sign 1 = 1 := by decide
  have h2 : Data.Rat.Sign.Basic.sign x = -1 := by
    unfold Data.Rat.Sign.Basic.sign
    rw [ite_eq_left hx]
  rw [h1, h2]
  rfl

private theorem signJump_one_zero : Data.Rat.Sign.Jump.signJump 1 0 = 1 := by decide

/-- Constant clear edge `(cRe, cIm)` on `[lo, hi]` with `0 < cRe^2 + cIm^2` has raw Cauchy index `0`. -/
private def cardinalClearEdge (cRe cIm lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (nz : 0 < cRe ^ 2 + cIm ^ 2) : ClearEdge where
  realPart := DensePolynomial.constant cRe
  imagPart := DensePolynomial.constant cIm
  lower := lo
  upper := hi
  proper := proper
  forward := fwd
  clearance :=
    { bound := cRe ^ 2 + cIm ^ 2
      positive := nz
      lower := fun _ _ => by
        rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant] }

private theorem cardinalClearEdge_rawIndex (cRe cIm lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (nz : 0 < cRe ^ 2 + cIm ^ 2) :
    (cardinalClearEdge cRe cIm lo hi proper fwd nz).rawIndex = 0 := by
  unfold cardinalClearEdge ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
  cases fwd <;> exact Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic.cauchyIndex2_constants cRe cIm _ _

/-- Horizontal edge sign separation: on `[lower, upper]` at `s = ±η` (`η = event.enclosingHeight`),
`Im(q(t + i s))` has strict nonzero sign determined by `s` and `factorRising`. -/
private theorem enclosing_horizontal_im_bound {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) (s : Rational)
    (sAbs : s = event.enclosingHeight ∨ s = -event.enclosingHeight)
    (t : Rational) (inside : event.lower ≤ t ∧ t ≤ event.upper) :
    let q := event.model.crossing.factor
    let η := event.enclosingHeight
    let m := event.derivMargin
    (0 < s → event.model.crossing.factorRising = true → m * η / 2 ≤ (q.eval ⟨t, s⟩).im) ∧
    (s < 0 → event.model.crossing.factorRising = true → (q.eval ⟨t, s⟩).im ≤ -(m * η / 2)) ∧
    (0 < s → event.model.crossing.factorRising = false → (q.eval ⟨t, s⟩).im ≤ -(m * η / 2)) ∧
    (s < 0 → event.model.crossing.factorRising = false → m * η / 2 ≤ (q.eval ⟨t, s⟩).im) := by
  dsimp only
  let q := event.model.crossing.factor
  let η := event.enclosingHeight
  let m := event.derivMargin
  let box1 := complexStripBox event.lower event.upper 1 event.ordered (by decide : (0 : Rational) ≤ 1)
  let R := denseTaylorRemainderBound q box1
  have ⟨ηPos, ηLe1⟩ := event.enclosingHeight_pos_and_le_one
  have mPos : 0 < m := event.derivMargin_pos
  have RPos : 0 < R := denseTaylorRemainderBound_pos q box1
  have sSqEq : s ^ 2 = η ^ 2 := by
    rcases sAbs with rfl | rfl <;> ring1
  have sIn1 : -1 ≤ s ∧ s ≤ 1 := by
    have hNeg : -1 ≤ -η := neg_le_neg_direct ηLe1
    have hNegNonpos : -η ≤ 0 := by have h := neg_le_neg_direct ηPos.le; rwa [neg_zero] at h
    rcases sAbs with rfl | rfl
    · exact ⟨hNeg.trans (hNegNonpos.trans ηPos.le), ηLe1⟩
    · exact ⟨hNeg, hNegNonpos.trans (by decide : (0 : Rational) ≤ 1)⟩
  have zBox : box1.Contains ⟨t, s⟩ := ⟨inside.1, inside.2, sIn1.1, sIn1.2⟩
  have tBox : box1.Contains ⟨t, 0⟩ :=
    ⟨inside.1, inside.2, (by decide : (-1 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 1)⟩
  have hTaylor := normSq_dense_taylor_remainder_le q zBox tBox
  have hDiff : (⟨t, s⟩ : Canonical) - ⟨t, 0⟩ = ⟨0, s⟩ := by
    apply Gaussian.Basic.ext <;> [change t - t = 0; change s - 0 = s] <;> ring1
  have hDiffNorm : normSq ((⟨t, s⟩ : Canonical) - ⟨t, 0⟩) = η ^ 2 := by
    rw [hDiff, Gaussian.Norm.Basic.normSq_eq_canonical]
    change 0 * 0 + s * s = η ^ 2
    rw [← sSqEq]; ring1
  have hRemLe : denseEvalTaylorRemainderBound q box1 ≤ R := Basic.le_max_right _ _
  have hRemBound : normSq (q.eval ⟨t, s⟩ - q.eval ⟨t, 0⟩ - (derivative q).eval ⟨t, 0⟩ * ⟨0, s⟩) ≤ R * (η ^ 2) ^ 2 := by
    have h1 := hTaylor.trans (mul_le_mul_of_nonneg_right_direct hRemLe (sq_nonneg_direct _))
    rw [hDiffNorm, hDiff] at h1
    exact h1
  -- Bound `R * η^2 < (m / 2)^2` since `η ≤ 1` and `η ≤ m^2 / (8 R + 1)`
  have hRηSqLt : R * η ^ 2 < m ^ 2 / 4 := by
    have ηLeBound : η ≤ m ^ 2 / (8 * R + 1) :=
      (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
    have ηSqLeη : η ^ 2 ≤ η := by
      have h := mul_le_mul_of_nonneg_left_direct ηLe1 ηPos.le
      rw [mul_one] at h; exact (show η ^ 2 = η * η by ring1).trans_le h
    have h8RPos : (0 : Rational) < 8 * R + 1 :=
      rat_add_pos (mul_pos_direct (by decide : (0 : Rational) < 8) RPos) (by decide : (0 : Rational) < 1)
    have hRFracLt : R / (8 * R + 1) < (1 : Rational) / 4 := by
      have h1 : 4 * R < 8 * R + 1 := by
        have h4RPos : 0 < 4 * R := mul_pos_direct (by decide : (0 : Rational) < 4) RPos
        have h := add_lt_add_left_direct (rat_add_pos h4RPos (by decide : (0 : Rational) < 1)) (4 * R)
        rw [add_zero] at h
        exact h.trans_eq (by ring1)
      have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct h8RPos)
      have h3 := mul_lt_mul_of_pos_right_direct h2 (inv_pos_direct (by decide : (0 : Rational) < 4))
      have lhsEq : 4 * R * (8 * R + 1)⁻¹ * (4 : Rational)⁻¹ = R / (8 * R + 1) := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        calc
          4 * R * (8 * R + 1)⁻¹ * (4 : Rational)⁻¹ = R * (8 * R + 1)⁻¹ * (4 * (4 : Rational)⁻¹) := by ring1
          _ = R * (8 * R + 1)⁻¹ * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel 4 (by decide)]
          _ = R * (8 * R + 1)⁻¹ := mul_one _
      have rhsEq : (8 * R + 1) * (8 * R + 1)⁻¹ * (4 : Rational)⁻¹ = (1 : Rational) / 4 := by
        rw [Rat.Fraction.Field.mul_inv_cancel (8 * R + 1) h8RPos.ne.symm, one_mul,
          Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul]
      rw [lhsEq, rhsEq] at h3
      exact h3
    have hMSqPos : 0 < m ^ 2 := pow_pos_direct mPos 2
    have hStep1 : R * η ^ 2 ≤ R * (m ^ 2 / (8 * R + 1)) :=
      mul_le_mul_of_nonneg_left_direct (ηSqLeη.trans ηLeBound) RPos.le
    have hStep2 : R * (m ^ 2 / (8 * R + 1)) = (R / (8 * R + 1)) * m ^ 2 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
    have hStep3 : (R / (8 * R + 1)) * m ^ 2 < ((1 : Rational) / 4) * m ^ 2 :=
      mul_lt_mul_of_pos_right_direct hRFracLt hMSqPos
    have hStep4 : ((1 : Rational) / 4) * m ^ 2 = m ^ 2 / 4 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
    exact (hStep1.trans_eq hStep2).trans_lt (hStep3.trans_eq hStep4)
  -- Imaginary part of remainder: `err.im = (q.eval ⟨t, s⟩).im - s * ((derivative q).eval ⟨t, 0⟩).re`
  have qRealIm : (q.eval ⟨t, 0⟩).im = 0 := event.model.crossing.factorReal.eval_im_zero t
  have errImSqLt : ((q.eval ⟨t, s⟩).im - ((derivative q).eval ⟨t, 0⟩).re * s) ^ 2 < (m * η / 2) ^ 2 := by
    let err := q.eval ⟨t, s⟩ - q.eval ⟨t, 0⟩ - (derivative q).eval ⟨t, 0⟩ * ⟨0, s⟩
    have errIm : err.im = (q.eval ⟨t, s⟩).im - ((derivative q).eval ⟨t, 0⟩).re * s := by
      dsimp only [err]
      change (q.eval ⟨t, s⟩).im - (q.eval ⟨t, 0⟩).im -
        (((derivative q).eval ⟨t, 0⟩).re * s + ((derivative q).eval ⟨t, 0⟩).im * 0) = _
      rw [qRealIm]; ring1
    have hImLe : err.im ^ 2 ≤ normSq err := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      have nonneg : 0 ≤ err.re * err.re := by have h := sq_nonneg_direct err.re; rw [pow_two] at h; exact h
      calc
        err.im ^ 2 = 0 + err.im * err.im := by ring1
        _ ≤ err.re * err.re + err.im * err.im := add_le_add_direct nonneg (Basic.le_refl _)
    have hBound2 : R * (η ^ 2) ^ 2 < (m * η / 2) ^ 2 := by
      have hMul := mul_lt_mul_of_pos_right_direct hRηSqLt (pow_pos_direct ηPos 2)
      have rhsEq : m ^ 2 / 4 * η ^ 2 = (m * η / 2) ^ 2 := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        have h4 : (4 : Rational)⁻¹ = ((2 : Rational)⁻¹) ^ 2 := by decide
        rw [h4]; ring1
      exact (show R * (η ^ 2) ^ 2 = R * η ^ 2 * η ^ 2 by ring1).trans_lt (hMul.trans_eq rhsEq)
    rw [← errIm]
    exact (hImLe.trans hRemBound).trans_lt hBound2
  have halfPos : 0 < m * η / 2 := div_pos_direct (mul_pos_direct mPos ηPos) (by decide : (0 : Rational) < 2)
  have absLtOfSqLt : ∀ a b : Rational, 0 < b → a ^ 2 < b ^ 2 → -b < a ∧ a < b := by
    intro a b hb hSq
    constructor
    · by_cases h : -b < a
      · exact h
      · have hLe : a ≤ -b := le_of_not_gt_direct h
        have hNegGe : b ≤ -a := by have h1 := neg_le_neg_direct hLe; rwa [neg_neg] at h1
        have hSqGe := pow_le_pow_direct hb.le hNegGe 2
        have hFlip : (-a) ^ 2 = a ^ 2 := by ring1
        rw [hFlip] at hSqGe
        exact (not_lt_of_ge hSqGe hSq).elim
    · by_cases h : a < b
      · exact h
      · have hGe : b ≤ a := le_of_not_gt_direct h
        exact (not_lt_of_ge (pow_le_pow_direct hb.le hGe 2) hSq).elim
  have hBand := absLtOfSqLt _ _ halfPos errImSqLt
  have hDM := event.derivMargin_spec t inside
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sPos hRise
    have sEq : s = η := by
      rcases sAbs with rfl | rfl
      · rfl
      · have hNeg : -η < 0 := by have h := neg_lt_neg_direct ηPos; rwa [neg_zero] at h
        exact (rat_lt_irrefl (sPos.trans hNeg)).elim
    have hDGe : m * η ≤ ((derivative q).eval ⟨t, 0⟩).re * s := by
      rw [sEq]; exact mul_le_mul_of_nonneg_right_direct (hDM.1 hRise) ηPos.le
    have h1 := add_lt_add_right_direct hBand.1 (((derivative q).eval ⟨t, 0⟩).re * s)
    have h2 : m * η / 2 ≤ -(m * η / 2) + ((derivative q).eval ⟨t, 0⟩).re * s := by
      have h := add_le_add_direct (Basic.le_refl (-(m * η / 2))) hDGe
      exact (show m * η / 2 = -(m * η / 2) + m * η by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hHalf : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
        calc
          m * η * (2 : Rational)⁻¹ = m * η * (1 - (2 : Rational)⁻¹) := by rw [hHalf]
          _ = -(m * η * (2 : Rational)⁻¹) + m * η := by ring1).trans_le h
    exact (h2.trans_lt h1).le.trans_eq (by ring1)
  · intro sNeg hRise
    have sEq : s = -η := by
      rcases sAbs with rfl | rfl
      · exact (rat_lt_irrefl (ηPos.trans sNeg)).elim
      · rfl
    have hDLe : ((derivative q).eval ⟨t, 0⟩).re * s ≤ -(m * η) := by
      rw [sEq]
      have h := mul_le_mul_of_nonneg_right_direct (hDM.1 hRise) ηPos.le
      have hNeg := neg_le_neg_direct h
      exact (show ((derivative q).eval ⟨t, 0⟩).re * (-η) =
        -(((derivative q).eval ⟨t, 0⟩).re * η) by ring1).trans_le hNeg
    have h1 := add_lt_add_right_direct hBand.2 (((derivative q).eval ⟨t, 0⟩).re * s)
    have h2 : m * η / 2 + ((derivative q).eval ⟨t, 0⟩).re * s ≤ -(m * η / 2) := by
      have h := add_le_add_direct (Basic.le_refl (m * η / 2)) hDLe
      exact h.trans_eq (by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hHalf : (2 : Rational)⁻¹ - 1 = -((2 : Rational)⁻¹) := by decide
        calc
          m * η * (2 : Rational)⁻¹ + -(m * η) = m * η * ((2 : Rational)⁻¹ - 1) := by ring1
          _ = m * η * -((2 : Rational)⁻¹) := by rw [hHalf]
          _ = -(m * η * (2 : Rational)⁻¹) := by ring1)
    exact ((show (q.eval ⟨t, s⟩).im =
      ((q.eval ⟨t, s⟩).im - ((derivative q).eval ⟨t, 0⟩).re * s) +
        ((derivative q).eval ⟨t, 0⟩).re * s by ring1).trans_le
      (h1.le.trans h2))
  · intro sPos hFall
    have sEq : s = η := by
      rcases sAbs with rfl | rfl
      · rfl
      · have hNeg : -η < 0 := by have h := neg_lt_neg_direct ηPos; rwa [neg_zero] at h
        exact (rat_lt_irrefl (sPos.trans hNeg)).elim
    have hDLe : ((derivative q).eval ⟨t, 0⟩).re * s ≤ -(m * η) := by
      rw [sEq]
      have h := mul_le_mul_of_nonneg_right_direct (hDM.2 hFall) ηPos.le
      have hNeg := neg_le_neg_direct h
      exact (show ((derivative q).eval ⟨t, 0⟩).re * η = -(-((derivative q).eval ⟨t, 0⟩).re * η) by ring1).trans_le hNeg
    have h1 := add_lt_add_right_direct hBand.2 (((derivative q).eval ⟨t, 0⟩).re * s)
    have h2 : m * η / 2 + ((derivative q).eval ⟨t, 0⟩).re * s ≤ -(m * η / 2) := by
      have h := add_le_add_direct (Basic.le_refl (m * η / 2)) hDLe
      exact h.trans_eq (by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hHalf : (2 : Rational)⁻¹ - 1 = -((2 : Rational)⁻¹) := by decide
        calc
          m * η * (2 : Rational)⁻¹ + -(m * η) = m * η * ((2 : Rational)⁻¹ - 1) := by ring1
          _ = m * η * -((2 : Rational)⁻¹) := by rw [hHalf]
          _ = -(m * η * (2 : Rational)⁻¹) := by ring1)
    exact ((show (q.eval ⟨t, s⟩).im =
      ((q.eval ⟨t, s⟩).im - ((derivative q).eval ⟨t, 0⟩).re * s) +
        ((derivative q).eval ⟨t, 0⟩).re * s by ring1).trans_le
      (h1.le.trans h2))
  · intro sNeg hFall
    have sEq : s = -η := by
      rcases sAbs with rfl | rfl
      · exact (rat_lt_irrefl (ηPos.trans sNeg)).elim
      · rfl
    have hDGe : m * η ≤ ((derivative q).eval ⟨t, 0⟩).re * s := by
      rw [sEq]
      have h := mul_le_mul_of_nonneg_right_direct (hDM.2 hFall) ηPos.le
      exact h.trans_eq (by ring1)
    have h1 := add_lt_add_right_direct hBand.1 (((derivative q).eval ⟨t, 0⟩).re * s)
    have h2 : m * η / 2 ≤ -(m * η / 2) + ((derivative q).eval ⟨t, 0⟩).re * s := by
      have h := add_le_add_direct (Basic.le_refl (-(m * η / 2))) hDGe
      exact (show m * η / 2 = -(m * η / 2) + m * η by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hHalf : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
        calc
          m * η * (2 : Rational)⁻¹ = m * η * (1 - (2 : Rational)⁻¹) := by rw [hHalf]
          _ = -(m * η * (2 : Rational)⁻¹) + m * η := by ring1).trans_le h
    exact (h2.trans_lt h1).le.trans_eq (by ring1)

/-- Vertical edge sign separation: at `t = lower` or `t = upper` and `s ∈ [-η, η]`,
`Re(q(t + i s))` keeps the exact strict sign of `q(t)` with half-magnitude clearance. -/
private theorem enclosing_vertical_re_bound {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) (x : Rational) (xEnd : x = event.lower ∨ x = event.upper)
    (s : Rational) (sIn : -event.enclosingHeight ≤ s ∧ s ≤ event.enclosingHeight) :
    let q := event.model.crossing.factor
    let r := (q.eval ⟨x, 0⟩).re
    (0 < r → r / 2 ≤ (q.eval ⟨x, s⟩).re) ∧
    (r < 0 → (q.eval ⟨x, s⟩).re ≤ r / 2) := by
  dsimp only
  let q := event.model.crossing.factor
  let η := event.enclosingHeight
  let box1 := complexStripBox event.lower event.upper 1 event.ordered (by decide : (0 : Rational) ≤ 1)
  let L := denseLipschitzBound q box1
  let eMin := min (((q.eval ⟨event.lower, 0⟩).re) ^ 2) (((q.eval ⟨event.upper, 0⟩).re) ^ 2)
  have ⟨ηPos, ηLe1⟩ := event.enclosingHeight_pos_and_le_one
  have LPos : 0 < L := denseLipschitzBound_pos q box1
  have xIn : event.lower ≤ x ∧ x ≤ event.upper := by
    rcases xEnd with rfl | rfl
    · exact ⟨Basic.le_refl _, event.ordered⟩
    · exact ⟨event.ordered, Basic.le_refl _⟩
  have sIn1 : -1 ≤ s ∧ s ≤ 1 := ⟨(neg_le_neg_direct ηLe1).trans sIn.1, sIn.2.trans ηLe1⟩
  have zBox : box1.Contains ⟨x, s⟩ := ⟨xIn.1, xIn.2, sIn1.1, sIn1.2⟩
  have xBox : box1.Contains ⟨x, 0⟩ :=
    ⟨xIn.1, xIn.2, (by decide : (-1 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 1)⟩
  have hLip := normSq_eval_sub_eval_le_denseLipschitzBound q zBox xBox
  have sSqLe : s ^ 2 ≤ η ^ 2 := by
    by_cases hPos : 0 ≤ s
    · exact pow_le_pow_direct hPos sIn.2 2
    · have hNegPos : 0 ≤ -s := by have h := neg_lt_neg_direct (lt_of_not_ge_direct hPos); rw [neg_zero] at h; exact h.le
      have hNegLe : -s ≤ η := by have h := neg_le_neg_direct sIn.1; rwa [neg_neg] at h
      exact (show s ^ 2 = (-s) ^ 2 by ring1).trans_le (pow_le_pow_direct hNegPos hNegLe 2)
  have hDiffNorm : normSq ((⟨x, s⟩ : Canonical) - ⟨x, 0⟩) = s ^ 2 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (x - x) * (x - x) + (s - 0) * (s - 0) = s ^ 2; ring1
  rw [hDiffNorm] at hLip
  have eMinLe : eMin ≤ ((q.eval ⟨x, 0⟩).re) ^ 2 := by
    rcases xEnd with rfl | rfl
    · exact Basic.min_le_left _ _
    · exact Basic.min_le_right _ _
  have hLηSqLt : L * η ^ 2 < ((q.eval ⟨x, 0⟩).re) ^ 2 / 4 := by
    have ηLeBound : η ≤ eMin / (8 * L + 1) :=
      (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
    have ηSqLeη : η ^ 2 ≤ η := by
      have h := mul_le_mul_of_nonneg_left_direct ηLe1 ηPos.le
      rw [mul_one] at h; exact (show η ^ 2 = η * η by ring1).trans_le h
    have h8LPos : (0 : Rational) < 8 * L + 1 :=
      rat_add_pos (mul_pos_direct (by decide : (0 : Rational) < 8) LPos) (by decide : (0 : Rational) < 1)
    have hLFracLt : L / (8 * L + 1) < (1 : Rational) / 4 := by
      have h1 : 4 * L < 8 * L + 1 := by
        have h4LPos : 0 < 4 * L := mul_pos_direct (by decide : (0 : Rational) < 4) LPos
        have h := add_lt_add_left_direct (rat_add_pos h4LPos (by decide : (0 : Rational) < 1)) (4 * L)
        rw [add_zero] at h; exact h.trans_eq (by ring1)
      have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct h8LPos)
      have h3 := mul_lt_mul_of_pos_right_direct h2 (inv_pos_direct (by decide : (0 : Rational) < 4))
      have lhsEq : 4 * L * (8 * L + 1)⁻¹ * (4 : Rational)⁻¹ = L / (8 * L + 1) := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        calc
          4 * L * (8 * L + 1)⁻¹ * (4 : Rational)⁻¹ = L * (8 * L + 1)⁻¹ * (4 * (4 : Rational)⁻¹) := by ring1
          _ = L * (8 * L + 1)⁻¹ * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel 4 (by decide)]
          _ = L * (8 * L + 1)⁻¹ := mul_one _
      have rhsEq : (8 * L + 1) * (8 * L + 1)⁻¹ * (4 : Rational)⁻¹ = (1 : Rational) / 4 := by
        rw [Rat.Fraction.Field.mul_inv_cancel (8 * L + 1) h8LPos.ne.symm, one_mul,
          Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul]
      rw [lhsEq, rhsEq] at h3; exact h3
    have hEL : 0 < ((q.eval ⟨event.lower, 0⟩).re) ^ 2 := by
      cases hR : event.model.crossing.factorRising with
      | true =>
          have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
          have hNeg : 0 < -(q.eval ⟨event.lower, 0⟩).re := by have h := neg_lt_neg_direct hs.1; rwa [neg_zero] at h
          exact (pow_pos_direct hNeg 2).trans_eq (by ring1)
      | false =>
          have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
          exact pow_pos_direct hs.1 2
    have hEU : 0 < ((q.eval ⟨event.upper, 0⟩).re) ^ 2 := by
      cases hR : event.model.crossing.factorRising with
      | true =>
          have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs; exact pow_pos_direct hs.2 2
      | false =>
          have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
          have hNeg : 0 < -(q.eval ⟨event.upper, 0⟩).re := by have h := neg_lt_neg_direct hs.2; rwa [neg_zero] at h
          exact (pow_pos_direct hNeg 2).trans_eq (by ring1)
    have hEMinPos : 0 < eMin := Basic.lt_min hEL hEU
    have hStep1 : L * η ^ 2 ≤ L * (eMin / (8 * L + 1)) :=
      mul_le_mul_of_nonneg_left_direct (ηSqLeη.trans ηLeBound) LPos.le
    have hStep2 : L * (eMin / (8 * L + 1)) = (L / (8 * L + 1)) * eMin := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
    have hStep3 : (L / (8 * L + 1)) * eMin < ((1 : Rational) / 4) * eMin :=
      mul_lt_mul_of_pos_right_direct hLFracLt hEMinPos
    have hStep4 : ((1 : Rational) / 4) * eMin ≤ ((q.eval ⟨x, 0⟩).re) ^ 2 / 4 := by
      have h := mul_le_mul_of_nonneg_left_direct eMinLe (by decide : (0 : Rational) ≤ (1 : Rational) / 4)
      exact h.trans_eq (by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1)
    exact ((hStep1.trans_eq hStep2).trans_lt hStep3).trans_le hStep4
  have hReSqLt : ((q.eval ⟨x, s⟩).re - (q.eval ⟨x, 0⟩).re) ^ 2 < ((q.eval ⟨x, 0⟩).re / 2) ^ 2 := by
    let d := q.eval ⟨x, s⟩ - q.eval ⟨x, 0⟩
    have hLe : d.re ^ 2 ≤ normSq d := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      have nonneg : 0 ≤ d.im * d.im := by have h := sq_nonneg_direct d.im; rw [pow_two] at h; exact h
      calc
        d.re ^ 2 = d.re * d.re + 0 := by ring1
        _ ≤ d.re * d.re + d.im * d.im := add_le_add_direct (Basic.le_refl _) nonneg
    have hSqEq : ((q.eval ⟨x, 0⟩).re) ^ 2 / 4 = ((q.eval ⟨x, 0⟩).re / 2) ^ 2 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h4 : (4 : Rational)⁻¹ = ((2 : Rational)⁻¹) ^ 2 := by decide
      rw [h4]; ring1
    exact ((hLe.trans hLip).trans (mul_le_mul_of_nonneg_left_direct sSqLe LPos.le)).trans_lt (hLηSqLt.trans_eq hSqEq)
  constructor
  · intro rPos
    by_cases hGe : (q.eval ⟨x, 0⟩).re / 2 ≤ (q.eval ⟨x, s⟩).re
    · exact hGe
    · have hLt := lt_of_not_ge_direct hGe
      have halfPos : 0 < (q.eval ⟨x, 0⟩).re / 2 := div_pos_direct rPos (by decide : (0 : Rational) < 2)
      have hDiffGe : (q.eval ⟨x, 0⟩).re / 2 ≤ (q.eval ⟨x, 0⟩).re - (q.eval ⟨x, s⟩).re := by
        have h := add_lt_add_left_direct (neg_lt_neg_direct hLt) (q.eval ⟨x, 0⟩).re
        exact ((show (q.eval ⟨x, 0⟩).re / 2 = (q.eval ⟨x, 0⟩).re + -((q.eval ⟨x, 0⟩).re / 2) by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
          have hH : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
          calc
            (q.eval ⟨x, 0⟩).re * (2 : Rational)⁻¹ = (q.eval ⟨x, 0⟩).re * (1 - (2 : Rational)⁻¹) := by rw [hH]
            _ = (q.eval ⟨x, 0⟩).re + -((q.eval ⟨x, 0⟩).re * (2 : Rational)⁻¹) := by ring1).trans_lt
          (h.trans_eq (by ring1))).le
      have hSqGe := pow_le_pow_direct halfPos.le hDiffGe 2
      have hFlip : ((q.eval ⟨x, 0⟩).re - (q.eval ⟨x, s⟩).re) ^ 2 =
          ((q.eval ⟨x, s⟩).re - (q.eval ⟨x, 0⟩).re) ^ 2 := by ring1
      rw [hFlip] at hSqGe
      exact (not_lt_of_ge hSqGe hReSqLt).elim
  · intro rNeg
    by_cases hLe : (q.eval ⟨x, s⟩).re ≤ (q.eval ⟨x, 0⟩).re / 2
    · exact hLe
    · have hGt := lt_of_not_ge_direct hLe
      have negHalfPos : 0 < -((q.eval ⟨x, 0⟩).re / 2) := by
        have h := neg_lt_neg_direct (rat_div_two_neg rNeg)
        rwa [neg_zero] at h
      have hDiffGe : -((q.eval ⟨x, 0⟩).re / 2) ≤ (q.eval ⟨x, s⟩).re - (q.eval ⟨x, 0⟩).re := by
        have h := add_lt_add_right_direct hGt (-(q.eval ⟨x, 0⟩).re)
        exact ((show -((q.eval ⟨x, 0⟩).re / 2) = (q.eval ⟨x, 0⟩).re / 2 + -(q.eval ⟨x, 0⟩).re by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
          have hH : (2 : Rational)⁻¹ - 1 = -((2 : Rational)⁻¹) := by decide
          calc
            -((q.eval ⟨x, 0⟩).re * (2 : Rational)⁻¹) = (q.eval ⟨x, 0⟩).re * -((2 : Rational)⁻¹) := by ring1
            _ = (q.eval ⟨x, 0⟩).re * ((2 : Rational)⁻¹ - 1) := by rw [← hH]
            _ = (q.eval ⟨x, 0⟩).re * (2 : Rational)⁻¹ + -(q.eval ⟨x, 0⟩).re := by ring1).trans_lt
          (h.trans_eq (by ring1))).le
      have hSqGe := pow_le_pow_direct negHalfPos.le hDiffGe 2
      have hFlip : (-((q.eval ⟨x, 0⟩).re / 2)) ^ 2 = ((q.eval ⟨x, 0⟩).re / 2) ^ 2 := by ring1
      rw [hFlip] at hSqGe
      exact (not_lt_of_ge hSqGe hReSqLt).elim

/-- Helper: build a `ClearEdge` from `composeLine q origin direction` on `[lo, hi]`. -/
private def affineFactorEdge (q : Poly) (origin direction : Canonical)
    (lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (bound : Rational) (boundPos : 0 < bound)
    (lower : ∀ t : Rational, lo ≤ t ∧ t ≤ hi → bound ≤ normSq (q.eval (origin + ⟨t, 0⟩ * direction))) : ClearEdge :=
  let poly := Substitution.Affine.composeLine q origin direction
  { realPart := realPart poly
    imagPart := imagPart poly
    lower := lo
    upper := hi
    proper := proper
    forward := fwd
    clearance :=
      { bound := bound
        positive := boundPos
        lower := fun t inside => by
          have hEval := Substitution.Affine.eval_composeLine q origin direction t
          have hLine : Geometry.Rational.Affine.line origin direction t = origin + ⟨t, 0⟩ * direction := by
            unfold Geometry.Rational.Affine.line Gaussian.Cast.Path.ofCoordinate
            rfl
          rw [hLine] at hEval
          change bound ≤ (realPart poly).eval t ^ 2 + (imagPart poly).eval t ^ 2
          rw [eval_realPart, eval_imagPart]
          have hC : poly.eval (Gaussian.Cast.Path.ofCoordinate t) = q.eval (origin + ⟨t, 0⟩ * direction) := hEval
          rw [hC]
          have eqNorm : (q.eval (origin + ⟨t, 0⟩ * direction)).re ^ 2 +
              (q.eval (origin + ⟨t, 0⟩ * direction)).im ^ 2 =
              normSq (q.eval (origin + ⟨t, 0⟩ * direction)) := by
            rw [Gaussian.Norm.Basic.normSq_eq_canonical]
            change _ = _ * _ + _ * _; ring1
          rw [eqNorm]
          exact lower t inside } }

private theorem affineFactorEdge_evalAt (q : Poly) (origin direction : Canonical)
    (lo hi : Rational) (proper : lo < hi) (fwd : Bool) (bound : Rational) (boundPos : 0 < bound) (lower : _)
    (t : Rational) :
    (affineFactorEdge q origin direction lo hi proper fwd bound boundPos lower).evalAt t =
      q.eval (origin + ⟨t, 0⟩ * direction) := by
  unfold affineFactorEdge ClearEdge.evalAt
  dsimp only
  rw [eval_realPart, eval_imagPart]
  have hEval := Substitution.Affine.eval_composeLine q origin direction t
  have hLine : Geometry.Rational.Affine.line origin direction t = origin + ⟨t, 0⟩ * direction := by
    unfold Geometry.Rational.Affine.line Gaussian.Cast.Path.ofCoordinate
    rfl
  rw [hLine] at hEval
  exact hEval

set_option genInjectivity false in
/-- One certified clear boundary edge of `[event.lower, event.upper] × [-η, η]` with its readback laws. -/
private structure EnclosingEdge (q : Poly) (lo hi : Rational) (point : Rational → Canonical)
    (startPt stopPt : Canonical) where
  /-- The certified clear edge. -/
  edge : ClearEdge
  /-- Left parameter endpoint of the edge. -/
  lo_eq : edge.lower = lo
  /-- Right parameter endpoint of the edge. -/
  hi_eq : edge.upper = hi
  /-- Pointwise evaluation matches `q` along the parameterized boundary segment. -/
  eval_eq : ∀ t, edge.evalAt t = q.eval (point t)
  /-- Starting corner value matches `q` at `startPt`. -/
  start_eq : edge.startVal = q.eval startPt
  /-- Stopping corner value matches `q` at `stopPt`. -/
  stop_eq : edge.stopVal = q.eval stopPt

set_option genInjectivity false in
/-- Four certified clear boundary edges of `[event.lower, event.upper] × [-η, η]`. -/
private structure EnclosingEdges {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) where
  /-- Bottom horizontal edge along `Im(z) = -η`. -/
  bot : EnclosingEdge event.model.crossing.factor event.lower event.upper
    (fun t => ⟨t, -event.enclosingHeight⟩) ⟨event.lower, -event.enclosingHeight⟩
    ⟨event.upper, -event.enclosingHeight⟩
  /-- Right vertical edge along `Re(z) = event.upper`. -/
  right : EnclosingEdge event.model.crossing.factor (-event.enclosingHeight) event.enclosingHeight
    (fun s => ⟨event.upper, s⟩) ⟨event.upper, -event.enclosingHeight⟩ ⟨event.upper, event.enclosingHeight⟩
  /-- Top horizontal edge along `Im(z) = η`. -/
  top : EnclosingEdge event.model.crossing.factor event.lower event.upper
    (fun t => ⟨t, event.enclosingHeight⟩) ⟨event.upper, event.enclosingHeight⟩
    ⟨event.lower, event.enclosingHeight⟩
  /-- Left vertical edge along `Re(z) = event.lower`. -/
  left : EnclosingEdge event.model.crossing.factor (-event.enclosingHeight) event.enclosingHeight
    (fun s => ⟨event.lower, s⟩) ⟨event.lower, event.enclosingHeight⟩ ⟨event.lower, -event.enclosingHeight⟩

/-- Construct the four boundary edges of `[event.lower, event.upper] × [-η, η]` around an interior crossing. -/
private def buildEnclosingEdges {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) : EnclosingEdges event :=
  let q := event.model.crossing.factor
  let η := event.enclosingHeight
  have ⟨ηPos, _⟩ := event.enclosingHeight_pos_and_le_one
  have negEtaLtEta : -η < η := by
    have hNeg : -η < 0 := by have h := neg_lt_neg_direct ηPos; rwa [neg_zero] at h
    exact hNeg.trans ηPos
  let hBound : Rational := (event.derivMargin * η / 2) ^ 2
  have hBoundPos : 0 < hBound := pow_pos_direct
    (div_pos_direct (mul_pos_direct event.derivMargin_pos ηPos) (by decide : (0 : Rational) < 2)) 2
  let lBound : Rational := ((q.eval ⟨event.lower, 0⟩).re / 2) ^ 2
  let uBound : Rational := ((q.eval ⟨event.upper, 0⟩).re / 2) ^ 2
  have lBoundPos : 0 < lBound := by
    have hNe : (q.eval ⟨event.lower, 0⟩).re ≠ 0 := by
      cases hR : event.model.crossing.factorRising with
      | true => have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs; exact hs.1.ne
      | false =>
          have hs := event.model.crossing.factorSigns
          rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
          exact hs.1.ne.symm
    exact exact_rational_sq_pos (by
      intro h0
      have hMul := congrArg (· * (2 : Rational)) h0
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
        Rat.Fraction.Field.inv_mul_cancel 2 (by decide), mul_one, zero_mul] at hMul
      exact hNe hMul)
  have uBoundPos : 0 < uBound := by
    have hNe : (q.eval ⟨event.upper, 0⟩).re ≠ 0 := by
      cases hR : event.model.crossing.factorRising with
      | true => have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs; exact hs.2.ne.symm
      | false =>
          have hs := event.model.crossing.factorSigns
          rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
          exact hs.2.ne
    exact exact_rational_sq_pos (by
      intro h0
      have hMul := congrArg (· * (2 : Rational)) h0
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
        Rat.Fraction.Field.inv_mul_cancel 2 (by decide), mul_one, zero_mul] at hMul
      exact hNe hMul)
  have ptHoriz : ∀ (s t : Rational), (⟨0, s⟩ : Canonical) + ⟨t, 0⟩ * ⟨1, 0⟩ = ⟨t, s⟩ := fun s t => by
    apply Gaussian.Basic.ext
    · change 0 + (t * 1 - 0 * 0) = t; ring1
    · change s + (t * 0 + 0 * 1) = s; ring1
  have ptVert : ∀ (x s : Rational), (⟨x, 0⟩ : Canonical) + ⟨s, 0⟩ * ⟨0, 1⟩ = ⟨x, s⟩ := fun x s => by
    apply Gaussian.Basic.ext
    · change x + (s * 0 - 0 * 1) = x; ring1
    · change 0 + (s * 1 + 0 * 0) = s; ring1
  have imSqLower : ∀ (s : Rational), (s = η ∨ s = -η) → ∀ t, event.lower ≤ t ∧ t ≤ event.upper →
      hBound ≤ normSq (q.eval ((⟨0, s⟩ : Canonical) + ⟨t, 0⟩ * ⟨1, 0⟩)) := by
    intro s hs t inside
    rw [ptHoriz]
    have hb := event.enclosing_horizontal_im_bound s hs t inside
    have hImSq : hBound ≤ (q.eval ⟨t, s⟩).im ^ 2 := by
      have halfPos : 0 < event.derivMargin * η / 2 :=
        div_pos_direct (mul_pos_direct event.derivMargin_pos ηPos) (by decide : (0 : Rational) < 2)
      rcases hs with rfl | rfl
      · cases hR : event.model.crossing.factorRising with
        | true => exact pow_le_pow_direct halfPos.le (hb.1 ηPos hR) 2
        | false =>
            have hNeg := neg_le_neg_direct (hb.2.2.1 ηPos hR)
            rw [neg_neg] at hNeg
            exact (pow_le_pow_direct halfPos.le hNeg 2).trans_eq (by ring1)
      · have negPos : -η < 0 := by have h := neg_lt_neg_direct ηPos; rwa [neg_zero] at h
        cases hR : event.model.crossing.factorRising with
        | true =>
            have hNeg := neg_le_neg_direct (hb.2.1 negPos hR)
            rw [neg_neg] at hNeg
            exact (pow_le_pow_direct halfPos.le hNeg 2).trans_eq (by ring1)
        | false => exact pow_le_pow_direct halfPos.le (hb.2.2.2 negPos hR) 2
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    have nonneg : 0 ≤ (q.eval ⟨t, s⟩).re * (q.eval ⟨t, s⟩).re := by
      have h := sq_nonneg_direct (q.eval ⟨t, s⟩).re; rw [pow_two] at h; exact h
    exact hImSq.trans (by
      calc
        (q.eval ⟨t, s⟩).im ^ 2 = 0 + (q.eval ⟨t, s⟩).im * (q.eval ⟨t, s⟩).im := by ring1
        _ ≤ _ := add_le_add_direct nonneg (Basic.le_refl _))
  have reSqLower : ∀ (x : Rational) (hx : x = event.lower ∨ x = event.upper),
      ∀ s, -η ≤ s ∧ s ≤ η →
        ((q.eval ⟨x, 0⟩).re / 2) ^ 2 ≤ normSq (q.eval ((⟨x, 0⟩ : Canonical) + ⟨s, 0⟩ * ⟨0, 1⟩)) := by
    intro x hx s sIn
    rw [ptVert]
    have hb := event.enclosing_vertical_re_bound x hx s sIn
    have hReSq : ((q.eval ⟨x, 0⟩).re / 2) ^ 2 ≤ (q.eval ⟨x, s⟩).re ^ 2 := by
      have hPosOrNeg : 0 < (q.eval ⟨x, 0⟩).re ∨ (q.eval ⟨x, 0⟩).re < 0 := by
        rcases hx with rfl | rfl
        · cases hR : event.model.crossing.factorRising with
          | true => have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs; exact Or.inr hs.1
          | false =>
              have hs := event.model.crossing.factorSigns
              rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
              exact Or.inl hs.1
        · cases hR : event.model.crossing.factorRising with
          | true => have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs; exact Or.inl hs.2
          | false =>
              have hs := event.model.crossing.factorSigns
              rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
              exact Or.inr hs.2
      rcases hPosOrNeg with rPos | rNeg
      · exact pow_le_pow_direct (div_pos_direct rPos (by decide : (0 : Rational) < 2)).le (hb.1 rPos) 2
      · have hNeg := neg_le_neg_direct (hb.2 rNeg)
        have negHalfPos : 0 < -((q.eval ⟨x, 0⟩).re / 2) := by
          have h := neg_lt_neg_direct (rat_div_two_neg rNeg)
          rwa [neg_zero] at h
        exact (show ((q.eval ⟨x, 0⟩).re / 2) ^ 2 = (-((q.eval ⟨x, 0⟩).re / 2)) ^ 2 by ring1).trans_le
          ((pow_le_pow_direct negHalfPos.le hNeg 2).trans_eq (by ring1))
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    have nonneg : 0 ≤ (q.eval ⟨x, s⟩).im * (q.eval ⟨x, s⟩).im := by
      have h := sq_nonneg_direct (q.eval ⟨x, s⟩).im; rw [pow_two] at h; exact h
    exact hReSq.trans (by
      calc
        (q.eval ⟨x, s⟩).re ^ 2 = (q.eval ⟨x, s⟩).re * (q.eval ⟨x, s⟩).re + 0 := by ring1
        _ ≤ _ := add_le_add_direct (Basic.le_refl _) nonneg)
  let botEdge := affineFactorEdge q ⟨0, -η⟩ ⟨1, 0⟩ event.lower event.upper event.lower_lt_upper true
    hBound hBoundPos (imSqLower (-η) (Or.inr rfl))
  let rightEdge := affineFactorEdge q ⟨event.upper, 0⟩ ⟨0, 1⟩ (-η) η negEtaLtEta true
    uBound uBoundPos (reSqLower event.upper (Or.inr rfl))
  let topEdge := affineFactorEdge q ⟨0, η⟩ ⟨1, 0⟩ event.lower event.upper event.lower_lt_upper false
    hBound hBoundPos (imSqLower η (Or.inl rfl))
  let leftEdge := affineFactorEdge q ⟨event.lower, 0⟩ ⟨0, 1⟩ (-η) η negEtaLtEta false
    lBound lBoundPos (reSqLower event.lower (Or.inl rfl))
  { bot :=
      { edge := botEdge, lo_eq := rfl, hi_eq := rfl
        eval_eq := fun t => by rw [affineFactorEdge_evalAt, ptHoriz]
        start_eq := by change botEdge.evalAt event.lower = _; rw [affineFactorEdge_evalAt, ptHoriz]
        stop_eq := by change botEdge.evalAt event.upper = _; rw [affineFactorEdge_evalAt, ptHoriz] }
    right :=
      { edge := rightEdge, lo_eq := rfl, hi_eq := rfl
        eval_eq := fun s => by rw [affineFactorEdge_evalAt, ptVert]
        start_eq := by change rightEdge.evalAt (-η) = _; rw [affineFactorEdge_evalAt, ptVert]
        stop_eq := by change rightEdge.evalAt η = _; rw [affineFactorEdge_evalAt, ptVert] }
    top :=
      { edge := topEdge, lo_eq := rfl, hi_eq := rfl
        eval_eq := fun t => by rw [affineFactorEdge_evalAt, ptHoriz]
        start_eq := by change topEdge.evalAt event.upper = _; rw [affineFactorEdge_evalAt, ptHoriz]
        stop_eq := by change topEdge.evalAt event.lower = _; rw [affineFactorEdge_evalAt, ptHoriz] }
    left :=
      { edge := leftEdge, lo_eq := rfl, hi_eq := rfl
        eval_eq := fun s => by rw [affineFactorEdge_evalAt, ptVert]
        start_eq := by change leftEdge.evalAt η = _; rw [affineFactorEdge_evalAt, ptVert]
        stop_eq := by change leftEdge.evalAt (-η) = _; rw [affineFactorEdge_evalAt, ptVert] } }

/-- Closed complex box loop evaluating `event.model.crossing.factor` counterclockwise around
`∂([event.lower, event.upper] × [-event.enclosingHeight, event.enclosingHeight])`. -/
def enclosingBoxLoop {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) : ClosedLoop :=
  let edges := event.buildEnclosingEdges
  ⟨event.model.crossing.factor.eval ⟨event.lower, -event.enclosingHeight⟩,
    .cons edges.bot.edge edges.bot.start_eq
      (.cons edges.right.edge (edges.right.start_eq.trans edges.bot.stop_eq.symm)
        (.cons edges.top.edge (edges.top.start_eq.trans edges.right.stop_eq.symm)
          (.cons edges.left.edge (edges.left.start_eq.trans edges.top.stop_eq.symm)
            (ClearChain.transportStop edges.left.stop_eq (.nil edges.left.edge.stopVal)))))⟩

/-- Helper: cardinal-direction `vertexHomotopyCorrection2` values determined strictly by corner coordinate signs. -/
private theorem cardinal_corrections (w : Canonical) :
    (w.re < 0 → w.im < 0 → vertexHomotopyCorrection2 ⟨0, -1⟩ w = 2) ∧
    (0 < w.re → w.im < 0 → vertexHomotopyCorrection2 ⟨0, -1⟩ w = 2) ∧
    (0 < w.re → w.im < 0 → vertexHomotopyCorrection2 ⟨1, 0⟩ w = 3) ∧
    (0 < w.re → 0 < w.im → vertexHomotopyCorrection2 ⟨1, 0⟩ w = 1) ∧
    (0 < w.re → 0 < w.im → vertexHomotopyCorrection2 ⟨0, 1⟩ w = 2) ∧
    (w.re < 0 → 0 < w.im → vertexHomotopyCorrection2 ⟨0, 1⟩ w = 2) ∧
    (w.re < 0 → 0 < w.im → vertexHomotopyCorrection2 ⟨-1, 0⟩ w = 3) ∧
    (w.re < 0 → w.im < 0 → vertexHomotopyCorrection2 ⟨-1, 0⟩ w = 1) := by
  have negPos : ∀ x : Rational, x < 0 → 0 < -x := fun x hx => by have h := neg_lt_neg_direct hx; rwa [neg_zero] at h
  have posNeg : ∀ x : Rational, 0 < x → -x < 0 := fun x hx => by have h := neg_lt_neg_direct hx; rwa [neg_zero] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr hi
    unfold vertexHomotopyCorrection2; dsimp only
    have e1 : (0 * w.re + -1 * w.im) * (0 * w.im - -1 * w.re) = (-w.im) * w.re := by ring1
    have e2 : (0 * w.im - -1 * w.re) * (-(-1) * w.im) = (-w.re) * (-w.im) := by ring1
    rw [e1, e2]
    have hNeg : (-w.im) * w.re < 0 := by
      have h := mul_pos_direct (negPos _ hi) (negPos _ hr)
      have hN := posNeg _ h; exact hN.trans_eq' (by ring1)
    have hPos : 0 < (-w.re) * (-w.im) := mul_pos_direct (negPos _ hr) (negPos _ hi)
    rw [signJump_one_of_neg hNeg, signJump_one_of_pos hPos]; rfl
  · intro hr hi
    unfold vertexHomotopyCorrection2; dsimp only
    have e1 : (0 * w.re + -1 * w.im) * (0 * w.im - -1 * w.re) = (-w.im) * w.re := by ring1
    have e2 : (0 * w.im - -1 * w.re) * (-(-1) * w.im) = -(w.re * (-w.im)) := by ring1
    rw [e1, e2]
    rw [signJump_one_of_pos (mul_pos_direct (negPos _ hi) hr),
      signJump_one_of_neg (posNeg _ (mul_pos_direct hr (negPos _ hi)))]; rfl
  · intro hr hi
    unfold vertexHomotopyCorrection2; dsimp only
    have e1 : (1 * w.re + 0 * w.im) * (1 * w.im - 0 * w.re) = -(w.re * (-w.im)) := by ring1
    have e2 : (1 * w.im - 0 * w.re) * (-0 * w.im) = 0 := by ring1
    rw [e1, e2, signJump_one_of_neg (posNeg _ (mul_pos_direct hr (negPos _ hi))), signJump_one_zero]; rfl
  · intro hr hi
    unfold vertexHomotopyCorrection2; dsimp only
    have e1 : (1 * w.re + 0 * w.im) * (1 * w.im - 0 * w.re) = w.re * w.im := by ring1
    have e2 : (1 * w.im - 0 * w.re) * (-0 * w.im) = 0 := by ring1
    rw [e1, e2, signJump_one_of_pos (mul_pos_direct hr hi), signJump_one_zero]; rfl
  · intro hr hi
    unfold vertexHomotopyCorrection2; dsimp only
    have e1 : (0 * w.re + 1 * w.im) * (0 * w.im - 1 * w.re) = -(w.im * w.re) := by ring1
    have e2 : (0 * w.im - 1 * w.re) * (-1 * w.im) = w.re * w.im := by ring1
    rw [e1, e2, signJump_one_of_neg (posNeg _ (mul_pos_direct hi hr)),
      signJump_one_of_pos (mul_pos_direct hr hi)]; rfl
  · intro hr hi
    unfold vertexHomotopyCorrection2; dsimp only
    have e1 : (0 * w.re + 1 * w.im) * (0 * w.im - 1 * w.re) = w.im * (-w.re) := by ring1
    have e2 : (0 * w.im - 1 * w.re) * (-1 * w.im) = -((-w.re) * w.im) := by ring1
    rw [e1, e2, signJump_one_of_pos (mul_pos_direct hi (negPos _ hr)),
      signJump_one_of_neg (posNeg _ (mul_pos_direct (negPos _ hr) hi))]; rfl
  · intro hr hi
    unfold vertexHomotopyCorrection2; dsimp only
    have e1 : (-1 * w.re + 0 * w.im) * (-1 * w.im - 0 * w.re) = -((-w.re) * w.im) := by ring1
    have e2 : (-1 * w.im - 0 * w.re) * (-0 * w.im) = 0 := by ring1
    rw [e1, e2, signJump_one_of_neg (posNeg _ (mul_pos_direct (negPos _ hr) hi)), signJump_one_zero]; rfl
  · intro hr hi
    unfold vertexHomotopyCorrection2; dsimp only
    have e1 : (-1 * w.re + 0 * w.im) * (-1 * w.im - 0 * w.re) = (-w.re) * (-w.im) := by ring1
    have e2 : (-1 * w.im - 0 * w.re) * (-0 * w.im) = 0 := by ring1
    rw [e1, e2, signJump_one_of_pos (mul_pos_direct (negPos _ hr) (negPos _ hi)), signJump_one_zero]; rfl

/-- Exact single-root-owner theorem: `event.model.crossing.factor` has winding `+1` around the enclosing box
`[event.lower, event.upper] × [-event.enclosingHeight, event.enclosingHeight]`, establishing an exact
one-to-one correspondence between listed interior events and distinct simple real roots of `det(H)`. -/
theorem unique_root_owner {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) :
    event.enclosingBoxLoop.winding = 1 := by
  let q := event.model.crossing.factor
  let η := event.enclosingHeight
  let edges := event.buildEnclosingEdges
  have ⟨ηPos, _⟩ := event.enclosingHeight_pos_and_le_one
  have negEtaLtEta : -η < η := by
    have hNeg : -η < 0 := by have h := neg_lt_neg_direct ηPos; rwa [neg_zero] at h
    exact hNeg.trans ηPos
  have halfPos : 0 < event.derivMargin * η / 2 :=
    div_pos_direct (mul_pos_direct event.derivMargin_pos ηPos) (by decide : (0 : Rational) < 2)
  have negHalfNeg : -(event.derivMargin * η / 2) < 0 := by
    have h := neg_lt_neg_direct halfPos; rwa [neg_zero] at h
  have edgeRaw : ∀ (e : ClearEdge) (cRe cIm : Rational) (nz : 0 < cRe ^ 2 + cIm ^ 2),
      (∀ t, e.lower ≤ t ∧ t ≤ e.upper → 0 < cRe * e.realPart.eval t + cIm * e.imagPart.eval t) →
      e.rawIndex = vertexHomotopyCorrection2 ⟨cRe, cIm⟩ e.startVal -
        vertexHomotopyCorrection2 ⟨cRe, cIm⟩ e.stopVal := by
    intro e cRe cIm nz hDot
    let cEdge := cardinalClearEdge cRe cIm e.lower e.upper e.proper e.forward nz
    have hP := ClearEdge.positiveDot_rawIndex cEdge e rfl rfl rfl (fun t ht => by
      change 0 < (DensePolynomial.constant cRe).eval t * e.realPart.eval t +
        (DensePolynomial.constant cIm).eval t * e.imagPart.eval t
      rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
      exact hDot t ht)
    rw [cardinalClearEdge_rawIndex] at hP
    have cStart : cEdge.startVal = ⟨cRe, cIm⟩ := by
      unfold cEdge cardinalClearEdge ClearEdge.startVal ClearEdge.evalAt ClearEdge.startParam
      cases e.forward <;> (dsimp only; rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant])
    have cStop : cEdge.stopVal = ⟨cRe, cIm⟩ := by
      unfold cEdge cardinalClearEdge ClearEdge.stopVal ClearEdge.evalAt ClearEdge.stopParam
      cases e.forward <;> (dsimp only; rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant])
    rw [cStart, cStop, zero_add] at hP
    exact hP
  have hNegEtaNeg : -η < 0 := by have h := neg_lt_neg_direct ηPos; rwa [neg_zero] at h
  have hRaw : event.enclosingBoxLoop.rawWinding = 4 := by
    unfold enclosingBoxLoop ClosedLoop.rawWinding
    dsimp only
    change edges.bot.edge.rawIndex + (edges.right.edge.rawIndex + (edges.top.edge.rawIndex +
      (edges.left.edge.rawIndex + (ClearChain.transportStop _ _).rawIndex))) = 4
    rw [ClearChain.rawIndex_transportStop_eq]
    change edges.bot.edge.rawIndex + (edges.right.edge.rawIndex + (edges.top.edge.rawIndex +
      (edges.left.edge.rawIndex + 0))) = 4
    have hBot := fun t ht => event.enclosing_horizontal_im_bound (-η) (Or.inr rfl) t ht
    have hTop := fun t ht => event.enclosing_horizontal_im_bound η (Or.inl rfl) t ht
    have hLeft := fun s hs => event.enclosing_vertical_re_bound event.lower (Or.inl rfl) s hs
    have hRight := fun s hs => event.enclosing_vertical_re_bound event.upper (Or.inr rfl) s hs
    have lIn : event.lower ≤ event.lower ∧ event.lower ≤ event.upper := ⟨Basic.le_refl _, event.ordered⟩
    have uIn : event.lower ≤ event.upper ∧ event.upper ≤ event.upper := ⟨event.ordered, Basic.le_refl _⟩
    have negEtaIn : -η ≤ -η ∧ -η ≤ η := ⟨Basic.le_refl _, negEtaLtEta.le⟩
    have etaIn : -η ≤ η ∧ η ≤ η := ⟨negEtaLtEta.le, Basic.le_refl _⟩
    cases hR : event.model.crossing.factorRising with
    | true =>
        have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
        have hBL_re : (q.eval ⟨event.lower, -η⟩).re < 0 :=
          ((hLeft (-η) negEtaIn).2 hs.1).trans_lt (rat_div_two_neg hs.1)
        have hBL_im : (q.eval ⟨event.lower, -η⟩).im < 0 :=
          ((hBot event.lower lIn).2.1 hNegEtaNeg hR).trans_lt negHalfNeg
        have hBR_re : 0 < (q.eval ⟨event.upper, -η⟩).re :=
          (div_pos_direct hs.2 (by decide : (0 : Rational) < 2)).trans_le ((hRight (-η) negEtaIn).1 hs.2)
        have hBR_im : (q.eval ⟨event.upper, -η⟩).im < 0 :=
          ((hBot event.upper uIn).2.1 hNegEtaNeg hR).trans_lt negHalfNeg
        have hTR_re : 0 < (q.eval ⟨event.upper, η⟩).re :=
          (div_pos_direct hs.2 (by decide : (0 : Rational) < 2)).trans_le ((hRight η etaIn).1 hs.2)
        have hTR_im : 0 < (q.eval ⟨event.upper, η⟩).im := halfPos.trans_le ((hTop event.upper uIn).1 ηPos hR)
        have hTL_re : (q.eval ⟨event.lower, η⟩).re < 0 :=
          ((hLeft η etaIn).2 hs.1).trans_lt (rat_div_two_neg hs.1)
        have hTL_im : 0 < (q.eval ⟨event.lower, η⟩).im := halfPos.trans_le ((hTop event.lower lIn).1 ηPos hR)
        have rBot := edgeRaw edges.bot.edge 0 (-1) (by decide) (fun t ht => by
          rw [edges.bot.lo_eq, edges.bot.hi_eq] at ht
          have hIm : edges.bot.edge.imagPart.eval t = (q.eval ⟨t, -η⟩).im :=
            congrArg Canonical.im (edges.bot.eval_eq t)
          rw [hIm, zero_mul, zero_add]
          have hN := ((hBot t ht).2.1 hNegEtaNeg hR).trans_lt negHalfNeg
          have hP := neg_lt_neg_direct hN; rw [neg_zero] at hP
          exact hP.trans_eq (by ring1))
        have rRight := edgeRaw edges.right.edge 1 0 (by decide) (fun s hsIn => by
          rw [edges.right.lo_eq, edges.right.hi_eq] at hsIn
          have hRe : edges.right.edge.realPart.eval s = (q.eval ⟨event.upper, s⟩).re :=
            congrArg Canonical.re (edges.right.eval_eq s)
          rw [hRe, one_mul, zero_mul, add_zero]
          exact (div_pos_direct hs.2 (by decide : (0 : Rational) < 2)).trans_le ((hRight s hsIn).1 hs.2))
        have rTop := edgeRaw edges.top.edge 0 1 (by decide) (fun t ht => by
          rw [edges.top.lo_eq, edges.top.hi_eq] at ht
          have hIm : edges.top.edge.imagPart.eval t = (q.eval ⟨t, η⟩).im :=
            congrArg Canonical.im (edges.top.eval_eq t)
          rw [hIm, zero_mul, zero_add, one_mul]
          exact halfPos.trans_le ((hTop t ht).1 ηPos hR))
        have rLeft := edgeRaw edges.left.edge (-1) 0 (by decide) (fun s hsIn => by
          rw [edges.left.lo_eq, edges.left.hi_eq] at hsIn
          have hRe : edges.left.edge.realPart.eval s = (q.eval ⟨event.lower, s⟩).re :=
            congrArg Canonical.re (edges.left.eval_eq s)
          rw [hRe, zero_mul, add_zero]
          have hN := ((hLeft s hsIn).2 hs.1).trans_lt (rat_div_two_neg hs.1)
          have hP := neg_lt_neg_direct hN; rw [neg_zero] at hP
          exact hP.trans_eq (by ring1))
        rw [rBot, rRight, rTop, rLeft,
          edges.bot.start_eq, edges.bot.stop_eq, edges.right.start_eq, edges.right.stop_eq,
          edges.top.start_eq, edges.top.stop_eq, edges.left.start_eq, edges.left.stop_eq,
          (cardinal_corrections _).1 hBL_re hBL_im,
          (cardinal_corrections _).2.1 hBR_re hBR_im,
          (cardinal_corrections _).2.2.1 hBR_re hBR_im,
          (cardinal_corrections _).2.2.2.1 hTR_re hTR_im,
          (cardinal_corrections _).2.2.2.2.1 hTR_re hTR_im,
          (cardinal_corrections _).2.2.2.2.2.1 hTL_re hTL_im,
          (cardinal_corrections _).2.2.2.2.2.2.1 hTL_re hTL_im,
          (cardinal_corrections _).2.2.2.2.2.2.2 hBL_re hBL_im]
        decide
    | false =>
        have hs := event.model.crossing.factorSigns; rw [hR, ite_eq_right (by decide : ¬false = true)] at hs
        have hBL_re : 0 < (q.eval ⟨event.lower, -η⟩).re :=
          (div_pos_direct hs.1 (by decide : (0 : Rational) < 2)).trans_le ((hLeft (-η) negEtaIn).1 hs.1)
        have hBL_im : 0 < (q.eval ⟨event.lower, -η⟩).im :=
          halfPos.trans_le ((hBot event.lower lIn).2.2.2 hNegEtaNeg hR)
        have hBR_re : (q.eval ⟨event.upper, -η⟩).re < 0 :=
          ((hRight (-η) negEtaIn).2 hs.2).trans_lt (rat_div_two_neg hs.2)
        have hBR_im : 0 < (q.eval ⟨event.upper, -η⟩).im :=
          halfPos.trans_le ((hBot event.upper uIn).2.2.2 hNegEtaNeg hR)
        have hTR_re : (q.eval ⟨event.upper, η⟩).re < 0 :=
          ((hRight η etaIn).2 hs.2).trans_lt (rat_div_two_neg hs.2)
        have hTR_im : (q.eval ⟨event.upper, η⟩).im < 0 :=
          ((hTop event.upper uIn).2.2.1 ηPos hR).trans_lt negHalfNeg
        have hTL_re : 0 < (q.eval ⟨event.lower, η⟩).re :=
          (div_pos_direct hs.1 (by decide : (0 : Rational) < 2)).trans_le ((hLeft η etaIn).1 hs.1)
        have hTL_im : (q.eval ⟨event.lower, η⟩).im < 0 :=
          ((hTop event.lower lIn).2.2.1 ηPos hR).trans_lt negHalfNeg
        have rBot := edgeRaw edges.bot.edge 0 1 (by decide) (fun t ht => by
          rw [edges.bot.lo_eq, edges.bot.hi_eq] at ht
          have hIm : edges.bot.edge.imagPart.eval t = (q.eval ⟨t, -η⟩).im :=
            congrArg Canonical.im (edges.bot.eval_eq t)
          rw [hIm, zero_mul, zero_add, one_mul]
          exact halfPos.trans_le ((hBot t ht).2.2.2 hNegEtaNeg hR))
        have rRight := edgeRaw edges.right.edge (-1) 0 (by decide) (fun s hsIn => by
          rw [edges.right.lo_eq, edges.right.hi_eq] at hsIn
          have hRe : edges.right.edge.realPart.eval s = (q.eval ⟨event.upper, s⟩).re :=
            congrArg Canonical.re (edges.right.eval_eq s)
          rw [hRe, zero_mul, add_zero]
          have hN := ((hRight s hsIn).2 hs.2).trans_lt (rat_div_two_neg hs.2)
          have hP := neg_lt_neg_direct hN; rw [neg_zero] at hP
          exact hP.trans_eq (by ring1))
        have rTop := edgeRaw edges.top.edge 0 (-1) (by decide) (fun t ht => by
          rw [edges.top.lo_eq, edges.top.hi_eq] at ht
          have hIm : edges.top.edge.imagPart.eval t = (q.eval ⟨t, η⟩).im :=
            congrArg Canonical.im (edges.top.eval_eq t)
          rw [hIm, zero_mul, zero_add]
          have hN := ((hTop t ht).2.2.1 ηPos hR).trans_lt negHalfNeg
          have hP := neg_lt_neg_direct hN; rw [neg_zero] at hP
          exact hP.trans_eq (by ring1))
        have rLeft := edgeRaw edges.left.edge 1 0 (by decide) (fun s hsIn => by
          rw [edges.left.lo_eq, edges.left.hi_eq] at hsIn
          have hRe : edges.left.edge.realPart.eval s = (q.eval ⟨event.lower, s⟩).re :=
            congrArg Canonical.re (edges.left.eval_eq s)
          rw [hRe, one_mul, zero_mul, add_zero]
          exact (div_pos_direct hs.1 (by decide : (0 : Rational) < 2)).trans_le ((hLeft s hsIn).1 hs.1))
        rw [rBot, rRight, rTop, rLeft,
          edges.bot.start_eq, edges.bot.stop_eq, edges.right.start_eq, edges.right.stop_eq,
          edges.top.start_eq, edges.top.stop_eq, edges.left.start_eq, edges.left.stop_eq,
          (cardinal_corrections _).2.2.2.2.1 hBL_re hBL_im,
          (cardinal_corrections _).2.2.2.2.2.1 hBR_re hBR_im,
          (cardinal_corrections _).2.2.2.2.2.2.1 hBR_re hBR_im,
          (cardinal_corrections _).2.2.2.2.2.2.2 hTR_re hTR_im,
          (cardinal_corrections _).1 hTR_re hTR_im,
          (cardinal_corrections _).2.1 hTL_re hTL_im,
          (cardinal_corrections _).2.2.1 hTL_re hTL_im,
          (cardinal_corrections _).2.2.2.1 hBL_re hBL_im]
        decide
  unfold ClosedLoop.winding
  rw [hRaw]
  rfl

end InteriorCrossing

/-! ## 4. Piece-level complex-strip algebraic completeness -/

set_option genInjectivity false in
/-- Complete complex-strip refinement of a `PieceSegment` retaining `StripClearance` on every clear cell
and `InteriorCrossing` (with enclosing box winding `1`) on every crossing cell. -/
inductive PieceStripSegment {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece) :
    (lower upper : Rational) → lower ≤ upper → Type where
  /-- A complex-strip clear cell certifying `det(H(z)) ≠ 0` on `[lower, upper] × [-η, η]`. -/
  | clear {lower upper : Rational} (ordered : lower ≤ upper)
      (strip : StripClearance piece hermitian lower upper ordered) :
      PieceStripSegment piece hermitian lower upper ordered
  /-- A certified transverse crossing cell whose factor has enclosing box winding `1`. -/
  | crossing {lower upper : Rational} (ordered : lower ≤ upper)
      (event : InteriorCrossing piece hermitian)
      (lower_eq : event.lower = lower) (upper_eq : event.upper = upper) :
      PieceStripSegment piece hermitian lower upper ordered
  /-- Concatenation of two adjacent complex-strip segments. -/
  | append {lower mid upper : Rational} (ordered : lower ≤ upper)
      (leftOrdered : lower ≤ mid) (rightOrdered : mid ≤ upper)
      (left : PieceStripSegment piece hermitian lower mid leftOrdered)
      (right : PieceStripSegment piece hermitian mid upper rightOrdered) :
      PieceStripSegment piece hermitian lower upper ordered

constructive_injectivity PieceStripSegment

namespace PieceStripSegment

/-- Listed crossing events in ascending order. -/
@[expose] def events {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    PieceStripSegment piece hermitian lower upper ordered → List (InteriorCrossing piece hermitian)
  | _, _, _, .clear _ _ => []
  | _, _, _, .crossing _ event _ _ => [event]
  | _, _, _, .append _ _ _ left right => left.events ++ right.events

/-- Minimum complex-strip half-height `η > 0` across all clear and crossing cells. -/
@[expose] def minHeight {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    PieceStripSegment piece hermitian lower upper ordered → Rational
  | _, _, _, .clear _ strip => strip.minHeight
  | _, _, _, .crossing _ event _ _ => event.enclosingHeight
  | _, _, _, .append _ _ _ left right => min left.minHeight right.minHeight

/-- Positivity of `seg.minHeight`. -/
theorem minHeight_pos {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : PieceStripSegment piece hermitian lower upper ordered) : 0 < seg.minHeight := by
  induction seg with
  | clear _ strip => exact strip.minHeight_pos
  | crossing _ event _ _ => exact event.enclosingHeight_pos_and_le_one.1
  | append _ _ _ _ _ ihL ihR => exact Basic.lt_min ihL ihR

/-- Lift a certified `PieceSegment` to a `PieceStripSegment` by certifying complex-strip clearance on clear cells. -/
def ofPieceSegment {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (budget etaSteps : Nat) :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    PieceSegment piece hermitian lower upper ordered →
    Option (PieceStripSegment piece hermitian lower upper ordered)
  | lower, upper, ordered, .clear _ _ =>
      match certifyStripClearance piece hermitian budget etaSteps lower upper ordered with
      | some strip => some (.clear ordered strip)
      | none => none
  | _, _, ordered, .crossing _ ev lEq uEq => some (.crossing ordered ev lEq uEq)
  | _, _, ordered, .append _ lOrd rOrd left right =>
      match ofPieceSegment budget etaSteps left, ofPieceSegment budget etaSteps right with
      | some lStrip, some rStrip => some (.append ordered lOrd rOrd lStrip rStrip)
      | _, _ => none

/-- Complex-strip algebraic completeness: every Gaussian root `z` of `det(H)` entering the complex strip
`[lower, upper] × [-seg.minHeight, seg.minHeight]` must project into a listed `InteriorCrossing` cell
(and cannot enter any clear cell's complex strip). -/
theorem algebraic_completeness {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : PieceStripSegment piece hermitian lower upper ordered)
    (z : Canonical)
    (inStrip : (complexStripBox lower upper seg.minHeight ordered seg.minHeight_pos.le).Contains z)
    (detZero : Laplace.scalarDeterminant n (Evaluation.evalMatrix z piece.entries) = 0) :
    ∃ event ∈ seg.events, event.lower ≤ z.re ∧ z.re ≤ event.upper ∧ event.enclosingBoxLoop.winding = 1 := by
  induction seg with
  | @clear l u ord strip =>
      exact (strip.determinant_ne_zero_at z inStrip detZero).elim
  | @crossing l u ord event lEq uEq =>
      refine ⟨event, List.Mem.head _, ?_, ?_, event.unique_root_owner⟩
      · rw [lEq]; exact inStrip.1
      · rw [uEq]; exact inStrip.2.1
  | @append l m u ord lOrd rOrd left right ihL ihR =>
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
      have hMinL : min left.minHeight right.minHeight ≤ left.minHeight := Basic.min_le_left _ _
      have hMinR : min left.minHeight right.minHeight ≤ right.minHeight := Basic.min_le_right _ _
      by_cases hLeft : z.re ≤ m
      · obtain ⟨ev, mem, b1, b2, hw⟩ := ihL ⟨inStrip.1, hLeft,
          (neg_le_neg_direct hMinL).trans inStrip.2.2.1, inStrip.2.2.2.trans hMinL⟩
        exact ⟨ev, memLeft mem, b1, b2, hw⟩
      · obtain ⟨ev, mem, b1, b2, hw⟩ := ihR ⟨(lt_of_not_ge_direct hLeft).le, inStrip.2.1,
          (neg_le_neg_direct hMinR).trans inStrip.2.2.1, inStrip.2.2.2.trans hMinR⟩
        exact ⟨ev, memRight mem, b1, b2, hw⟩

end PieceStripSegment

end Purelib.LinearAlgebra.SpectralFlow.Crossings
