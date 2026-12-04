module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
public import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Clearance.Box.Boundary.Affine
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Operations
import Purelib.Polynomial.Clearance.Box.Boundary.Power
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Extensionality
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual
import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.Polynomial.Dense.Gaussian.Coprime.Basic
import Purelib.Polynomial.Dense.Gaussian.Linear.Affine
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Cofactor
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Decomposition
import Purelib.Polynomial.Dense.Gaussian.Power
public import Purelib.Polynomial.Dense.Gaussian.Roots.Certificate
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
import Purelib.Polynomial.Winding.Box.Affine
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Polynomial.Winding.Box.Constant
import Purelib.Polynomial.Winding.Box.Power
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.RootIsolation.Multiplicity.Site.Winding
public import Purelib.RootIsolation.Multiplicity.Observation.Track
public import Purelib.RationalFunctions.Winding.Box.Basic
import Purelib.RationalFunctions.Winding.Box.Quotient
import Purelib.RootIsolation.FTA.Squarefree.Basic

import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Winding.Box.Multiplicity

section
public section

/-!
# Total finite rational-function zero and pole sites

This module packages the signed multiplicity theorem over every finite
degree branch.  Linear factors return only exact displayed Gaussian-rational
zeros or poles.  Higher factors retain shrinking box tracks.  Constants have
no finite sites, and the identically-zero numerator has its own constructor.
-/

namespace Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side
namespace PositiveSideInput

open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RationalFunctions
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic (PositiveContext)
open Purelib.Polynomial.Dense.Gaussian.Roots.Certificate (ExactRoot)
open Purelib.Polynomial.Dense.Gaussian.Linear.Affine (affineCoordinate)
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.Geometry.Rational.Box.Square.Centered.Affine (centeredSquare)

/-- A higher-degree weighted zero site has ordinary quotient winding equal to its retained multiplicity.

The indexed squarefree-factor track is protected from the opposite polynomial, and the exact represented source retains
the factorization weights. -/
theorem higherZeroBoxWinding
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (index : Fin context.focus.part.polynomial.natDegree) :
    let site := input.higherTrackInput context boxes index
    Winding.Box.Basic.rationalBoxWinding
        site.representedSource opposite site.state.box =
      context.focus.multiplicity :=
  (input.higherTrackInput context boxes index).representedBoxWinding

/-- A higher-degree weighted pole site has ordinary quotient winding equal to its negative multiplicity.

Use the same protected squarefree-factor track with the opposite polynomial as numerator. -/
theorem higherPoleBoxWinding
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (index : Fin context.focus.part.polynomial.natDegree) :
    let site := input.higherTrackInput context boxes index
    Winding.Box.Basic.rationalBoxWinding
        opposite site.representedSource site.state.box =
      -(context.focus.multiplicity : Int) :=
  (input.higherTrackInput context boxes index).representedPoleBoxWinding

/-- A higher-degree weighted zero site has ordinary quotient winding equal to its retained multiplicity directly for
the original `source` polynomial. -/
theorem higherZeroBoxWinding_source
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (index : Fin context.focus.part.polynomial.natDegree) :
    let site := input.higherTrackInput context boxes index
    Winding.Box.Basic.rationalBoxWinding source opposite site.state.box =
      context.focus.multiplicity := by
  dsimp only
  let site := input.higherTrackInput context boxes index
  have hNormEq : source.normalize = site.representedSource :=
    Dense.Extensionality.normalized_eq_of_sub_isZero
      (DensePolynomial.normalize_normalize source)
      (DensePolynomial.normalize_mul _ _)
      site.representedFactorization
  rw [← Winding.Box.Basic.rationalBoxWinding_normalize_left source opposite site.state.box]
  exact (congrArg (fun p => Winding.Box.Basic.rationalBoxWinding p opposite site.state.box) hNormEq).trans
    site.representedBoxWinding

/-- A higher-degree weighted pole site has ordinary quotient winding equal to its negative multiplicity directly for
the original `source` polynomial. -/
theorem higherPoleBoxWinding_source
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (index : Fin context.focus.part.polynomial.natDegree) :
    let site := input.higherTrackInput context boxes index
    Winding.Box.Basic.rationalBoxWinding opposite source site.state.box =
      -(context.focus.multiplicity : Int) := by
  dsimp only
  let site := input.higherTrackInput context boxes index
  have hNormEq : source.normalize = site.representedSource :=
    Dense.Extensionality.normalized_eq_of_sub_isZero
      (DensePolynomial.normalize_normalize source)
      (DensePolynomial.normalize_mul _ _)
      site.representedFactorization
  rw [← Winding.Box.Basic.rationalBoxWinding_normalize_right opposite source site.state.box]
  exact (congrArg (fun p => Winding.Box.Basic.rationalBoxWinding opposite p site.state.box) hNormEq).trans
    site.representedPoleBoxWinding

section ExactSiteWinding

open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)

private theorem degreeOne_normalize_eq_affineCoordinate
    {p : CoefficientPolynomial}
    (degree : p.natDegree = 1) (root : ExactRoot p) :
    p.normalize =
      affineCoordinate (Dense.Gaussian.Roots.Linear.rootData degree).leading root.point := by
  let data := Dense.Gaussian.Roots.Linear.rootData degree
  have hEvalZero : data.leading * root.point + data.trailing = 0 := by
    have hNormEval : p.normalize.eval root.point = 0 := by
      rw [DensePolynomial.eval_normalize]
      exact root.root
    change DensePolynomial.evalCoeffs root.point p.normalize.coeffs = 0 at hNormEval
    rw [data.normalizedCoeffs] at hNormEval
    change (0 * root.point + data.leading) * root.point + data.trailing = 0 at hNormEval
    have hSimp : (0 * root.point + data.leading) * root.point + data.trailing =
        data.leading * root.point + data.trailing := by ring1
    rw [← hSimp]
    exact hNormEval
  have hTrailing : data.trailing = -(data.leading * root.point) := by
    calc
      data.trailing = (data.leading * root.point + data.trailing) - data.leading * root.point := by ring1
      _ = 0 - data.leading * root.point := by rw [hEvalZero]
      _ = -(data.leading * root.point) := by ring1
  rw [Dense.Gaussian.Linear.Affine.affineCoordinate_eq_linear data.leadingNonzero root.point]
  apply DensePolynomial.ext
  rw [data.normalizedCoeffs, hTrailing]

private theorem normSq_add_le_two_mul (u v : Gaussian.Basic.Canonical) :
    Gaussian.Norm.Basic.normSq (u + v) ≤
      2 * Gaussian.Norm.Basic.normSq u + 2 * Gaussian.Norm.Basic.normSq v := by
  have hDiff : 0 ≤ Gaussian.Norm.Basic.normSq (u - v) := Gaussian.Norm.Basic.normSq_nonneg _
  apply Arithmetic.le_of_sub_nonneg_direct
  have hPar : 2 * Gaussian.Norm.Basic.normSq u + 2 * Gaussian.Norm.Basic.normSq v -
      Gaussian.Norm.Basic.normSq (u + v) = Gaussian.Norm.Basic.normSq (u - v) := by
    unfold Gaussian.Norm.Basic.normSq
    simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  rw [hPar]
  exact hDiff

private theorem centeredSquare_refines_unit (c : Gaussian.Basic.Canonical)
    {r : Fraction.Rational} (hNonneg : 0 ≤ r) (hLeOne : r ≤ 1) :
    (centeredSquare c r hNonneg).Refines (centeredSquare c 1 (by decide)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change c.re - 1 ≤ c.re - r
    apply Arithmetic.le_of_sub_nonneg_direct
    have hAlg : (c.re - r) - (c.re - 1) = 1 - r := by ring1
    rw [hAlg]
    exact Arithmetic.sub_nonneg_direct hLeOne
  · change c.re + r ≤ c.re + 1
    exact add_le_add le_rfl hLeOne
  · change c.im - 1 ≤ c.im - r
    apply Arithmetic.le_of_sub_nonneg_direct
    have hAlg : (c.im - r) - (c.im - 1) = 1 - r := by ring1
    rw [hAlg]
    exact Arithmetic.sub_nonneg_direct hLeOne
  · change c.im + r ≤ c.im + 1
    exact add_le_add le_rfl hLeOne

private theorem centeredSquare_contains_center (c : Gaussian.Basic.Canonical)
    {r : Fraction.Rational} (hNonneg : 0 ≤ r) :
    (centeredSquare c r hNonneg).Contains c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change c.re - r ≤ c.re
    apply Arithmetic.le_of_sub_nonneg_direct
    have hAlg : c.re - (c.re - r) = r := by ring1
    rw [hAlg]; exact hNonneg
  · change c.re ≤ c.re + r
    apply Arithmetic.le_of_sub_nonneg_direct
    have hAlg : (c.re + r) - c.re = r := by ring1
    rw [hAlg]; exact hNonneg
  · change c.im - r ≤ c.im
    apply Arithmetic.le_of_sub_nonneg_direct
    have hAlg : c.im - (c.im - r) = r := by ring1
    rw [hAlg]; exact hNonneg
  · change c.im ≤ c.im + r
    apply Arithmetic.le_of_sub_nonneg_direct
    have hAlg : (c.im + r) - c.im = r := by ring1
    rw [hAlg]; exact hNonneg

private theorem centeredSquare_diagonalSq_eq (c : Gaussian.Basic.Canonical)
    {r : Fraction.Rational} (hNonneg : 0 ≤ r) :
    (centeredSquare c r hNonneg).diagonalSq = 8 * r ^ 2 := by
  unfold Box.diagonalSq centeredSquare
  rw [Fraction.square_eq_mul, Fraction.square_eq_mul]
  ring1

private theorem normSq_pos_of_ne {v : Gaussian.Basic.Canonical} (hNe : v ≠ 0) :
    0 < Gaussian.Norm.Basic.normSq v :=
  ⟨Gaussian.Norm.Basic.normSq_nonneg v, fun hLe =>
    hNe (Gaussian.Norm.Basic.normSq_eq_zero.mp
      (Basic.le_antisymm _ _ hLe (Gaussian.Norm.Basic.normSq_nonneg v)))⟩

private theorem rat_pos_64 : (0 : Fraction.Rational) < 64 := by
  have hEq : (64 : Fraction.Rational) = (8 : Fraction.Rational) * 8 := by ring1
  rw [hEq]
  exact Arithmetic.mul_pos_direct (by decide) (by decide)

/-- Positive centered-square radius on which a polynomial nonzero at `c` stays bounded away from zero. -/
@[expose] def nonzeroPointRadius (q : CoefficientPolynomial)
    (c : Gaussian.Basic.Canonical) : Fraction.Rational :=
  min 1 (Gaussian.Norm.Basic.normSq (q.eval c) /
    (64 * denseLipschitzBound q (centeredSquare c 1 (by decide))))

private theorem nonzeroPointRadius_pos
    {q : CoefficientPolynomial} {c : Gaussian.Basic.Canonical} (hNe : q.eval c ≠ 0) :
    0 < nonzeroPointRadius q c := by
  unfold nonzeroPointRadius
  apply Basic.lt_min (by decide)
  apply Field.div_pos_direct
  · exact normSq_pos_of_ne hNe
  · exact Arithmetic.mul_pos_direct rat_pos_64 (denseLipschitzBound_pos q _)

private theorem box_dist_le_diagonalSq {box : Box} {z c : Gaussian.Basic.Canonical}
    (hZ : box.Contains z) (hC : box.Contains c) :
    Gaussian.Norm.Basic.normSq (z - c) ≤ box.diagonalSq := by
  have hAddNonneg : ∀ {u v : Fraction.Rational}, 0 ≤ u → 0 ≤ v → 0 ≤ u + v := by
    intro u v hu hv
    have h := add_le_add hu hv
    rw [zero_add] at h
    exact h
  have hCoordSq : ∀ {a b lo hi : Fraction.Rational},
      lo ≤ a → a ≤ hi → lo ≤ b → b ≤ hi → (a - b) ^ 2 ≤ (hi - lo) * (hi - lo) := by
    intro a b lo hi hLoA hAHi hLoB hBHi
    have hSubLe : a - b ≤ hi - lo := by
      apply Arithmetic.le_of_sub_nonneg_direct
      have hAlg : (hi - lo) - (a - b) = (hi - a) + (b - lo) := by ring1
      rw [hAlg]
      exact hAddNonneg (Arithmetic.sub_nonneg_direct hAHi) (Arithmetic.sub_nonneg_direct hLoB)
    have hNegLe : -(a - b) ≤ hi - lo := by
      apply Arithmetic.le_of_sub_nonneg_direct
      have hAlg : (hi - lo) - -(a - b) = (hi - b) + (a - lo) := by ring1
      rw [hAlg]
      exact hAddNonneg (Arithmetic.sub_nonneg_direct hBHi) (Arithmetic.sub_nonneg_direct hLoA)
    have hSqEq : (hi - lo) ^ 2 = (hi - lo) * (hi - lo) := by ring1
    rw [← hSqEq]
    cases Basic.le_total 0 (a - b) with
    | inl hN => exact Arithmetic.pow_le_pow_direct hN hSubLe 2
    | inr hP =>
        have hNN : 0 ≤ -(a - b) := by
          have hA : -(a - b) = 0 - (a - b) := by ring1
          rw [hA]; exact Arithmetic.sub_nonneg_direct hP
        have hSq := Arithmetic.pow_le_pow_direct hNN hNegLe 2
        have hEq : (-(a - b)) ^ 2 = (a - b) ^ 2 := by ring1
        rw [hEq] at hSq; exact hSq
  unfold Box.diagonalSq
  rw [Fraction.square_eq_mul, Fraction.square_eq_mul]
  change (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 ≤
    (box.xUpper - box.xLower) * (box.xUpper - box.xLower) +
      (box.yUpper - box.yLower) * (box.yUpper - box.yLower)
  exact add_le_add
    (hCoordSq hZ.1 hZ.2.1 hC.1 hC.2.1)
    (hCoordSq hZ.2.2.1 hZ.2.2.2 hC.2.2.1 hC.2.2.2)

private def clearance_and_zeroWinding_of_nonzero_at_center
    {q : CoefficientPolynomial} {c : Gaussian.Basic.Canonical} (hNe : q.eval c ≠ 0)
    {r : Fraction.Rational} (hPos : 0 < r) (hLe : r ≤ nonzeroPointRadius q c) :
    BoundaryClearance q (centeredSquare c r hPos.le) ×
      PLift (Winding.Box.Basic.quadrupledBoxWinding q (centeredSquare c r hPos.le) = 0) := by
  let ambient := centeredSquare c 1 (by decide)
  let box := centeredSquare c r hPos.le
  let L := denseLipschitzBound q ambient
  have hLPos : 0 < L := denseLipschitzBound_pos q ambient
  have hNormPos : 0 < Gaussian.Norm.Basic.normSq (q.eval c) := normSq_pos_of_ne hNe
  have hLeOne : r ≤ 1 := hLe.trans (Basic.min_le_left _ _)
  have hLeFrac : r ≤ Gaussian.Norm.Basic.normSq (q.eval c) / (64 * L) :=
    hLe.trans (Basic.min_le_right _ _)
  have hRefines : box.Refines ambient := centeredSquare_refines_unit c hPos.le hLeOne
  have hContainsC : box.Contains c := centeredSquare_contains_center c hPos.le
  have hRSqLeR : r ^ 2 ≤ r := by
    have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hLeOne hPos.le
    have hL : r * r = r ^ 2 := by ring1
    have hR : r * 1 = r := by ring1
    rw [hL, hR] at hMul
    exact hMul
  have hVarEight : 8 * (L * box.diagonalSq) ≤ Gaussian.Norm.Basic.normSq (q.eval c) := by
    have h64LPos : (0 : Fraction.Rational) < 64 * L :=
      Arithmetic.mul_pos_direct rat_pos_64 hLPos
    have hScaled : r * (64 * L) ≤ Gaussian.Norm.Basic.normSq (q.eval c) := by
      have hMul := Arithmetic.mul_le_mul_of_nonneg_right_direct hLeFrac h64LPos.le
      have hCancel : Gaussian.Norm.Basic.normSq (q.eval c) / (64 * L) * (64 * L) =
          Gaussian.Norm.Basic.normSq (q.eval c) :=
        Fraction.Field.div_mul_cancel_of_ne _ _ (fun h0 => by
          rw [h0] at h64LPos; exact h64LPos.2 (Basic.le_refl 0))
      rw [hCancel] at hMul
      exact hMul
    have hDiag : 8 * (L * box.diagonalSq) = (64 * L) * r ^ 2 := by
      rw [centeredSquare_diagonalSq_eq c hPos.le]; ring1
    rw [hDiag]
    have hStep1 : (64 * L) * r ^ 2 ≤ (64 * L) * r :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct hRSqLeR h64LPos.le
    have hComm : (64 * L) * r = r * (64 * L) := by ring1
    exact hStep1.trans (by rw [hComm]; exact hScaled)
  have hPointLowerEight : ∀ z : Gaussian.Basic.Canonical, box.Contains z →
      3 * Gaussian.Norm.Basic.normSq (q.eval c) ≤ 8 * Gaussian.Norm.Basic.normSq (q.eval z) := by
    intro z hZIn
    have hDistLe : Gaussian.Norm.Basic.normSq (z - c) ≤ box.diagonalSq :=
      box_dist_le_diagonalSq hZIn hContainsC
    have hDiffLe : 8 * Gaussian.Norm.Basic.normSq (q.eval z - q.eval c) ≤
        Gaussian.Norm.Basic.normSq (q.eval c) := by
      have hLip := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound
        q (hRefines.contains hZIn) (hRefines.contains hContainsC)
      have hB := hLip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hDistLe hLPos.le)
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct hB (by decide : (0 : Fraction.Rational) ≤ 8)).trans hVarEight
    have hSplit : q.eval c = q.eval z + -(q.eval z - q.eval c) := by ring1
    have hTri : Gaussian.Norm.Basic.normSq (q.eval c) ≤
        2 * Gaussian.Norm.Basic.normSq (q.eval z) +
          2 * Gaussian.Norm.Basic.normSq (q.eval z - q.eval c) := by
      calc
        Gaussian.Norm.Basic.normSq (q.eval c) =
            Gaussian.Norm.Basic.normSq (q.eval z + -(q.eval z - q.eval c)) := by rw [← hSplit]
        _ ≤ 2 * Gaussian.Norm.Basic.normSq (q.eval z) +
            2 * Gaussian.Norm.Basic.normSq (-(q.eval z - q.eval c)) := normSq_add_le_two_mul _ _
        _ = 2 * Gaussian.Norm.Basic.normSq (q.eval z) +
            2 * Gaussian.Norm.Basic.normSq (q.eval z - q.eval c) := by
          rw [Gaussian.Norm.Basic.normSq_neg]
    have hTri4 := Arithmetic.mul_le_mul_of_nonneg_left_direct hTri (by decide : (0 : Fraction.Rational) ≤ 4)
    have hFourR : 4 * (2 * Gaussian.Norm.Basic.normSq (q.eval z) +
          2 * Gaussian.Norm.Basic.normSq (q.eval z - q.eval c)) =
        8 * Gaussian.Norm.Basic.normSq (q.eval z) +
          8 * Gaussian.Norm.Basic.normSq (q.eval z - q.eval c) := by ring1
    rw [hFourR] at hTri4
    have hComb := hTri4.trans (add_le_add le_rfl hDiffLe)
    apply Arithmetic.le_of_sub_nonneg_direct
    have hNonneg := Arithmetic.sub_nonneg_direct hComb
    have hAlg : 8 * Gaussian.Norm.Basic.normSq (q.eval z) - 3 * Gaussian.Norm.Basic.normSq (q.eval c) =
        8 * Gaussian.Norm.Basic.normSq (q.eval z) + Gaussian.Norm.Basic.normSq (q.eval c) -
          4 * Gaussian.Norm.Basic.normSq (q.eval c) := by ring1
    rw [hAlg]
    exact hNonneg
  have hPointLower : ∀ z : Gaussian.Basic.Canonical, box.Contains z →
      Gaussian.Norm.Basic.normSq (q.eval c) / 8 ≤ Gaussian.Norm.Basic.normSq (q.eval z) := by
    intro z hZIn
    apply Arithmetic.le_of_mul_le_mul_right_direct _ (by decide : (0 : Fraction.Rational) < 8)
    have hDiv : Gaussian.Norm.Basic.normSq (q.eval c) / 8 * 8 = Gaussian.Norm.Basic.normSq (q.eval c) :=
      Fraction.Field.div_mul_cancel_of_ne _ 8 (by decide)
    have hOneLeThree : Gaussian.Norm.Basic.normSq (q.eval c) ≤ 3 * Gaussian.Norm.Basic.normSq (q.eval c) := by
      have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Fraction.Rational) ≤ 3) hNormPos.le
      have hL : (1 : Fraction.Rational) * Gaussian.Norm.Basic.normSq (q.eval c) =
          Gaussian.Norm.Basic.normSq (q.eval c) := by ring1
      rw [hL] at hM; exact hM
    have hComm : Gaussian.Norm.Basic.normSq (q.eval z) * 8 = 8 * Gaussian.Norm.Basic.normSq (q.eval z) := by ring1
    rw [hDiv, hComm]
    exact hOneLeThree.trans (hPointLowerEight z hZIn)
  let clearance : BoundaryClearance q box :=
    { bound := Gaussian.Norm.Basic.normSq (q.eval c) / 8
      positive := Field.div_pos_direct hNormPos (by decide)
      lower := fun z hBdry => by
        simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using hPointLower z hBdry.1 }
  have hWindZero : Winding.Box.Basic.quadrupledBoxWinding q box = 0 := by
    by_cases hDegPos : 0 < q.natDegree
    · have hAnchorLt : Dense.Gaussian.Bounds.Box.Residual.anchorResidualBound q ambient box <
          Gaussian.Norm.Basic.normSq (q.eval box.anchor) := by
        apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := 8) _ (by decide)
        have hCommL : Dense.Gaussian.Bounds.Box.Residual.anchorResidualBound q ambient box * 8 =
            8 * (L * box.diagonalSq) := by
          unfold Dense.Gaussian.Bounds.Box.Residual.anchorResidualBound; ring1
        have hCommR : Gaussian.Norm.Basic.normSq (q.eval box.anchor) * 8 =
            8 * Gaussian.Norm.Basic.normSq (q.eval box.anchor) := by ring1
        rw [hCommL, hCommR]
        have hStrict : Gaussian.Norm.Basic.normSq (q.eval c) <
            3 * Gaussian.Norm.Basic.normSq (q.eval c) := by
          have hM := Arithmetic.mul_lt_mul_of_pos_right_direct (by decide : (1 : Fraction.Rational) < 3) hNormPos
          have hL : (1 : Fraction.Rational) * Gaussian.Norm.Basic.normSq (q.eval c) =
              Gaussian.Norm.Basic.normSq (q.eval c) := by ring1
          rw [hL] at hM; exact hM
        exact hVarEight.trans_lt (hStrict.trans_le (hPointLowerEight box.anchor box.contains_anchor))
      exact Winding.Box.Residual.quadrupledBoxWinding_eq_zero_of_anchorResidualBound_lt q
        hDegPos hRefines (Box.Square.Centered.centeredSquare_proper c hPos) hAnchorLt
    · have hDegZero : q.natDegree = 0 := Nat.eq_zero_of_not_pos hDegPos
      have hQNonzero : q.isZero = false := by
        cases hZ : q.isZero
        · rfl
        · have hEvalZero : q.eval c = 0 := by
            rw [← DensePolynomial.eval_normalize]
            have hNormNil : q.normalize.coeffs = [] := by
              unfold DensePolynomial.isZero at hZ
              cases hC : q.normalize.coeffs with
              | nil => rfl
              | cons _ _ => rw [hC] at hZ; cases hZ
            change DensePolynomial.evalCoeffs c q.normalize.coeffs = 0
            rw [hNormNil]; rfl
          exact False.elim (hNe hEvalZero)
      have hConstEq : q.normalize = Dense.Gaussian.Constants.gaussianConstant (q.eval c) := by
        have hCount := DensePolynomial.natDegree_add_one_eq_degreeCount hQNonzero
        rw [hDegZero] at hCount
        cases hCoeffs : q.normalize.coeffs with
        | nil =>
            change 0 + 1 = q.normalize.coeffs.length at hCount
            rw [hCoeffs] at hCount; cases hCount
        | cons a rest =>
            cases rest with
            | nil =>
                have hEvalA : q.eval c = a := by
                  rw [← DensePolynomial.eval_normalize]
                  change DensePolynomial.evalCoeffs c q.normalize.coeffs = a
                  rw [hCoeffs]
                  change 0 * c + a = a; ring1
                rw [hEvalA]
                apply DensePolynomial.ext
                rw [hCoeffs]; rfl
            | cons _ _ =>
                change 0 + 1 = q.normalize.coeffs.length at hCount
                rw [hCoeffs] at hCount; cases hCount
      calc
        Winding.Box.Basic.quadrupledBoxWinding q box =
            Winding.Box.Basic.quadrupledBoxWinding q.normalize box :=
          (Winding.Box.Basic.quadrupledBoxWinding_normalize q box).symm
        _ = Winding.Box.Basic.quadrupledBoxWinding (Dense.Gaussian.Constants.gaussianConstant (q.eval c)) box := by
          rw [hConstEq]
        _ = 0 := Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant hNe box
  exact (clearance, ⟨hWindZero⟩)

/-- Explicit positive centered-square radius protecting an exact degree-one site from both the remaining same-side
cofactor and the opposite polynomial. -/
@[expose] def exactSiteRadius
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (root : ExactRoot context.focus.part.polynomial) :
    Fraction.Rational :=
  min
    (nonzeroPointRadius (context.otherPolynomial input.preprocessing.decomposition) root.point)
    (nonzeroPointRadius opposite root.point)

private theorem other_eval_ne_zero_of_exactRoot
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (root : ExactRoot context.focus.part.polynomial) :
    (context.otherPolynomial input.preprocessing.decomposition).eval root.point ≠ 0 := by
  let cop := context.otherCoprime input.preprocessing.decomposition input.entries_pairwise
  intro hZero
  have hBez := cop.identity root.point
  rw [root.root, hZero] at hBez
  have hZeroOne : (0 : Gaussian.Basic.Canonical) = 1 := by
    calc
      (0 : Gaussian.Basic.Canonical) =
          cop.left.eval root.point * 0 + cop.right.eval root.point * 0 := by ring1
      _ = 1 := hBez.symm
  exact (by decide : (0 : Gaussian.Basic.Canonical) ≠ 1) hZeroOne

/-- The protected centered-square radius for an exact degree-one site is strictly positive. -/
theorem exactSiteRadius_pos
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (root : ExactRoot context.focus.part.polynomial)
    (oppositeAtRoot : opposite.eval root.point ≠ 0) :
    0 < exactSiteRadius input context root :=
  Basic.lt_min
    (nonzeroPointRadius_pos (other_eval_ne_zero_of_exactRoot input context root))
    (nonzeroPointRadius_pos oppositeAtRoot)

/-- Explicit protected rational box centered at an exact degree-one site. -/
@[expose] def exactSiteBox
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (root : ExactRoot context.focus.part.polynomial)
    (oppositeAtRoot : opposite.eval root.point ≠ 0) : Box :=
  centeredSquare root.point
    (exactSiteRadius input context root)
    (exactSiteRadius_pos input context root oppositeAtRoot).le

private def exactSiteData
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (root : ExactRoot context.focus.part.polynomial)
    (degree : context.focus.part.polynomial.natDegree = 1)
    (oppositeAtRoot : opposite.eval root.point ≠ 0) :
    let box := exactSiteBox input context root oppositeAtRoot
    let repSource := Dense.Gaussian.Power.polynomialPower
        context.focus.part.polynomial context.focus.multiplicity *
      context.otherPolynomial input.preprocessing.decomposition
    BoundaryClearance repSource box ×
      BoundaryClearance opposite box ×
      PLift (source.normalize = repSource ∧
        box.Proper ∧
        Winding.Box.Basic.quadrupledBoxWinding repSource box =
          (4 : Int) * context.focus.multiplicity ∧
        Winding.Box.Basic.quadrupledBoxWinding opposite box = 0) := by
  let r := exactSiteRadius input context root
  have hrPos : 0 < r := exactSiteRadius_pos input context root oppositeAtRoot
  let box := exactSiteBox input context root oppositeAtRoot
  have hProper : box.Proper := Box.Square.Centered.centeredSquare_proper root.point hrPos
  let data := Dense.Gaussian.Roots.Linear.rootData degree
  have hFocusNorm : context.focus.part.polynomial.normalize =
      affineCoordinate data.leading root.point :=
    degreeOne_normalize_eq_affineCoordinate degree root
  have hFocusClearAffine := Clearance.Box.Boundary.Affine.affineCoordinate_boundaryClearance
    data.leadingNonzero root.point hrPos
  let hFocusClear : BoundaryClearance context.focus.part.polynomial box :=
    { bound := hFocusClearAffine.bound
      positive := hFocusClearAffine.positive
      lower := fun z hBdry => by
        rw [← DensePolynomial.eval_normalize, hFocusNorm]
        exact hFocusClearAffine.lower z hBdry }
  have hFocusWind : Winding.Box.Basic.quadrupledBoxWinding context.focus.part.polynomial box = 4 := by
    calc
      Winding.Box.Basic.quadrupledBoxWinding context.focus.part.polynomial box =
          Winding.Box.Basic.quadrupledBoxWinding context.focus.part.polynomial.normalize box :=
        (Winding.Box.Basic.quadrupledBoxWinding_normalize _ _).symm
      _ = Winding.Box.Basic.quadrupledBoxWinding
            (affineCoordinate data.leading root.point) box := by
        rw [hFocusNorm]
      _ = 4 := Winding.Box.Affine.quadrupledBoxWinding_affineCoordinate_centeredSquare
        data.leadingNonzero root.point hrPos
  let otherPair := clearance_and_zeroWinding_of_nonzero_at_center
    (other_eval_ne_zero_of_exactRoot input context root) hrPos (Basic.min_le_left _ _)
  let oppPair := clearance_and_zeroWinding_of_nonzero_at_center
    oppositeAtRoot hrPos (Basic.min_le_right _ _)
  let repSource := Dense.Gaussian.Power.polynomialPower
      context.focus.part.polynomial context.focus.multiplicity *
    context.otherPolynomial input.preprocessing.decomposition
  have hFact := context.multiplicityFactorization input.preprocessing.decomposition rfl
  have hNormEq : source.normalize = repSource :=
    Dense.Extensionality.normalized_eq_of_sub_isZero
      (DensePolynomial.normalize_normalize source)
      (DensePolynomial.normalize_mul _ _)
      hFact
  let repClear := BoundaryClearance.mul
    (Clearance.Box.Boundary.Power.polynomialPower_boundaryClearance hFocusClear context.focus.multiplicity)
    otherPair.1
  have hRepWind : Winding.Box.Basic.quadrupledBoxWinding repSource box =
      (4 : Int) * context.focus.multiplicity := by
    have hPow := Winding.Box.Power.quadrupledBoxWinding_polynomialPower
      hProper hFocusClear context.focus.multiplicity
    have hProd := Winding.Box.Product.quadrupledBoxWinding_mul_of_boundaryClearances
      _ _ box hProper
      (Clearance.Box.Boundary.Power.polynomialPower_boundaryClearance hFocusClear context.focus.multiplicity)
      otherPair.1
    change Winding.Box.Basic.quadrupledBoxWinding
      (Dense.Gaussian.Power.polynomialPower context.focus.part.polynomial context.focus.multiplicity *
        context.otherPolynomial input.preprocessing.decomposition) box = _
    rw [hProd, hPow, hFocusWind]
    have hOtherZero : Winding.Box.Basic.quadrupledBoxWinding
        (context.otherPolynomial input.preprocessing.decomposition) box = 0 := otherPair.2.down
    rw [hOtherZero]
    ring1
  exact (repClear, oppPair.1, ⟨hNormEq, hProper, hRepWind, oppPair.2.down⟩)

/-- An exact degree-one weighted zero site has ordinary quotient winding equal to its retained multiplicity on its
protected centered square, stated directly for the original `source` polynomial. -/
theorem exactZeroBoxWinding_source
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (root : ExactRoot context.focus.part.polynomial)
    (degree : context.focus.part.polynomial.natDegree = 1)
    (oppositeAtRoot : opposite.eval root.point ≠ 0) :
    Winding.Box.Basic.rationalBoxWinding source opposite
        (exactSiteBox input context root oppositeAtRoot) =
      context.focus.multiplicity := by
  let info := exactSiteData input context root degree oppositeAtRoot
  rcases info.2.2 with ⟨hNormEq, hProper, hRepWind, hOppWind⟩
  have hQuot := Winding.Box.Quotient.rationalQuadrupledWinding_eq_sub_of_boundaryClearances
    _ opposite (exactSiteBox input context root oppositeAtRoot) hProper info.1 info.2.1
  have hQuad : Winding.Box.Basic.rationalQuadrupledWinding
      (Dense.Gaussian.Power.polynomialPower context.focus.part.polynomial context.focus.multiplicity *
        context.otherPolynomial input.preprocessing.decomposition)
      opposite (exactSiteBox input context root oppositeAtRoot) =
      4 * (context.focus.multiplicity : Int) := by
    rw [hQuot, hRepWind, hOppWind]
    ring1
  rw [← Winding.Box.Basic.rationalBoxWinding_normalize_left source opposite
      (exactSiteBox input context root oppositeAtRoot), hNormEq]
  exact Winding.Box.Basic.rationalBoxWinding_eq_of_quadrupled_eq_four_mul hQuad

/-- An exact degree-one weighted pole site has ordinary quotient winding equal to its negative multiplicity on its
protected centered square, stated directly for the original `source` polynomial. -/
theorem exactPoleBoxWinding_source
    {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite)
    (context : PositiveContext input.entries)
    (root : ExactRoot context.focus.part.polynomial)
    (degree : context.focus.part.polynomial.natDegree = 1)
    (oppositeAtRoot : opposite.eval root.point ≠ 0) :
    Winding.Box.Basic.rationalBoxWinding opposite source
        (exactSiteBox input context root oppositeAtRoot) =
      -(context.focus.multiplicity : Int) := by
  let info := exactSiteData input context root degree oppositeAtRoot
  rcases info.2.2 with ⟨hNormEq, hProper, hRepWind, hOppWind⟩
  have hQuot := Winding.Box.Quotient.rationalQuadrupledWinding_eq_sub_of_boundaryClearances
    opposite _ (exactSiteBox input context root oppositeAtRoot) hProper info.2.1 info.1
  have hQuad : Winding.Box.Basic.rationalQuadrupledWinding opposite
      (Dense.Gaussian.Power.polynomialPower context.focus.part.polynomial context.focus.multiplicity *
        context.otherPolynomial input.preprocessing.decomposition)
      (exactSiteBox input context root oppositeAtRoot) =
      4 * (-(context.focus.multiplicity : Int)) := by
    rw [hQuot, hOppWind, hRepWind]
    ring1
  rw [← Winding.Box.Basic.rationalBoxWinding_normalize_right opposite source
      (exactSiteBox input context root oppositeAtRoot), hNormEq]
  exact Winding.Box.Basic.rationalBoxWinding_eq_of_quadrupled_eq_four_mul hQuad

end ExactSiteWinding

end PositiveSideInput
end Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side

end
