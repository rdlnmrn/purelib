module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.FixedSlope
import Purelib.Curves.Superelliptic.Periods.HigherDegree.PatchLinearity
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SubdividedStokes
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Primitive
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
import Purelib.Curves.Superelliptic.Periods.HigherDegree.GridHomotopy
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Derivative.Bounds
public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Reference-depth and dyadic-depth schedules for fixed-slope branch caps

Provides branch-level reference depths, dyadic face/row depths, chord-level
depth-comparison bounds, and pure-box face and two-segment grid-homotopy lemmas.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
  (BoxTriangleDiameter dyadicEdgeWedge dyadicEdgeWedge_reverse dyadicTriangleBoundaryWedge)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.Framed (FixedSlopeFrame)

/-- Constructive maximum of a `Fin`-indexed natural family above an initial floor. -/
private def finMaxNatCap : {n : Nat} → Nat → (Fin n → Nat) → Nat
  | 0, init, _ => init
  | _ + 1, init, f => finMaxNatCap (max init (f 0)) (fun i => f i.succ)

/-- Every entry is at most `finMaxNatCap`. -/
private theorem le_finMaxNatCap : ∀ {n : Nat} (init : Nat) (f : Fin n → Nat) (i : Fin n),
    f i ≤ finMaxNatCap init f
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, init, f, ⟨0, _⟩ => by
    have hInitLe : ∀ {k : Nat} (a : Nat) (g : Fin k → Nat), a ≤ finMaxNatCap a g := by
      intro k
      induction k with
      | zero => intro a _; exact Nat.le_refl a
      | succ k ih => intro a g; exact (Data.Nat.Order.le_max_left a (g 0)).trans (ih _ _)
    exact (Data.Nat.Order.le_max_right init (f 0)).trans (hInitLe _ _)
  | _ + 1, init, f, ⟨k + 1, hk⟩ =>
    le_finMaxNatCap (max init (f 0)) (fun j => f j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Direct constructive natural-addition cast to `Rational` without `propext`. -/
private theorem natCast_add_rat_cap (a b : Nat) :
    ((a + b : Nat) : Rational) = (a : Rational) + (b : Rational) := by
  induction b with
  | zero => change (a : Rational) = (a : Rational) + 0; ring1
  | succ b ih => rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, ih]; ring1

/-- Identity `((2^d : Nat) : Rational)^2 * (1/4)^d = 1`. -/
private theorem pow_two_sq_mul_quarter_cap (d : Nat) :
    ((2 ^ d : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ d = 1 := by
  induction d with
  | zero => decide +kernel
  | succ k ih =>
    have hNat : ((2 ^ (k + 1) : Nat) : Rational) = ((2 ^ k : Nat) : Rational) * 2 := by
      have hTwo : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega0
      rw [hTwo, natCast_add_rat_cap]; ring1
    rw [hNat, pow_succ]
    have h4 : (2 : Rational) ^ 2 * (1 / 4 : Rational) = 1 := by decide +kernel
    calc
      (((2 ^ k : Nat) : Rational) * 2) ^ 2 * ((1 / 4 : Rational) ^ k * (1 / 4 : Rational))
        = (((2 ^ k : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ k) *
            ((2 : Rational) ^ 2 * (1 / 4 : Rational)) := by ring1
      _ = 1 * 1 := by rw [ih, h4]
      _ = 1 := by ring1

/-- Standalone box reference depth paying `384 * M * (8 * quarterRadius dScale refD) * (16 * diag)^2 ≤ target / 4`. -/
public def capBoxRefDepth (box : Box) (M dScale target : Rational)
    (hM : 0 ≤ M) (hD : 0 ≤ dScale) (targetPos : 0 < target) : Nat :=
  let epsCoeff : Rational := 384 * M * (8 * dScale) * (16 * box.diagonalSq) ^ 2
  have hNonneg : 0 ≤ epsCoeff :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 384) hM)
        (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 8) hD))
      (Arithmetic.sq_nonneg_direct _)
  (Selection.build epsCoeff hNonneg 0 (target / 4) (Field.div_pos_direct targetPos (by decide))).stage

/-- Any `refD ≥ capBoxRefDepth` pays both the row-homotopy and face-interior `eps` ceilings. -/
public theorem capBoxRefDepth_paid {box : Box} {M dScale target : Rational}
    (hM : 0 ≤ M) (hD : 0 ≤ dScale) (targetPos : 0 < target) {refD : Nat}
    (hRef : capBoxRefDepth box M dScale target hM hD targetPos ≤ refD) :
    let eps := 8 * quarterRadius dScale refD
    384 * M * eps * (16 * box.diagonalSq) ^ 2 ≤ target / 4 ∧
      32 * M * eps * box.diagonalSq ^ 2 ≤ target / 2 := by
  intro eps
  let epsCoeff : Rational := 384 * M * (8 * dScale) * (16 * box.diagonalSq) ^ 2
  have hNonneg : 0 ≤ epsCoeff :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 384) hM)
        (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 8) hD))
      (Arithmetic.sq_nonneg_direct _)
  let sel := Selection.build epsCoeff hNonneg 0 (target / 4) (Field.div_pos_direct targetPos (by decide))
  have hBig : 384 * M * eps * (16 * box.diagonalSq) ^ 2 ≤ target / 4 := by
    have hEq : 384 * M * eps * (16 * box.diagonalSq) ^ 2 = quarterRadius epsCoeff refD := by
      dsimp only [eps, epsCoeff]; rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1
    rw [hEq]
    exact (quarterRadius_antitone hNonneg hRef).trans (sel.allowance_eq.symm.trans_le sel.accurate.le)
  have hEpsNonneg : 0 ≤ eps :=
    Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 8) (quarterRadius_nonneg hD refD)
  have hSmall : 32 * M * eps * box.diagonalSq ^ 2 ≤ target / 2 := by
    have hC : (32 : Rational) ≤ 384 * 256 := by decide +kernel
    have hRest : 0 ≤ M * eps * box.diagonalSq ^ 2 :=
      Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hM hEpsNonneg) (Arithmetic.sq_nonneg_direct _)
    have hLe1 : 32 * M * eps * box.diagonalSq ^ 2 ≤ 384 * M * eps * (16 * box.diagonalSq) ^ 2 :=
      ((by ring1 : 32 * M * eps * box.diagonalSq ^ 2 = 32 * (M * eps * box.diagonalSq ^ 2)).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_right_direct hC hRest)).trans_eq (by ring1)
    have hQLeH : target / 4 ≤ target / 2 := by
      have h1 : (target / 4) * 4 ≤ (target / 2) * 4 := by
        have h4 := Rat.Fraction.Field.div_mul_cancel_of_ne target 4 (by decide : (4 : Rational) ≠ 0)
        have h2 := Rat.Fraction.Field.div_mul_cancel_of_ne target 2 (by decide : (2 : Rational) ≠ 0)
        have hR : (target / 2) * 4 = ((target / 2) * 2) * 2 := by ring1
        rw [h4, hR, h2]
        exact ((by ring1 : target = target + 0).trans_le
          (Arithmetic.add_le_add_direct (Basic.le_refl target) targetPos.le)).trans_eq (by ring1)
      exact Arithmetic.le_of_mul_le_mul_right_direct h1 (by decide : (0 : Rational) < 4)
    exact hLe1.trans (hBig.trans hQLeH)
  exact ⟨hBig, hSmall⟩

/-- Standalone box dyadic depth paying both face-interior approximation and two-segment row grid homotopy. -/
public def capBoxFaceRowDepth (box : Box) (f0 g0 : CoefficientPolynomial) (remL remR target : Rational)
    (targetPos : 0 < target) : Nat :=
  let coeff : Rational := max 0 (max (denseEvalNormBound f0 box) (denseEvalNormBound g0 box))
  let rem : Rational := max 0 (max remL remR)
  let factor : Rational := 16 * (2 * coeff * rem + rem ^ 2)
  have hCoeffNonneg : 0 ≤ coeff := Basic.le_max_left _ _
  have hRemNonneg : 0 ≤ rem := Basic.le_max_left _ _
  have hFactorNonneg : 0 ≤ factor :=
    Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16)
      (add_nonneg (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hCoeffNonneg) hRemNonneg)
        (Arithmetic.sq_nonneg_direct rem))
  let baseFace := (Selection.build box.diagonalSq box.diagonalSq_nonneg 0 1 (by decide)).stage
  let scaleFace : Rational := 2 * ((4 : Rational) ^ (2 * baseFace) * factor)
  have hFaceNonneg : 0 ≤ scaleFace :=
    Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 4) (2 * baseFace))
        hFactorNonneg)
  let dFace := baseFace + (Selection.build scaleFace hFaceNonneg 0 (target / 2)
    (Field.div_pos_direct targetPos (by decide))).stage
  have h16Nonneg : 0 ≤ (16 : Rational) * box.diagonalSq :=
    Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16) box.diagonalSq_nonneg
  let baseRow := (Selection.build ((16 : Rational) * box.diagonalSq) h16Nonneg 0 1 (by decide)).stage
  let scaleRow : Rational := 24 * factor * (16 * box.diagonalSq) ^ 3
  have hRowNonneg : 0 ≤ scaleRow :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 24) hFactorNonneg)
      (Arithmetic.pow_nonneg_direct h16Nonneg 3)
  let dRow := max baseRow (Selection.build scaleRow hRowNonneg 0 (target / 4)
    (Field.div_pos_direct targetPos (by decide))).stage
  max dFace dRow

/-- Standalone face-interior bound from `capBoxFaceRowDepth`. -/
public theorem capBoxFace_approx_le {box : Box} {f0 g0 : CoefficientPolynomial}
    (pS qS : Canonical → Canonical)
    (left0 : DensePrimitive f0 box) (right0 : DensePrimitive g0 box)
    {M eps target : Rational} (mNonneg : 0 ≤ M) (epsNonneg : 0 ≤ eps) (targetPos : 0 < target)
    (lipPS : ∀ {a b}, box.Contains a → box.Contains b → normSq (pS b - pS a) ≤ M * normSq (b - a))
    (lipQS : ∀ {a b}, box.Contains a → box.Contains b → normSq (qS b - qS a) ≤ M * normSq (b - a))
    (lipP0 : ∀ {a b}, box.Contains a → box.Contains b →
      normSq (left0.value.eval b - left0.value.eval a) ≤ M * normSq (b - a))
    (lipQ0 : ∀ {a b}, box.Contains a → box.Contains b →
      normSq (right0.value.eval b - right0.value.eval a) ≤ M * normSq (b - a))
    (gapP : ∀ {a b}, box.Contains a → box.Contains b →
      normSq ((pS b - pS a) - (left0.value.eval b - left0.value.eval a)) ≤ eps * normSq (b - a))
    (gapQ : ∀ {a b}, box.Contains a → box.Contains b →
      normSq ((qS b - qS a) - (right0.value.eval b - right0.value.eval a)) ≤ eps * normSq (b - a))
    {a b c : Canonical} (ha : box.Contains a) (hb : box.Contains b) (hc : box.Contains c)
    {d : Nat} (hD : capBoxFaceRowDepth box f0 g0 left0.remainderBound right0.remainderBound target targetPos ≤ d)
    (hEpsPaid : 32 * M * eps * box.diagonalSq ^ 2 ≤ target / 2) :
    normSq (dyadicTriangleBoundaryWedge (fun z => ⟨pS z, qS z⟩) a b c d) ≤ target := by
  let coeff := max 0 (max (denseEvalNormBound f0 box) (denseEvalNormBound g0 box))
  let rem := max 0 (max left0.remainderBound right0.remainderBound)
  have hCoeffOk : ∀ z, box.Contains z → max (normSq (f0.eval z)) (normSq (g0.eval z)) ≤ coeff := fun z hz =>
    Basic.max_le
      (((normSq_eval_le_denseEvalNormBound f0 hz).trans (Basic.le_max_left _ _)).trans (Basic.le_max_right _ _))
      (((normSq_eval_le_denseEvalNormBound g0 hz).trans (Basic.le_max_right _ _)).trans (Basic.le_max_right _ _))
  have hRemOk : max left0.remainderBound right0.remainderBound ≤ rem :=
    Basic.max_le ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _))
      ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))
  have hTri : BoxTriangleDiameter box a b c box.diagonalSq :=
    ⟨⟨ha, box.normSq_sub_le_diagonalSq hb ha⟩,
      ⟨hb, box.normSq_sub_le_diagonalSq hc hb⟩,
      ⟨hc, box.normSq_sub_le_diagonalSq ha hc⟩⟩
  let factor : Rational := 16 * (2 * coeff * rem + rem ^ 2)
  have hCoeffNonneg : 0 ≤ coeff := Basic.le_max_left _ _
  have hRemNonneg : 0 ≤ rem := Basic.le_max_left _ _
  have hFactorNonneg : 0 ≤ factor :=
    Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16)
      (add_nonneg (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hCoeffNonneg) hRemNonneg)
        (Arithmetic.sq_nonneg_direct rem))
  let baseFace := (Selection.build box.diagonalSq box.diagonalSq_nonneg 0 1 (by decide)).stage
  let scaleFace : Rational := 2 * ((4 : Rational) ^ (2 * baseFace) * factor)
  have hFaceNonneg : 0 ≤ scaleFace :=
    Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 4) (2 * baseFace))
        hFactorNonneg)
  let selFace := Selection.build scaleFace hFaceNonneg 0 (target / 2) (Field.div_pos_direct targetPos (by decide))
  have hDFaceLe : baseFace + selFace.stage ≤ d := by
    unfold capBoxFaceRowDepth at hD
    exact (Data.Nat.Order.le_max_left _ _).trans hD
  let dExtra := d - baseFace
  have hdEq : baseFace + dExtra = d := by omega0
  have hSelLe : selFace.stage ≤ dExtra := by omega0
  have hApprox := dyadicTriangleBoundaryWedge_approx_normSq_le left0 right0 pS qS
    hCoeffOk hRemOk mNonneg epsNonneg box.diagonalSq_nonneg lipPS lipQS lipP0 lipQ0 gapP gapQ hTri dExtra
  dsimp only at hApprox
  rw [hdEq] at hApprox
  have hTerm1 : 2 * quarterRadius ((4 : Rational) ^ (2 * baseFace) * factor) dExtra ≤ target / 2 := by
    have hEq : 2 * quarterRadius ((4 : Rational) ^ (2 * baseFace) * factor) dExtra =
        quarterRadius scaleFace dExtra := by
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; dsimp only [scaleFace]; ring1
    rw [hEq]
    exact (quarterRadius_antitone hFaceNonneg hSelLe).trans
      (selFace.allowance_eq.symm.trans_le selFace.accurate.le)
  have hHalfSum : target / 2 + target / 2 = target := by
    have h2 := Rat.Fraction.Field.div_mul_cancel_of_ne target 2 (by decide : (2 : Rational) ≠ 0)
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
    calc
      (target / 2 + target / 2) * 2 = (target / 2) * 2 + (target / 2) * 2 := by ring1
      _ = target + target := by rw [h2]
      _ = target * 2 := by ring1
  exact hApprox.trans ((Arithmetic.add_le_add_direct hTerm1 hEpsPaid).trans_eq hHalfSum)

/-- Pure-algebra endpoint scaling helper outside heavy telescopes. -/
public theorem capRowEndPaid_le {M diagSq target gapVal : Rational}
    (hMPos : 0 < M) (hGapNonneg : 0 ≤ gapVal)
    (hGapLe : gapVal ≤ (target / 2) / (12 * M ^ 2 * max 1 diagSq)) :
    12 * M ^ 2 * diagSq * gapVal ≤ target / 2 := by
  let D := max 1 diagSq
  have hDPos : (0 : Rational) < D := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hDenPos : 0 < 12 * M ^ 2 * D :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 12) (Arithmetic.pow_pos_direct hMPos 2)) hDPos
  have hScale1 : 12 * M ^ 2 * diagSq ≤ 12 * M ^ 2 * D :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right _ _)
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 12) (Arithmetic.sq_nonneg_direct M))
  have hScale2 : 12 * M ^ 2 * diagSq * gapVal ≤ (12 * M ^ 2 * D) * ((target / 2) / (12 * M ^ 2 * D)) :=
    Arithmetic.mul_le_mul_direct hScale1 hGapLe hGapNonneg hDenPos.le
  exact hScale2.trans_eq (by
    have hCancel := Rat.Fraction.Field.div_mul_cancel_of_ne (target / 2) (12 * M ^ 2 * D) hDenPos.ne'
    calc
      (12 * M ^ 2 * D) * ((target / 2) / (12 * M ^ 2 * D))
        = ((target / 2) / (12 * M ^ 2 * D)) * (12 * M ^ 2 * D) := by ring1
      _ = target / 2 := hCancel)

/-- Pure-algebra two-segment grid homotopy bound from `capBoxFaceRowDepth`. -/
public theorem capBoxRow_two_segments_le {box : Box} {f0 g0 : CoefficientPolynomial}
    (pS qS : Canonical → Canonical)
    (left0 : DensePrimitive f0 box) (right0 : DensePrimitive g0 box)
    {M eps target : Rational} (mNonneg : 0 ≤ M) (epsNonneg : 0 ≤ eps) (targetPos : 0 < target)
    (lipPS : ∀ {a b}, box.Contains a → box.Contains b → normSq (pS b - pS a) ≤ M * normSq (b - a))
    (lipQS : ∀ {a b}, box.Contains a → box.Contains b → normSq (qS b - qS a) ≤ M * normSq (b - a))
    (lipP0 : ∀ {a b}, box.Contains a → box.Contains b →
      normSq (left0.value.eval b - left0.value.eval a) ≤ M * normSq (b - a))
    (lipQ0 : ∀ {a b}, box.Contains a → box.Contains b →
      normSq (right0.value.eval b - right0.value.eval a) ≤ M * normSq (b - a))
    (gapP : ∀ {a b}, box.Contains a → box.Contains b →
      normSq ((pS b - pS a) - (left0.value.eval b - left0.value.eval a)) ≤ eps * normSq (b - a))
    (gapQ : ∀ {a b}, box.Contains a → box.Contains b →
      normSq ((qS b - qS a) - (right0.value.eval b - right0.value.eval a)) ≤ eps * normSq (b - a))
    {inner first last : Canonical}
    (innerIn : box.Contains inner) (firstIn : box.Contains first) (lastIn : box.Contains last)
    {d : Nat} (hD : capBoxFaceRowDepth box f0 g0 left0.remainderBound right0.remainderBound target targetPos ≤ d)
    (hEpsPaid : 384 * M * eps * (16 * box.diagonalSq) ^ 2 ≤ target / 4)
    (hEndPaid : 12 * M ^ 2 * box.diagonalSq * normSq (first - last) ≤ target / 2) :
    let pair (z : Canonical) : PrimitivePoint := ⟨pS z, qS z⟩
    normSq (dyadicEdgeWedge (fun z => (pair z).sub (pair inner)) inner first d +
      dyadicEdgeWedge (fun z => (pair z).sub (pair last)) last inner d) ≤ target := by
  intro pair
  let coeff := max 0 (max (denseEvalNormBound f0 box) (denseEvalNormBound g0 box))
  let rem := max 0 (max left0.remainderBound right0.remainderBound)
  have hCoeffOk : ∀ z, box.Contains z → max (normSq (f0.eval z)) (normSq (g0.eval z)) ≤ coeff := fun z hz =>
    Basic.max_le
      (((normSq_eval_le_denseEvalNormBound f0 hz).trans (Basic.le_max_left _ _)).trans (Basic.le_max_right _ _))
      (((normSq_eval_le_denseEvalNormBound g0 hz).trans (Basic.le_max_right _ _)).trans (Basic.le_max_right _ _))
  have hRemOk : max left0.remainderBound right0.remainderBound ≤ rem :=
    Basic.max_le ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _))
      ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))
  let factor : Rational := 16 * (2 * coeff * rem + rem ^ 2)
  have hCoeffNonneg : 0 ≤ coeff := Basic.le_max_left _ _
  have hRemNonneg : 0 ≤ rem := Basic.le_max_left _ _
  have hFactorNonneg : 0 ≤ factor :=
    Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16)
      (add_nonneg (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hCoeffNonneg) hRemNonneg)
        (Arithmetic.sq_nonneg_direct rem))
  have h16Nonneg : 0 ≤ (16 : Rational) * box.diagonalSq :=
    Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16) box.diagonalSq_nonneg
  let selBase := Selection.build ((16 : Rational) * box.diagonalSq) h16Nonneg 0 1 (by decide)
  let scaleRow : Rational := 24 * factor * (16 * box.diagonalSq) ^ 3
  have hRowNonneg : 0 ≤ scaleRow :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 24) hFactorNonneg)
      (Arithmetic.pow_nonneg_direct h16Nonneg 3)
  let selRow := Selection.build scaleRow hRowNonneg 0 (target / 4) (Field.div_pos_direct targetPos (by decide))
  have hBaseLe : selBase.stage ≤ d := by
    unfold capBoxFaceRowDepth at hD
    exact ((Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)).trans hD
  have hRowLe : selRow.stage ≤ d := by
    unfold capBoxFaceRowDepth at hD
    exact ((Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _)).trans hD
  have hCellUnit : 16 * box.diagonalSq * (1 / 4 : Rational) ^ d ≤ 1 := by
    rw [← quarterRadius_eq_mul_pow]
    exact (quarterRadius_antitone h16Nonneg hBaseLe).trans (selBase.allowance_eq.symm.trans_le selBase.accurate.le)
  have hDepthPaid : 24 * factor * (16 * box.diagonalSq) ^ 3 * (1 / 4 : Rational) ^ d ≤ target / 4 := by
    rw [← quarterRadius_eq_mul_pow]
    exact (quarterRadius_antitone hRowNonneg hRowLe).trans (selRow.allowance_eq.symm.trans_le selRow.accurate.le)
  let u (k : Fin (2 ^ d + 1)) := dyadicPoint inner first d k
  let t (k : Fin (2 ^ d + 1)) := dyadicPoint inner last d k
  have uIn (k : Fin (2 ^ d + 1)) : box.Contains (u k) := dyadicPoint_in_box innerIn firstIn d k
  have tIn (k : Fin (2 ^ d + 1)) : box.Contains (t k) := dyadicPoint_in_box innerIn lastIn d k
  let stepSq := quarterRadius box.diagonalSq d
  have hStepNonneg : 0 ≤ stepSq := quarterRadius_nonneg box.diagonalSq_nonneg d
  have uStep (r : Fin (2 ^ d)) : normSq (u r.succ - u r.castSucc) ≤ stepSq := by
    dsimp only [stepSq]
    rw [dyadicPoint_step_normSq inner first d r, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (box.normSq_sub_le_diagonalSq firstIn innerIn) (Arithmetic.pow_nonneg_direct (by decide) d)
  have tStep (r : Fin (2 ^ d)) : normSq (t r.succ - t r.castSucc) ≤ stepSq := by
    dsimp only [stepSq]
    rw [dyadicPoint_step_normSq inner last d r, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (box.normSq_sub_le_diagonalSq lastIn innerIn) (Arithmetic.pow_nonneg_direct (by decide) d)
  have hCellEq : 8 * (stepSq + quarterRadius box.diagonalSq d) = 16 * box.diagonalSq * (1 / 4 : Rational) ^ d := by
    dsimp only [stepSq]; rw [quarterRadius_eq_mul_pow]; ring1
  have hGrid := gridHomotopy_normSq_le left0 right0 pS qS hCoeffOk hRemOk mNonneg epsNonneg hStepNonneg
    lipPS lipQS lipP0 lipQ0 gapP gapQ u t uIn tIn uStep tStep d (hCellEq.trans_le hCellUnit)
  have hRewrite :
      dyadicEdgeWedge (fun z => (pair z).sub (pair inner)) inner first d +
        dyadicEdgeWedge (fun z => (pair z).sub (pair last)) last inner d =
      Algebra.FiniteSum.Fin.sumFin (fun r : Fin (2 ^ d) =>
        Topology.Polygon.Stokes.edgeArea ((pair (u r.castSucc)).sub (pair (u 0)))
          ((pair (u r.succ)).sub (pair (u 0)))) -
      Algebra.FiniteSum.Fin.sumFin (fun r : Fin (2 ^ d) =>
        Topology.Polygon.Stokes.edgeArea ((pair (t r.castSucc)).sub (pair (u 0)))
          ((pair (t r.succ)).sub (pair (u 0)))) := by
    dsimp only [u, t]
    rw [dyadicPoint_zero inner first d, dyadicEdgeWedge_sub_start_eq_sub_finish pair last inner d,
      dyadicEdgeWedge_reverse (fun z => (pair z).sub (pair inner)) inner last d,
      dyadicEdgeWedge_eq_polyline, dyadicEdgeWedge_eq_polyline]
    ring1
  rw [hRewrite]
  refine hGrid.trans ?_
  have hStartZero : normSq (t 0 - u 0) = 0 := by
    dsimp only [t, u]; rw [dyadicPoint_zero, dyadicPoint_zero]
    have hSub : inner - inner = 0 := by ring1
    rw [hSub, normSq_zero]
  have hEndEq : normSq (t (Fin.last (2 ^ d)) - u (Fin.last (2 ^ d))) = normSq (first - last) := by
    dsimp only [t, u]; rw [dyadicPoint_last, dyadicPoint_last]; exact normSq_sub_symm last first
  rw [hStartZero, hEndEq, hCellEq]
  let D16 := 16 * box.diagonalSq
  have hCancel4 :
      ((2 ^ d : Nat) : Rational) ^ 2 * ((2 ^ d : Nat) : Rational) ^ 2 * ((1 / 4 : Rational) ^ d) ^ 2 = 1 := by
    have h1 := pow_two_sq_mul_quarter_cap d
    calc
      ((2 ^ d : Nat) : Rational) ^ 2 * ((2 ^ d : Nat) : Rational) ^ 2 * ((1 / 4 : Rational) ^ d) ^ 2
        = (((2 ^ d : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ d) *
            (((2 ^ d : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ d) := by ring1
      _ = 1 * 1 := by rw [h1]
      _ = 1 := by ring1
  have hSimp :
      3 * (((2 ^ d : Nat) : Rational) ^ 2 * (((2 ^ d : Nat) : Rational) ^ 2 *
        (4 * (2 * (factor * (D16 * (1 / 4 : Rational) ^ d) ^ 3) +
          32 * M * eps * (D16 * (1 / 4 : Rational) ^ d) ^ 2))) +
        4 * M ^ 2 * box.diagonalSq * normSq (first - last) +
        4 * M ^ 2 * box.diagonalSq * 0) =
      24 * factor * D16 ^ 3 * (1 / 4 : Rational) ^ d +
        384 * M * eps * D16 ^ 2 +
        12 * M ^ 2 * box.diagonalSq * normSq (first - last) := by
    calc
      3 * (((2 ^ d : Nat) : Rational) ^ 2 * (((2 ^ d : Nat) : Rational) ^ 2 *
          (4 * (2 * (factor * (D16 * (1 / 4 : Rational) ^ d) ^ 3) +
            32 * M * eps * (D16 * (1 / 4 : Rational) ^ d) ^ 2))) +
          4 * M ^ 2 * box.diagonalSq * normSq (first - last) +
          4 * M ^ 2 * box.diagonalSq * 0)
        = (((2 ^ d : Nat) : Rational) ^ 2 * ((2 ^ d : Nat) : Rational) ^ 2 * ((1 / 4 : Rational) ^ d) ^ 2) *
            (24 * factor * D16 ^ 3 * (1 / 4 : Rational) ^ d + 384 * M * eps * D16 ^ 2) +
          12 * M ^ 2 * box.diagonalSq * normSq (first - last) := by ring1
      _ = 1 * (24 * factor * D16 ^ 3 * (1 / 4 : Rational) ^ d + 384 * M * eps * D16 ^ 2) +
          12 * M ^ 2 * box.diagonalSq * normSq (first - last) := by rw [hCancel4]
      _ = 24 * factor * D16 ^ 3 * (1 / 4 : Rational) ^ d +
          384 * M * eps * D16 ^ 2 +
          12 * M ^ 2 * box.diagonalSq * normSq (first - last) := by ring1
  rw [hSimp]
  have hQuarter : target / 4 + target / 4 + target / 2 = target := by
    have h4 := Rat.Fraction.Field.div_mul_cancel_of_ne target 4 (by decide : (4 : Rational) ≠ 0)
    have h2 := Rat.Fraction.Field.div_mul_cancel_of_ne target 2 (by decide : (2 : Rational) ≠ 0)
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
    calc
      (target / 4 + target / 4 + target / 2) * 4
        = (target / 4) * 4 + (target / 4) * 4 + ((target / 2) * 2) * 2 := by ring1
      _ = target + target + target * 2 := by rw [h4, h2]
      _ = target * 4 := by ring1
  exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hDepthPaid hEpsPaid) hEndPaid).trans_eq hQuarter

/-- Chord-level depth-comparison bound for fixed-slope polynomial primitives on any segment in `support.cap.box`. -/
public theorem fixedSlope_depth_segment_gap_chord {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {branch : Fin curve.polynomial.natDegree} {cap : Cap neighborhoods branch}
    (support : cap.FixedSlopeSupport higher)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {earlier later : Nat} (ordered : earlier ≤ later)
    {first last : Canonical} (firstIn : support.cap.box.Contains first) (lastIn : support.cap.box.Contains last) :
    let dScale := max 1 (rows.polynomialDensityError support.anchor support.cap.box 0 0 0)
    let p (d : Nat) := DensePrimitive.ofPolynomial
      (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * d) d) support.cap.box
    normSq (((p later).value.eval last - (p later).value.eval first) -
      ((p earlier).value.eval last - (p earlier).value.eval first)) ≤
      8 * quarterRadius dScale earlier * normSq (last - first) := by
  intro dScale p
  have dScaleNonneg : 0 ≤ dScale := (show (0 : Rational) ≤ 1 by decide).trans (Basic.le_max_left _ _)
  let interval : Purelib.Data.Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  let dir := last - first
  have lineIn (t : Rational) (ht : interval.Contains t) :
      support.cap.box.Contains (Affine.line first dir t) :=
    Box.contains_line firstIn lastIn ht
  have hDiff (t : Rational) (ht : interval.Contains t) :
      normSq ((rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive
          (2 * later) later).eval (Affine.line first dir t) -
        (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive
          (2 * earlier) earlier).eval (Affine.line first dir t)) ≤
      4 * quarterRadius dScale earlier := by
    let z := Affine.line first dir t
    have zIn : support.cap.box.Contains z := lineIn t ht
    let coord := (support.cap.point z zIn).coordinate
    let st := max later support.anchor.stage
    let actual := (sheets : Canonical) *
      ((curve.clearedPolynomial coefficients rows (coord.paidReading st)).eval z /
        (GCD.derivative curve.polynomial).eval (coord.paidReading st))
    have paid : quarterRadius 1 st ≤ support.anchor.targetBudget :=
      (quarterRadius_antitone (by decide) (Data.Nat.Order.le_max_right _ _)).trans support.anchor.paid
    have cmp (d : Nat) (leSt : d ≤ st) :
        normSq ((rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * d) d).eval z -
          actual) ≤ quarterRadius dScale d := by
      have bnd := (support.density_error_le rows zIn coord (2 * d) d st paid).trans
        (rows.polynomialDensityError_le_quarter support.anchor support.cap.box leSt)
      exact bnd.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right (1 : Rational) _)
        (quarterRadius_nonneg (by decide) d)).trans_eq (by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, Rat.Fraction.Field.one_mul]))
    have hL := (cmp later (Data.Nat.Order.le_max_left _ _)).trans (quarterRadius_antitone dScaleNonneg ordered)
    have hE := cmp earlier (ordered.trans (Data.Nat.Order.le_max_left _ _))
    exact (normSq_sub_le_via _ actual _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct hL ((normSq_sub_symm _ _).trans_le hE))
        (by decide)).trans_eq (by ring1))
  have seg := Primitive.Segment.Comparison.DensePrimitive.difference_increment_le
    (p later) (p earlier) (1 : Canonical) first dir Gaussian.Norm.Basic.normSq_one
    interval lineIn lineIn (4 * quarterRadius dScale earlier)
    (fun t ht => by rw [Gaussian.Basic.one_mul]; exact hDiff t ht)
    (first := 1) (last := 0) (by decide) (by decide)
  rw [Affine.line_one, Affine.line_zero, Gaussian.Basic.one_mul] at seg
  exact seg.trans_eq (by ring1)

/-- Lipschitz increment bound on a fixed-slope primitive at any model depth using `support.densityValueCeiling`. -/
public theorem fixedSlope_increment_le_ceiling {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {branch : Fin curve.polynomial.natDegree} {cap : Cap neighborhoods branch}
    (support : cap.FixedSlopeSupport higher)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (depth : Nat)
    {a b : Canonical} (ha : support.cap.box.Contains a) (hb : support.cap.box.Contains b) :
    let prim := DensePrimitive.ofPolynomial
      (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * depth) depth)
      support.cap.box
    normSq (prim.value.eval b - prim.value.eval a) ≤
      2 * support.densityValueCeiling rows * normSq (b - a) := by
  intro prim
  exact Derivative.Bounds.eval_sub_eval_le_of_derivative_bound prim.value ha hb
    (support.densityValueCeiling rows) fun z zIn =>
      (congrArg normSq (prim.derivative_eq z)).trans_le (support.density_value_le rows zIn _)

section CapSchedule

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  (frame : FixedSlopeFrame original)
  {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
  (firstRows : curve.RowPolynomials firstCoeffs)
  (lastRows : curve.RowPolynomials lastCoeffs)

/-- Branch-level slope ceiling covering both `firstRows` and `lastRows` uniformly across all model depths. -/
public def capPairSlope (branch : Fin curve.polynomial.natDegree) : Rational :=
  let support := (frame.get branch).support
  max 1 (max (2 * support.densityValueCeiling firstRows) (2 * support.densityValueCeiling lastRows))

/-- Branch-level density-error scale covering both `firstRows` and `lastRows`. -/
public def capPairErrorScale (branch : Fin curve.polynomial.natDegree) : Rational :=
  let support := (frame.get branch).support
  max 1 (max (firstRows.polynomialDensityError support.anchor support.cap.box 0 0 0)
    (lastRows.polynomialDensityError support.anchor support.cap.box 0 0 0))

/-- Positivity of `capPairSlope`. -/
public theorem capPairSlope_pos (branch : Fin curve.polynomial.natDegree) :
    0 < capPairSlope frame firstRows lastRows branch :=
  (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)

/-- Nonnegativity of `capPairSlope`. -/
public theorem capPairSlope_nonneg (branch : Fin curve.polynomial.natDegree) :
    0 ≤ capPairSlope frame firstRows lastRows branch :=
  (capPairSlope_pos frame firstRows lastRows branch).le

/-- Nonnegativity of `capPairErrorScale`. -/
public theorem capPairErrorScale_nonneg (branch : Fin curve.polynomial.natDegree) :
    0 ≤ capPairErrorScale frame firstRows lastRows branch :=
  (by decide : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)

/-- Common cap model reference depth across all branches. -/
public def capRefDepth (target : Rational) (targetPos : 0 < target) : Nat :=
  finMaxNatCap 0 fun branch : Fin curve.polynomial.natDegree =>
    capBoxRefDepth (frame.get branch).support.cap.box
      (capPairSlope frame firstRows lastRows branch)
      (capPairErrorScale frame firstRows lastRows branch) target
      (capPairSlope_nonneg frame firstRows lastRows branch)
      (capPairErrorScale_nonneg frame firstRows lastRows branch) targetPos

/-- Each branch's box reference depth is at most `capRefDepth`. -/
public theorem capBoxRefDepth_le_capRefDepth (target : Rational) (targetPos : 0 < target)
    (branch : Fin curve.polynomial.natDegree) :
    capBoxRefDepth (frame.get branch).support.cap.box
      (capPairSlope frame firstRows lastRows branch)
      (capPairErrorScale frame firstRows lastRows branch) target
      (capPairSlope_nonneg frame firstRows lastRows branch)
      (capPairErrorScale_nonneg frame firstRows lastRows branch) targetPos ≤
      capRefDepth frame firstRows lastRows target targetPos :=
  le_finMaxNatCap 0 (fun b : Fin curve.polynomial.natDegree =>
    capBoxRefDepth (frame.get b).support.cap.box
      (capPairSlope frame firstRows lastRows b)
      (capPairErrorScale frame firstRows lastRows b) target
      (capPairSlope_nonneg frame firstRows lastRows b)
      (capPairErrorScale_nonneg frame firstRows lastRows b) targetPos) branch

/-- Common dyadic depth paying all cap faces and cap row contacts across all branches. -/
public def capFaceAndRowDepth (target : Rational) (targetPos : 0 < target) : Nat :=
  let refD := capRefDepth frame firstRows lastRows target targetPos
  finMaxNatCap 0 fun branch : Fin curve.polynomial.natDegree =>
    let support := (frame.get branch).support
    let box := support.cap.box
    let densL0 := firstRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * refD) refD
    let densR0 := lastRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * refD) refD
    capBoxFaceRowDepth box densL0 densR0 (DensePrimitive.ofPolynomial densL0 box).remainderBound
      (DensePrimitive.ofPolynomial densR0 box).remainderBound target targetPos

/-- Each branch's box face/row depth is at most `capFaceAndRowDepth`. -/
public theorem capBoxFaceRowDepth_le_capFaceAndRowDepth (target : Rational) (targetPos : 0 < target)
    (branch : Fin curve.polynomial.natDegree) :
    let refD := capRefDepth frame firstRows lastRows target targetPos
    let support := (frame.get branch).support
    let box := support.cap.box
    let densL0 := firstRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * refD) refD
    let densR0 := lastRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * refD) refD
    capBoxFaceRowDepth box densL0 densR0 (DensePrimitive.ofPolynomial densL0 box).remainderBound
      (DensePrimitive.ofPolynomial densR0 box).remainderBound target targetPos ≤
      capFaceAndRowDepth frame firstRows lastRows target targetPos := by
  let refD := capRefDepth frame firstRows lastRows target targetPos
  exact le_finMaxNatCap 0 (fun b : Fin curve.polynomial.natDegree =>
    let s := (frame.get b).support
    let dL := firstRows.polynomialDensity s.anchor s.cap.neighborhoods.sheetsPositive (2 * refD) refD
    let dR := lastRows.polynomialDensity s.anchor s.cap.neighborhoods.sheetsPositive (2 * refD) refD
    capBoxFaceRowDepth s.cap.box dL dR (DensePrimitive.ofPolynomial dL s.cap.box).remainderBound
      (DensePrimitive.ofPolynomial dR s.cap.box).remainderBound target targetPos) branch

/-- Outer row endpoint-gap target for one branch so the vertical endpoint term is at most `target / 2`. -/
public def capRowGapTarget (target : Rational) (targetPos : 0 < target)
    (branch : Fin curve.polynomial.natDegree) : { value : Rational // 0 < value } :=
  let box := (frame.get branch).support.cap.box
  let M := capPairSlope frame firstRows lastRows branch
  let D := max 1 box.diagonalSq
  have hM : (0 : Rational) < M := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hD : (0 : Rational) < D := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let denom : Rational := 12 * M ^ 2 * D
  have hDenPos : 0 < denom :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 12) (Arithmetic.pow_pos_direct hM 2)) hD
  ⟨(target / 2) / denom, Field.div_pos_direct (Field.div_pos_direct targetPos (by decide)) hDenPos⟩

/-- Unfold `capRowGapTarget` directly into the `capBoxRow_two_segments_le` endpoint hypothesis. -/
public theorem capRowGapTarget_endPaid_le (target : Rational) (targetPos : 0 < target)
    (branch : Fin curve.polynomial.natDegree) {gapVal : Rational} (hNonneg : 0 ≤ gapVal)
    (hLe : gapVal ≤ (capRowGapTarget frame firstRows lastRows target targetPos branch).val) :
    12 * (capPairSlope frame firstRows lastRows branch) ^ 2 *
      (frame.get branch).support.cap.box.diagonalSq * gapVal ≤ target / 2 :=
  capRowEndPaid_le (capPairSlope_pos frame firstRows lastRows branch) hNonneg hLe

end CapSchedule

/-- Standalone helper: uniform Lipschitz and reference-depth gap bounds for any fixed-slope primitive pair. -/
public theorem capBranch_lip_and_gap {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (branch : Fin curve.polynomial.natDegree) {refD modelDepth : Nat} (hModel : refD ≤ modelDepth)
    (primL : DensePrimitive
      (firstRows.polynomialDensity (frame.get branch).support.anchor
        (frame.get branch).support.cap.neighborhoods.sheetsPositive (2 * modelDepth) modelDepth)
      (frame.get branch).support.cap.box)
    (primR : DensePrimitive
      (lastRows.polynomialDensity (frame.get branch).support.anchor
        (frame.get branch).support.cap.neighborhoods.sheetsPositive (2 * modelDepth) modelDepth)
      (frame.get branch).support.cap.box) :
    let support := (frame.get branch).support
    let box := support.cap.box
    let pL0 := DensePrimitive.ofPolynomial
      (firstRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * refD) refD) box
    let pR0 := DensePrimitive.ofPolynomial
      (lastRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * refD) refD) box
    let M := capPairSlope frame firstRows lastRows branch
    let eps := 8 * quarterRadius (capPairErrorScale frame firstRows lastRows branch) refD
    (∀ {a b}, box.Contains a → box.Contains b → normSq (primL.value.eval b - primL.value.eval a) ≤ M * normSq (b - a)) ∧
    (∀ {a b}, box.Contains a → box.Contains b → normSq (primR.value.eval b - primR.value.eval a) ≤ M * normSq (b - a)) ∧
    (∀ {a b}, box.Contains a → box.Contains b → normSq (pL0.value.eval b - pL0.value.eval a) ≤ M * normSq (b - a)) ∧
    (∀ {a b}, box.Contains a → box.Contains b → normSq (pR0.value.eval b - pR0.value.eval a) ≤ M * normSq (b - a)) ∧
    (∀ {a b}, box.Contains a → box.Contains b →
      normSq ((primL.value.eval b - primL.value.eval a) - (pL0.value.eval b - pL0.value.eval a)) ≤
        eps * normSq (b - a)) ∧
    (∀ {a b}, box.Contains a → box.Contains b →
      normSq ((primR.value.eval b - primR.value.eval a) - (pR0.value.eval b - pR0.value.eval a)) ≤
        eps * normSq (b - a)) := by
  intro support box pL0 pR0 M eps
  let pL (k : Nat) := DensePrimitive.ofPolynomial
    (firstRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * k) k) box
  let pR (k : Nat) := DensePrimitive.ofPolynomial
    (lastRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * k) k) box
  have hSameL {a b : Canonical} (ha : box.Contains a) (hb : box.Contains b) :
      primL.value.eval b - primL.value.eval a = (pL modelDepth).value.eval b - (pL modelDepth).value.eval a :=
    (densePrimitive_increment_eq_antiderivative primL ha hb).trans
      (densePrimitive_increment_eq_antiderivative (pL modelDepth) ha hb).symm
  have hSameR {a b : Canonical} (ha : box.Contains a) (hb : box.Contains b) :
      primR.value.eval b - primR.value.eval a = (pR modelDepth).value.eval b - (pR modelDepth).value.eval a :=
    (densePrimitive_increment_eq_antiderivative primR ha hb).trans
      (densePrimitive_increment_eq_antiderivative (pR modelDepth) ha hb).symm
  have hLipPL (k : Nat) {a b : Canonical} (ha : box.Contains a) (hb : box.Contains b) :
      normSq ((pL k).value.eval b - (pL k).value.eval a) ≤ M * normSq (b - a) :=
    (fixedSlope_increment_le_ceiling support firstRows k ha hb).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _)) (Gaussian.Norm.Basic.normSq_nonneg _))
  have hLipPR (k : Nat) {a b : Canonical} (ha : box.Contains a) (hb : box.Contains b) :
      normSq ((pR k).value.eval b - (pR k).value.eval a) ≤ M * normSq (b - a) :=
    (fixedSlope_increment_le_ceiling support lastRows k ha hb).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _)) (Gaussian.Norm.Basic.normSq_nonneg _))
  refine ⟨fun ha hb => (congrArg normSq (hSameL ha hb)).trans_le (hLipPL modelDepth ha hb),
    fun ha hb => (congrArg normSq (hSameR ha hb)).trans_le (hLipPR modelDepth ha hb),
    hLipPL refD, hLipPR refD, ?_, ?_⟩
  · intro a b ha hb
    rw [hSameL ha hb]
    have hScaleLe : max 1 (firstRows.polynomialDensityError support.anchor box 0 0 0) ≤
        capPairErrorScale frame firstRows lastRows branch :=
      Basic.max_le (Basic.le_max_left _ _) ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _))
    refine (fixedSlope_depth_segment_gap_chord support firstRows hModel ha hb).trans ?_
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (by rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
            exact Arithmetic.mul_le_mul_of_nonneg_right_direct hScaleLe
              (Arithmetic.pow_nonneg_direct (by decide) _))
        (by decide))
      (Gaussian.Norm.Basic.normSq_nonneg _)
  · intro a b ha hb
    rw [hSameR ha hb]
    have hScaleLe : max 1 (lastRows.polynomialDensityError support.anchor box 0 0 0) ≤
        capPairErrorScale frame firstRows lastRows branch :=
      Basic.max_le (Basic.le_max_left _ _) ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))
    refine (fixedSlope_depth_segment_gap_chord support lastRows hModel ha hb).trans ?_
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (by rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
            exact Arithmetic.mul_le_mul_of_nonneg_right_direct hScaleLe
              (Arithmetic.pow_nonneg_direct (by decide) _))
        (by decide))
      (Gaussian.Norm.Basic.normSq_nonneg _)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
