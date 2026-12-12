module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Host
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.BaseObservation
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitive.Chart
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitiveChart.Readback
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitive.Host
import Purelib.Curves.Superelliptic.Periods.HigherDegree.CrossChartWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanTargets
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Derivative
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimEdgeCoeff
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimRequirements
public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
import Purelib.Algebra.NatCast
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy.Increment
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.Readback
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.ClearSheetContinuation.Subdivision.Bounds
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Single-edge ordinary–infinity-disk cross-chart dyadic wedge defect bound -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (Comparison Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseEvalNormBound normSq_eval_le_denseEvalNormBound twice_normSq_eval_zero_le_denseEvalNormBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive (dyadicEdgeWedge)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision (Endpoint EndpointWord)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors Retains VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives LeafRefinements)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.ComponentPoint.NativeSteps.Chords (movementRate)
open BoundaryGrid.SourceComponentSampling (BranchPayments)
open BoundaryGrid.SourceVertexPayments
open BoundaryGrid.SourceVertexPayments.ClockWord
open Purelib.Curves.Superelliptic.Curve.RowPolynomials (BoundaryPrimitive)

/-- Squared difference of two points in `[0, 1]` is at most `1`. -/
private theorem rim_unit_diff_sq_le_one {a b : Rational} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (b - a) ^ 2 ≤ 1 := by
  have upper : b - a ≤ 1 := (Arithmetic.sub_le_sub_direct hb.2 ha.1).trans_eq (by ring1)
  have lower : -(1 : Rational) ≤ b - a := (by ring1 : -(1 : Rational) = 0 - 1).trans_le
    (Arithmetic.sub_le_sub_direct hb.1 ha.2)
  rcases Basic.le_total (0 : Rational) (b - a) with nonneg | neg
  · have sqEq : (b - a) ^ 2 = (b - a) * (b - a) := by ring1
    rw [sqEq]
    exact (Arithmetic.mul_le_mul_direct upper upper nonneg (by decide)).trans_eq (by ring1)
  · have flipNonneg : 0 ≤ -(b - a) := (by ring1 : (0 : Rational) = -0).trans_le (Arithmetic.neg_le_neg_direct neg)
    have flipUpper : -(b - a) ≤ 1 := (Arithmetic.neg_le_neg_direct lower).trans_eq (by ring1)
    have sqEq : (b - a) ^ 2 = (-(b - a)) * (-(b - a)) := by ring1
    rw [sqEq]
    exact (Arithmetic.mul_le_mul_direct flipUpper flipUpper flipNonneg (by decide)).trans_eq (by ring1)

/-- Pure-rational helper: `a * (b * c) = (a * b) * c`. -/
private theorem rim_mul_assoc (a b c : Rational) : a * (b * c) = (a * b) * c := by ring1

/-- Pure-rational helper: `x + 1 ≤ 2 * max 1 x`. -/
private theorem add_one_le_two_max_one (x : Rational) : x + 1 ≤ 2 * max 1 x := by
  have h1 : x ≤ max 1 x := Basic.le_max_right 1 x
  have h2 : (1 : Rational) ≤ max 1 x := Basic.le_max_left 1 x
  exact (Arithmetic.add_le_add_direct h1 h2).trans_eq (by ring1)

/-- Pure-rational helper: `1 * x = x`. -/
private theorem rim_one_mul (x : Rational) : 1 * x = x := by ring1

/-- Pure-rational helper: `((1 / 2 : Rational) ^ d) ^ 2 = (1 / 4 : Rational) ^ d`. -/
private theorem rim_half_pow_sq (d : Nat) : ((1 / 2 : Rational) ^ d) ^ 2 = (1 / 4 : Rational) ^ d := by
  induction d with
  | zero => decide
  | succ k ih =>
    have hQ : ((1 / 2 : Rational)) ^ 2 = 1 / 4 := by decide
    have hStep : ((1 / 2 : Rational) ^ (k + 1)) ^ 2 =
        ((1 / 2 : Rational) ^ k) ^ 2 * ((1 / 2 : Rational) ^ 2) := by
      rw [pow_succ]; ring1
    rw [hStep, hQ, ih, pow_succ]

/-- Choose positive `obsErr` satisfying `8 * obsErr^2 ≤ (1 / 4)^d`. -/
private def rimObsErrChoice (d : Nat) :
    { e : Rational // 0 < e ∧ 8 * e ^ 2 ≤ (1 / 4 : Rational) ^ d } :=
  let q : Rational := (1 / 4 : Rational) ^ d
  have hQPos : 0 < q := Arithmetic.pow_pos_direct (by decide) d
  let e : Rational := min 1 (q / 8)
  have hEPos : 0 < e := Basic.lt_min (by decide) (Field.div_pos_direct hQPos (by decide))
  have hELe1 : e ≤ 1 := Basic.min_le_left _ _
  have hELeQ : e ≤ q / 8 := Basic.min_le_right _ _
  have hSq : e ^ 2 ≤ q / 8 := by
    have hM := Arithmetic.mul_le_mul_direct hELe1 hELeQ hEPos.le (by decide)
    exact (by ring1 : e ^ 2 = e * e).trans_le (hM.trans_eq (by ring1))
  have hMul : 8 * e ^ 2 ≤ q := by
    have h8 := Arithmetic.mul_le_mul_of_nonneg_left_direct hSq (by decide : (0 : Rational) ≤ 8)
    refine h8.trans_eq ?_
    have hCancel := Rat.Fraction.Field.div_mul_cancel_of_ne q 8 (by decide : (8 : Rational) ≠ 0)
    calc
      8 * (q / 8) = (q / 8) * 8 := by ring1
      _ = q := hCancel
  ⟨e, hEPos, hMul⟩

/-- Choose positive `baseErr` satisfying `8 * tb * (8 * baseErr) ≤ resid`. -/
private def rimBaseErrChoice (tb resid : Rational) (residPos : 0 < resid) :
    { b : Rational // 0 < b ∧ 8 * tb * (8 * b) ≤ resid } :=
  let S : Rational := max 1 tb
  have hSPos : (0 : Rational) < S := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have h64Pos : (0 : Rational) < 64 := by decide +kernel
  have hDenPos : (0 : Rational) < 64 * S := Arithmetic.mul_pos_direct h64Pos hSPos
  let b : Rational := resid / (64 * S)
  have hBPos : 0 < b := Field.div_pos_direct residPos hDenPos
  have hBound : 8 * tb * (8 * b) ≤ resid := by
    have hTbLe : tb ≤ S := Basic.le_max_right 1 tb
    have h64BNonneg : 0 ≤ 64 * b := Arithmetic.mul_nonneg_direct h64Pos.le hBPos.le
    have hStep := Arithmetic.mul_le_mul_of_nonneg_right_direct hTbLe h64BNonneg
    have hEqL : 8 * tb * (8 * b) = tb * (64 * b) := by ring1
    have hCancel := Rat.Fraction.Field.div_mul_cancel_of_ne resid (64 * S) hDenPos.ne'
    have hEqR : S * (64 * b) = resid := by
      calc
        S * (64 * b) = b * (64 * S) := by ring1
        _ = resid := hCancel
    exact hEqL.trans_le (hStep.trans_eq hEqR)
  ⟨b, hBPos, hBound⟩

/-- Pure-rational linear-term payment for `RimRequirements` built at `allowance = 4 * lin`. -/
private theorem rim_lin_term_paid {sourceScale varBound tanBound lin : Rational}
    (linPos : 0 < lin) (diskFloor : Nat) :
    let allowPos : 0 < 4 * lin := Arithmetic.mul_pos_direct (by decide) linPos
    let req := rimRequirementsOfScalars sourceScale varBound tanBound (4 * lin) allowPos diskFloor
    4 * (0 + req.coefficientBound) * (sourceScale + 1) ≤ lin := by
  intro allowPos req
  let S := max 1 sourceScale
  have hSPos : (0 : Rational) < S := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hDenPos : (0 : Rational) < 4 * S := Arithmetic.mul_pos_direct (by decide) hSPos
  have hStep : 4 * (0 + req.coefficientBound) * (sourceScale + 1) ≤ 4 * req.coefficientBound * (2 * S) := by
    have hEq : 4 * (0 + req.coefficientBound) = 4 * req.coefficientBound := by ring1
    rw [hEq]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (add_one_le_two_max_one sourceScale)
      (Arithmetic.mul_nonneg_direct (by decide) req.coefficientBoundPos.le)
  refine hStep.trans_eq ?_
  have hCancel := Rat.Fraction.Field.div_mul_cancel_of_ne req.wordTarget (4 * S) hDenPos.ne'
  have h4 := Rat.Fraction.Field.div_mul_cancel_of_ne (4 * lin) 4 (by decide : (4 : Rational) ≠ 0)
  have h2 := Rat.Fraction.Field.div_mul_cancel_of_ne ((4 * lin) / 4) 2 (by decide : (2 : Rational) ≠ 0)
  have hW : req.wordTarget * 2 = lin := by
    change ((4 * lin) / 4 / 2) * 2 = lin
    rw [h2]
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
    rw [h4]; ring1
  calc
    4 * req.coefficientBound * (2 * S) = (req.wordTarget / (4 * S) * (4 * S)) * 2 := by
      change 4 * (req.wordTarget / (4 * S)) * (2 * S) = _; ring1
    _ = req.wordTarget * 2 := by rw [hCancel]
    _ = lin := hW

/-- Pure-rational zero-gap helper factored outside heavy telescopes. -/
private theorem rim_zero_gap (x y z : Canonical) : normSq ((y - x) - (y - x)) ≤ 0 * normSq z := by
  have hZ : (y - x) - (y - x) = 0 := by ring1
  rw [hZ, normSq_zero]
  exact (by ring1 : (0 : Rational) = 0 * normSq z).le

/-- Pure-rational zero-epsilon payment helper factored outside heavy telescopes. -/
private theorem rim_zero_eps_paid (m c target : Rational) (targetPos : 0 < target) :
    384 * m * 0 * c ^ 2 ≤ target / 18 :=
  (by ring1 : 384 * m * 0 * c ^ 2 = 0).trans_le
    (Field.div_pos_direct targetPos (by decide +kernel : (0 : Rational) < 18)).le

/-- Combine comparison bound `< endT / 4` with Cauchy bound `≤ endT / 4` into `≤ endT`. -/
private theorem rim_end_gap_combine {u r rObs : Canonical} {endT : Rational}
    (hComp : normSq (u - r) < endT / 4) (hCauchy : normSq (r - rObs) ≤ endT / 4) :
    normSq (rObs - u) ≤ endT := by
  rw [normSq_sub_symm]
  have hVia := (normSq_sub_le_via u r rObs).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hComp.le hCauchy) (by decide))
  refine hVia.trans_eq ?_
  have h4 := Rat.Fraction.Field.div_mul_cancel_of_ne endT 4 (by decide : (4 : Rational) ≠ 0)
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
  calc
    2 * (endT / 4 + endT / 4) * 4 = (endT / 4) * 4 * 4 := by ring1
    _ = endT * 4 := by rw [h4]

/-- Pure-rational transport of `DensePrimitive` across a box equality. -/
private def rimCastDenseBox {p : CoefficientPolynomial} {b1 b2 : Box}
    (h : b1 = b2) (prim : DensePrimitive p b1) :
    { q : DensePrimitive p b2 // q.value = prim.value ∧ q.remainderBound = prim.remainderBound } := by
  cases h; exact ⟨prim, rfl, rfl⟩

/-- Nonnegativity of the quartic pullback constant in `signed_pullback_increment_le_of_bound`. -/
private theorem rim_quartic_nonneg {sr tr tb chq ss ts : Rational}
    (hsr : 0 ≤ sr) (htr : 0 ≤ tr) (htb : 0 ≤ tb) (hchq : 0 ≤ chq) :
    0 ≤ 4 * sr * ss ^ 2 + 8 * tr * ts ^ 2 + 8 * tb * chq :=
  add_nonneg
    (add_nonneg
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) hsr) (Arithmetic.sq_nonneg_direct ss))
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) htr) (Arithmetic.sq_nonneg_direct ts)))
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) htb) hchq)

/-- Pure-rational `2 * ((a + b) * c) ≤ (2 * max 1 ...)`: direct `a * s + e ≤ (sMax + 1) * q`. -/
private theorem rim_source_step_le {rate maxRate sq q errSq : Rational}
    (hRate : rate ≤ maxRate) (hRateNonneg : 0 ≤ rate) (hSqNonneg : 0 ≤ sq) (hSqLe : sq ≤ q)
    (hErr : errSq ≤ q) :
    rate * sq + errSq ≤ (maxRate + 1) * q := by
  have h1 : rate * sq ≤ maxRate * q :=
    Arithmetic.mul_le_mul_direct hRate hSqLe hSqNonneg (hRateNonneg.trans hRate)
  exact (Arithmetic.add_le_add_direct h1 hErr).trans_eq (by ring1)

/-- Pure-rational `a * x^2 ≤ a * y^2` for `0 ≤ a`, `0 ≤ x ≤ y`. -/
private theorem rim_mul_sq_mono {a x y : Rational} (ha : 0 ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    a * x ^ 2 ≤ a * y ^ 2 :=
  Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.pow_le_pow_direct hx hxy 2) ha

/-- Pure-rational `c * (s * q)^2 = (c * s^2) * q^2`. -/
private theorem rim_chord_quartic_eq (c s q : Rational) : c * (s * q) ^ 2 = (c * s ^ 2) * q ^ 2 := by ring1

/-- Pure-rational helper: `((2^d : Nat) : Rational) * (1 / 2)^d = 1`. -/
private theorem pow_two_mul_half_pow (d : Nat) :
    ((2 ^ d : Nat) : Rational) * (1 / 2 : Rational) ^ d = 1 := by
  induction d with
  | zero => decide
  | succ m ih =>
    have hNat : ((2 ^ (m + 1) : Nat) : Rational) = ((2 ^ m : Nat) : Rational) * 2 := by
      rw [Nat.pow_succ]; exact Algebra.NatCast.mul (2 ^ m) 2
    have hHalf : (2 : Rational) * (1 / 2 : Rational) = 1 := by decide
    rw [hNat, pow_succ]
    calc
      ((2 ^ m : Nat) : Rational) * 2 * ((1 / 2 : Rational) ^ m * (1 / 2 : Rational)) =
          (((2 ^ m : Nat) : Rational) * (1 / 2 : Rational) ^ m) * (2 * (1 / 2 : Rational)) := by ring1
      _ = 1 * 1 := by rw [ih, hHalf]
      _ = 1 := by ring1

/-- Pure-rational Nat helper: `((2^d - k : Nat) : Rational) * (1 / 2)^d = 1 - k * (1 / 2)^d` for `k ≤ 2^d`. -/
private theorem rev_dyadic_param_eq (d : Nat) (k : Fin (2 ^ d + 1)) :
    ((2 ^ d - k.val : Nat) : Rational) * (1 / 2 : Rational) ^ d =
      1 - (k.val : Rational) * (1 / 2 : Rational) ^ d := by
  have hLe : k.val ≤ 2 ^ d := Nat.le_of_lt_succ k.isLt
  have hAdd : (2 ^ d - k.val) + k.val = 2 ^ d := Nat.sub_add_cancel hLe
  have hCastAdd : ((2 ^ d - k.val : Nat) : Rational) + (k.val : Rational) = ((2 ^ d : Nat) : Rational) :=
    (Algebra.NatCast.add (2 ^ d - k.val) k.val).symm.trans (congrArg (fun n : Nat => (n : Rational)) hAdd)
  have hSub : ((2 ^ d - k.val : Nat) : Rational) = ((2 ^ d : Nat) : Rational) - (k.val : Rational) := by
    calc
      ((2 ^ d - k.val : Nat) : Rational) =
          (((2 ^ d - k.val : Nat) : Rational) + (k.val : Rational)) - (k.val : Rational) := by ring1
      _ = ((2 ^ d : Nat) : Rational) - (k.val : Rational) := by rw [hCastAdd]
  rw [hSub]
  calc
    (((2 ^ d : Nat) : Rational) - (k.val : Rational)) * (1 / 2 : Rational) ^ d =
        ((2 ^ d : Nat) : Rational) * (1 / 2 : Rational) ^ d - (k.val : Rational) * (1 / 2 : Rational) ^ d := by ring1
    _ = 1 - (k.val : Rational) * (1 / 2 : Rational) ^ d := by rw [pow_two_mul_half_pow d]

/-- Pure-rational helper: `a = b * c` and `c ≤ d` and `0 ≤ b` imply `a ≤ b * d`. -/
private theorem rim_eq_mul_le {a b c d : Rational} (hEq : a = b * c) (hLe : c ≤ d) (hb : 0 ≤ b) :
    a ≤ b * d :=
  hEq.trans_le (Arithmetic.mul_le_mul_of_nonneg_left_direct hLe hb)

/-- Pure-rational helper: `x ≤ c`, `0 ≤ s`, `4 * (0 + c) * s ≤ l` imply `4 * (0 + x) * s ≤ l`. -/
private theorem rim_coeff_scale_le {x c s l : Rational} (hx : x ≤ c) (hs : 0 ≤ s)
    (hLin : 4 * (0 + c) * s ≤ l) :
    4 * (0 + x) * s ≤ l :=
  (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl 0) hx) (by decide : (0 : Rational) ≤ 4))
    hs).trans hLin

/-- Pure-rational helper: `1 - k * (1/2)^d` is in `[0, 1]` and matches `dyadicPoint oEnd oStart d k`. -/
private theorem affineLine_rev_param_eq_dyadicPoint (a b : Canonical) (d : Nat) (k : Fin (2 ^ d + 1)) :
    Geometry.Rational.Affine.line a (b - a) (1 - (k.val : Rational) * (1 / 2 : Rational) ^ d) =
      dyadicPoint b a d k := by
  let u := EndpointWord.build d .first .last
  have hU := endpointWord_get_parameter u k
  have hParam : 1 - (u.get (Fin.cast (endpointWord_length_eq u).symm k)).parameter =
      1 - (k.val : Rational) * (1 / 2 : Rational) ^ d := by
    rw [hU]
    change 1 - (0 + (k.val : Rational) * (1 / 2 : Rational) ^ d * (1 - 0)) = _; ring1
  exact (congrArg (Geometry.Rational.Affine.line a (b - a)) hParam.symm).trans
    (affineLine_rev_unit_endpointWord_eq_dyadicPoint a b u k)

/-- Pure 0-binder polynomial-equality transport for `dyadicEdgeWedge`. -/
private theorem rim_rw_pairR {pL pR1 pR2 : CoefficientPolynomial} (h : pR1 = pR2)
    (pairO : Canonical → PrimitivePoint) (tStart tEnd oStart oEnd : Canonical) (d : Nat) {target : Rational} :
    normSq (dyadicEdgeWedge
        (fun z => (⟨pL.eval z, pR1.eval z⟩ : PrimitivePoint).sub ⟨pL.eval tStart, pR1.eval tStart⟩)
        tStart tEnd d +
      dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target →
    normSq (dyadicEdgeWedge
        (fun z => (⟨pL.eval z, pR2.eval z⟩ : PrimitivePoint).sub ⟨pL.eval tStart, pR2.eval tStart⟩)
        tStart tEnd d +
      dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target := by
  cases h; exact id

/-- Pure-rational Nat helper for reversed step index: `2^d - r = (2^d - 1 - r) + 1` when `r < 2^d`. -/
private theorem rev_step_right_eq {d r : Nat} (hr : r < 2 ^ d) : 2 ^ d - r = (2 ^ d - 1 - r) + 1 := by
  have h1 : 1 ≤ 2 ^ d - r := Nat.le_sub_of_add_le' (Nat.succ_le_of_lt hr)
  have h2 : 2 ^ d - 1 - r = (2 ^ d - r) - 1 := by
    rw [Nat.sub_sub, Nat.add_comm 1 r, ← Nat.sub_sub]
  rw [h2]
  exact (Nat.sub_add_cancel h1).symm

/-- Pure-rational Nat helper for reversed step index: `2^d - (r + 1) = 2^d - 1 - r`. -/
private theorem rev_step_left_eq (d r : Nat) : 2 ^ d - (r + 1) = 2 ^ d - 1 - r := by
  rw [Nat.sub_sub, Nat.add_comm 1 r, ← Nat.sub_sub]

/-- Pure-rational Nat helper: `2^d - 1 - r < 2^d` when `r < 2^d`. -/
private theorem rev_step_lt {d r : Nat} (hr : r < 2 ^ d) : 2 ^ d - 1 - r < 2 ^ d := by
  have hPos : 0 < 2 ^ d := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  exact Nat.lt_of_le_of_lt (Nat.sub_le (2 ^ d - 1) r) (Nat.sub_lt hPos (Nat.succ_pos 0))

/-- Pure 0-binder transport for the three step inequalities (`hChord`, `hTgtMove`, `hLinAtL`, `hLinAtR`),
avoiding expensive `rw` inside the `BoundaryGrid` telescope. -/
private theorem rim_step_rewrite {a b qS qE xS xE qS' qE' : Canonical}
    (hxS : xS = b) (hxE : xE = a) (hqS : qS = qS') (hqE : qE = qE')
    {p : Nat} {chFactor baseErr tScale stepSq sScale linVal : Rational}
    {qPolyL qPolyR xPolyL xPolyR : CoefficientPolynomial}
    (hChord : normSq (xS - xE - (-(p : Canonical) * (qS ^ (p + 1))⁻¹) * (qE - qS)) ≤
      chFactor * normSq (qE - qS) ^ 2 + 8 * baseErr)
    (hSpan : normSq (xS - xE) = tScale * stepSq)
    (hLinL : 4 * (0 + normSq (qPolyL.eval qS - xPolyL.eval xE *
      (-(p : Canonical) * (qS ^ (p + 1))⁻¹))) * sScale ≤ linVal)
    (hLinR : 4 * (0 + normSq (qPolyR.eval qS - xPolyR.eval xE *
      (-(p : Canonical) * (qS ^ (p + 1))⁻¹))) * sScale ≤ linVal) :
    let tan := -(p : Canonical) * (qS' ^ (p + 1))⁻¹
    normSq (b - a - tan * (qE' - qS')) ≤ chFactor * normSq (qE' - qS') ^ 2 + 8 * baseErr ∧
    normSq (b - a) = tScale * stepSq ∧
    4 * (0 + normSq (qPolyL.eval qS' - xPolyL.eval a * tan)) * sScale ≤ linVal ∧
    4 * (0 + normSq (qPolyR.eval qS' - xPolyR.eval a * tan)) * sScale ≤ linVal := by
  cases hxS; cases hxE; cases hqS; cases hqE
  exact ⟨hChord, hSpan, hLinL, hLinR⟩

/-- Pure 0-binder endpoint gap helper combining sample equality, program equality, `Equivalent.compare`,
and Cauchy `later_close`. -/
private theorem rim_endpoint_gap_paid {t u : Canonical} {progLeft progRight : GeometricApproximation}
    {diskObsStage internalStage : Nat} {endT : Rational}
    (comp : Comparison progLeft.toApproximation progRight.toApproximation 0 diskObsStage (endT / 4))
    (hLeftGe : comp.leftIndex ≤ internalStage)
    (hT : t = progRight.sample diskObsStage) (hU : u = progLeft.sample internalStage)
    (hObs : quarterRadius progRight.errorScale diskObsStage ≤ endT / 4) :
    normSq (t - u) ≤ endT := by
  cases hT; cases hU
  exact rim_end_gap_combine (comp.close hLeftGe (Nat.le_refl _))
    ((progRight.later_close comp.right_ge).trans hObs)

/-- Pure 0-binder ordinary dyadic step quadrance bound for one `BoundaryPrimitive` pair. -/
private theorem rim_ord_dyadic_step_le {boxO : Box} {oStart oEnd : Canonical}
    (hOStart : boxO.Contains oStart) (hOEnd : boxO.Contains oEnd)
    {pL pR : CoefficientPolynomial}
    (primL : DensePrimitive pL boxO) (primR : DensePrimitive pR boxO)
    {cL cR stepScale : Rational}
    (hIncL : ∀ {x y}, boxO.Contains x → boxO.Contains y →
      normSq (primL.value.eval y - primL.value.eval x) ≤ cL * normSq (y - x))
    (hIncR : ∀ {x y}, boxO.Contains x → boxO.Contains y →
      normSq (primR.value.eval y - primR.value.eval x) ≤ cR * normSq (y - x))
    (hcL : 0 ≤ cL) (hcR : 0 ≤ cR)
    (hStepL : cL * boxO.diagonalSq ≤ stepScale) (hStepR : cR * boxO.diagonalSq ≤ stepScale)
    (d : Nat) (r : Fin (2 ^ d)) :
    let a := dyadicPoint oEnd oStart d r.castSucc
    let b := dyadicPoint oEnd oStart d r.succ
    normSq (primL.value.eval b - primL.value.eval a) ≤ stepScale * (1 / 4 : Rational) ^ d ∧
    normSq (primR.value.eval b - primR.value.eval a) ≤ stepScale * (1 / 4 : Rational) ^ d := by
  intro a b
  have haIn : boxO.Contains a := dyadicPoint_in_box hOEnd hOStart d r.castSucc
  have hbIn : boxO.Contains b := dyadicPoint_in_box hOEnd hOStart d r.succ
  have hDist : normSq (b - a) ≤ boxO.diagonalSq * (1 / 4 : Rational) ^ d := by
    dsimp only [a, b]
    rw [dyadicPoint_step_normSq oEnd oStart d r, quarterRadius_eq_mul_pow]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (boxO.normSq_sub_le_diagonalSq hOStart hOEnd) (Arithmetic.pow_nonneg_direct (by decide) d)
  refine ⟨?_, ?_⟩
  · exact (((hIncL haIn hbIn).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hDist hcL)).trans_eq
      (rim_mul_assoc _ _ _)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct hStepL
        (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) d))
  · exact (((hIncR haIn hbIn).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hDist hcR)).trans_eq
      (rim_mul_assoc _ _ _)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct hStepR
        (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) d))

/-- Pure 0-binder transport of `rim_lin_term_paid` across a `RimRequirements` equality. -/
private theorem rim_coeff_bound_paid {x sourceScale varBound tanBound lin : Rational}
    (linPos : 0 < lin) {diskFloor : Nat} {req : RimRequirements}
    (hReq : req = rimRequirementsOfScalars sourceScale varBound tanBound (4 * lin)
      (Arithmetic.mul_pos_direct (by decide) linPos) diskFloor)
    (hx : x ≤ req.coefficientBound) (hScaleNonneg : 0 ≤ sourceScale + 1) :
    4 * (0 + x) * (sourceScale + 1) ≤ lin := by
  cases hReq
  exact rim_coeff_scale_le hx hScaleNonneg (rim_lin_term_paid linPos diskFloor)

variable {qPoly xPoly : CoefficientPolynomial} {qBox xBox : Box}
  (diskPrim : DensePrimitive qPoly qBox) (hostPrim : DensePrimitive xPoly xBox)

/-- Single-step pullback helper for one reversed infinity-rim step, factored to avoid duplicating proof terms. -/
private theorem rim_single_step_le
    {qStart qStop xStart xStop tan : Canonical}
    (hqStart : qBox.Contains qStart) (hqStop : qBox.Contains qStop)
    (hxStart : xBox.Contains xStart) (hxStop : xBox.Contains xStop)
    {coeffBound targetBound sourceScale targetScale chordFactor baseErr : Rational}
    (hCoeff : normSq (qPoly.eval qStart - xPoly.eval xStop * tan) ≤ coeffBound)
    (hTb : normSq (xPoly.eval xStop) ≤ targetBound)
    (hChordNonneg : 0 ≤ chordFactor)
    (hChordRaw : normSq (xStart - xStop - tan * (qStop - qStart)) ≤
      chordFactor * normSq (qStop - qStart) ^ 2 + 8 * baseErr)
    (d : Nat)
    (hSrcMove : normSq (qStop - qStart) ≤ sourceScale * (1 / 4 : Rational) ^ d)
    (hTgtMove : normSq (xStart - xStop) ≤ targetScale * (1 / 4 : Rational) ^ d)
    {linScale quarticScale residScale : Rational}
    (hLinLe : 4 * (0 + coeffBound) * sourceScale ≤ linScale)
    (hQLe : 4 * diskPrim.remainderBound * sourceScale ^ 2 + 8 * hostPrim.remainderBound * targetScale ^ 2 +
      8 * targetBound * (chordFactor * sourceScale ^ 2) ≤ quarticScale)
    (hResLe : 8 * targetBound * (8 * baseErr) ≤ residScale) :
    normSq ((diskPrim.value.eval qStop - diskPrim.value.eval qStart) +
      (hostPrim.value.eval xStop - hostPrim.value.eval xStart)) ≤
      linScale * (1 / 4 : Rational) ^ d + quarticScale * ((1 / 4 : Rational) ^ d) ^ 2 + residScale := by
  let step : Rational := (1 / 2 : Rational) ^ d
  have hStepSq : step ^ 2 = (1 / 4 : Rational) ^ d := rim_half_pow_sq d
  have hZeroW : normSq (qPoly.eval qStart - qPoly.eval qStart) ≤ (0 : Rational) :=
    (congrArg normSq (Gaussian.Basic.sub_self _)).trans_le (normSq_zero.trans_le (Basic.le_refl 0))
  have hSrcMove' : normSq (qStop - qStart) ≤ sourceScale * step ^ 2 := hSrcMove.trans_eq (by rw [hStepSq])
  have hTgtMove' : normSq (xStart - xStop) ≤ targetScale * step ^ 2 := hTgtMove.trans_eq (by rw [hStepSq])
  have hChord : normSq (xStart - xStop - tan * (qStop - qStart)) ≤
      (chordFactor * sourceScale ^ 2) * (step ^ 2) ^ 2 + 8 * baseErr :=
    hChordRaw.trans
      (Arithmetic.add_le_add_right_direct
        ((rim_mul_sq_mono hChordNonneg (normSq_nonneg _) hSrcMove').trans_eq
          (rim_chord_quartic_eq chordFactor sourceScale (step ^ 2)))
        (8 * baseErr))
  have hRaw := signed_pullback_increment_le_of_bound diskPrim hostPrim hqStart hqStop hxStart hxStop
    hZeroW hCoeff hTb hChord hSrcMove' hTgtMove'
  rw [hStepSq] at hRaw
  exact hRaw.trans
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct hLinLe (Arithmetic.pow_nonneg_direct (by decide) d))
        (Arithmetic.mul_le_mul_of_nonneg_right_direct hQLe (Arithmetic.sq_nonneg_direct _)))
      hResLe)

section

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  (charts : ComponentCoordinates prepared)
  {refCoeffs : GaussianVector curve.differentialDimension}
  {refRows : curve.RowPolynomials refCoeffs}
  (refRet : ReciprocalPreparation charts refRows 3)
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  (saved : BoundaryGrid refRet neighborhoods higher movementStart)
  (source : Fin saved.sources.positions.length)
  (coordinates : Occurrence.Coordinates (saved.occurrences.get source))
  (sheet : Fin sheets) {initial requested : Nat}
  {branch : BranchPayments refRet saved.radius}
  {bank : Fibres.ParameterBank saved requested}
  (vertexPayments : SourceVertexPayments.{0} saved branch source coordinates sheet initial requested bank)
  {relativeDepth : Nat} (intervals : List Subdivision.ParameterEdge)
  (intervalsRead : intervals = Subdivision.dyadicEdges relativeDepth .first .last)
  (hostOrd : Fin intervals.length)
  {qPolyL qPolyR xPolyL xPolyR : CoefficientPolynomial} {boxS boxO : Box}
  (diskPrimL : DensePrimitive qPolyL boxS) (diskPrimR : DensePrimitive qPolyR boxS)
  (hostPrimL : DensePrimitive xPolyL boxO) (hostPrimR : DensePrimitive xPolyR boxO)
  (hDomRef : (refRet.seed vertexPayments.values.endpoints.val.1.component).domain = boxS)
  (tStart tEnd : Canonical) (hTStartIn : boxS.Contains tStart) (hTEndIn : boxS.Contains tEnd)
  (oStart oEnd : Canonical) (hOStartIn : boxO.Contains oStart) (hOEndIn : boxO.Contains oEnd)

set_option cleanup.letToHave false in
include intervalsRead hDomRef hTStartIn hTEndIn hOStartIn hOEndIn in
/-- Core cross-chart dyadic wedge bound on a single rim clock word, stripped of `LeafModels`,
`Refinement`, `DiskRimPreparation`, and `prepareReciprocals` binders. -/
private theorem rimEdgeWedge_from_word
    (rimFirstProg rimNextProg : GeometricApproximation)
    (diskObsStage : Nat)
    (hTStartEq : tStart = rimNextProg.sample diskObsStage)
    (hTEndEq : tEnd = rimFirstProg.sample diskObsStage)
    (M_disk stepScale target : Rational)
    (mNonneg : 0 ≤ M_disk) (stepScaleNonneg : 0 ≤ stepScale) (targetPos : 0 < target)
    (hDiskStep : M_disk * (maxRimSourceScale saved + 1) ≤ stepScale)
    (lipL : ∀ {a b}, boxS.Contains a → boxS.Contains b →
      normSq (diskPrimL.value.eval b - diskPrimL.value.eval a) ≤ M_disk * normSq (b - a))
    (lipR : ∀ {a b}, boxS.Contains a → boxS.Contains b →
      normSq (diskPrimR.value.eval b - diskPrimR.value.eval a) ≤ M_disk * normSq (b - a))
    (hOValStepAll : ∀ (d : Nat) (r : Fin (2 ^ d)),
      let a := dyadicPoint oEnd oStart d r.castSucc
      let b := dyadicPoint oEnd oStart d r.succ
      normSq (hostPrimL.value.eval b - hostPrimL.value.eval a) ≤ stepScale * (1 / 4 : Rational) ^ d ∧
      normSq (hostPrimR.value.eval b - hostPrimR.value.eval a) ≤ stepScale * (1 / 4 : Rational) ^ d)
    (hFirstObs : quarterRadius rimFirstProg.errorScale diskObsStage ≤
      (outerFanEndGapTarget M_disk boxS.diagonalSq target targetPos).val / 4)
    (hNextObs : quarterRadius rimNextProg.errorScale diskObsStage ≤
      (outerFanEndGapTarget M_disk boxS.diagonalSq target targetPos).val / 4)
    (wordFacts :
      let interval := intervals.get hostOrd
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      ∀ (d : Nat) (endpoints : EndpointWord d interval.left interval.right)
        (word : ClockWord vertexPayments endpoints.val),
        (∀ (k : Fin (2 ^ d + 1)),
          ordinaryAt vertexPayments word (Fin.cast (endpointWord_length_eq endpoints).symm
            ⟨2 ^ d - k.val, Nat.lt_succ_of_le (Nat.sub_le (2 ^ d) k.val)⟩) = dyadicPoint oEnd oStart d k) ∧
        (∃ coeffFloorL : Nat, ∀ (stage : Nat), coeffFloorL ≤ stage →
          ∀ (idx : Fin (Subdivision.dyadicEdges d interval.left interval.right).length),
            4 * (0 + normSq (qPolyL.eval (reciprocalAt vertexPayments word stage (endpoints.rightIndex idx)) -
              xPolyL.eval (ordinaryAt vertexPayments word (endpoints.rightIndex idx)) *
                (-(curve.infinityBasePower : Canonical) *
                  ((reciprocalAt vertexPayments word stage (endpoints.rightIndex idx)) ^
                    (curve.infinityBasePower + 1))⁻¹))) *
              (maxRimSourceScale saved + 1) ≤ lin.val) ∧
        (∃ coeffFloorR : Nat, ∀ (stage : Nat), coeffFloorR ≤ stage →
          ∀ (idx : Fin (Subdivision.dyadicEdges d interval.left interval.right).length),
            4 * (0 + normSq (qPolyR.eval (reciprocalAt vertexPayments word stage (endpoints.rightIndex idx)) -
              xPolyR.eval (ordinaryAt vertexPayments word (endpoints.rightIndex idx)) *
                (-(curve.infinityBasePower : Canonical) *
                  ((reciprocalAt vertexPayments word stage (endpoints.rightIndex idx)) ^
                    (curve.infinityBasePower + 1))⁻¹))) *
              (maxRimSourceScale saved + 1) ≤ lin.val))
    (endpointsEquiv :
      let interval := intervals.get hostOrd
      ∀ (depth : Nat) (endpoints : EndpointWord depth interval.left interval.right),
        let firstPt := ScheduledPoint.point vertexPayments
          (atScheduledClock curve prepared charts refRows refRet
            vertexPayments (endpoints.get endpoints.first))
        let finishPt := ScheduledPoint.point vertexPayments
          (atScheduledClock curve prepared charts refRows refRet
            vertexPayments (endpoints.get endpoints.last))
        Equivalent firstPt.boundaryParameter.toApproximation rimFirstProg.toApproximation ×
          Equivalent finishPt.boundaryParameter.toApproximation rimNextProg.toApproximation) :
    let pairS (z : Canonical) : PrimitivePoint := ⟨diskPrimL.value.eval z, diskPrimR.value.eval z⟩
    let pairO (z : Canonical) : PrimitivePoint := ⟨hostPrimL.value.eval z, hostPrimR.value.eval z⟩
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
        dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target := by
  intro pairS pairO
  let sScale : Rational := maxRimSourceScale saved + 1
  let tScale : Rational := ordinarySpanSq saved source
  let chFactor : Rational := inverseChordFactor vertexPayments
  let tbL : Rational := denseEvalNormBound xPolyL boxO
  let tbR : Rational := denseEvalNormBound xPolyR boxO
  have hTbLNonneg : 0 ≤ tbL :=
    (Arithmetic.mul_nonneg_direct (by decide) (normSq_nonneg _)).trans
      (twice_normSq_eval_zero_le_denseEvalNormBound xPolyL boxO)
  let tbMax : Rational := max tbL tbR
  let chQ : Rational := chFactor * sScale ^ 2
  have hChQNonneg : 0 ≤ chQ :=
    Arithmetic.mul_nonneg_direct (inverseChordFactor_nonnegative vertexPayments) (Arithmetic.sq_nonneg_direct _)
  let qL : Rational := 4 * diskPrimL.remainderBound * sScale ^ 2 +
    8 * hostPrimL.remainderBound * tScale ^ 2 + 8 * tbL * chQ
  let qR : Rational := 4 * diskPrimR.remainderBound * sScale ^ 2 +
    8 * hostPrimR.remainderBound * tScale ^ 2 + 8 * tbR * chQ
  let quarticScale : Rational := max qL qR
  have hQNonneg : 0 ≤ quarticScale :=
    (rim_quartic_nonneg diskPrimL.remainderBound_nonnegative hostPrimL.remainderBound_nonnegative
      hTbLNonneg hChQNonneg).trans (Basic.le_max_left _ _)
  let minAdditional := ComponentSampling.PaidVertices.depth saved.radius branch vertexPayments.values - relativeDepth
  let dCross := crossChartDepth boxS qPolyL qPolyR
    diskPrimL.remainderBound diskPrimR.remainderBound sScale stepScale quarticScale target
    stepScaleNonneg hQNonneg targetPos
  refine ⟨max dCross minAdditional, fun d hD => ?_⟩
  have hDCross : dCross ≤ d := (Data.Nat.Order.le_max_left _ _).trans hD
  have hTraceFits : ComponentSampling.PaidVertices.depth saved.radius branch vertexPayments.values ≤
      relativeDepth + d := by
    have hGe : minAdditional ≤ d := (Data.Nat.Order.le_max_right _ _).trans hD
    exact (Nat.le_add_of_sub_le hGe).trans_eq (Nat.add_comm d relativeDepth)
  let interval := intervals.get hostOrd
  let lin := outerFanWedgeLinTarget stepScale target targetPos
  let res := outerFanWedgeResidTarget d stepScale target targetPos
  let endT := outerFanEndGapTarget M_disk boxS.diagonalSq target targetPos
  suffices hWord :
      ∀ (endpoints : EndpointWord d interval.left interval.right)
        (word : ClockWord vertexPayments endpoints.val),
        (chartParameterAt vertexPayments word endpoints.first).val =
          (ScheduledPoint.point vertexPayments
            (atScheduledClock curve prepared charts refRows refRet vertexPayments
              (endpoints.get endpoints.first))).boundaryParameter →
        (chartParameterAt vertexPayments word endpoints.last).val =
          (ScheduledPoint.point vertexPayments
            (atScheduledClock curve prepared charts refRows refRet vertexPayments
              (endpoints.get endpoints.last))).boundaryParameter →
        normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
          dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target from
    let endpoints := EndpointWord.build d interval.left interval.right
    let word := prepareClockWord vertexPayments endpoints.val
    hWord endpoints word
      ((chartParameterAt_program vertexPayments word endpoints.first).trans
        (prepareClockWord_boundaryParameterAt vertexPayments endpoints.first))
      ((chartParameterAt_program vertexPayments word endpoints.last).trans
        (prepareClockWord_boundaryParameterAt vertexPayments endpoints.last))
  intro endpoints word hFirstProgEq hFinishProgEq
  suffices hChoices :
      ∀ (obsChoice : { e : Rational // 0 < e ∧ 8 * e ^ 2 ≤ (1 / 4 : Rational) ^ d })
        (baseChoice : { b : Rational // 0 < b ∧ 8 * tbMax * (8 * b) ≤ res.val }),
        normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
          dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target from
    hChoices (rimObsErrChoice d) (rimBaseErrChoice tbMax res.val res.property)
  intro obsChoice baseChoice
  suffices hMove :
      ∀ (movement : Movement vertexPayments intervals hostOrd endpoints word obsChoice.val)
        (basePaid : Selection (baseObservationScale vertexPayments word) 0 baseChoice.val),
        normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
          dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target from
    hMove (prepareMovement vertexPayments intervals hostOrd endpoints word intervalsRead
      (prepareQEntries vertexPayments word) hTraceFits obsChoice.val obsChoice.property.1)
      (prepareBaseObservation vertexPayments word 0 baseChoice.val baseChoice.property.1)
  intro movement basePaid
  rcases wordFacts d endpoints word with ⟨hOrdAtEq, ⟨coeffFloorL, hCoeffL⟩, ⟨coeffFloorR, hCoeffR⟩⟩
  let epEquivs := endpointsEquiv d endpoints
  let firstEquiv : Equivalent (chartParameterAt vertexPayments word endpoints.first).val.toApproximation
      rimFirstProg.toApproximation :=
    epEquivs.1.withSamples _ _
      (fun s => congrArg (fun p : GeometricApproximation => p.sample s) hFirstProgEq) (fun _ => rfl)
  let finishEquiv : Equivalent (chartParameterAt vertexPayments word endpoints.last).val.toApproximation
      rimNextProg.toApproximation :=
    epEquivs.2.withSamples _ _
      (fun s => congrArg (fun p : GeometricApproximation => p.sample s) hFinishProgEq) (fun _ => rfl)
  have hEndQPos : 0 < endT.val / 4 := Field.div_pos_direct endT.property (by decide)
  suffices hComps :
      ∀ (firstComp : Comparison (chartParameterAt vertexPayments word endpoints.first).val.toApproximation
            rimFirstProg.toApproximation 0 diskObsStage (endT.val / 4))
        (finishComp : Comparison (chartParameterAt vertexPayments word endpoints.last).val.toApproximation
            rimNextProg.toApproximation 0 diskObsStage (endT.val / 4)),
        normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
          dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target from
    hComps (firstEquiv.compare 0 diskObsStage (endT.val / 4) hEndQPos)
      (finishEquiv.compare 0 diskObsStage (endT.val / 4) hEndQPos)
  intro firstComp finishComp
  suffices hStage :
      ∀ (internalStage : Nat),
        basePaid.stage ≤ internalStage →
        movement.2.val ≤ internalStage →
        coeffFloorL ≤ internalStage →
        coeffFloorR ≤ internalStage →
        firstComp.leftIndex ≤ internalStage →
        finishComp.leftIndex ≤ internalStage →
        normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
          dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target by
    let st1 := max basePaid.stage movement.2.val
    let st2 := max coeffFloorL coeffFloorR
    let st3 := max firstComp.leftIndex finishComp.leftIndex
    let st := max st1 (max st2 st3)
    have h1 : st1 ≤ st := Data.Nat.Order.le_max_left _ _
    have h2 : st2 ≤ st := (Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)
    have h3 : st3 ≤ st := (Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _)
    exact hStage st ((Data.Nat.Order.le_max_left _ _).trans h1) ((Data.Nat.Order.le_max_right _ _).trans h1)
      ((Data.Nat.Order.le_max_left _ _).trans h2) ((Data.Nat.Order.le_max_right _ _).trans h2)
      ((Data.Nat.Order.le_max_left _ _).trans h3) ((Data.Nat.Order.le_max_right _ _).trans h3)
  intro internalStage hBaseLe hMoveLe hCoeffLLe hCoeffRLe hFirstLe hFinishLe
  have hWordLen : endpoints.val.length = 2 ^ d + 1 := endpointWord_length_eq endpoints
  have hEdgeLen : (Subdivision.dyadicEdges d interval.left interval.right).length = 2 ^ d :=
    Subdivision.dyadicEdges_length d interval.left interval.right
  let revIdx (k : Fin (2 ^ d + 1)) : Fin endpoints.val.length :=
    Fin.cast hWordLen.symm ⟨2 ^ d - k.val, Nat.lt_succ_of_le (Nat.sub_le (2 ^ d) k.val)⟩
  let u (k : Fin (2 ^ d + 1)) : Canonical := reciprocalAt vertexPayments word internalStage (revIdx k)
  have hUIn : ∀ k, boxS.Contains (u k) := fun k =>
    hDomRef ▸ parameterSample_inside vertexPayments word (revIdx k) internalStage
  have hStepSpan (r : Fin (2 ^ d)) :
      let edgeIdx : Fin (Subdivision.dyadicEdges d interval.left interval.right).length :=
        Fin.cast hEdgeLen.symm ⟨2 ^ d - 1 - r.val, rev_step_lt r.isLt⟩
      let edge := (Subdivision.dyadicEdges d interval.left interval.right).get edgeIdx
      (edge.right.parameter - edge.left.parameter) ^ 2 ≤ (1 / 4 : Rational) ^ d := by
    intro edgeIdx edge
    have hSqEq := Subdivision.dyadicEdges_parameterSquare d interval.left interval.right edge
      (List.getElem_mem edgeIdx.isLt)
    have hWLe : (interval.right.parameter - interval.left.parameter) ^ 2 ≤ 1 :=
      rim_unit_diff_sq_le_one interval.left.inside interval.right.inside
    exact (hSqEq.trans (quarterRadius_eq_mul_pow _ d)).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct hWLe (Arithmetic.pow_nonneg_direct (by decide) d)).trans_eq
        (rim_one_mul _))
  have hUStep : ∀ r : Fin (2 ^ d), normSq (u r.succ - u r.castSucc) ≤ sScale * (1 / 4 : Rational) ^ d := fun r => by
    let edgeIdx : Fin (Subdivision.dyadicEdges d interval.left interval.right).length :=
      Fin.cast hEdgeLen.symm ⟨2 ^ d - 1 - r.val, rev_step_lt r.isLt⟩
    have hLIdx : revIdx r.succ = endpoints.leftIndex edgeIdx := Fin.ext (rev_step_left_eq d r.val)
    have hRIdx : revIdx r.castSucc = endpoints.rightIndex edgeIdx := Fin.ext (rev_step_right_eq r.isLt)
    have hRaw := movement.2.property internalStage hMoveLe edgeIdx
    have hMoveEq : u r.succ - u r.castSucc =
        reciprocalAt vertexPayments word internalStage (endpoints.leftIndex edgeIdx) -
          reciprocalAt vertexPayments word internalStage (endpoints.rightIndex edgeIdx) :=
      congrArg₂ (· - ·) (congrArg (reciprocalAt vertexPayments word internalStage) hLIdx)
        (congrArg (reciprocalAt vertexPayments word internalStage) hRIdx)
    have hRateNonneg : 0 ≤ 8 * (movementRate saved source) ^ 2 :=
      Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)
    exact (congrArg normSq hMoveEq).trans_le
      (hRaw.trans (rim_source_step_le (rimSourceScale_le_maxRimSourceScale saved source)
        hRateNonneg (Arithmetic.sq_nonneg_direct _) (hStepSpan r) obsChoice.property.2))
  have hUValStep : ∀ r : Fin (2 ^ d),
      normSq (diskPrimL.value.eval (u r.succ) - diskPrimL.value.eval (u r.castSucc)) ≤
        stepScale * (1 / 4 : Rational) ^ d ∧
      normSq (diskPrimR.value.eval (u r.succ) - diskPrimR.value.eval (u r.castSucc)) ≤
        stepScale * (1 / 4 : Rational) ^ d := fun r => by
    have h1 := (lipL (hUIn r.castSucc) (hUIn r.succ)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (hUStep r) mNonneg)
    have h2 := (lipR (hUIn r.castSucc) (hUIn r.succ)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (hUStep r) mNonneg)
    have hMul := Arithmetic.mul_le_mul_of_nonneg_right_direct hDiskStep
      (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) d)
    exact ⟨(h1.trans_eq (rim_mul_assoc _ _ _)).trans hMul, (h2.trans_eq (rim_mul_assoc _ _ _)).trans hMul⟩
  have hIncDiff : ∀ r : Fin (2 ^ d),
      let a := dyadicPoint oEnd oStart d r.castSucc
      let b := dyadicPoint oEnd oStart d r.succ
      normSq ((diskPrimL.value.eval (u r.succ) - diskPrimL.value.eval (u r.castSucc)) +
        ((pairO a).left - (pairO b).left)) ≤
        lin.val * (1 / 4 : Rational) ^ d + quarticScale * ((1 / 4 : Rational) ^ d) ^ 2 + res.val ∧
      normSq ((diskPrimR.value.eval (u r.succ) - diskPrimR.value.eval (u r.castSucc)) +
        ((pairO a).right - (pairO b).right)) ≤
        lin.val * (1 / 4 : Rational) ^ d + quarticScale * ((1 / 4 : Rational) ^ d) ^ 2 + res.val := fun r => by
    intro a b
    let edgeIdx : Fin (Subdivision.dyadicEdges d interval.left interval.right).length :=
      Fin.cast hEdgeLen.symm ⟨2 ^ d - 1 - r.val, rev_step_lt r.isLt⟩
    have hLIdx : revIdx r.succ = endpoints.leftIndex edgeIdx := Fin.ext (rev_step_left_eq d r.val)
    have hRIdx : revIdx r.castSucc = endpoints.rightIndex edgeIdx := Fin.ext (rev_step_right_eq r.isLt)
    have hXStart : ordinaryAt vertexPayments word (endpoints.leftIndex edgeIdx) = b :=
      (congrArg (ordinaryAt vertexPayments word) hLIdx.symm).trans (hOrdAtEq r.succ)
    have hXStop : ordinaryAt vertexPayments word (endpoints.rightIndex edgeIdx) = a :=
      (congrArg (ordinaryAt vertexPayments word) hRIdx.symm).trans (hOrdAtEq r.castSucc)
    have hQStart : reciprocalAt vertexPayments word internalStage (endpoints.rightIndex edgeIdx) = u r.castSucc :=
      congrArg (reciprocalAt vertexPayments word internalStage) hRIdx.symm
    have hQStop : reciprocalAt vertexPayments word internalStage (endpoints.leftIndex edgeIdx) = u r.succ :=
      congrArg (reciprocalAt vertexPayments word internalStage) hLIdx.symm
    have hBIn : boxO.Contains b := dyadicPoint_in_box hOEndIn hOStartIn d r.succ
    have hAIn : boxO.Contains a := dyadicPoint_in_box hOEndIn hOStartIn d r.castSucc
    have hRew := rim_step_rewrite hXStart hXStop hQStart hQStop
      (inverseChord_le vertexPayments word basePaid (endpoints.leftIndex edgeIdx)
        (endpoints.rightIndex edgeIdx) internalStage hBaseLe)
      (ordinary_edge_span vertexPayments endpoints word edgeIdx)
      (hCoeffL internalStage hCoeffLLe edgeIdx)
      (hCoeffR internalStage hCoeffRLe edgeIdx)
    have hTSNonneg : 0 ≤ tScale :=
      normSq_nonneg ((saved.occurrences.get source).key.2 - (saved.occurrences.get source).key.1)
    have hTgtMove : normSq (b - a) ≤ tScale * (1 / 4 : Rational) ^ d :=
      rim_eq_mul_le hRew.2.1 (hStepSpan r) hTSNonneg
    have hResL : 8 * tbL * (8 * baseChoice.val) ≤ res.val :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left tbL tbR) (by decide))
        (Arithmetic.mul_nonneg_direct (by decide) baseChoice.property.1.le)).trans baseChoice.property.2
    have hResR : 8 * tbR * (8 * baseChoice.val) ≤ res.val :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right tbL tbR) (by decide))
        (Arithmetic.mul_nonneg_direct (by decide) baseChoice.property.1.le)).trans baseChoice.property.2
    refine ⟨?_, ?_⟩
    · exact rim_single_step_le diskPrimL hostPrimL (hUIn r.castSucc) (hUIn r.succ) hBIn hAIn
        (Basic.le_refl _) (normSq_eval_le_denseEvalNormBound xPolyL hAIn)
        (inverseChordFactor_nonnegative vertexPayments) hRew.1 d (hUStep r) hTgtMove
        hRew.2.2.1 (Basic.le_max_left qL qR) hResL
    · exact rim_single_step_le diskPrimR hostPrimR (hUIn r.castSucc) (hUIn r.succ) hBIn hAIn
        (Basic.le_refl _) (normSq_eval_le_denseEvalNormBound xPolyR hAIn)
        (inverseChordFactor_nonnegative vertexPayments) hRew.1 d (hUStep r) hTgtMove
        hRew.2.2.2 (Basic.le_max_right qL qR) hResR
  have hU0Eq : u 0 = (chartParameterAt vertexPayments word endpoints.last).val.sample internalStage := by
    have hIdx : revIdx 0 = endpoints.last := Fin.ext
      ((Nat.sub_zero (2 ^ d)).trans ((Nat.add_sub_cancel (2 ^ d) 1).symm.trans
        (congrArg (· - 1) hWordLen.symm)))
    exact (congrArg (reciprocalAt vertexPayments word internalStage) hIdx).trans
      (chartParameterAt_sample vertexPayments word endpoints.last internalStage).symm
  have hULastEq : u (Fin.last (2 ^ d)) =
      (chartParameterAt vertexPayments word endpoints.first).val.sample internalStage := by
    have hIdx : revIdx (Fin.last (2 ^ d)) = endpoints.first := Fin.ext (Nat.sub_self (2 ^ d))
    exact (congrArg (reciprocalAt vertexPayments word internalStage) hIdx).trans
      (chartParameterAt_sample vertexPayments word endpoints.first internalStage).symm
  have hStartGap : normSq (tStart - u 0) ≤ endT.val :=
    rim_endpoint_gap_paid finishComp hFinishLe hTStartEq hU0Eq hNextObs
  have hFinishGap : normSq (tEnd - u (Fin.last (2 ^ d))) ≤ endT.val :=
    rim_endpoint_gap_paid firstComp hFirstLe hTEndEq hULastEq hFirstObs
  have hEndStartPaid := (outerFanEndGapTarget_paid boxS.diagonalSq_nonneg targetPos (normSq_nonneg _) hStartGap).1
  have hEndFinishPaid := (outerFanEndGapTarget_paid boxS.diagonalSq_nonneg targetPos (normSq_nonneg _) hFinishGap).2
  exact crossChart_dyadic_defect_le diskPrimL diskPrimR diskPrimL.value.eval diskPrimR.value.eval pairO
    mNonneg (Basic.le_refl 0) stepScaleNonneg lin.property.le hQNonneg res.property.le targetPos
    lipL lipR lipL lipR (fun _ _ => rim_zero_gap _ _ _) (fun _ _ => rim_zero_gap _ _ _)
    hTStartIn hTEndIn hDCross u hUIn hUStep hUValStep (hOValStepAll d) hIncDiff
    (rim_zero_eps_paid M_disk _ target targetPos) hEndStartPaid hEndFinishPaid
    (outerFanWedgeLinTarget_paid targetPos) (outerFanWedgeResidTarget_paid d targetPos)

end

set_option cleanup.letToHave false in
/-- Point-by-point dyadic readback of `ordinaryAt` on a reversed rim endpoint word. -/
private theorem rimEdgeWedge_ordAtEq
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared}
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart}
    {fineDepth : Nat} {fine : Refinement saved.meshes.cells fineDepth} {fineExteriors : Exteriors fine}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)}
    {sheet : Fin sheets} {initial requested : Nat}
    {branch : BranchPayments (prepareReciprocals charts refRows 3) saved.radius}
    {bank : Fibres.ParameterBank saved requested}
    (vertexPayments : SourceVertexPayments.{0} saved branch source coordinates sheet initial requested bank)
    {relativeDepth : Nat} {intervals : List Subdivision.ParameterEdge}
    (subdiv : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (nativeIndex : Fin subdiv.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (subdiv.edges.get nativeIndex))
    (d : Nat)
    (endpoints : EndpointWord d (intervals.get (Fin.cast subdiv.intervals_length nativeIndex)).left
      (intervals.get (Fin.cast subdiv.intervals_length nativeIndex)).right)
    (word : ClockWord vertexPayments endpoints.val) (k : Fin (2 ^ d + 1)) :
    let cell := (saved.occurrences.get source).face
    let oStart := (fine.mesh cell).vertices.coordinate host.edge.start
    let oEnd := (fine.mesh cell).vertices.coordinate host.edge.finish
    ordinaryAt vertexPayments word (Fin.cast (endpointWord_length_eq endpoints).symm
      ⟨2 ^ d - k.val, Nat.lt_succ_of_le (Nat.sub_le (2 ^ d) k.val)⟩) = dyadicPoint oEnd oStart d k := by
  intro cell oStart oEnd
  let interval := intervals.get (Fin.cast subdiv.intervals_length nativeIndex)
  let v := Fin.cast (endpointWord_length_eq endpoints).symm
    ⟨2 ^ d - k.val, Nat.lt_succ_of_le (Nat.sub_le (2 ^ d) k.val)⟩
  let point := pointAt vertexPayments word v
  let c : Rational := 1 - (k.val : Rational) * (1 / 2 : Rational) ^ d
  have hEpParam := endpointWord_get_parameter endpoints
    ⟨2 ^ d - k.val, Nat.lt_succ_of_le (Nat.sub_le (2 ^ d) k.val)⟩
  have hAtClock : (endpoints.val.get v).parameter = subdiv.localParameter nativeIndex c :=
    hEpParam.trans (congrArg (fun t => interval.left.parameter + t * (interval.right.parameter -
      interval.left.parameter)) (rev_dyadic_param_eq d k))
  exact (point.hostPoint_eq subdiv nativeIndex c hAtClock host).trans
    (affineLine_rev_param_eq_dyadicPoint oStart oEnd d k)

set_option cleanup.letToHave false in
/-- Single-row scaled coefficient discrepancy floor for one infinity-rim clock word. -/
private theorem rimEdgeWedge_coeffFloor
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {fineDepth : Nat} (fine : Refinement saved.meshes.cells fineDepth)
    (fineExteriors : Exteriors fine) {sewing : fineExteriors.Sewing}
    {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
    {meshes : identified.Meshes} (ordinaryCoordinates : Coordinates fine) (assembly : Incidence meshes)
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources saved.meshes.cells
      ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {tolerance : Rational}
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (ordinary : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) rows models paid.stage)
    (ordered : sources.depth ≤ fineDepth) (retains : Retains saved.meshes.refined fine)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source))
    (sheet : Fin sheets) {initial requested : Nat}
    {branch : BranchPayments (prepareReciprocals charts refRows 3) saved.radius}
    {bank : Fibres.ParameterBank saved requested}
    (vertexPayments : SourceVertexPayments.{0} saved branch source coordinates sheet initial requested bank)
    {relativeDepth : Nat} (intervals : List Subdivision.ParameterEdge)
    (subdiv : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (nativeIndex : Fin subdiv.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (subdiv.edges.get nativeIndex))
    (chart : Fin prepared.components.components.length)
    (chartEq : vertexPayments.values.endpoints.val.1.component = chart)
    {diskModelStage : Nat}
    (diskMixed : (prepareReciprocals charts rows 3).Mixed chart diskModelStage)
    (lin : Rational) (linPos : 0 < lin)
    (hOrd : tolerance ≤ (prepareRimRequirements charts saved models rows (4 * lin)
      (Arithmetic.mul_pos_direct (by decide) linPos)).ordTol)
    (hDiskModel : (prepareRimRequirements charts saved models rows (4 * lin)
      (Arithmetic.mul_pos_direct (by decide) linPos)).diskModelFloor ≤ diskModelStage)
    (d : Nat)
    (endpoints : EndpointWord d (intervals.get (Fin.cast subdiv.intervals_length nativeIndex)).left
      (intervals.get (Fin.cast subdiv.intervals_length nativeIndex)).right)
    (word : ClockWord vertexPayments endpoints.val) :
    let interval := intervals.get (Fin.cast subdiv.intervals_length nativeIndex)
    ∃ coeffFloor : Nat, ∀ (stage : Nat), coeffFloor ≤ stage →
      ∀ (idx : Fin (Subdivision.dyadicEdges d interval.left interval.right).length),
        4 * (0 + normSq (diskMixed.polynomial.eval
            (reciprocalAt vertexPayments word stage (endpoints.rightIndex idx)) -
          (ordinary.atHost (saved.occurrences.get source).face host).polynomial.eval
              (ordinaryAt vertexPayments word (endpoints.rightIndex idx)) *
            (-(curve.infinityBasePower : Canonical) *
              ((reciprocalAt vertexPayments word stage (endpoints.rightIndex idx)) ^
                (curve.infinityBasePower + 1))⁻¹))) *
          (maxRimSourceScale saved + 1) ≤ lin := by
  have hAllowPos : 0 < 4 * lin := Arithmetic.mul_pos_direct (by decide) linPos
  have hReqEq := prepareRimRequirements_eq charts saved models rows (4 * lin) hAllowPos
  have hScaleNonneg : 0 ≤ maxRimSourceScale saved + 1 :=
    add_nonneg ((Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)).trans
      (rimSourceScale_le_maxRimSourceScale saved source)) (by decide)
  rcases @rimEdgeCoeff_exists sheets curve prepared charts refCoeffs refRows neighborhoods higher movementStart
      saved coefficients rows fineDepth fine fineExteriors sewing fineVertices identified meshes
      ordinaryCoordinates assembly ordinaryPolynomial constants ceiling sources current modelStart models
      tolerance paid positiveTolerance ordinary ordered retains source coordinates sheet initial requested
      branch bank vertexPayments relativeDepth intervals subdiv nativeIndex host chart chartEq
      diskModelStage diskMixed d endpoints word (4 * lin) hAllowPos hOrd hDiskModel with
    ⟨fl, hfl⟩
  exact ⟨fl, fun stage stageGe idx =>
    rim_coeff_bound_paid linPos hReqEq (hfl stage stageGe idx) hScaleNonneg⟩

set_option cleanup.letToHave false in
/-- Ordinary host-edge dyadic step quadrance bound, stripped of `BoundaryGrid` and `prepareReciprocals`. -/
private theorem rimEdgeWedge_ordValStep
    {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher} {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine} {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordStage : Nat}
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models ordStage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models ordStage)
    (ordered : sources.depth ≤ fineDepth)
    (cell : Fin faces.regulars.length)
    {edge : OrientedEdge (fine.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (fine.mesh cell) edge)
    (stepScale : Rational)
    (hOrdStep : ∀ c r s,
      let savedModel := (((models.get c).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        firstRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale ∧
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        lastRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale) :
    let oStart := (fine.mesh cell).vertices.coordinate host.edge.start
    let oEnd := (fine.mesh cell).vertices.coordinate host.edge.finish
    let hostPrimL := firstOrd.atHost cell host
    let hostPrimR := lastOrd.atHost cell host
    ∀ (d : Nat) (r : Fin (2 ^ d)),
      let a := dyadicPoint oEnd oStart d r.castSucc
      let b := dyadicPoint oEnd oStart d r.succ
      normSq (hostPrimL.primitive.value.eval b - hostPrimL.primitive.value.eval a) ≤
        stepScale * (1 / 4 : Rational) ^ d ∧
      normSq (hostPrimR.primitive.value.eval b - hostPrimR.primitive.value.eval a) ≤
        stepScale * (1 / 4 : Rational) ^ d := by
  intro oStart oEnd hostPrimL hostPrimR
  let pos := Coordinates.hostPosition (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    ordinaryCoordinates cell host
  let savedModel := (((models.get cell).get pos.1).get pos.2.1).2.val
  let boxO := savedModel.aligned.domain.2.val
  let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
  have hEndsInside := Coordinates.LeafModels.host_ends_inside
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := ordinaryCoordinates)
    models ordered cell host
  have hCeilLNonneg : 0 ≤ 2 * BoundaryPrimitive.valueCeiling
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows boxO bnds.inverseUpper :=
    Arithmetic.mul_nonneg_direct (by decide) ((normSq_nonneg _).trans (hostPrimL.value_le bnds oStart hEndsInside.1))
  have hCeilRNonneg : 0 ≤ 2 * BoundaryPrimitive.valueCeiling
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows boxO bnds.inverseUpper :=
    Arithmetic.mul_nonneg_direct (by decide) ((normSq_nonneg _).trans (hostPrimR.value_le bnds oStart hEndsInside.1))
  exact rim_ord_dyadic_step_le hEndsInside.1 hEndsInside.2 hostPrimL.primitive hostPrimR.primitive
    (fun hx hy => hostPrimL.increment_quadrance_le bnds hx hy)
    (fun hx hy => hostPrimR.increment_quadrance_le bnds hx hy)
    hCeilLNonneg hCeilRNonneg (hOrdStep cell pos.1 pos.2.1).1 (hOrdStep cell pos.1 pos.2.1).2

set_option cleanup.letToHave false in
/-- Single canonical-mesh infinity-rim edge cross-chart dyadic wedge defect bound, returning an
existential dyadic depth purely in `Prop`. -/
public theorem rimEdgeWedge_exists_depth
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {fineDepth : Nat} (fine : Refinement saved.meshes.cells fineDepth)
    (fineExteriors : Exteriors fine) {sewing : fineExteriors.Sewing}
    {fineVertices : VertexBank fine} {identified : sewing.Vertices fineVertices}
    {meshes : identified.Meshes} (ordinaryCoordinates : Coordinates fine) (assembly : Incidence meshes)
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources saved.meshes.cells
      ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {tolerance : Rational}
    (paid : LeafRefinements (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models tolerance)
    (positiveTolerance : 0 < tolerance)
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models paid.stage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models paid.stage)
    (ordered : sources.depth ≤ fineDepth) (retains : Retains saved.meshes.refined fine)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source))
    (sheet : Fin sheets) {initial requested : Nat}
    {branch : BranchPayments (prepareReciprocals charts refRows 3) saved.radius}
    {bank : Fibres.ParameterBank saved requested}
    (vertexPayments : SourceVertexPayments.{0} saved branch source coordinates sheet initial requested bank)
    {relativeDepth : Nat} (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges relativeDepth .first .last)
    (subdiv : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (nativeIndex : Fin subdiv.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (subdiv.edges.get nativeIndex))
    {original count : Nat} {diskComp : Fin count} {rimWord : List (OrientedEdge original)}
    (disk : Disk diskComp rimWord)
    (chart : Fin prepared.components.components.length)
    (chartEq : vertexPayments.values.endpoints.val.1.component = chart)
    (firstRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts firstRows 3) chart)
    (lastRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts lastRows 3) chart)
    (diskObsStage diskModelStage : Nat)
    (leftDisk : (prepareReciprocals charts firstRows 3).DiskRimPreparation chart disk firstRim diskObsStage
      diskModelStage)
    (rightDisk : (prepareReciprocals charts lastRows 3).DiskRimPreparation chart disk lastRim diskObsStage
      diskModelStage)
    (position : Fin rimWord.length)
    (M_disk stepScale target : Rational)
    (mNonneg : 0 ≤ M_disk) (stepScaleNonneg : 0 ≤ stepScale) (targetPos : 0 < target)
    (hDiskStep : M_disk * (maxRimSourceScale saved + 1) ≤ stepScale)
    (hOrdStep : ∀ cell r s,
      let savedModel := (((models.get cell).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        firstRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale ∧
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        lastRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale)
    (lipL : ∀ {a b}, ((prepareReciprocals charts firstRows 3).seed chart).domain.Contains a →
      ((prepareReciprocals charts firstRows 3).seed chart).domain.Contains b →
      normSq (leftDisk.2.2.1.1.val.primitive.value.eval b - leftDisk.2.2.1.1.val.primitive.value.eval a) ≤
        M_disk * normSq (b - a))
    (lipR : ∀ {a b}, ((prepareReciprocals charts firstRows 3).seed chart).domain.Contains a →
      ((prepareReciprocals charts firstRows 3).seed chart).domain.Contains b →
      normSq (rightDisk.2.2.1.1.val.primitive.value.eval b - rightDisk.2.2.1.1.val.primitive.value.eval a) ≤
        M_disk * normSq (b - a))
    (hOrdL :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      tolerance ≤ (prepareRimRequirements charts saved models firstRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).ordTol)
    (hOrdR :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      tolerance ≤ (prepareRimRequirements charts saved models lastRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).ordTol)
    (hDiskModelL :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      (prepareRimRequirements charts saved models firstRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).diskModelFloor ≤ diskModelStage)
    (hDiskModelR :
      let lin := outerFanWedgeLinTarget stepScale target targetPos
      (prepareRimRequirements charts saved models lastRows (4 * lin.val)
        (Arithmetic.mul_pos_direct (by decide) lin.property)).diskModelFloor ≤ diskModelStage)
    (hFirstObs :
      let boxS := ((prepareReciprocals charts firstRows 3).seed chart).domain
      quarterRadius (firstRim position).val.errorScale diskObsStage ≤
        (outerFanEndGapTarget M_disk boxS.diagonalSq target targetPos).val / 4)
    (hNextObs :
      let boxS := ((prepareReciprocals charts firstRows 3).seed chart).domain
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      quarterRadius (firstRim next).val.errorScale diskObsStage ≤
        (outerFanEndGapTarget M_disk boxS.diagonalSq target targetPos).val / 4)
    (endpointsEquiv :
      let interval := intervals.get (Fin.cast subdiv.intervals_length nativeIndex)
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      ∀ (depth : Nat) (endpoints : EndpointWord depth interval.left interval.right),
        let firstPt := ScheduledPoint.point vertexPayments
          (atScheduledClock curve prepared charts refRows (prepareReciprocals charts refRows 3)
            vertexPayments (endpoints.get endpoints.first))
        let finishPt := ScheduledPoint.point vertexPayments
          (atScheduledClock curve prepared charts refRows (prepareReciprocals charts refRows 3)
            vertexPayments (endpoints.get endpoints.last))
        Equivalent firstPt.boundaryParameter.toApproximation (firstRim position).val.toApproximation ×
          Equivalent finishPt.boundaryParameter.toApproximation (firstRim next).val.toApproximation) :
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let face := Fin.cast disk.word_length.symm position
    let nextFace := Fin.cast disk.word_length.symm next
    let tStart := (leftDisk.2.1.val nextFace).val
    let tEnd := (leftDisk.2.1.val face).val
    let cell := (saved.occurrences.get source).face
    let oStart := (fine.mesh cell).vertices.coordinate host.edge.start
    let oEnd := (fine.mesh cell).vertices.coordinate host.edge.finish
    let pairS (z : Canonical) : PrimitivePoint :=
      ⟨leftDisk.2.2.1.1.val.primitive.value.eval z, rightDisk.2.2.1.1.val.primitive.value.eval z⟩
    let pairO (z : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.atHost cell host).primitive.value.eval z, (lastOrd.atHost cell host).primitive.value.eval z⟩
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
        dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target := by
  intro next face nextFace tStart tEnd cell oStart oEnd pairS pairO
  let hostOrd : Fin intervals.length := Fin.cast subdiv.intervals_length nativeIndex
  let hostPrimL := firstOrd.atHost cell host
  let hostPrimR := lastOrd.atHost cell host
  let pos := Coordinates.hostPosition (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    ordinaryCoordinates cell host
  let boxO := (((models.get cell).get pos.1).get pos.2.1).2.val.aligned.domain.2.val
  have hEndsInside := Coordinates.LeafModels.host_ends_inside
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := ordinaryCoordinates)
    models ordered cell host
  let lin := outerFanWedgeLinTarget stepScale target targetPos
  let firstRet := prepareReciprocals charts firstRows 3
  let lastRet := prepareReciprocals charts lastRows 3
  let refRet := prepareReciprocals charts refRows 3
  let boxS := (firstRet.seed chart).domain
  have hDomRL : (lastRet.seed chart).domain = boxS :=
    (prepareReciprocals_model_geometry_eq firstRows lastRows charts 3 0 chart).1.symm
  have hDomRef : (refRet.seed vertexPayments.values.endpoints.val.1.component).domain = boxS :=
    (congrArg (fun c => (refRet.seed c).domain) chartEq).trans
      (prepareReciprocals_model_geometry_eq refRows firstRows charts 3 0 chart).1
  suffices hCastR :
      ∀ (diskPrimR : DensePrimitive rightDisk.2.2.1.1.val.polynomial boxS),
        diskPrimR.value = rightDisk.2.2.1.1.val.primitive.value →
        ∃ d0 : Nat, ∀ d, d0 ≤ d →
          normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
            dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target from
    let c := rimCastDenseBox hDomRL rightDisk.2.2.1.1.val.primitive
    hCastR c.val c.property.1
  intro diskPrimR hDiskPrimRVal
  have hLipR : ∀ {a b}, boxS.Contains a → boxS.Contains b →
      normSq (diskPrimR.value.eval b - diskPrimR.value.eval a) ≤ M_disk * normSq (b - a) :=
    fun ha hb =>
      (congrArg (fun p : CoefficientPolynomial => normSq (p.eval _ - p.eval _))
        hDiskPrimRVal).trans_le (lipR ha hb)
  rcases @rimEdgeWedge_from_word sheets curve prepared charts refCoeffs refRows refRet neighborhoods higher
      movementStart saved source coordinates sheet initial requested branch bank vertexPayments
      relativeDepth intervals intervalsRead hostOrd leftDisk.2.2.1.1.val.polynomial
      rightDisk.2.2.1.1.val.polynomial hostPrimL.polynomial hostPrimR.polynomial boxS boxO
      leftDisk.2.2.1.1.val.primitive diskPrimR hostPrimL.primitive hostPrimR.primitive
      hDomRef tStart tEnd (leftDisk.2.1.val nextFace).property (leftDisk.2.1.val face).property
      oStart oEnd hEndsInside.1 hEndsInside.2 (firstRim position).val (firstRim next).val diskObsStage
      (DiskRimPreparation.point_sample_eq leftDisk nextFace)
      (DiskRimPreparation.point_sample_eq leftDisk face)
      M_disk stepScale target mNonneg stepScaleNonneg targetPos hDiskStep lipL hLipR
      (rimEdgeWedge_ordValStep models firstRows lastRows firstOrd lastOrd ordered cell host stepScale hOrdStep)
      hFirstObs hNextObs
      (fun d endpoints word =>
        And.intro (rimEdgeWedge_ordAtEq vertexPayments subdiv nativeIndex host d endpoints word)
          (And.intro
            (@rimEdgeWedge_coeffFloor sheets curve prepared charts refCoeffs refRows neighborhoods higher movementStart
              saved firstCoeffs firstRows fineDepth fine fineExteriors sewing fineVertices identified meshes
              ordinaryCoordinates assembly ordinaryPolynomial constants ceiling sources current modelStart models
              tolerance paid positiveTolerance firstOrd ordered retains source coordinates sheet initial requested
              branch bank vertexPayments relativeDepth intervals subdiv nativeIndex host chart chartEq
              diskModelStage leftDisk.2.2.1.1.val lin.val lin.property hOrdL hDiskModelL d endpoints word)
            (@rimEdgeWedge_coeffFloor sheets curve prepared charts refCoeffs refRows neighborhoods higher movementStart
              saved lastCoeffs lastRows fineDepth fine fineExteriors sewing fineVertices identified meshes
              ordinaryCoordinates assembly ordinaryPolynomial constants ceiling sources current modelStart models
              tolerance paid positiveTolerance lastOrd ordered retains source coordinates sheet initial requested
              branch bank vertexPayments relativeDepth intervals subdiv nativeIndex host chart chartEq
              diskModelStage rightDisk.2.2.1.1.val lin.val lin.property hOrdR hDiskModelR d endpoints word)))
      endpointsEquiv with ⟨d0, hd0⟩
  exact ⟨d0, fun d hd => rim_rw_pairR hDiskPrimRVal pairO tStart tEnd oStart oEnd d (hd0 d hd)⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
