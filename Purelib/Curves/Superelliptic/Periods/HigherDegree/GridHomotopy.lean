module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.PatchEdgeSplit
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SubdividedStokes
public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Dyadic polyline identities, two-term approximation wedges, and convex-box grid homotopies

Provides stage-independent approximation bounds for `dyadicTriangleBoundaryWedge`,
2D convex-box grid telescoping between two polylines, and increment-discrepancy
bounds for comparing two polylines of `PrimitivePoint`s.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ sumFin_zero)
open Purelib.Algebra.FiniteSum.Gaussian (sumFin_addCases)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast (Path.ofCoordinate)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_neg normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy.AffineTriangle
  (segmentMidpoint segmentMidpoint_normSq_left segmentMidpoint_normSq_right segmentMidpoint_reverse)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
  (BoxTriangleDiameter dyadicEdgeWedge dyadicTriangleBoundaryWedge
    dyadicTriangleBoundaryWedge_normSq_le dyadicTriangleBoundaryWedge_succ dyadicTriangleBoundaryWedge_zero)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea edgeArea_reverse triangleWedgeArea)

/-- Norm-squared bound on a 3-way sum of Gaussian rationals. -/
private theorem normSq_three_sum_le_local (x y z : Canonical) :
    normSq (x + y + z) ≤ 3 * (normSq x + normSq y + normSq z) := by
  have hRe : (x.re + y.re + z.re) ^ 2 ≤ 3 * (x.re ^ 2 + y.re ^ 2 + z.re ^ 2) := by
    have hSq : 0 ≤ (x.re - y.re) ^ 2 + (y.re - z.re) ^ 2 + (z.re - x.re) ^ 2 :=
      add_nonneg (add_nonneg (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.sq_nonneg_direct _)
    have hId : 3 * (x.re ^ 2 + y.re ^ 2 + z.re ^ 2) - (x.re + y.re + z.re) ^ 2 =
        (x.re - y.re) ^ 2 + (y.re - z.re) ^ 2 + (z.re - x.re) ^ 2 := by ring1
    have h1 := Arithmetic.add_le_add_right_direct (hId ▸ hSq) ((x.re + y.re + z.re) ^ 2)
    exact ((by ring1 : (x.re + y.re + z.re) ^ 2 = 0 + (x.re + y.re + z.re) ^ 2).trans_le h1).trans_eq (by ring1)
  have hIm : (x.im + y.im + z.im) ^ 2 ≤ 3 * (x.im ^ 2 + y.im ^ 2 + z.im ^ 2) := by
    have hSq : 0 ≤ (x.im - y.im) ^ 2 + (y.im - z.im) ^ 2 + (z.im - x.im) ^ 2 :=
      add_nonneg (add_nonneg (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.sq_nonneg_direct _)
    have hId : 3 * (x.im ^ 2 + y.im ^ 2 + z.im ^ 2) - (x.im + y.im + z.im) ^ 2 =
        (x.im - y.im) ^ 2 + (y.im - z.im) ^ 2 + (z.im - x.im) ^ 2 := by ring1
    have h1 := Arithmetic.add_le_add_right_direct (hId ▸ hSq) ((x.im + y.im + z.im) ^ 2)
    exact ((by ring1 : (x.im + y.im + z.im) ^ 2 = 0 + (x.im + y.im + z.im) ^ 2).trans_le h1).trans_eq (by ring1)
  change (x.re + y.re + z.re) ^ 2 + (x.im + y.im + z.im) ^ 2 ≤
    3 * ((x.re ^ 2 + x.im ^ 2) + (y.re ^ 2 + y.im ^ 2) + (z.re ^ 2 + z.im ^ 2))
  exact (Arithmetic.add_le_add_direct hRe hIm).trans_eq (by ring1)

/-- Norm-squared bound on a 4-way sum of Gaussian rationals. -/
private theorem normSq_four_sum_le (a b c d : Canonical) :
    normSq (a + b + c + d) ≤ 4 * (normSq a + normSq b + normSq c + normSq d) := by
  have h1 := normSq_add_le_two (a + b) (c + d)
  have h2 := normSq_add_le_two a b
  have h3 := normSq_add_le_two c d
  have hEq : a + b + c + d = (a + b) + (c + d) := by ring1
  rw [hEq]
  exact h1.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct h2 h3) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))

/-- Direct constructive natural-addition cast to `Rational` without `propext`. -/
private theorem natCast_add_rat (a b : Nat) :
    ((a + b : Nat) : Rational) = (a : Rational) + (b : Rational) := by
  induction b with
  | zero => change (a : Rational) = (a : Rational) + 0; ring1
  | succ b ih => rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, ih]; ring1

/-- Identity `(2^d : Rational) * (1/2)^d = 1`. -/
private theorem pow_two_mul_half_pow (d : Nat) :
    ((2 ^ d : Nat) : Rational) * (1 / 2 : Rational) ^ d = 1 := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    have hNat : ((2 ^ (d + 1) : Nat) : Rational) = ((2 ^ d : Nat) : Rational) * 2 := by
      have hTwoNat : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega0
      rw [hTwoNat, natCast_add_rat]; ring1
    rw [hNat, pow_succ]
    have hTwo : (2 : Rational) * (1 / 2 : Rational) = 1 := by decide +kernel
    calc
      ((2 ^ d : Nat) : Rational) * 2 * ((1 / 2 : Rational) ^ d * (1 / 2 : Rational))
        = (((2 ^ d : Nat) : Rational) * (1 / 2 : Rational) ^ d) * (2 * (1 / 2 : Rational)) := by ring1
      _ = 1 * 1 := by rw [ih, hTwo]
      _ = 1 := by ring1

/-- Identity `((2^m : Nat) : Rational)^2 * (1/4)^m = 1`. -/
private theorem pow_two_sq_mul_quarter_pow (m : Nat) :
    ((2 ^ m : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ m = 1 := by
  induction m with
  | zero => decide +kernel
  | succ k ih =>
    have hNat : ((2 ^ (k + 1) : Nat) : Rational) = ((2 ^ k : Nat) : Rational) * 2 := by
      have hTwoNat : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega0
      rw [hTwoNat, natCast_add_rat]; ring1
    rw [hNat, pow_succ]
    have h4 : (2 : Rational) ^ 2 * (1 / 4 : Rational) = 1 := by decide +kernel
    calc
      (((2 ^ k : Nat) : Rational) * 2) ^ 2 * ((1 / 4 : Rational) ^ k * (1 / 4 : Rational))
        = (((2 ^ k : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ k) * ((2 : Rational) ^ 2 * (1 / 4 : Rational)) := by
            ring1
      _ = 1 * 1 := by rw [ih, h4]
      _ = 1 := by ring1

/-- Identity `((1/2)^d)^2 = (1/4)^d`. -/
private theorem half_pow_sq (d : Nat) : ((1 / 2 : Rational) ^ d) ^ 2 = (1 / 4 : Rational) ^ d := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    rw [pow_succ, pow_succ]
    have h4 : (1 / 2 : Rational) ^ 2 = 1 / 4 := by decide +kernel
    calc
      ((1 / 2 : Rational) ^ d * (1 / 2 : Rational)) ^ 2
        = ((1 / 2 : Rational) ^ d) ^ 2 * (1 / 2 : Rational) ^ 2 := by ring1
      _ = (1 / 4 : Rational) ^ d * (1 / 4 : Rational) := by rw [ih, h4]

/-- Scalar identity: `triangleWedgeArea` of `(p_s, q_s)` minus `(p_0, q_0)` splits into 4 increment products. -/
private theorem triangleWedgeArea_diff_eq (p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3 : Canonical) :
    triangleWedgeArea ⟨p1, q1⟩ ⟨p2, q2⟩ ⟨p3, q3⟩ - triangleWedgeArea ⟨r1, s1⟩ ⟨r2, s2⟩ ⟨r3, s3⟩ =
      ((p2 - p1) - (r2 - r1)) * (q3 - q1) + (r2 - r1) * ((q3 - q1) - (s3 - s1)) +
        (-(((q2 - q1) - (s2 - s1)) * (p3 - p1))) + (-((s2 - s1) * ((p3 - p1) - (r3 - r1)))) := by
  unfold triangleWedgeArea
  ring1

/-- Single-triangle approximation error: if two pairs `(p_s, q_s)` and `(p_0, q_0)` are both `M`-Lipschitz on `box`
and agree in increments to `eps * normSq (v - u)`, then their `triangleWedgeArea` difference has
`normSq ≤ 16 * M * eps * diamSq ^ 2`. -/
public theorem triangleWedgeArea_approx_diff_normSq_le {box : Box}
    (pS qS p0 q0 : Canonical → Canonical) {M eps diamSq : Rational}
    (mNonneg : 0 ≤ M) (epsNonneg : 0 ≤ eps) (diamNonneg : 0 ≤ diamSq)
    (lipPS : ∀ {u v}, box.Contains u → box.Contains v → normSq (pS v - pS u) ≤ M * normSq (v - u))
    (lipQS : ∀ {u v}, box.Contains u → box.Contains v → normSq (qS v - qS u) ≤ M * normSq (v - u))
    (lipP0 : ∀ {u v}, box.Contains u → box.Contains v → normSq (p0 v - p0 u) ≤ M * normSq (v - u))
    (lipQ0 : ∀ {u v}, box.Contains u → box.Contains v → normSq (q0 v - q0 u) ≤ M * normSq (v - u))
    (gapP : ∀ {u v}, box.Contains u → box.Contains v →
      normSq ((pS v - pS u) - (p0 v - p0 u)) ≤ eps * normSq (v - u))
    (gapQ : ∀ {u v}, box.Contains u → box.Contains v →
      normSq ((qS v - qS u) - (q0 v - q0 u)) ≤ eps * normSq (v - u))
    {a b c : Canonical} (tri : BoxTriangleDiameter box a b c diamSq) :
    let pairS (z : Canonical) : PrimitivePoint := ⟨pS z, qS z⟩
    let pair0 (z : Canonical) : PrimitivePoint := ⟨p0 z, q0 z⟩
    normSq (triangleWedgeArea (pairS a) (pairS b) (pairS c) -
      triangleWedgeArea (pair0 a) (pair0 b) (pair0 c)) ≤ 16 * M * eps * diamSq ^ 2 := by
  intro pairS pair0
  have hAC : normSq (c - a) ≤ diamSq := (normSq_sub_symm c a).trans_le tri.thirdBound
  have hAB : normSq (b - a) ≤ diamSq := tri.firstBound
  have b1 : normSq (((pS b - pS a) - (p0 b - p0 a)) * (qS c - qS a)) ≤ M * eps * diamSq ^ 2 := by
    rw [normSq_mul]
    have hL := (gapP tri.firstInside tri.secondInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hAB epsNonneg)
    have hR := (lipQS tri.firstInside tri.thirdInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hAC mNonneg)
    exact (Arithmetic.mul_le_mul_direct hL hR (normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct epsNonneg diamNonneg)).trans_eq (by ring1)
  have b2 : normSq ((p0 b - p0 a) * ((qS c - qS a) - (q0 c - q0 a))) ≤ M * eps * diamSq ^ 2 := by
    rw [normSq_mul]
    have hL := (lipP0 tri.firstInside tri.secondInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hAB mNonneg)
    have hR := (gapQ tri.firstInside tri.thirdInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hAC epsNonneg)
    exact (Arithmetic.mul_le_mul_direct hL hR (normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct mNonneg diamNonneg)).trans_eq (by ring1)
  have b3 : normSq (-(((qS b - qS a) - (q0 b - q0 a)) * (pS c - pS a))) ≤ M * eps * diamSq ^ 2 := by
    rw [normSq_neg, normSq_mul]
    have hL := (gapQ tri.firstInside tri.secondInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hAB epsNonneg)
    have hR := (lipPS tri.firstInside tri.thirdInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hAC mNonneg)
    exact (Arithmetic.mul_le_mul_direct hL hR (normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct epsNonneg diamNonneg)).trans_eq (by ring1)
  have b4 : normSq (-((q0 b - q0 a) * ((pS c - pS a) - (p0 c - p0 a)))) ≤ M * eps * diamSq ^ 2 := by
    rw [normSq_neg, normSq_mul]
    have hL := (lipQ0 tri.firstInside tri.secondInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hAB mNonneg)
    have hR := (gapP tri.firstInside tri.thirdInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hAC epsNonneg)
    exact (Arithmetic.mul_le_mul_direct hL hR (normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct mNonneg diamNonneg)).trans_eq (by ring1)
  rw [triangleWedgeArea_diff_eq]
  exact (normSq_four_sum_le _ _ _ _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct b1 b2) b3) b4)
      (by decide : (0 : Rational) ≤ 4)).trans_eq (by ring1))

/-- Helper: `(1/4) * x = x / 4`. -/
private theorem quarter_mul_eq_div (x : Rational) : (1 / 4 : Rational) * x = x / 4 := by
  rw [Data.Rat.Fraction.Field.div_eq_mul_inv_direct, Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Depth-invariant approximation error for `dyadicTriangleBoundaryWedge`: the `4^d` subtriangles and
`16^{-d}` area-squared scaling cancel identically, leaving `16 * M * eps * diamSq ^ 2` at EVERY depth `d`. -/
public theorem dyadicTriangleBoundaryWedge_approx_diff_normSq_le {box : Box}
    (pS qS p0 q0 : Canonical → Canonical) {M eps : Rational}
    (mNonneg : 0 ≤ M) (epsNonneg : 0 ≤ eps)
    (lipPS : ∀ {u v}, box.Contains u → box.Contains v → normSq (pS v - pS u) ≤ M * normSq (v - u))
    (lipQS : ∀ {u v}, box.Contains u → box.Contains v → normSq (qS v - qS u) ≤ M * normSq (v - u))
    (lipP0 : ∀ {u v}, box.Contains u → box.Contains v → normSq (p0 v - p0 u) ≤ M * normSq (v - u))
    (lipQ0 : ∀ {u v}, box.Contains u → box.Contains v → normSq (q0 v - q0 u) ≤ M * normSq (v - u))
    (gapP : ∀ {u v}, box.Contains u → box.Contains v →
      normSq ((pS v - pS u) - (p0 v - p0 u)) ≤ eps * normSq (v - u))
    (gapQ : ∀ {u v}, box.Contains u → box.Contains v →
      normSq ((qS v - qS u) - (q0 v - q0 u)) ≤ eps * normSq (v - u))
    {diamSq : Rational} (diamNonneg : 0 ≤ diamSq)
    {a b c : Canonical} (tri : BoxTriangleDiameter box a b c diamSq) (d : Nat) :
    let pairS (z : Canonical) : PrimitivePoint := ⟨pS z, qS z⟩
    let pair0 (z : Canonical) : PrimitivePoint := ⟨p0 z, q0 z⟩
    normSq (dyadicTriangleBoundaryWedge pairS a b c d - dyadicTriangleBoundaryWedge pair0 a b c d) ≤
      16 * M * eps * diamSq ^ 2 := by
  intro pairS pair0
  induction d generalizing a b c diamSq with
  | zero =>
    rw [dyadicTriangleBoundaryWedge_zero, dyadicTriangleBoundaryWedge_zero]
    exact triangleWedgeArea_approx_diff_normSq_le pS qS p0 q0 mNonneg epsNonneg diamNonneg
      lipPS lipQS lipP0 lipQ0 gapP gapQ tri
  | succ d ih =>
    rw [dyadicTriangleBoundaryWedge_succ, dyadicTriangleBoundaryWedge_succ]
    let ab := segmentMidpoint a b
    let bc := segmentMidpoint b c
    let ca := segmentMidpoint c a
    have abIn : box.Contains ab := Box.contains_line tri.firstInside tri.secondInside (by decide)
    have bcIn : box.Contains bc := Box.contains_line tri.secondInside tri.thirdInside (by decide)
    have caIn : box.Contains ca := Box.contains_line tri.thirdInside tri.firstInside (by decide)
    have d4Nonneg : 0 ≤ diamSq / 4 := Field.div_nonneg_direct diamNonneg (by decide)
    have hSide (u v : Canonical) (huv : normSq (v - u) ≤ diamSq) :
        normSq (segmentMidpoint u v - u) ≤ diamSq / 4 ∧ normSq (v - segmentMidpoint u v) ≤ diamSq / 4 :=
      ⟨(segmentMidpoint_normSq_left u v).trans_le
          ((Arithmetic.mul_le_mul_of_nonneg_left_direct huv (by decide)).trans_eq (quarter_mul_eq_div diamSq)),
       (segmentMidpoint_normSq_right u v).trans_le
          ((Arithmetic.mul_le_mul_of_nonneg_left_direct huv (by decide)).trans_eq (quarter_mul_eq_div diamSq))⟩
    have hPar (u v w : Canonical) (hvw : normSq (w - v) ≤ diamSq) :
        normSq (segmentMidpoint u w - segmentMidpoint u v) ≤ diamSq / 4 :=
      (Integration.Energy.AffineTriangle.segmentMidpoint_normSq_parallel u w v).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct hvw (by decide)).trans_eq (quarter_mul_eq_div diamSq))
    have t1 : BoxTriangleDiameter box a ab ca (diamSq / 4) :=
      ⟨⟨tri.firstInside, (hSide a b tri.firstBound).1⟩,
        ⟨abIn, (congrArg (fun m => normSq (m - ab)) (segmentMidpoint_reverse a c)).trans_le
          (hPar a b c tri.secondBound)⟩,
        ⟨caIn, (hSide c a tri.thirdBound).2⟩⟩
    have t2 : BoxTriangleDiameter box ab b bc (diamSq / 4) :=
      ⟨⟨abIn, (hSide a b tri.firstBound).2⟩,
        ⟨tri.secondInside, (hSide b c tri.secondBound).1⟩,
        ⟨bcIn, (congrArg (fun m => normSq (m - bc)) (segmentMidpoint_reverse b a)).trans_le
          (hPar b c a tri.thirdBound)⟩⟩
    have t3 : BoxTriangleDiameter box ca bc c (diamSq / 4) :=
      ⟨⟨caIn, (congrArg (fun m => normSq (m - ca)) (segmentMidpoint_reverse c b)).trans_le
          (hPar c a b tri.firstBound)⟩,
        ⟨bcIn, (hSide b c tri.secondBound).2⟩,
        ⟨tri.thirdInside, (hSide c a tri.thirdBound).1⟩⟩
    have t4 : BoxTriangleDiameter box ab bc ca (diamSq / 4) :=
      ⟨⟨abIn, (congrArg (fun m => normSq (bc - m)) (segmentMidpoint_reverse b a)).trans_le
          (hPar b a c ((normSq_sub_symm c a).trans_le tri.thirdBound))⟩,
        ⟨bcIn, (congrArg (fun m => normSq (ca - m)) (segmentMidpoint_reverse c b)).trans_le
          (hPar c b a ((normSq_sub_symm a b).trans_le tri.firstBound))⟩,
        ⟨caIn, (congrArg (fun m => normSq (ab - m)) (segmentMidpoint_reverse a c)).trans_le
          (hPar a c b ((normSq_sub_symm b c).trans_le tri.secondBound))⟩⟩
    have b1 := ih d4Nonneg t1
    have b2 := ih d4Nonneg t2
    have b3 := ih d4Nonneg t3
    have b4 := ih d4Nonneg t4
    have hSplit :
        (dyadicTriangleBoundaryWedge pairS a ab ca d + dyadicTriangleBoundaryWedge pairS ab b bc d +
          (dyadicTriangleBoundaryWedge pairS ca bc c d + dyadicTriangleBoundaryWedge pairS ab bc ca d)) -
        (dyadicTriangleBoundaryWedge pair0 a ab ca d + dyadicTriangleBoundaryWedge pair0 ab b bc d +
          (dyadicTriangleBoundaryWedge pair0 ca bc c d + dyadicTriangleBoundaryWedge pair0 ab bc ca d)) =
        (dyadicTriangleBoundaryWedge pairS a ab ca d - dyadicTriangleBoundaryWedge pair0 a ab ca d) +
        (dyadicTriangleBoundaryWedge pairS ab b bc d - dyadicTriangleBoundaryWedge pair0 ab b bc d) +
        (dyadicTriangleBoundaryWedge pairS ca bc c d - dyadicTriangleBoundaryWedge pair0 ca bc c d) +
        (dyadicTriangleBoundaryWedge pairS ab bc ca d - dyadicTriangleBoundaryWedge pair0 ab bc ca d) := by ring1
    have hRew : normSq ((dyadicTriangleBoundaryWedge pairS a ab ca d + dyadicTriangleBoundaryWedge pairS ab b bc d +
          (dyadicTriangleBoundaryWedge pairS ca bc c d + dyadicTriangleBoundaryWedge pairS ab bc ca d)) -
        (dyadicTriangleBoundaryWedge pair0 a ab ca d + dyadicTriangleBoundaryWedge pair0 ab b bc d +
          (dyadicTriangleBoundaryWedge pair0 ca bc c d + dyadicTriangleBoundaryWedge pair0 ab bc ca d))) =
        normSq ((dyadicTriangleBoundaryWedge pairS a ab ca d - dyadicTriangleBoundaryWedge pair0 a ab ca d) +
          (dyadicTriangleBoundaryWedge pairS ab b bc d - dyadicTriangleBoundaryWedge pair0 ab b bc d) +
          (dyadicTriangleBoundaryWedge pairS ca bc c d - dyadicTriangleBoundaryWedge pair0 ca bc c d) +
          (dyadicTriangleBoundaryWedge pairS ab bc ca d - dyadicTriangleBoundaryWedge pair0 ab bc ca d)) :=
      congrArg normSq hSplit
    refine hRew.trans_le ((normSq_four_sum_le _ _ _ _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct b1 b2) b3) b4)
        (by decide : (0 : Rational) ≤ 4)).trans_eq ?_))
    have hSq : (diamSq / 4) ^ 2 = diamSq ^ 2 * (1 / 16 : Rational) := by
      rw [Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      have hInv : ((4 : Rational)⁻¹) ^ 2 = 1 / 16 := by decide +kernel
      calc
        (diamSq * (4 : Rational)⁻¹) ^ 2 = diamSq ^ 2 * ((4 : Rational)⁻¹) ^ 2 := by ring1
        _ = diamSq ^ 2 * (1 / 16) := congrArg (diamSq ^ 2 * ·) hInv
    rw [hSq]
    have hC : (4 : Rational) * (16 * (1 / 16) + 16 * (1 / 16) + 16 * (1 / 16) + 16 * (1 / 16)) = 16 := by
      decide +kernel
    calc
      4 * (16 * M * eps * (diamSq ^ 2 * (1 / 16)) + 16 * M * eps * (diamSq ^ 2 * (1 / 16)) +
          16 * M * eps * (diamSq ^ 2 * (1 / 16)) + 16 * M * eps * (diamSq ^ 2 * (1 / 16)))
        = (4 * (16 * (1 / 16) + 16 * (1 / 16) + 16 * (1 / 16) + 16 * (1 / 16))) * (M * eps * diamSq ^ 2) := by ring1
      _ = 16 * (M * eps * diamSq ^ 2) := congrArg (· * (M * eps * diamSq ^ 2)) hC
      _ = 16 * M * eps * diamSq ^ 2 := by ring1

/-- Combined two-term bound on `dyadicTriangleBoundaryWedge` of an approximating pair `(p_s, q_s)` against a
fixed reference `DensePrimitive` pair `(left0, right0)`. -/
public theorem dyadicTriangleBoundaryWedge_approx_normSq_le {p0 q0 : CoefficientPolynomial} {box : Box}
    (left0 : DensePrimitive p0 box) (right0 : DensePrimitive q0 box)
    (pS qS : Canonical → Canonical) {coeffBound remBound M eps diamSq : Rational}
    (coeffOk : ∀ z, box.Contains z → max (normSq (p0.eval z)) (normSq (q0.eval z)) ≤ coeffBound)
    (remOk : max left0.remainderBound right0.remainderBound ≤ remBound)
    (mNonneg : 0 ≤ M) (epsNonneg : 0 ≤ eps) (diamNonneg : 0 ≤ diamSq)
    (lipPS : ∀ {u v}, box.Contains u → box.Contains v → normSq (pS v - pS u) ≤ M * normSq (v - u))
    (lipQS : ∀ {u v}, box.Contains u → box.Contains v → normSq (qS v - qS u) ≤ M * normSq (v - u))
    (lipP0 : ∀ {u v}, box.Contains u → box.Contains v →
      normSq (left0.value.eval v - left0.value.eval u) ≤ M * normSq (v - u))
    (lipQ0 : ∀ {u v}, box.Contains u → box.Contains v →
      normSq (right0.value.eval v - right0.value.eval u) ≤ M * normSq (v - u))
    (gapP : ∀ {u v}, box.Contains u → box.Contains v →
      normSq ((pS v - pS u) - (left0.value.eval v - left0.value.eval u)) ≤ eps * normSq (v - u))
    (gapQ : ∀ {u v}, box.Contains u → box.Contains v →
      normSq ((qS v - qS u) - (right0.value.eval v - right0.value.eval u)) ≤ eps * normSq (v - u))
    {a b c : Canonical} (tri : BoxTriangleDiameter box a b c diamSq) (d : Nat) :
    let pairS (z : Canonical) : PrimitivePoint := ⟨pS z, qS z⟩
    let factor := 16 * (2 * coeffBound * remBound + remBound ^ 2)
    let base := (Selection.build diamSq diamNonneg 0 1 (by decide)).stage
    normSq (dyadicTriangleBoundaryWedge pairS a b c (base + d)) ≤
      2 * quarterRadius ((4 : Rational) ^ (2 * base) * factor) d + 32 * M * eps * diamSq ^ 2 := by
  intro pairS factor base
  let pair0 (z : Canonical) : PrimitivePoint := ⟨left0.value.eval z, right0.value.eval z⟩
  have hDiff := dyadicTriangleBoundaryWedge_approx_diff_normSq_le pS qS left0.value.eval right0.value.eval
    mNonneg epsNonneg lipPS lipQS lipP0 lipQ0 gapP gapQ diamNonneg tri (base + d)
  have hRef := dyadicTriangleBoundaryWedge_normSq_le_any left0 right0 coeffOk remOk diamNonneg tri d
  have hSplit : dyadicTriangleBoundaryWedge pairS a b c (base + d) =
      dyadicTriangleBoundaryWedge pair0 a b c (base + d) +
        (dyadicTriangleBoundaryWedge pairS a b c (base + d) -
          dyadicTriangleBoundaryWedge pair0 a b c (base + d)) := by ring1
  rw [hSplit]
  exact (normSq_add_le_two _ _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct hRef hDiff) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))

/-- The `k`-th dyadic point at depth `d` along the affine segment from `a` to `b`. -/
@[expose] public def dyadicPoint (a b : Canonical) (d : Nat) (k : Fin (2 ^ d + 1)) : Canonical :=
  Affine.line a (b - a) ((k.val : Rational) * (1 / 2 : Rational) ^ d)

/-- The parameter `k * (1/2)^d` lies in `[0, 1]` for every `k : Fin (2^d + 1)`. -/
public theorem dyadicParam_unit (d : Nat) (k : Fin (2 ^ d + 1)) :
    0 ≤ (k.val : Rational) * (1 / 2 : Rational) ^ d ∧
      (k.val : Rational) * (1 / 2 : Rational) ^ d ≤ 1 := by
  have hPowNonneg : (0 : Rational) ≤ (1 / 2 : Rational) ^ d :=
    Arithmetic.pow_nonneg_direct (by decide) d
  constructor
  · exact Arithmetic.mul_nonneg_direct (natCast_le_direct (Nat.zero_le k.val)) hPowNonneg
  · have hLe : (k.val : Rational) ≤ ((2 ^ d : Nat) : Rational) :=
      natCast_le_direct (Nat.le_of_lt_succ k.isLt)
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hPowNonneg).trans_eq (pow_two_mul_half_pow d)

/-- Every dyadic point of a segment inside a convex box stays in that box. -/
public theorem dyadicPoint_in_box {box : Box} {a b : Canonical}
    (aIn : box.Contains a) (bIn : box.Contains b) (d : Nat) (k : Fin (2 ^ d + 1)) :
    box.Contains (dyadicPoint a b d k) :=
  Box.contains_line aIn bIn (dyadicParam_unit d k)

/-- Endpoint `0` of `dyadicPoint` is `a`. -/
public theorem dyadicPoint_zero (a b : Canonical) (d : Nat) :
    dyadicPoint a b d 0 = a := by
  unfold dyadicPoint
  have h0 : ((0 : Nat) : Rational) * (1 / 2 : Rational) ^ d = 0 := by
    change (0 : Rational) * (1 / 2 : Rational) ^ d = 0; ring1
  change Affine.line a (b - a) (((0 : Nat) : Rational) * (1 / 2 : Rational) ^ d) = a
  rw [h0, Affine.line_zero]

/-- Endpoint `Fin.last (2^d)` of `dyadicPoint` is `b`. -/
public theorem dyadicPoint_last (a b : Canonical) (d : Nat) :
    dyadicPoint a b d (Fin.last (2 ^ d)) = b := by
  unfold dyadicPoint
  change Affine.line a (b - a) (((2 ^ d : Nat) : Rational) * (1 / 2 : Rational) ^ d) = b
  rw [pow_two_mul_half_pow d, Affine.line_one]

/-- Consecutive dyadic points are separated by `quarterRadius (normSq (b - a)) d`. -/
public theorem dyadicPoint_step_normSq (a b : Canonical) (d : Nat) (r : Fin (2 ^ d)) :
    normSq (dyadicPoint a b d r.succ - dyadicPoint a b d r.castSucc) = quarterRadius (normSq (b - a)) d := by
  unfold dyadicPoint
  rw [Affine.normSq_line_sub, quarterRadius_eq_mul_pow]
  have hScalar : ((r.succ.val : Rational) * (1 / 2 : Rational) ^ d) -
      ((r.castSucc.val : Rational) * (1 / 2 : Rational) ^ d) = (1 / 2 : Rational) ^ d := by
    change (((r.val + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ d) -
      ((r.val : Rational) * (1 / 2 : Rational) ^ d) = (1 / 2 : Rational) ^ d
    rw [Nat.cast_succ]; ring1
  rw [hScalar, half_pow_sq d]

/-- Coordinate cast preserves addition, subtraction, and multiplication. -/
private theorem ofCoordinate_add (x y : Rational) :
    Path.ofCoordinate (x + y) = Path.ofCoordinate x + Path.ofCoordinate y := by
  apply Data.Gaussian.Basic.Canonical.ext
  · change x + y = x + y; rfl
  · change (0 : Rational) = 0 + 0; ring1

/-- Coordinate cast preserves subtraction. -/
private theorem ofCoordinate_sub (x y : Rational) :
    Path.ofCoordinate (x - y) = Path.ofCoordinate x - Path.ofCoordinate y := by
  apply Data.Gaussian.Basic.Canonical.ext
  · change x - y = x - y; rfl
  · change (0 : Rational) = 0 - 0; ring1

/-- Coordinate cast preserves multiplication. -/
private theorem ofCoordinate_mul (x y : Rational) :
    Path.ofCoordinate (x * y) = Path.ofCoordinate x * Path.ofCoordinate y := by
  apply Data.Gaussian.Basic.Canonical.ext
  · change x * y = x * y - 0 * 0; ring1
  · change (0 : Rational) = x * 0 + 0 * y; ring1

/-- Coordinate cast of `1/2` satisfies `ofCoordinate (1/2) + ofCoordinate (1/2) = 1`. -/
private theorem ofCoordinate_half_add_half :
    Path.ofCoordinate (1 / 2 : Rational) + Path.ofCoordinate (1 / 2 : Rational) = 1 := by
  apply Data.Gaussian.Basic.Canonical.ext
  · change (1 / 2 : Rational) + (1 / 2 : Rational) = 1; decide +kernel
  · change (0 : Rational) + 0 = 0; ring1

/-- Coordinate cast of `1` is `1`. -/
private theorem ofCoordinate_one : Path.ofCoordinate (1 : Rational) = 1 := rfl

/-- Left-half dyadic point identity. -/
private theorem dyadicPoint_left_half (a b : Canonical) (d k : Nat) (hk : k ≤ 2 ^ d) :
    dyadicPoint a (segmentMidpoint a b) d ⟨k, Nat.lt_succ_of_le hk⟩ =
      dyadicPoint a b (d + 1) ⟨k, Nat.lt_succ_of_le (hk.trans (by rw [Nat.pow_succ]; omega0))⟩ := by
  unfold dyadicPoint segmentMidpoint Affine.line
  have hHalf : (1 / 2 : Rational) ^ (d + 1) = (1 / 2 : Rational) ^ d * (1 / 2 : Rational) := pow_succ _ d
  change a + Path.ofCoordinate ((k : Rational) * (1 / 2 : Rational) ^ d) *
      ((a + Path.ofCoordinate (1 / 2) * (b - a)) - a) =
    a + Path.ofCoordinate ((k : Rational) * (1 / 2 : Rational) ^ (d + 1)) * (b - a)
  rw [hHalf, ofCoordinate_mul, ofCoordinate_mul, ofCoordinate_mul]
  ring1

/-- Right-half dyadic point identity. -/
private theorem dyadicPoint_right_half (a b : Canonical) (d k : Nat) (hk : k ≤ 2 ^ d) :
    dyadicPoint (segmentMidpoint a b) b d ⟨k, Nat.lt_succ_of_le hk⟩ =
      dyadicPoint a b (d + 1) ⟨2 ^ d + k, Nat.lt_succ_of_le (by rw [Nat.pow_succ]; omega0)⟩ := by
  unfold dyadicPoint segmentMidpoint Affine.line
  have hHalf : (1 / 2 : Rational) ^ (d + 1) = (1 / 2 : Rational) ^ d * (1 / 2 : Rational) := pow_succ _ d
  have hM2 : b - (a + Path.ofCoordinate (1 / 2) * (b - a)) = Path.ofCoordinate (1 / 2) * (b - a) := by
    calc
      b - (a + Path.ofCoordinate (1 / 2) * (b - a))
        = (Path.ofCoordinate (1 / 2) + Path.ofCoordinate (1 / 2)) * (b - a) -
            Path.ofCoordinate (1 / 2) * (b - a) := by rw [ofCoordinate_half_add_half]; ring1
      _ = Path.ofCoordinate (1 / 2) * (b - a) := by ring1
  have hAddCast : (((2 ^ d + k : Nat) : Rational)) * (1 / 2 : Rational) ^ (d + 1) =
      (1 / 2 : Rational) + (k : Rational) * (1 / 2 : Rational) ^ d * (1 / 2 : Rational) := by
    rw [natCast_add_rat, hHalf]
    calc
      (((2 ^ d : Nat) : Rational) + (k : Rational)) * ((1 / 2 : Rational) ^ d * (1 / 2 : Rational))
        = (((2 ^ d : Nat) : Rational) * (1 / 2 : Rational) ^ d) * (1 / 2 : Rational) +
            (k : Rational) * (1 / 2 : Rational) ^ d * (1 / 2 : Rational) := by ring1
      _ = 1 * (1 / 2 : Rational) + (k : Rational) * (1 / 2 : Rational) ^ d * (1 / 2 : Rational) := by
            rw [pow_two_mul_half_pow d]
      _ = (1 / 2 : Rational) + (k : Rational) * (1 / 2 : Rational) ^ d * (1 / 2 : Rational) := by ring1
  change (a + Path.ofCoordinate (1 / 2) * (b - a)) +
      Path.ofCoordinate ((k : Rational) * (1 / 2 : Rational) ^ d) * (b - (a + Path.ofCoordinate (1 / 2) * (b - a))) =
    a + Path.ofCoordinate ((((2 ^ d + k : Nat) : Rational)) * (1 / 2 : Rational) ^ (d + 1)) * (b - a)
  rw [hM2, hAddCast, ofCoordinate_add, ofCoordinate_mul, ofCoordinate_mul, ofCoordinate_mul]
  ring1

/-- Transport `sumFin` across a `Nat` index equality. -/
private theorem sumFin_cast_eq {a b : Nat} (h : a = b) (f : Fin a → Canonical) (g : Fin b → Canonical)
    (hEq : ∀ r : Fin a, f r = g (Fin.cast h r)) : sumFin f = sumFin g := by
  subst h
  exact sumFin_congr hEq

/-- `dyadicEdgeWedge` equals the `sumFin` of `edgeArea` along the `2^d` segments of `dyadicPoint`. -/
public theorem dyadicEdgeWedge_eq_polyline (read : Canonical → PrimitivePoint)
    (a b : Canonical) (d : Nat) :
    dyadicEdgeWedge read a b d =
      sumFin (fun r : Fin (2 ^ d) =>
        edgeArea (read (dyadicPoint a b d r.castSucc)) (read (dyadicPoint a b d r.succ))) := by
  induction d generalizing a b with
  | zero =>
    change edgeArea (read a) (read b) =
      sumFin (fun r : Fin 1 => edgeArea (read (dyadicPoint a b 0 r.castSucc)) (read (dyadicPoint a b 0 r.succ)))
    rw [sumFin_succ]
    have hZ : sumFin (fun i : Fin 0 => edgeArea (read (dyadicPoint a b 0 i.succ.castSucc))
        (read (dyadicPoint a b 0 i.succ.succ))) = 0 :=
      (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    have h0 : dyadicPoint a b 0 (0 : Fin 1).castSucc = a := dyadicPoint_zero a b 0
    have h1 : dyadicPoint a b 0 (0 : Fin 1).succ = b := dyadicPoint_last a b 0
    rw [hZ, h0, h1]; ring1
  | succ d ih =>
    let m := segmentMidpoint a b
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega0
    change dyadicEdgeWedge read a m d + dyadicEdgeWedge read m b d = _
    rw [ih a m, ih m b]
    have hAdd := sumFin_addCases
      (fun r : Fin (2 ^ d) => edgeArea (read (dyadicPoint a m d r.castSucc)) (read (dyadicPoint a m d r.succ)))
      (fun r : Fin (2 ^ d) => edgeArea (read (dyadicPoint m b d r.castSucc)) (read (dyadicPoint m b d r.succ)))
    rw [← hAdd]
    refine sumFin_cast_eq hPow.symm _ _ fun r => ?_
    by_cases hLt : r.val < 2 ^ d
    · have hLeft := Data.Fin.addCases_left
        (fun r : Fin (2 ^ d) => edgeArea (read (dyadicPoint a m d r.castSucc)) (read (dyadicPoint a m d r.succ)))
        (fun r : Fin (2 ^ d) => edgeArea (read (dyadicPoint m b d r.castSucc)) (read (dyadicPoint m b d r.succ)))
        ⟨r.val, hLt⟩
      have hrEq : r = Fin.castAdd (2 ^ d) ⟨r.val, hLt⟩ := Fin.ext rfl
      rw [hrEq, hLeft]
      have h1 := dyadicPoint_left_half a b d r.val (Nat.le_of_lt hLt)
      have h2 := dyadicPoint_left_half a b d (r.val + 1) hLt
      exact congrArg₂ (fun x y => edgeArea (read x) (read y)) h1 h2
    · have hGe : 2 ^ d ≤ r.val := Nat.le_of_not_lt hLt
      let q : Fin (2 ^ d) := ⟨r.val - 2 ^ d, by omega0⟩
      have hRight := Data.Fin.addCases_right
        (fun r : Fin (2 ^ d) => edgeArea (read (dyadicPoint a m d r.castSucc)) (read (dyadicPoint a m d r.succ)))
        (fun r : Fin (2 ^ d) => edgeArea (read (dyadicPoint m b d r.castSucc)) (read (dyadicPoint m b d r.succ)))
        q
      have hrEq : r = Fin.natAdd (2 ^ d) q := Fin.ext (by change r.val = 2 ^ d + (r.val - 2 ^ d); omega0)
      rw [hrEq, hRight]
      have h1 := dyadicPoint_right_half a b d q.val (Nat.le_of_lt q.isLt)
      have h2 := dyadicPoint_right_half a b d (q.val + 1) q.isLt
      have hIdx1 : (⟨2 ^ d + q.val, Nat.lt_succ_of_le (by rw [Nat.pow_succ]; omega0)⟩ : Fin (2 ^ (d + 1) + 1)) =
          (Fin.cast hPow.symm (Fin.natAdd (2 ^ d) q)).castSucc := Fin.ext rfl
      have hIdx2 : (⟨2 ^ d + (q.val + 1), Nat.lt_succ_of_le (by rw [Nat.pow_succ]; omega0)⟩ : Fin (2 ^ (d + 1) + 1)) =
          (Fin.cast hPow.symm (Fin.natAdd (2 ^ d) q)).succ :=
        Fin.ext (by change 2 ^ d + (q.val + 1) = (2 ^ d + q.val) + 1; omega0)
      rw [hIdx1] at h1; rw [hIdx2] at h2
      exact congrArg₂ (fun x y => edgeArea (read x) (read y)) h1 h2

/-- Negation distributes over `sumFin` of Gaussian rationals. -/
private theorem sumFin_neg_local {count : Nat} (f : Fin count → Canonical) :
    sumFin (fun r => -(f r)) = -(sumFin f) := by
  induction count with
  | zero =>
    have h1 : sumFin (fun r : Fin 0 => -(f r)) = 0 := (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    have h2 : sumFin f = 0 := (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    rw [h1, h2]; ring1
  | succ k ih =>
    rw [sumFin_succ, sumFin_succ, ih fun i => f i.succ]; ring1

/-- Exact 2D grid telescoping identity: the sum of `2 * n * m` cell triangles equals the top polyline minus
the bottom polyline plus the right vertical polyline minus the left vertical polyline. -/
public theorem gridHomotopy_telescope (read : Canonical → PrimitivePoint) (n : Nat) :
    ∀ (m : Nat) (p : Fin (m + 1) → Fin (n + 1) → Canonical),
      sumFin (fun j : Fin m => sumFin (fun r : Fin n =>
        triangleWedgeArea (read (p j.castSucc r.castSucc)) (read (p j.castSucc r.succ)) (read (p j.succ r.succ)) +
        triangleWedgeArea (read (p j.castSucc r.castSucc)) (read (p j.succ r.succ)) (read (p j.succ r.castSucc)))) =
      sumFin (fun r : Fin n => edgeArea (read (p 0 r.castSucc)) (read (p 0 r.succ))) +
      sumFin (fun j : Fin m => edgeArea (read (p j.castSucc (Fin.last n))) (read (p j.succ (Fin.last n)))) -
      sumFin (fun r : Fin n => edgeArea (read (p (Fin.last m) r.castSucc)) (read (p (Fin.last m) r.succ))) -
      sumFin (fun j : Fin m => edgeArea (read (p j.castSucc 0)) (read (p j.succ 0)))
  | 0, p => by
    have h0L : sumFin (fun j : Fin 0 => sumFin (fun r : Fin n =>
        triangleWedgeArea (read (p j.castSucc r.castSucc)) (read (p j.castSucc r.succ))
          (read (p j.succ r.succ)) +
        triangleWedgeArea (read (p j.castSucc r.castSucc)) (read (p j.succ r.succ))
          (read (p j.succ r.castSucc)))) = 0 :=
      (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    have h0R : sumFin (fun j : Fin 0 =>
        edgeArea (read (p j.castSucc (Fin.last n))) (read (p j.succ (Fin.last n)))) = 0 :=
      (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    have h0L2 : sumFin (fun j : Fin 0 => edgeArea (read (p j.castSucc 0)) (read (p j.succ 0))) = 0 :=
      (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    rw [h0L, h0R, h0L2]
    have hLast0 : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    rw [hLast0]; ring1
  | m + 1, p => by
    rw [sumFin_succ, sumFin_succ, sumFin_succ]
    have ih := gridHomotopy_telescope read n m (fun j => p j.succ)
    have hRow : sumFin (fun r : Fin n =>
        triangleWedgeArea (read (p 0 r.castSucc)) (read (p 0 r.succ)) (read (p (0 : Fin (m + 1)).succ r.succ)) +
        triangleWedgeArea (read (p 0 r.castSucc)) (read (p (0 : Fin (m + 1)).succ r.succ))
          (read (p (0 : Fin (m + 1)).succ r.castSucc))) =
        sumFin (fun r : Fin n => edgeArea (read (p 0 r.castSucc)) (read (p 0 r.succ))) +
        edgeArea (read (p 0 (Fin.last n))) (read (p (0 : Fin (m + 1)).succ (Fin.last n))) -
        sumFin (fun r : Fin n => edgeArea (read (p (0 : Fin (m + 1)).succ r.castSucc))
          (read (p (0 : Fin (m + 1)).succ r.succ))) -
        edgeArea (read (p 0 0)) (read (p (0 : Fin (m + 1)).succ 0)) := by
      have hStrip := quadStrip_telescope read 0 n (p 0) (p (0 : Fin (m + 1)).succ)
      have hQuad (r : Fin n) :
          triangleWedgeArea (read (p 0 r.castSucc)) (read (p 0 r.succ)) (read (p (0 : Fin (m + 1)).succ r.succ)) +
          triangleWedgeArea (read (p 0 r.castSucc)) (read (p (0 : Fin (m + 1)).succ r.succ))
            (read (p (0 : Fin (m + 1)).succ r.castSucc)) =
          dyadicEdgeWedge read (p 0 r.castSucc) (p 0 r.succ) 0 +
          dyadicEdgeWedge read (p 0 r.succ) (p (0 : Fin (m + 1)).succ r.succ) 0 +
          dyadicEdgeWedge read (p (0 : Fin (m + 1)).succ r.succ) (p (0 : Fin (m + 1)).succ r.castSucc) 0 +
          dyadicEdgeWedge read (p (0 : Fin (m + 1)).succ r.castSucc) (p 0 r.castSucc) 0 := by
        rw [quadBoundaryWedge_eq, dyadicTriangleBoundaryWedge_zero, dyadicTriangleBoundaryWedge_zero]
      have hRevSum : sumFin (fun r : Fin n =>
          dyadicEdgeWedge read (p (0 : Fin (m + 1)).succ r.succ) (p (0 : Fin (m + 1)).succ r.castSucc) 0) =
          -(sumFin (fun r : Fin n =>
            edgeArea (read (p (0 : Fin (m + 1)).succ r.castSucc)) (read (p (0 : Fin (m + 1)).succ r.succ)))) := by
        change sumFin (fun r : Fin n =>
          edgeArea (read (p (0 : Fin (m + 1)).succ r.succ)) (read (p (0 : Fin (m + 1)).succ r.castSucc))) = _
        rw [sumFin_congr (fun r => edgeArea_reverse
            (read (p (0 : Fin (m + 1)).succ r.castSucc)) (read (p (0 : Fin (m + 1)).succ r.succ))),
          sumFin_neg_local]
      have hRev0 := edgeArea_reverse (read (p 0 0)) (read (p (0 : Fin (m + 1)).succ 0))
      rw [sumFin_congr hQuad, hStrip, hRevSum]
      change sumFin (fun r : Fin n => edgeArea (read (p 0 r.castSucc)) (read (p 0 r.succ))) +
          edgeArea (read (p 0 (Fin.last n))) (read (p (0 : Fin (m + 1)).succ (Fin.last n))) +
          -(sumFin (fun r : Fin n => edgeArea (read (p (0 : Fin (m + 1)).succ r.castSucc))
            (read (p (0 : Fin (m + 1)).succ r.succ)))) +
          edgeArea (read (p (0 : Fin (m + 1)).succ 0)) (read (p 0 0)) = _
      rw [hRev0]; ring1
    have hZeroCast : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [hZeroCast, hRow]
    have hTail : (sumFin fun j : Fin m => sumFin fun r : Fin n =>
        triangleWedgeArea (read (p j.succ.castSucc r.castSucc)) (read (p j.succ.castSucc r.succ))
          (read (p j.succ.succ r.succ)) +
        triangleWedgeArea (read (p j.succ.castSucc r.castSucc)) (read (p j.succ.succ r.succ))
          (read (p j.succ.succ r.castSucc))) =
        sumFin (fun r : Fin n => edgeArea (read (p (0 : Fin (m + 1)).succ r.castSucc))
          (read (p (0 : Fin (m + 1)).succ r.succ))) +
        sumFin (fun j : Fin m => edgeArea (read (p j.succ.castSucc (Fin.last n)))
          (read (p j.succ.succ (Fin.last n)))) -
        sumFin (fun r : Fin n => edgeArea (read (p (Fin.last (m + 1)) r.castSucc))
          (read (p (Fin.last (m + 1)) r.succ))) -
        sumFin (fun j : Fin m => edgeArea (read (p j.succ.castSucc 0)) (read (p j.succ.succ 0))) := ih
    rw [hTail]; ring1

/-- Scalar identity: `edgeArea p q` in terms of `p` and increment `q - p`. -/
private theorem edgeArea_eq_increment (p q : PrimitivePoint) :
    edgeArea p q = p.left * (q.right - p.right) - p.right * (q.left - p.left) := by
  unfold edgeArea; ring1

/-- Subtraction distributes over `sumFin` of Gaussian rationals. -/
private theorem sumFin_sub_local {count : Nat} (left right : Fin count → Canonical) :
    sumFin (fun index => left index - right index) = sumFin left - sumFin right := by
  induction count with
  | zero =>
    have h1 : sumFin (fun index : Fin 0 => left index - right index) = 0 :=
      (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    have h2 : sumFin left = 0 := (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    have h3 : sumFin right = 0 := (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    rw [h1, h2, h3]; ring1
  | succ count ih =>
    rw [sumFin_succ, sumFin_succ, sumFin_succ, ih fun i => left i.succ]
    ring1

/-- Comparing two `PrimitivePoint` polylines anchored at `0` from their step increment bounds and discrepancies. -/
public theorem polylineWedge_diff_normSq_le {n : Nat} (v w : Fin (n + 1) → PrimitivePoint)
    (v0 : v 0 = PrimitivePoint.zero) (w0 : w 0 = PrimitivePoint.zero)
    {stepBound diffBound : Rational} (stepNonneg : 0 ≤ stepBound) (diffNonneg : 0 ≤ diffBound)
    (vStep : ∀ r : Fin n,
      normSq ((v r.succ).left - (v r.castSucc).left) ≤ stepBound ∧
      normSq ((v r.succ).right - (v r.castSucc).right) ≤ stepBound)
    (wStep : ∀ r : Fin n,
      normSq ((w r.succ).left - (w r.castSucc).left) ≤ stepBound ∧
      normSq ((w r.succ).right - (w r.castSucc).right) ≤ stepBound)
    (incDiff : ∀ r : Fin n,
      normSq (((v r.succ).left - (v r.castSucc).left) - ((w r.succ).left - (w r.castSucc).left)) ≤ diffBound ∧
      normSq (((v r.succ).right - (v r.castSucc).right) - ((w r.succ).right - (w r.castSucc).right)) ≤ diffBound) :
    normSq (sumFin (fun r : Fin n => edgeArea (v r.castSucc) (v r.succ)) -
      sumFin (fun r : Fin n => edgeArea (w r.castSucc) (w r.succ))) ≤
      16 * (n : Rational) ^ 4 * stepBound * diffBound := by
  have hPrefixBound (f : Fin (n + 1) → Canonical) (B : Rational) (bNonneg : 0 ≤ B)
      (f0 : f 0 = 0) (fStep : ∀ r : Fin n, normSq (f r.succ - f r.castSucc) ≤ B)
      (k : Fin (n + 1)) : normSq (f k) ≤ (n : Rational) ^ 2 * B := by
    have hTele (m : Nat) (hm : m ≤ n) :
        f ⟨m, Nat.lt_succ_of_le hm⟩ =
          sumFin (fun r : Fin m => f ⟨r.val + 1, by omega0⟩ - f ⟨r.val, by omega0⟩) := by
      induction m with
      | zero =>
        have hZ : sumFin (fun r : Fin 0 => f ⟨r.val + 1, by omega0⟩ - f ⟨r.val, by omega0⟩) = 0 :=
          (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
        exact f0.trans hZ.symm
      | succ m ih =>
        have hPrev := ih (Nat.le_of_succ_le hm)
        have hLast : sumFin (fun r : Fin (m + 1) => f ⟨r.val + 1, by omega0⟩ - f ⟨r.val, by omega0⟩) =
            sumFin (fun r : Fin m => f ⟨r.val + 1, by omega0⟩ - f ⟨r.val, by omega0⟩) +
              (f ⟨m + 1, Nat.lt_succ_of_le hm⟩ - f ⟨m, by omega0⟩) := by
          have hSplit := sumFin_addCases
            (fun r : Fin m => f ⟨r.val + 1, by omega0⟩ - f ⟨r.val, by omega0⟩)
            (fun _ : Fin 1 => f ⟨m + 1, Nat.lt_succ_of_le hm⟩ - f ⟨m, by omega0⟩)
          have hOne : sumFin (fun _ : Fin 1 => f ⟨m + 1, Nat.lt_succ_of_le hm⟩ - f ⟨m, by omega0⟩) =
              f ⟨m + 1, Nat.lt_succ_of_le hm⟩ - f ⟨m, by omega0⟩ := by
            rw [sumFin_succ]
            have hZ : sumFin (fun _ : Fin 0 => f ⟨m + 1, Nat.lt_succ_of_le hm⟩ - f ⟨m, by omega0⟩) = 0 :=
              (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
            rw [hZ]; ring1
          rw [← hOne, ← hSplit]
          refine sumFin_congr fun r => ?_
          by_cases hLt : r.val < m
          · have hr : r = Fin.castAdd 1 ⟨r.val, hLt⟩ := Fin.ext rfl
            rw [hr, Data.Fin.addCases_left]
            rfl
          · have hr : r = Fin.natAdd m 0 := Fin.ext (by change r.val = m + 0; omega0)
            rw [hr, Data.Fin.addCases_right]
            change f ⟨m + 0 + 1, _⟩ - f ⟨m + 0, _⟩ = f ⟨m + 1, _⟩ - f ⟨m, _⟩
            rfl
        rw [hLast, ← hPrev]; ring1
    have hK := hTele k.val (Nat.le_of_lt_succ k.isLt)
    have hSum := normSq_sumFin_le (fun r : Fin k.val => f ⟨r.val + 1, by omega0⟩ - f ⟨r.val, by omega0⟩) B
      fun r => fStep ⟨r.val, by omega0⟩
    have hLeN : (k.val : Rational) ≤ (n : Rational) :=
      natCast_le_direct (Nat.le_of_lt_succ k.isLt)
    have hSqLe : (k.val : Rational) ^ 2 ≤ (n : Rational) ^ 2 :=
      Arithmetic.pow_le_pow_direct (natCast_le_direct (Nat.zero_le k.val)) hLeN 2
    exact (congrArg normSq hK).trans_le
      (hSum.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hSqLe bNonneg))
  have hDiffSum : sumFin (fun r : Fin n => edgeArea (v r.castSucc) (v r.succ)) -
      sumFin (fun r : Fin n => edgeArea (w r.castSucc) (w r.succ)) =
      sumFin (fun r : Fin n => edgeArea (v r.castSucc) (v r.succ) - edgeArea (w r.castSucc) (w r.succ)) :=
    (sumFin_sub_local _ _).symm
  have hEach (r : Fin n) :
      normSq (edgeArea (v r.castSucc) (v r.succ) - edgeArea (w r.castSucc) (w r.succ)) ≤
        16 * (n : Rational) ^ 2 * stepBound * diffBound := by
    have hVL : normSq (v r.castSucc).left ≤ (n : Rational) ^ 2 * stepBound :=
      hPrefixBound (fun k => (v k).left) stepBound stepNonneg (congrArg PrimitivePoint.left v0)
        (fun i => (vStep i).1) r.castSucc
    have hVR : normSq (v r.castSucc).right ≤ (n : Rational) ^ 2 * stepBound :=
      hPrefixBound (fun k => (v k).right) stepBound stepNonneg (congrArg PrimitivePoint.right v0)
        (fun i => (vStep i).2) r.castSucc
    have hDL : normSq ((v r.castSucc).left - (w r.castSucc).left) ≤ (n : Rational) ^ 2 * diffBound :=
      hPrefixBound (fun k => (v k).left - (w k).left) diffBound diffNonneg
        (by rw [v0, w0]; change (0 : Canonical) - 0 = 0; ring1)
        (fun i => by
          have hEq : ((v i.succ).left - (w i.succ).left) - ((v i.castSucc).left - (w i.castSucc).left) =
              ((v i.succ).left - (v i.castSucc).left) - ((w i.succ).left - (w i.castSucc).left) := by ring1
          rw [hEq]; exact (incDiff i).1) r.castSucc
    have hDR : normSq ((v r.castSucc).right - (w r.castSucc).right) ≤ (n : Rational) ^ 2 * diffBound :=
      hPrefixBound (fun k => (v k).right - (w k).right) diffBound diffNonneg
        (by rw [v0, w0]; change (0 : Canonical) - 0 = 0; ring1)
        (fun i => by
          have hEq : ((v i.succ).right - (w i.succ).right) - ((v i.castSucc).right - (w i.castSucc).right) =
              ((v i.succ).right - (v i.castSucc).right) - ((w i.succ).right - (w i.castSucc).right) := by ring1
          rw [hEq]; exact (incDiff i).2) r.castSucc
    have hId : edgeArea (v r.castSucc) (v r.succ) - edgeArea (w r.castSucc) (w r.succ) =
        (v r.castSucc).left *
          (((v r.succ).right - (v r.castSucc).right) - ((w r.succ).right - (w r.castSucc).right)) +
        ((v r.castSucc).left - (w r.castSucc).left) * ((w r.succ).right - (w r.castSucc).right) +
        (-((v r.castSucc).right *
          (((v r.succ).left - (v r.castSucc).left) - ((w r.succ).left - (w r.castSucc).left)))) +
        (-(((v r.castSucc).right - (w r.castSucc).right) * ((w r.succ).left - (w r.castSucc).left))) := by
      rw [edgeArea_eq_increment, edgeArea_eq_increment]; ring1
    rw [hId]
    have hN2Step : 0 ≤ (n : Rational) ^ 2 * stepBound :=
      Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (n : Rational)) stepNonneg
    have hN2Diff : 0 ≤ (n : Rational) ^ 2 * diffBound :=
      Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (n : Rational)) diffNonneg
    have t1 : normSq ((v r.castSucc).left *
        (((v r.succ).right - (v r.castSucc).right) - ((w r.succ).right - (w r.castSucc).right))) ≤
        (n : Rational) ^ 2 * stepBound * diffBound := by
      rw [normSq_mul]
      exact (Arithmetic.mul_le_mul_direct hVL (incDiff r).2 (normSq_nonneg _) hN2Step).trans_eq (by ring1)
    have t2 : normSq (((v r.castSucc).left - (w r.castSucc).left) *
        ((w r.succ).right - (w r.castSucc).right)) ≤
        (n : Rational) ^ 2 * stepBound * diffBound := by
      rw [normSq_mul]
      exact (Arithmetic.mul_le_mul_direct hDL (wStep r).2 (normSq_nonneg _) hN2Diff).trans_eq (by ring1)
    have t3 : normSq (-((v r.castSucc).right *
        (((v r.succ).left - (v r.castSucc).left) - ((w r.succ).left - (w r.castSucc).left)))) ≤
        (n : Rational) ^ 2 * stepBound * diffBound := by
      rw [normSq_neg, normSq_mul]
      exact (Arithmetic.mul_le_mul_direct hVR (incDiff r).1 (normSq_nonneg _) hN2Step).trans_eq (by ring1)
    have t4 : normSq (-(((v r.castSucc).right - (w r.castSucc).right) *
        ((w r.succ).left - (w r.castSucc).left))) ≤
        (n : Rational) ^ 2 * stepBound * diffBound := by
      rw [normSq_neg, normSq_mul]
      exact (Arithmetic.mul_le_mul_direct hDR (wStep r).1 (normSq_nonneg _) hN2Diff).trans_eq (by ring1)
    exact (normSq_four_sum_le _ _ _ _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct t1 t2) t3) t4)
        (by decide : (0 : Rational) ≤ 4)).trans_eq (by ring1))
  rw [hDiffSum]
  exact (normSq_sumFin_le _ _ hEach).trans_eq (by ring1)

/-- Convex interpolation between two vectors `v1, v2` at `s ∈ [0, 1]` has `normSq ≤ 2 * (normSq v1 + normSq v2)`. -/
private theorem convex_comb_normSq_le (v1 v2 : Canonical) {s : Rational} (hs : 0 ≤ s ∧ s ≤ 1) :
    normSq (Path.ofCoordinate (1 - s) * v1 + Path.ofCoordinate s * v2) ≤
      2 * (normSq v1 + normSq v2) := by
  have h1 : (1 - s) ^ 2 ≤ 1 := by
    have hNonneg : 0 ≤ 1 - s :=
      (by ring1 : (0 : Rational) = 1 - 1).trans_le (Arithmetic.sub_le_sub_direct (Basic.le_refl 1) hs.2)
    have hLe1 : 1 - s ≤ 1 := (Arithmetic.sub_le_sub_direct (Basic.le_refl 1) hs.1).trans_eq (by ring1)
    exact (Arithmetic.pow_le_pow_direct hNonneg hLe1 2).trans_eq (by ring1)
  have h2 : s ^ 2 ≤ 1 := (Arithmetic.pow_le_pow_direct hs.1 hs.2 2).trans_eq (by ring1)
  have hN1 : normSq (Path.ofCoordinate (1 - s) * v1) ≤ normSq v1 := by
    rw [normSq_mul]
    have hOf : normSq (Path.ofCoordinate (1 - s)) = (1 - s) ^ 2 := by
      change (1 - s) ^ 2 + 0 ^ 2 = (1 - s) ^ 2; ring1
    rw [hOf]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct h1 (normSq_nonneg v1)).trans_eq (by ring1)
  have hN2 : normSq (Path.ofCoordinate s * v2) ≤ normSq v2 := by
    rw [normSq_mul]
    have hOf : normSq (Path.ofCoordinate s) = s ^ 2 := by
      change s ^ 2 + 0 ^ 2 = s ^ 2; ring1
    rw [hOf]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct h2 (normSq_nonneg v2)).trans_eq (by ring1)
  exact (normSq_add_le_two _ _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct hN1 hN2) (by decide : (0 : Rational) ≤ 2))

/-- Convex-box 2D grid homotopy bound between two polylines `u, t : Fin (n + 1) → Canonical` inside `box`. -/
public theorem gridHomotopy_normSq_le {p0 q0 : CoefficientPolynomial} {box : Box}
    (left0 : DensePrimitive p0 box) (right0 : DensePrimitive q0 box)
    (pS qS : Canonical → Canonical) {coeffBound remBound M eps stepSq : Rational}
    (coeffOk : ∀ z, box.Contains z → max (normSq (p0.eval z)) (normSq (q0.eval z)) ≤ coeffBound)
    (remOk : max left0.remainderBound right0.remainderBound ≤ remBound)
    (mNonneg : 0 ≤ M) (epsNonneg : 0 ≤ eps) (stepNonneg : 0 ≤ stepSq)
    (lipPS : ∀ {u v}, box.Contains u → box.Contains v → normSq (pS v - pS u) ≤ M * normSq (v - u))
    (lipQS : ∀ {u v}, box.Contains u → box.Contains v → normSq (qS v - qS u) ≤ M * normSq (v - u))
    (lipP0 : ∀ {u v}, box.Contains u → box.Contains v →
      normSq (left0.value.eval v - left0.value.eval u) ≤ M * normSq (v - u))
    (lipQ0 : ∀ {u v}, box.Contains u → box.Contains v →
      normSq (right0.value.eval v - right0.value.eval u) ≤ M * normSq (v - u))
    (gapP : ∀ {u v}, box.Contains u → box.Contains v →
      normSq ((pS v - pS u) - (left0.value.eval v - left0.value.eval u)) ≤ eps * normSq (v - u))
    (gapQ : ∀ {u v}, box.Contains u → box.Contains v →
      normSq ((qS v - qS u) - (right0.value.eval v - right0.value.eval u)) ≤ eps * normSq (v - u))
    {n : Nat} (u t : Fin (n + 1) → Canonical)
    (uIn : ∀ k, box.Contains (u k)) (tIn : ∀ k, box.Contains (t k))
    (uStep : ∀ r : Fin n, normSq (u r.succ - u r.castSucc) ≤ stepSq)
    (tStep : ∀ r : Fin n, normSq (t r.succ - t r.castSucc) ≤ stepSq)
    (m : Nat)
    (hCellUnit : 8 * (stepSq + quarterRadius box.diagonalSq m) ≤ 1) :
    let pairS (z : Canonical) : PrimitivePoint := ⟨pS z, qS z⟩
    let gS (z : Canonical) : PrimitivePoint := (pairS z).sub (pairS (u 0))
    let factor := 16 * (2 * coeffBound * remBound + remBound ^ 2)
    let cellDiam := 8 * (stepSq + quarterRadius box.diagonalSq m)
    normSq (sumFin (fun r : Fin n => edgeArea (gS (u r.castSucc)) (gS (u r.succ))) -
      sumFin (fun r : Fin n => edgeArea (gS (t r.castSucc)) (gS (t r.succ)))) ≤
      3 * ((((2 ^ m : Nat) : Rational) ^ 2 * ((n : Rational) ^ 2 *
          (4 * (2 * (factor * cellDiam ^ 3) + 32 * M * eps * cellDiam ^ 2)))) +
        4 * M ^ 2 * box.diagonalSq * normSq (t (Fin.last n) - u (Fin.last n)) +
        4 * M ^ 2 * box.diagonalSq * normSq (t 0 - u 0)) := by
  intro pairS gS factor cellDiam
  let p (j : Fin (2 ^ m + 1)) (r : Fin (n + 1)) : Canonical := dyadicPoint (u r) (t r) m j
  have pIn (j : Fin (2 ^ m + 1)) (r : Fin (n + 1)) : box.Contains (p j r) :=
    dyadicPoint_in_box (uIn r) (tIn r) m j
  have hCellNonneg : 0 ≤ cellDiam :=
    Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg stepNonneg (quarterRadius_nonneg box.diagonalSq_nonneg m))
  have hQNonneg : 0 ≤ quarterRadius box.diagonalSq m := quarterRadius_nonneg box.diagonalSq_nonneg m
  have hVert (j : Fin (2 ^ m)) (r : Fin (n + 1)) :
      normSq (p j.succ r - p j.castSucc r) ≤ quarterRadius box.diagonalSq m := by
    rw [dyadicPoint_step_normSq, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (box.normSq_sub_le_diagonalSq (tIn r) (uIn r)) (Arithmetic.pow_nonneg_direct (by decide) m)
  have hHoriz (j : Fin (2 ^ m + 1)) (r : Fin n) :
      normSq (p j r.succ - p j r.castSucc) ≤ 4 * stepSq := by
    let s : Rational := (j.val : Rational) * (1 / 2 : Rational) ^ m
    have hs := dyadicParam_unit m j
    have hEq : p j r.succ - p j r.castSucc =
        Path.ofCoordinate (1 - s) * (u r.succ - u r.castSucc) +
          Path.ofCoordinate s * (t r.succ - t r.castSucc) := by
      unfold p dyadicPoint Affine.line
      rw [ofCoordinate_sub, ofCoordinate_one]
      change (u r.succ + Path.ofCoordinate s * (t r.succ - u r.succ)) -
          (u r.castSucc + Path.ofCoordinate s * (t r.castSucc - u r.castSucc)) =
        (1 - Path.ofCoordinate s) * (u r.succ - u r.castSucc) +
          Path.ofCoordinate s * (t r.succ - t r.castSucc)
      ring1
    rw [hEq]
    exact (convex_comb_normSq_le _ _ hs).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (uStep r) (tStep r)) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))
  have hTriBound {a b c : Canonical} (tri : BoxTriangleDiameter box a b c cellDiam) :
      normSq (triangleWedgeArea (gS a) (gS b) (gS c)) ≤
        2 * (factor * cellDiam ^ 3) + 32 * M * eps * cellDiam ^ 2 := by
    have hShift : triangleWedgeArea (gS a) (gS b) (gS c) =
        triangleWedgeArea (pairS a) (pairS b) (pairS c) := by
      unfold gS triangleWedgeArea PrimitivePoint.sub; ring1
    rw [hShift]
    have hDiff := triangleWedgeArea_approx_diff_normSq_le pS qS left0.value.eval right0.value.eval
      mNonneg epsNonneg hCellNonneg lipPS lipQS lipP0 lipQ0 gapP gapQ tri
    have hRef := dyadicTriangleBoundaryWedge_normSq_le left0 right0 coeffOk remOk hCellNonneg hCellUnit tri 0
    dsimp only at hRef
    rw [dyadicTriangleBoundaryWedge_zero] at hRef
    have hQ0 : quarterRadius (factor * cellDiam ^ 3) 0 = factor * cellDiam ^ 3 :=
      (quarterRadius_eq_mul_pow _ 0).trans (Data.Rat.Fraction.Field.mul_one_direct _)
    rw [hQ0] at hRef
    have hSplit : triangleWedgeArea (pairS a) (pairS b) (pairS c) =
        triangleWedgeArea ⟨left0.value.eval a, right0.value.eval a⟩
          ⟨left0.value.eval b, right0.value.eval b⟩ ⟨left0.value.eval c, right0.value.eval c⟩ +
        (triangleWedgeArea (pairS a) (pairS b) (pairS c) -
          triangleWedgeArea ⟨left0.value.eval a, right0.value.eval a⟩
            ⟨left0.value.eval b, right0.value.eval b⟩ ⟨left0.value.eval c, right0.value.eval c⟩) := by ring1
    rw [hSplit]
    exact (normSq_add_le_two _ _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct hRef hDiff) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))
  have hStepLeCell : 4 * stepSq ≤ cellDiam := by
    have h1 : 4 * stepSq ≤ 8 * stepSq :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) stepNonneg
    have h2 : 8 * stepSq ≤ 8 * (stepSq + quarterRadius box.diagonalSq m) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        ((by ring1 : stepSq = stepSq + 0).trans_le (Arithmetic.add_le_add_direct (Basic.le_refl _) hQNonneg))
        (by decide)
    exact h1.trans h2
  have hQLeCell : quarterRadius box.diagonalSq m ≤ cellDiam := by
    have h1 : quarterRadius box.diagonalSq m ≤ 8 * quarterRadius box.diagonalSq m :=
      (by ring1 : quarterRadius box.diagonalSq m = 1 * quarterRadius box.diagonalSq m).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) hQNonneg)
    have h2 : 8 * quarterRadius box.diagonalSq m ≤ 8 * (stepSq + quarterRadius box.diagonalSq m) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        ((by ring1 : quarterRadius box.diagonalSq m = 0 + quarterRadius box.diagonalSq m).trans_le
          (Arithmetic.add_le_add_direct stepNonneg (Basic.le_refl _)))
        (by decide)
    exact h1.trans h2
  have hCell (j : Fin (2 ^ m)) (r : Fin n) :
      normSq (triangleWedgeArea (gS (p j.castSucc r.castSucc)) (gS (p j.castSucc r.succ)) (gS (p j.succ r.succ)) +
        triangleWedgeArea (gS (p j.castSucc r.castSucc)) (gS (p j.succ r.succ)) (gS (p j.succ r.castSucc))) ≤
        4 * (2 * (factor * cellDiam ^ 3) + 32 * M * eps * cellDiam ^ 2) := by
    have hH1 : normSq (p j.castSucc r.succ - p j.castSucc r.castSucc) ≤ cellDiam :=
      (hHoriz j.castSucc r).trans hStepLeCell
    have hH2 : normSq (p j.succ r.castSucc - p j.succ r.succ) ≤ cellDiam :=
      (normSq_sub_symm _ _).trans_le ((hHoriz j.succ r).trans hStepLeCell)
    have hV1 : normSq (p j.succ r.succ - p j.castSucc r.succ) ≤ cellDiam :=
      (hVert j r.succ).trans hQLeCell
    have hV2 : normSq (p j.castSucc r.castSucc - p j.succ r.castSucc) ≤ cellDiam :=
      (normSq_sub_symm _ _).trans_le ((hVert j r.castSucc).trans hQLeCell)
    have hDiag : normSq (p j.succ r.succ - p j.castSucc r.castSucc) ≤ cellDiam := by
      have hSplit : p j.succ r.succ - p j.castSucc r.castSucc =
          (p j.succ r.succ - p j.castSucc r.succ) + (p j.castSucc r.succ - p j.castSucc r.castSucc) := by ring1
      rw [hSplit]
      exact (normSq_add_le_two _ _).trans
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct (hVert j r.succ) (hHoriz j.castSucc r)) (by decide)).trans
          (by
            have hGap : 0 ≤ 6 * quarterRadius box.diagonalSq m := Arithmetic.mul_nonneg_direct (by decide) hQNonneg
            have hAdd := Arithmetic.add_le_add_right_direct hGap (2 * (quarterRadius box.diagonalSq m + 4 * stepSq))
            exact ((by ring1 : 2 * (quarterRadius box.diagonalSq m + 4 * stepSq) =
              0 + 2 * (quarterRadius box.diagonalSq m + 4 * stepSq)).trans_le hAdd).trans_eq (by ring1)))
    have t1 : BoxTriangleDiameter box (p j.castSucc r.castSucc) (p j.castSucc r.succ) (p j.succ r.succ) cellDiam :=
      ⟨⟨pIn _ _, hH1⟩, ⟨pIn _ _, hV1⟩, ⟨pIn _ _, (normSq_sub_symm _ _).trans_le hDiag⟩⟩
    have t2 : BoxTriangleDiameter box (p j.castSucc r.castSucc) (p j.succ r.succ) (p j.succ r.castSucc) cellDiam :=
      ⟨⟨pIn _ _, hDiag⟩, ⟨pIn _ _, hH2⟩, ⟨pIn _ _, hV2⟩⟩
    exact (normSq_add_le_two _ _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (hTriBound t1) (hTriBound t2)) (by decide)).trans_eq (by ring1))
  have hGridSum : normSq (sumFin (fun j : Fin (2 ^ m) => sumFin (fun r : Fin n =>
      triangleWedgeArea (gS (p j.castSucc r.castSucc)) (gS (p j.castSucc r.succ)) (gS (p j.succ r.succ)) +
      triangleWedgeArea (gS (p j.castSucc r.castSucc)) (gS (p j.succ r.succ)) (gS (p j.succ r.castSucc))))) ≤
      ((2 ^ m : Nat) : Rational) ^ 2 * ((n : Rational) ^ 2 *
        (4 * (2 * (factor * cellDiam ^ 3) + 32 * M * eps * cellDiam ^ 2))) :=
    normSq_sumFin_le _ _ fun j => normSq_sumFin_le _ _ fun r => hCell j r
  have hVertEdge (idx : Fin (n + 1)) :
      normSq (sumFin (fun j : Fin (2 ^ m) => edgeArea (gS (p j.castSucc idx)) (gS (p j.succ idx)))) ≤
        4 * M ^ 2 * box.diagonalSq * normSq (t idx - u idx) := by
    have hEachJ (j : Fin (2 ^ m)) :
        normSq (edgeArea (gS (p j.castSucc idx)) (gS (p j.succ idx))) ≤
          4 * M ^ 2 * box.diagonalSq * quarterRadius (normSq (t idx - u idx)) m := by
      rw [edgeArea_eq_increment]
      have hPL : normSq (gS (p j.castSucc idx)).left ≤ M * box.diagonalSq :=
        (lipPS (uIn 0) (pIn j.castSucc idx)).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct
            (box.normSq_sub_le_diagonalSq (pIn j.castSucc idx) (uIn 0)) mNonneg)
      have hPR : normSq (gS (p j.castSucc idx)).right ≤ M * box.diagonalSq :=
        (lipQS (uIn 0) (pIn j.castSucc idx)).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct
            (box.normSq_sub_le_diagonalSq (pIn j.castSucc idx) (uIn 0)) mNonneg)
      have hStepL : normSq ((gS (p j.succ idx)).left - (gS (p j.castSucc idx)).left) ≤
          M * quarterRadius (normSq (t idx - u idx)) m := by
        have hEq : (gS (p j.succ idx)).left - (gS (p j.castSucc idx)).left =
            pS (p j.succ idx) - pS (p j.castSucc idx) := by unfold gS PrimitivePoint.sub; ring1
        rw [hEq]
        exact (lipPS (pIn j.castSucc idx) (pIn j.succ idx)).trans_eq
          (congrArg (M * ·) (dyadicPoint_step_normSq (u idx) (t idx) m j))
      have hStepR : normSq ((gS (p j.succ idx)).right - (gS (p j.castSucc idx)).right) ≤
          M * quarterRadius (normSq (t idx - u idx)) m := by
        have hEq : (gS (p j.succ idx)).right - (gS (p j.castSucc idx)).right =
            qS (p j.succ idx) - qS (p j.castSucc idx) := by unfold gS PrimitivePoint.sub; ring1
        rw [hEq]
        exact (lipQS (pIn j.castSucc idx) (pIn j.succ idx)).trans_eq
          (congrArg (M * ·) (dyadicPoint_step_normSq (u idx) (t idx) m j))
      have hSub (x y : Canonical) : normSq (x - y) ≤ 2 * (normSq x + normSq y) := by
        have hE : x - y = x + (-y) := by ring1
        rw [hE]
        exact (normSq_add_le_two x (-y)).trans_eq (by rw [normSq_neg])
      have hMDiagNonneg : 0 ≤ M * box.diagonalSq :=
        Arithmetic.mul_nonneg_direct mNonneg box.diagonalSq_nonneg
      have hT1 : normSq ((gS (p j.castSucc idx)).left * ((gS (p j.succ idx)).right - (gS (p j.castSucc idx)).right)) ≤
          M ^ 2 * box.diagonalSq * quarterRadius (normSq (t idx - u idx)) m := by
        rw [normSq_mul]
        exact (Arithmetic.mul_le_mul_direct hPL hStepR (normSq_nonneg _) hMDiagNonneg).trans_eq (by ring1)
      have hT2 : normSq ((gS (p j.castSucc idx)).right * ((gS (p j.succ idx)).left - (gS (p j.castSucc idx)).left)) ≤
          M ^ 2 * box.diagonalSq * quarterRadius (normSq (t idx - u idx)) m := by
        rw [normSq_mul]
        exact (Arithmetic.mul_le_mul_direct hPR hStepL (normSq_nonneg _) hMDiagNonneg).trans_eq (by ring1)
      exact (hSub _ _).trans
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hT1 hT2) (by decide)).trans_eq
          (by ring1))
    refine (normSq_sumFin_le _ _ hEachJ).trans_eq ?_
    rw [quarterRadius_eq_mul_pow]
    calc
      ((2 ^ m : Nat) : Rational) ^ 2 * (4 * M ^ 2 * box.diagonalSq * (normSq (t idx - u idx) * (1 / 4 : Rational) ^ m))
        = (((2 ^ m : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ m) *
            (4 * M ^ 2 * box.diagonalSq * normSq (t idx - u idx)) := by ring1
      _ = 1 * (4 * M ^ 2 * box.diagonalSq * normSq (t idx - u idx)) := by rw [pow_two_sq_mul_quarter_pow m]
      _ = 4 * M ^ 2 * box.diagonalSq * normSq (t idx - u idx) := by ring1
  have hTele := gridHomotopy_telescope gS n (2 ^ m) p
  have hTop : sumFin (fun r : Fin n => edgeArea (gS (p 0 r.castSucc)) (gS (p 0 r.succ))) =
      sumFin (fun r : Fin n => edgeArea (gS (u r.castSucc)) (gS (u r.succ))) :=
    sumFin_congr fun r => by dsimp only [p]; rw [dyadicPoint_zero, dyadicPoint_zero]
  have hBot : sumFin (fun r : Fin n =>
      edgeArea (gS (p (Fin.last (2 ^ m)) r.castSucc)) (gS (p (Fin.last (2 ^ m)) r.succ))) =
      sumFin (fun r : Fin n => edgeArea (gS (t r.castSucc)) (gS (t r.succ))) :=
    sumFin_congr fun r => by dsimp only [p]; rw [dyadicPoint_last, dyadicPoint_last]
  have hRearrange :
      sumFin (fun r : Fin n => edgeArea (gS (u r.castSucc)) (gS (u r.succ))) -
      sumFin (fun r : Fin n => edgeArea (gS (t r.castSucc)) (gS (t r.succ))) =
      sumFin (fun j : Fin (2 ^ m) => sumFin (fun r : Fin n =>
        triangleWedgeArea (gS (p j.castSucc r.castSucc)) (gS (p j.castSucc r.succ)) (gS (p j.succ r.succ)) +
        triangleWedgeArea (gS (p j.castSucc r.castSucc)) (gS (p j.succ r.succ)) (gS (p j.succ r.castSucc)))) +
      (-(sumFin (fun j : Fin (2 ^ m) => edgeArea (gS (p j.castSucc (Fin.last n))) (gS (p j.succ (Fin.last n)))))) +
      sumFin (fun j : Fin (2 ^ m) => edgeArea (gS (p j.castSucc 0)) (gS (p j.succ 0))) := by
    rw [hTele, hTop, hBot]; ring1
  rw [hRearrange]
  refine (normSq_three_sum_le_local _ _ _).trans ?_
  rw [normSq_neg]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hGridSum (hVertEdge (Fin.last n))) (hVertEdge 0))
    (by decide : (0 : Rational) ≤ 3)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
