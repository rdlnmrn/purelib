module

public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Dyadic subdivision Stokes identities and cross-chart lens bounds

Extends `SubdividedWedge` with shift-invariance of the edge-subdivision defect,
exact decomposition of coarse `triangleWedgeArea` into subdivided face wedges
minus paired edge defects, uniform segment-refinement bounds, and convex-box
quad-strip lens bounds for cross-chart transitions.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy.AffineTriangle
  (segmentMidpoint segmentMidpoint_normSq_left segmentMidpoint_normSq_right segmentMidpoint_reverse)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
  (BoxTriangleDiameter dyadicEdgeWedge dyadicEdgeWedge_reverse dyadicTriangleBoundaryWedge
    dyadicTriangleBoundaryWedge_normSq_le dyadicTriangleBoundaryWedge_succ dyadicTriangleBoundaryWedge_zero)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea triangleWedgeArea)

/-- Constant shift formula for `edgeArea`. -/
private theorem edgeArea_add_shift (p q s : PrimitivePoint) :
    edgeArea (p.add s) (q.add s) =
      edgeArea p q + (s.left * (q.right - p.right) - s.right * (q.left - p.left)) := by
  unfold edgeArea PrimitivePoint.add
  ring1

/-- Constant shift formula for `dyadicEdgeWedge` at any subdivision depth. -/
public theorem dyadicEdgeWedge_add_shift (read : Canonical → PrimitivePoint)
    (s : PrimitivePoint) (a b : Canonical) (d : Nat) :
    dyadicEdgeWedge (fun z => (read z).add s) a b d =
      dyadicEdgeWedge read a b d +
        (s.left * ((read b).right - (read a).right) - s.right * ((read b).left - (read a).left)) := by
  induction d generalizing a b with
  | zero => exact edgeArea_add_shift (read a) (read b) s
  | succ d ih =>
    let m := segmentMidpoint a b
    change dyadicEdgeWedge (fun z => (read z).add s) a m d +
        dyadicEdgeWedge (fun z => (read z).add s) m b d = _
    rw [ih a m, ih m b]
    change (dyadicEdgeWedge read a m d + _) + (dyadicEdgeWedge read m b d + _) =
      (dyadicEdgeWedge read a m d + dyadicEdgeWedge read m b d) + _
    ring1

/-- The subdivision defect `dyadicEdgeWedge - edgeArea` is invariant under adding any constant shift. -/
public theorem dyadicEdgeWedge_sub_coarse_add_shift (read : Canonical → PrimitivePoint)
    (s : PrimitivePoint) (a b : Canonical) (d : Nat) :
    dyadicEdgeWedge (fun z => (read z).add s) a b d - edgeArea ((read a).add s) ((read b).add s) =
      dyadicEdgeWedge read a b d - edgeArea (read a) (read b) := by
  rw [dyadicEdgeWedge_add_shift, edgeArea_add_shift]
  ring1

/-- Subtracting a `PrimitivePoint` equals adding its negation. -/
private theorem sub_eq_add_neg (p q : PrimitivePoint) :
    p.sub q = p.add (PrimitivePoint.zero.sub q) := by
  unfold PrimitivePoint.sub PrimitivePoint.add PrimitivePoint.zero
  exact congrArg₂ PrimitivePoint.mk (by ring1) (by ring1)

/-- Centering a reader at the start endpoint reduces `dyadicEdgeWedge` to the subdivision defect. -/
public theorem dyadicEdgeWedge_sub_start_eq (read : Canonical → PrimitivePoint)
    (a b : Canonical) (d : Nat) :
    dyadicEdgeWedge (fun z => (read z).sub (read a)) a b d =
      dyadicEdgeWedge read a b d - edgeArea (read a) (read b) := by
  have hFun : ∀ z, (read z).sub (read a) = (read z).add (PrimitivePoint.zero.sub (read a)) :=
    fun z => sub_eq_add_neg (read z) (read a)
  have hCongr : dyadicEdgeWedge (fun z => (read z).sub (read a)) a b d =
      dyadicEdgeWedge (fun z => (read z).add (PrimitivePoint.zero.sub (read a))) a b d := by
    induction d generalizing a b with
    | zero =>
      unfold dyadicEdgeWedge
      rw [hFun a, hFun b]
    | succ d ih =>
      change dyadicEdgeWedge (fun z => (read z).sub (read a)) a (segmentMidpoint a b) d +
          dyadicEdgeWedge (fun z => (read z).sub (read a)) (segmentMidpoint a b) b d =
        dyadicEdgeWedge (fun z => (read z).add (PrimitivePoint.zero.sub (read a))) a (segmentMidpoint a b) d +
          dyadicEdgeWedge (fun z => (read z).add (PrimitivePoint.zero.sub (read a))) (segmentMidpoint a b) b d
      have h1 : ∀ u v, dyadicEdgeWedge (fun z => (read z).sub (read a)) u v d =
          dyadicEdgeWedge (fun z => (read z).add (PrimitivePoint.zero.sub (read a))) u v d := by
        clear ih
        induction d with
        | zero => intro u v; unfold dyadicEdgeWedge; rw [hFun u, hFun v]
        | succ k ihk =>
          intro u v
          change dyadicEdgeWedge _ u (segmentMidpoint u v) k + dyadicEdgeWedge _ (segmentMidpoint u v) v k =
            dyadicEdgeWedge _ u (segmentMidpoint u v) k + dyadicEdgeWedge _ (segmentMidpoint u v) v k
          rw [ihk u (segmentMidpoint u v), ihk (segmentMidpoint u v) v]
      rw [h1 a (segmentMidpoint a b), h1 (segmentMidpoint a b) b]
  have hZeroStart : edgeArea ((read a).add (PrimitivePoint.zero.sub (read a)))
      ((read b).add (PrimitivePoint.zero.sub (read a))) = 0 := by
    unfold edgeArea PrimitivePoint.add PrimitivePoint.sub PrimitivePoint.zero
    ring1
  have hInv := dyadicEdgeWedge_sub_coarse_add_shift read (PrimitivePoint.zero.sub (read a)) a b d
  rw [hZeroStart] at hInv
  calc
    dyadicEdgeWedge (fun z => (read z).sub (read a)) a b d
      = dyadicEdgeWedge (fun z => (read z).add (PrimitivePoint.zero.sub (read a))) a b d - 0 := by
          rw [hCongr]; ring1
    _ = dyadicEdgeWedge read a b d - edgeArea (read a) (read b) := hInv

/-- Pointwise equal readers produce equal `dyadicEdgeWedge` at every depth. -/
public theorem dyadicEdgeWedge_congr {r1 r2 : Canonical → PrimitivePoint}
    (hEq : ∀ z, r1 z = r2 z) (a b : Canonical) (d : Nat) :
    dyadicEdgeWedge r1 a b d = dyadicEdgeWedge r2 a b d := by
  induction d generalizing a b with
  | zero => unfold dyadicEdgeWedge; rw [hEq a, hEq b]
  | succ d ih =>
    change dyadicEdgeWedge r1 a (segmentMidpoint a b) d + dyadicEdgeWedge r1 (segmentMidpoint a b) b d =
      dyadicEdgeWedge r2 a (segmentMidpoint a b) d + dyadicEdgeWedge r2 (segmentMidpoint a b) b d
    rw [ih a (segmentMidpoint a b), ih (segmentMidpoint a b) b]

/-- Centering at the finish endpoint yields the exact same `dyadicEdgeWedge` as centering at the start endpoint. -/
public theorem dyadicEdgeWedge_sub_start_eq_sub_finish (read : Canonical → PrimitivePoint)
    (a b : Canonical) (d : Nat) :
    dyadicEdgeWedge (fun z => (read z).sub (read a)) a b d =
      dyadicEdgeWedge (fun z => (read z).sub (read b)) a b d := by
  have hStart := dyadicEdgeWedge_sub_start_eq read a b d
  have hFin : dyadicEdgeWedge (fun z => (read z).sub (read b)) a b d =
      dyadicEdgeWedge read a b d - edgeArea (read a) (read b) := by
    have hCongr := dyadicEdgeWedge_congr (fun z => sub_eq_add_neg (read z) (read b)) a b d
    have hZeroEnd : edgeArea ((read a).add (PrimitivePoint.zero.sub (read b)))
        ((read b).add (PrimitivePoint.zero.sub (read b))) = 0 := by
      unfold edgeArea PrimitivePoint.add PrimitivePoint.sub PrimitivePoint.zero
      ring1
    have hInv := dyadicEdgeWedge_sub_coarse_add_shift read (PrimitivePoint.zero.sub (read b)) a b d
    rw [hZeroEnd] at hInv
    calc
      dyadicEdgeWedge (fun z => (read z).sub (read b)) a b d
        = dyadicEdgeWedge (fun z => (read z).add (PrimitivePoint.zero.sub (read b))) a b d - 0 := by
            rw [hCongr]; ring1
      _ = dyadicEdgeWedge read a b d - edgeArea (read a) (read b) := hInv
  exact hStart.trans hFin.symm

/-- Exact decomposition of coarse `triangleWedgeArea` into the subdivided boundary minus its three edge defects. -/
public theorem triangleWedgeArea_eq_dyadicBoundary_sub_edges (read : Canonical → PrimitivePoint)
    (a b c : Canonical) (d : Nat) :
    triangleWedgeArea (read a) (read b) (read c) =
      dyadicTriangleBoundaryWedge read a b c d -
        (dyadicEdgeWedge (fun z => (read z).sub (read a)) a b d +
         dyadicEdgeWedge (fun z => (read z).sub (read b)) b c d +
         dyadicEdgeWedge (fun z => (read z).sub (read c)) c a d) := by
  rw [dyadicEdgeWedge_sub_start_eq read a b d,
    dyadicEdgeWedge_sub_start_eq read b c d,
    dyadicEdgeWedge_sub_start_eq read c a d]
  unfold dyadicTriangleBoundaryWedge triangleWedgeArea edgeArea
  ring1

/-- Norm-squared bound on a nested pair sum `(a + b) + (c + d)`. -/
private theorem normSq_pair_sum_le (a b c d : Canonical) :
    normSq ((a + b) + (c + d)) ≤ 4 * (normSq a + normSq b + normSq c + normSq d) := by
  have h1 := normSq_add_le_two (a + b) (c + d)
  have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (normSq_add_le_two a b) (normSq_add_le_two c d)) (by decide : (0 : Rational) ≤ 2)
  exact h1.trans (h2.trans_eq (by ring1))

/-- Quarter scaling helper `(1/4) * x ≤ y / 4` from `x ≤ y`. -/
private theorem quarter_mul_le_div {x y : Rational} (h : x ≤ y) : (1 / 4 : Rational) * x ≤ y / 4 := by
  have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct h (by decide : (0 : Rational) ≤ 1 / 4)
  exact h1.trans_eq (by
    rw [Data.Rat.Fraction.Field.div_eq_mul_inv_direct, Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Unconditional dyadic triangle boundary wedge bound for arbitrary `diamSq ≥ 0` (removing `diamSq ≤ 1`). -/
public theorem dyadicTriangleBoundaryWedge_normSq_le_any {p q : CoefficientPolynomial} {box : Box}
    (left : DensePrimitive p box) (right : DensePrimitive q box)
    {coeffBound remBound diamSq : Rational}
    (coeffOk : ∀ z, box.Contains z → max (normSq (p.eval z)) (normSq (q.eval z)) ≤ coeffBound)
    (remOk : max left.remainderBound right.remainderBound ≤ remBound)
    (diamNonneg : 0 ≤ diamSq)
    {first second third : Canonical}
    (tri : BoxTriangleDiameter box first second third diamSq)
    (d : Nat) :
    let pair (point : Canonical) : PrimitivePoint := ⟨left.value.eval point, right.value.eval point⟩
    let factor := 16 * (2 * coeffBound * remBound + remBound ^ 2)
    let base := (Selection.build diamSq diamNonneg 0 1 (by decide)).stage
    normSq (dyadicTriangleBoundaryWedge pair first second third (base + d)) ≤
      quarterRadius ((4 : Rational) ^ (2 * base) * factor) d := by
  intro pair factor base
  have hBaseLe : quarterRadius diamSq base ≤ 1 :=
    (Selection.build diamSq diamNonneg 0 1 (by decide)).accurate.le
  have hHelper : ∀ (k : Nat) {D : Rational} (hD : 0 ≤ D)
      {a b c : Canonical} (hTri : BoxTriangleDiameter box a b c D),
      quarterRadius D k ≤ 1 →
      normSq (dyadicTriangleBoundaryWedge pair a b c (k + d)) ≤
        quarterRadius ((4 : Rational) ^ (2 * k) * factor) d := by
    intro k
    induction k with
    | zero =>
      intro D hD a b c hTri hQ0
      have hD1 : D ≤ 1 := by
        have hEq : quarterRadius D 0 = D :=
          (quarterRadius_eq_mul_pow D 0).trans (Data.Rat.Fraction.Field.mul_one_direct D)
        exact hEq ▸ hQ0
      rw [Nat.zero_add]
      have hB := dyadicTriangleBoundaryWedge_normSq_le left right coeffOk remOk hD hD1 hTri d
      have hCoeffNonneg : 0 ≤ coeffBound :=
        ((normSq_nonneg _).trans (Basic.le_max_left _ _)).trans (coeffOk a hTri.firstInside)
      have hRemNonneg : 0 ≤ remBound :=
        (left.remainderBound_nonnegative.trans (Basic.le_max_left _ _)).trans remOk
      have hFactorNonneg : 0 ≤ factor :=
        Arithmetic.mul_nonneg_direct (by decide)
          (add_nonneg (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) hCoeffNonneg) hRemNonneg)
            (Arithmetic.sq_nonneg_direct remBound))
      have hD3 : D ^ 3 ≤ 1 := by
        have h1 : D ^ 2 ≤ 1 := (Arithmetic.pow_le_pow_direct hD hD1 2).trans_eq (by ring1)
        exact (Arithmetic.pow_le_pow_direct hD hD1 3).trans_eq (by ring1)
      have hScaleLe : factor * D ^ 3 ≤ (4 : Rational) ^ (2 * 0) * factor := by
        have hOne : (4 : Rational) ^ (2 * 0) * factor = factor * 1 := by ring1
        rw [hOne]
        exact Arithmetic.mul_le_mul_of_nonneg_left_direct hD3 hFactorNonneg
      refine hB.trans ?_
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      exact Arithmetic.mul_le_mul_of_nonneg_right_direct hScaleLe (Arithmetic.pow_nonneg_direct (by decide) d)
    | succ k ih =>
      intro D hD a b c hTri hQk
      have hD4Nonneg : 0 ≤ D / 4 := Field.div_nonneg_direct hD (by decide)
      have hQD4 : quarterRadius (D / 4) k ≤ 1 := by
        have hEq : quarterRadius (D / 4) k = quarterRadius D (k + 1) := by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, pow_succ,
            Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
          have hInv : (4 : Rational)⁻¹ = 1 / 4 := by decide +kernel
          rw [hInv]; ring1
        exact hEq ▸ hQk
      have hAdd : k + 1 + d = (k + d) + 1 := by omega0
      rw [hAdd, dyadicTriangleBoundaryWedge_succ]
      let ab := segmentMidpoint a b
      let bc := segmentMidpoint b c
      let ca := segmentMidpoint c a
      have abIn : box.Contains ab := Geometry.Rational.Box.contains_line hTri.firstInside hTri.secondInside (by decide)
      have bcIn : box.Contains bc := Geometry.Rational.Box.contains_line hTri.secondInside hTri.thirdInside (by decide)
      have caIn : box.Contains ca := Geometry.Rational.Box.contains_line hTri.thirdInside hTri.firstInside (by decide)
      have hSide (u v : Canonical) (huv : normSq (v - u) ≤ D) :
          normSq (segmentMidpoint u v - u) ≤ D / 4 ∧ normSq (v - segmentMidpoint u v) ≤ D / 4 :=
        ⟨(segmentMidpoint_normSq_left u v).trans_le (quarter_mul_le_div huv),
         (segmentMidpoint_normSq_right u v).trans_le (quarter_mul_le_div huv)⟩
      have hPar (u v w : Canonical) (hvw : normSq (w - v) ≤ D) :
          normSq (segmentMidpoint u w - segmentMidpoint u v) ≤ D / 4 :=
        (Integration.Energy.AffineTriangle.segmentMidpoint_normSq_parallel u w v).trans_le (quarter_mul_le_div hvw)
      have t1 : BoxTriangleDiameter box a ab ca (D / 4) :=
        ⟨⟨hTri.firstInside, (hSide a b hTri.firstBound).1⟩,
          ⟨abIn, (congrArg (fun m => normSq (m - ab)) (segmentMidpoint_reverse a c)).trans_le
            (hPar a b c hTri.secondBound)⟩,
          ⟨caIn, (hSide c a hTri.thirdBound).2⟩⟩
      have t2 : BoxTriangleDiameter box ab b bc (D / 4) :=
        ⟨⟨abIn, (hSide a b hTri.firstBound).2⟩,
          ⟨hTri.secondInside, (hSide b c hTri.secondBound).1⟩,
          ⟨bcIn, (congrArg (fun m => normSq (m - bc)) (segmentMidpoint_reverse b a)).trans_le
            (hPar b c a hTri.thirdBound)⟩⟩
      have t3 : BoxTriangleDiameter box ca bc c (D / 4) :=
        ⟨⟨caIn, (congrArg (fun m => normSq (m - ca)) (segmentMidpoint_reverse c b)).trans_le
            (hPar c a b hTri.firstBound)⟩,
          ⟨bcIn, (hSide b c hTri.secondBound).2⟩,
          ⟨hTri.thirdInside, (hSide c a hTri.thirdBound).1⟩⟩
      have t4 : BoxTriangleDiameter box ab bc ca (D / 4) :=
        ⟨⟨abIn, (congrArg (fun m => normSq (bc - m)) (segmentMidpoint_reverse b a)).trans_le
            (hPar b a c ((normSq_sub_symm c a).trans_le hTri.thirdBound))⟩,
          ⟨bcIn, (congrArg (fun m => normSq (ca - m)) (segmentMidpoint_reverse c b)).trans_le
            (hPar c b a ((normSq_sub_symm a b).trans_le hTri.firstBound))⟩,
          ⟨caIn, (congrArg (fun m => normSq (ab - m)) (segmentMidpoint_reverse a c)).trans_le
            (hPar a c b ((normSq_sub_symm b c).trans_le hTri.secondBound))⟩⟩
      have b1 := ih hD4Nonneg t1 hQD4
      have b2 := ih hD4Nonneg t2 hQD4
      have b3 := ih hD4Nonneg t3 hQD4
      have b4 := ih hD4Nonneg t4 hQD4
      have hSum4 := normSq_pair_sum_le
        (dyadicTriangleBoundaryWedge pair a ab ca (k + d))
        (dyadicTriangleBoundaryWedge pair ab b bc (k + d))
        (dyadicTriangleBoundaryWedge pair ca bc c (k + d))
        (dyadicTriangleBoundaryWedge pair ab bc ca (k + d))
      refine hSum4.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct b1 b2) b3) b4)
        (by decide : (0 : Rational) ≤ 4)).trans_eq ?_)
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      have hPow : (4 : Rational) ^ (2 * (k + 1)) = (4 : Rational) ^ (2 * k) * 16 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega0, pow_add]
        exact congrArg ((4 : Rational) ^ (2 * k) * ·) (by decide +kernel)
      rw [hPow]; ring1
  exact hHelper base diamNonneg tri hBaseLe

/-- Quad boundary wedge equals the sum of two triangle boundary wedges sharing the diagonal `(a, c)`. -/
public theorem quadBoundaryWedge_eq (read : Canonical → PrimitivePoint)
    (a b c d : Canonical) (k : Nat) :
    dyadicEdgeWedge read a b k + dyadicEdgeWedge read b c k +
      dyadicEdgeWedge read c d k + dyadicEdgeWedge read d a k =
      dyadicTriangleBoundaryWedge read a b c k + dyadicTriangleBoundaryWedge read a c d k := by
  unfold dyadicTriangleBoundaryWedge
  rw [dyadicEdgeWedge_reverse read a c k]
  ring1

/-- Finite quad-strip telescoping identity for any `n` consecutive steps `w_0..w_n` and `u_0..u_n`. -/
public theorem quadStrip_telescope (read : Canonical → PrimitivePoint) (k : Nat) :
    ∀ (n : Nat) (w u : Fin (n + 1) → Canonical),
      sumFin (fun r : Fin n =>
        dyadicEdgeWedge read (w r.castSucc) (w r.succ) k +
        dyadicEdgeWedge read (w r.succ) (u r.succ) k +
        dyadicEdgeWedge read (u r.succ) (u r.castSucc) k +
        dyadicEdgeWedge read (u r.castSucc) (w r.castSucc) k) =
      sumFin (fun r : Fin n => dyadicEdgeWedge read (w r.castSucc) (w r.succ) k) +
      dyadicEdgeWedge read (w (Fin.last n)) (u (Fin.last n)) k +
      sumFin (fun r : Fin n => dyadicEdgeWedge read (u r.succ) (u r.castSucc) k) +
      dyadicEdgeWedge read (u 0) (w 0) k
  | 0, w, u => by
    change (0 : Canonical) = 0 + dyadicEdgeWedge read (w 0) (u 0) k + 0 + dyadicEdgeWedge read (u 0) (w 0) k
    rw [dyadicEdgeWedge_reverse read (w 0) (u 0) k]
    ring1
  | n + 1, w, u => by
    rw [Algebra.FiniteSum.Fin.sumFin_succ, Algebra.FiniteSum.Fin.sumFin_succ,
      Algebra.FiniteSum.Fin.sumFin_succ]
    have ih := quadStrip_telescope read k n (fun i => w i.succ) (fun i => u i.succ)
    have hCastSucc (i : Fin n) : i.succ.castSucc = i.castSucc.succ := rfl
    have hLastSucc : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have hZeroCast : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have hRev := dyadicEdgeWedge_reverse read (w (0 : Fin (n + 1)).succ) (u (0 : Fin (n + 1)).succ) k
    have hTailEq :
        (sumFin fun i : Fin n =>
          dyadicEdgeWedge read (w i.succ.castSucc) (w i.succ.succ) k +
          dyadicEdgeWedge read (w i.succ.succ) (u i.succ.succ) k +
          dyadicEdgeWedge read (u i.succ.succ) (u i.succ.castSucc) k +
          dyadicEdgeWedge read (u i.succ.castSucc) (w i.succ.castSucc) k) =
        (sumFin fun i : Fin n => dyadicEdgeWedge read (w i.succ.castSucc) (w i.succ.succ) k) +
        dyadicEdgeWedge read (w (Fin.last (n + 1))) (u (Fin.last (n + 1))) k +
        (sumFin fun i : Fin n => dyadicEdgeWedge read (u i.succ.succ) (u i.succ.castSucc) k) +
        dyadicEdgeWedge read (u (0 : Fin (n + 1)).succ) (w (0 : Fin (n + 1)).succ) k := ih
    rw [hTailEq, hZeroCast, hRev]
    ring1

end Purelib.Curves.Superelliptic.Periods.HigherDegree
