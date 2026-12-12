module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
import Purelib.Curves.Superelliptic.Periods.HigherDegree.GridHomotopy
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SubdividedStokes
import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Comparison
import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Cut
import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Comparison
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Diagonal
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafContact
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.CrossCell
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy.Increment
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Roots.Continuation

/-! # Subdivided face-interior and seam-defect bounds on ordinary faces and ordinary–ordinary contacts

Uses the stage-independent `withDerivativeBounds` and `prepareOrdinarySeamRequest`
to produce a dyadic depth floor (for face interiors) and a reciprocal tolerance
(for ordinary–ordinary seam defects, independent of depth `d`) purely in the
ordinary coordinates/models telescope.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
  (BoxTriangleDiameter dyadicEdgeWedge dyadicEdgeWedge_reverse dyadicTriangleBoundaryWedge)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank (signedKey)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle PrimitivePoint)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (PuncturedFaces)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafPrimitives LeafRefinements prepareOrdinarySeamRequest sourcePosition sourcePosition_index)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open Purelib.Curves.Superelliptic.Curve.RowPolynomials (BoundaryPrimitive SeamCoefficientPayment)

/-- Pure-algebra cancellation: identical polynomials on exact reversed endpoints have zero dyadic defect sum. -/
public theorem same_poly_reversed_defect_zero (read : Canonical → PrimitivePoint) (a b : Canonical) (d : Nat) :
    dyadicEdgeWedge (fun z => (read z).sub (read a)) a b d +
      dyadicEdgeWedge (fun z => (read z).sub (read b)) b a d = 0 := by
  rw [dyadicEdgeWedge_sub_start_eq_sub_finish read b a d, dyadicEdgeWedge_reverse _ a b d]
  ring1

/-- Pure-algebra helper: `((2^d : Nat) : Rational)^4 * (1/4)^d * (1/4)^d = 1`. -/
private theorem pow_two_fourth_mul_quarter_sq (d : Nat) :
    ((2 ^ d : Nat) : Rational) ^ 4 * (1 / 4 : Rational) ^ d * (1 / 4 : Rational) ^ d = 1 := by
  have hSq : ((2 ^ d : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ d = 1 := by
    induction d with
    | zero => decide +kernel
    | succ k ih =>
      have hNat : ((2 ^ (k + 1) : Nat) : Rational) = ((2 ^ k : Nat) : Rational) * 2 := by
        have hTwo : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega0
        have hAdd : ∀ a b : Nat, ((a + b : Nat) : Rational) = (a : Rational) + (b : Rational) := by
          intro a b; induction b with
          | zero => change (a : Rational) = (a : Rational) + 0; ring1
          | succ b ihb => rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, ihb]; ring1
        rw [hTwo, hAdd]; ring1
      rw [hNat, pow_succ]
      have h4 : (2 : Rational) ^ 2 * (1 / 4 : Rational) = 1 := by decide +kernel
      calc
        (((2 ^ k : Nat) : Rational) * 2) ^ 2 * ((1 / 4 : Rational) ^ k * (1 / 4 : Rational))
          = (((2 ^ k : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ k) * ((2 : Rational) ^ 2 * (1 / 4 : Rational)) := by
              ring1
        _ = 1 * 1 := by rw [ih, h4]
        _ = 1 := by ring1
  calc
    ((2 ^ d : Nat) : Rational) ^ 4 * (1 / 4 : Rational) ^ d * (1 / 4 : Rational) ^ d
      = (((2 ^ d : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ d) *
          (((2 ^ d : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ d) := by ring1
    _ = 1 * 1 := by rw [hSq]
    _ = 1 := by ring1

/-- Identity `((1/2)^d)^2 = (1/4)^d`. -/
private theorem half_pow_sq_ord (d : Nat) : ((1 / 2 : Rational) ^ d) ^ 2 = (1 / 4 : Rational) ^ d := by
  induction d with
  | zero => decide +kernel
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have h4 : (1 / 2 : Rational) ^ 2 = 1 / 4 := by decide +kernel
    calc
      ((1 / 2 : Rational) ^ k * (1 / 2 : Rational)) ^ 2
        = ((1 / 2 : Rational) ^ k) ^ 2 * (1 / 2 : Rational) ^ 2 := by ring1
      _ = (1 / 4 : Rational) ^ k * (1 / 4 : Rational) := by rw [ih, h4]

/-- Pure-algebra seam comparison: two pairs `(p1, q1)` and `(p2, q2)` sharing a segment `[a, b]` with
Lipschitz bound `M` and subinterval increment gap `≤ gapCoeff * (t2 - t1)^2` have depth-independent
defect sum bound `16 * M * normSq (b - a) * gapCoeff`. -/
public theorem shared_segment_defect_normSq_le (p1 q1 p2 q2 : Canonical → Canonical)
    (a b : Canonical) {M gapCoeff : Rational} (mNonneg : 0 ≤ M) (gapNonneg : 0 ≤ gapCoeff)
    (lip1 : ∀ {t1 t2 : Rational}, (0 ≤ t1 ∧ t1 ≤ 1) → (0 ≤ t2 ∧ t2 ≤ 1) →
      normSq (p1 (Affine.line a (b - a) t2) - p1 (Affine.line a (b - a) t1)) ≤
        M * normSq (Affine.line a (b - a) t2 - Affine.line a (b - a) t1) ∧
      normSq (q1 (Affine.line a (b - a) t2) - q1 (Affine.line a (b - a) t1)) ≤
        M * normSq (Affine.line a (b - a) t2 - Affine.line a (b - a) t1))
    (lip2 : ∀ {t1 t2 : Rational}, (0 ≤ t1 ∧ t1 ≤ 1) → (0 ≤ t2 ∧ t2 ≤ 1) →
      normSq (p2 (Affine.line a (b - a) t2) - p2 (Affine.line a (b - a) t1)) ≤
        M * normSq (Affine.line a (b - a) t2 - Affine.line a (b - a) t1) ∧
      normSq (q2 (Affine.line a (b - a) t2) - q2 (Affine.line a (b - a) t1)) ≤
        M * normSq (Affine.line a (b - a) t2 - Affine.line a (b - a) t1))
    (gap : ∀ {t1 t2 : Rational}, (0 ≤ t1 ∧ t1 ≤ 1) → (0 ≤ t2 ∧ t2 ≤ 1) →
      normSq ((p1 (Affine.line a (b - a) t2) - p1 (Affine.line a (b - a) t1)) -
        (p2 (Affine.line a (b - a) t2) - p2 (Affine.line a (b - a) t1))) ≤ gapCoeff * (t2 - t1) ^ 2 ∧
      normSq ((q1 (Affine.line a (b - a) t2) - q1 (Affine.line a (b - a) t1)) -
        (q2 (Affine.line a (b - a) t2) - q2 (Affine.line a (b - a) t1))) ≤ gapCoeff * (t2 - t1) ^ 2)
    (d : Nat) :
    let pair1 (z : Canonical) : PrimitivePoint := ⟨p1 z, q1 z⟩
    let pair2 (z : Canonical) : PrimitivePoint := ⟨p2 z, q2 z⟩
    normSq (dyadicEdgeWedge (fun z => (pair1 z).sub (pair1 a)) a b d +
      dyadicEdgeWedge (fun z => (pair2 z).sub (pair2 b)) b a d) ≤
      16 * M * normSq (b - a) * gapCoeff := by
  intro pair1 pair2
  rw [dyadicEdgeWedge_sub_start_eq_sub_finish pair2 b a d, dyadicEdgeWedge_reverse _ a b d]
  have hSub : dyadicEdgeWedge (fun z => (pair1 z).sub (pair1 a)) a b d +
      -dyadicEdgeWedge (fun z => (pair2 z).sub (pair2 a)) a b d =
      dyadicEdgeWedge (fun z => (pair1 z).sub (pair1 a)) a b d -
      dyadicEdgeWedge (fun z => (pair2 z).sub (pair2 a)) a b d := by ring1
  rw [hSub, dyadicEdgeWedge_eq_polyline, dyadicEdgeWedge_eq_polyline]
  let v (k : Fin (2 ^ d + 1)) : PrimitivePoint := (pair1 (dyadicPoint a b d k)).sub (pair1 a)
  let w (k : Fin (2 ^ d + 1)) : PrimitivePoint := (pair2 (dyadicPoint a b d k)).sub (pair2 a)
  have v0 : v 0 = PrimitivePoint.zero := by
    dsimp only [v]; rw [dyadicPoint_zero]; unfold PrimitivePoint.sub PrimitivePoint.zero
    exact congrArg₂ PrimitivePoint.mk (by ring1) (by ring1)
  have w0 : w 0 = PrimitivePoint.zero := by
    dsimp only [w]; rw [dyadicPoint_zero]; unfold PrimitivePoint.sub PrimitivePoint.zero
    exact congrArg₂ PrimitivePoint.mk (by ring1) (by ring1)
  have hStepBound : 0 ≤ M * quarterRadius (normSq (b - a)) d :=
    Arithmetic.mul_nonneg_direct mNonneg (quarterRadius_nonneg (normSq_nonneg _) d)
  have hDiffBound : 0 ≤ gapCoeff * (1 / 4 : Rational) ^ d :=
    Arithmetic.mul_nonneg_direct gapNonneg (Arithmetic.pow_nonneg_direct (by decide) d)
  have hParamDiff (r : Fin (2 ^ d)) :
      ((r.succ.val : Rational) * (1 / 2 : Rational) ^ d -
        (r.castSucc.val : Rational) * (1 / 2 : Rational) ^ d) ^ 2 = (1 / 4 : Rational) ^ d := by
    have hD : (r.succ.val : Rational) * (1 / 2 : Rational) ^ d -
        (r.castSucc.val : Rational) * (1 / 2 : Rational) ^ d = (1 / 2 : Rational) ^ d := by
      change ((r.val + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ d -
        (r.val : Rational) * (1 / 2 : Rational) ^ d = (1 / 2 : Rational) ^ d
      rw [Nat.cast_succ]; ring1
    rw [hD]
    exact half_pow_sq_ord d
  have hvStep (r : Fin (2 ^ d)) :
      normSq ((v r.succ).left - (v r.castSucc).left) ≤ M * quarterRadius (normSq (b - a)) d ∧
      normSq ((v r.succ).right - (v r.castSucc).right) ≤ M * quarterRadius (normSq (b - a)) d := by
    have hL := lip1 (dyadicParam_unit d r.castSucc) (dyadicParam_unit d r.succ)
    have hDist := dyadicPoint_step_normSq a b d r
    have hEL : (v r.succ).left - (v r.castSucc).left =
        p1 (dyadicPoint a b d r.succ) - p1 (dyadicPoint a b d r.castSucc) := by
      unfold v pair1 PrimitivePoint.sub; ring1
    have hER : (v r.succ).right - (v r.castSucc).right =
        q1 (dyadicPoint a b d r.succ) - q1 (dyadicPoint a b d r.castSucc) := by
      unfold v pair1 PrimitivePoint.sub; ring1
    rw [hEL, hER]
    exact ⟨hL.1.trans_eq (congrArg (M * ·) hDist), hL.2.trans_eq (congrArg (M * ·) hDist)⟩
  have hwStep (r : Fin (2 ^ d)) :
      normSq ((w r.succ).left - (w r.castSucc).left) ≤ M * quarterRadius (normSq (b - a)) d ∧
      normSq ((w r.succ).right - (w r.castSucc).right) ≤ M * quarterRadius (normSq (b - a)) d := by
    have hL := lip2 (dyadicParam_unit d r.castSucc) (dyadicParam_unit d r.succ)
    have hDist := dyadicPoint_step_normSq a b d r
    have hEL : (w r.succ).left - (w r.castSucc).left =
        p2 (dyadicPoint a b d r.succ) - p2 (dyadicPoint a b d r.castSucc) := by
      unfold w pair2 PrimitivePoint.sub; ring1
    have hER : (w r.succ).right - (w r.castSucc).right =
        q2 (dyadicPoint a b d r.succ) - q2 (dyadicPoint a b d r.castSucc) := by
      unfold w pair2 PrimitivePoint.sub; ring1
    rw [hEL, hER]
    exact ⟨hL.1.trans_eq (congrArg (M * ·) hDist), hL.2.trans_eq (congrArg (M * ·) hDist)⟩
  have hIncDiff (r : Fin (2 ^ d)) :
      normSq (((v r.succ).left - (v r.castSucc).left) - ((w r.succ).left - (w r.castSucc).left)) ≤
        gapCoeff * (1 / 4 : Rational) ^ d ∧
      normSq (((v r.succ).right - (v r.castSucc).right) - ((w r.succ).right - (w r.castSucc).right)) ≤
        gapCoeff * (1 / 4 : Rational) ^ d := by
    have hG := gap (dyadicParam_unit d r.castSucc) (dyadicParam_unit d r.succ)
    have hEL : ((v r.succ).left - (v r.castSucc).left) - ((w r.succ).left - (w r.castSucc).left) =
        (p1 (dyadicPoint a b d r.succ) - p1 (dyadicPoint a b d r.castSucc)) -
          (p2 (dyadicPoint a b d r.succ) - p2 (dyadicPoint a b d r.castSucc)) := by
      unfold v w pair1 pair2 PrimitivePoint.sub; ring1
    have hER : ((v r.succ).right - (v r.castSucc).right) - ((w r.succ).right - (w r.castSucc).right) =
        (q1 (dyadicPoint a b d r.succ) - q1 (dyadicPoint a b d r.castSucc)) -
          (q2 (dyadicPoint a b d r.succ) - q2 (dyadicPoint a b d r.castSucc)) := by
      unfold v w pair1 pair2 PrimitivePoint.sub; ring1
    rw [hEL, hER]
    exact ⟨hG.1.trans_eq (congrArg (gapCoeff * ·) (hParamDiff r)),
      hG.2.trans_eq (congrArg (gapCoeff * ·) (hParamDiff r))⟩
  have hPoly := polylineWedge_diff_normSq_le v w v0 w0 hStepBound hDiffBound hvStep hwStep hIncDiff
  refine hPoly.trans_eq ?_
  rw [quarterRadius_eq_mul_pow]
  calc
    16 * ((2 ^ d : Nat) : Rational) ^ 4 * (M * (normSq (b - a) * (1 / 4 : Rational) ^ d)) *
        (gapCoeff * (1 / 4 : Rational) ^ d)
      = (((2 ^ d : Nat) : Rational) ^ 4 * (1 / 4 : Rational) ^ d * (1 / 4 : Rational) ^ d) *
          (16 * M * normSq (b - a) * gapCoeff) := by ring1
    _ = 1 * (16 * M * normSq (b - a) * gapCoeff) := by rw [pow_two_fourth_mul_quarter_sq d]
    _ = 16 * M * normSq (b - a) * gapCoeff := by ring1

/-- Zero-binder positivity of `(1 : Rational)`. -/
private theorem rat_zero_lt_one_ow : (0 : Rational) < 1 := by decide

/-- Zero-binder nonnegativity of `(2 : Rational)`. -/
private theorem rat_zero_le_two_ow : (0 : Rational) ≤ 2 := by decide

/-- Zero-binder nonnegativity of `(4 : Rational)`. -/
private theorem rat_zero_le_four_ow : (0 : Rational) ≤ 4 := by decide

/-- Zero-binder nonnegativity of `(16 : Rational)`. -/
private theorem rat_zero_le_sixteen_ow : (0 : Rational) ≤ 16 := by decide

/-- Zero-binder positivity of `(16 : Rational)`. -/
private theorem rat_zero_lt_sixteen_ow : (0 : Rational) < 16 := by decide

/-- Maximum of a `Fin`-indexed natural family above an initial floor. -/
private def finMaxNatOrd : {n : Nat} → Nat → (Fin n → Nat) → Nat
  | 0, init, _ => init
  | _ + 1, init, f => finMaxNatOrd (max init (f 0)) (fun i => f i.succ)

/-- Every entry is at most `finMaxNatOrd`. -/
private theorem le_finMaxNatOrd : ∀ {n : Nat} (init : Nat) (f : Fin n → Nat) (i : Fin n),
    f i ≤ finMaxNatOrd init f
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, init, f, ⟨0, _⟩ => by
    have hInitLe : ∀ {k : Nat} (a : Nat) (g : Fin k → Nat), a ≤ finMaxNatOrd a g := by
      intro k
      induction k with
      | zero => intro a _; exact Nat.le_refl a
      | succ k ih => intro a g; exact (Data.Nat.Order.le_max_left a (g 0)).trans (ih _ _)
    exact (Data.Nat.Order.le_max_right init (f 0)).trans (hInitLe _ _)
  | _ + 1, init, f, ⟨k + 1, hk⟩ =>
    le_finMaxNatOrd (max init (f 0)) (fun j => f j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Pure-scalar dyadic depth floor for one face box and derivative bounds. -/
private def ordFaceScalarDepth (diagSq : Rational) (diagNonneg : 0 ≤ diagSq)
    (c1 c2 d1 d2 target : Rational) (targetPos : 0 < target) : Nat :=
  let coeff := max 0 (max c1 c2)
  let rem := max 0 (max (4 * d1) (4 * d2))
  let factor := 16 * (2 * coeff * rem + rem ^ 2)
  let base := (Selection.build diagSq diagNonneg 0 1 rat_zero_lt_one_ow).stage
  let scale := (4 : Rational) ^ (2 * base) * factor
  have hCoeffNonneg : 0 ≤ coeff := Basic.le_max_left _ _
  have hRemNonneg : 0 ≤ rem := Basic.le_max_left _ _
  have hFactorNonneg : 0 ≤ factor :=
    Arithmetic.mul_nonneg_direct rat_zero_le_sixteen_ow
      (add_nonneg (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct rat_zero_le_two_ow hCoeffNonneg)
        hRemNonneg) (Arithmetic.sq_nonneg_direct rem))
  have hScaleNonneg : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct rat_zero_le_four_ow (2 * base)) hFactorNonneg
  base + (Selection.build scale hScaleNonneg 0 target targetPos).stage

/-- Pure-scalar payment of `ordFaceScalarDepth` for any depth `d` at or above it. -/
private theorem ordFaceScalarDepth_paid {box : Box} {pL pR : CoefficientPolynomial}
    (primL : DensePrimitive pL box) (primR : DensePrimitive pR box)
    {c1 c2 d1 d2 target : Rational} (targetPos : 0 < target)
    (hC : ∀ z, box.Contains z → max (normSq (pL.eval z)) (normSq (pR.eval z)) ≤ max 0 (max c1 c2))
    (hR : max primL.remainderBound primR.remainderBound ≤ max 0 (max (4 * d1) (4 * d2)))
    {pt0 pt1 pt2 : Canonical} (hTri : BoxTriangleDiameter box pt0 pt1 pt2 box.diagonalSq)
    {pair : Canonical → PrimitivePoint}
    (hPair : ∀ z, (⟨primL.value.eval z, primR.value.eval z⟩ : PrimitivePoint) = pair z)
    {d : Nat}
    (hD : ordFaceScalarDepth box.diagonalSq box.diagonalSq_nonneg c1 c2 d1 d2 target targetPos ≤ d) :
    normSq (dyadicTriangleBoundaryWedge pair pt0 pt1 pt2 d) ≤ target := by
  let coeff := max 0 (max c1 c2)
  let rem := max 0 (max (4 * d1) (4 * d2))
  let factor := 16 * (2 * coeff * rem + rem ^ 2)
  let base := (Selection.build box.diagonalSq box.diagonalSq_nonneg 0 1 rat_zero_lt_one_ow).stage
  let dExtra := d - base
  have hCoeffNonneg : 0 ≤ coeff := Basic.le_max_left _ _
  have hRemNonneg : 0 ≤ rem := Basic.le_max_left _ _
  have hFactorNonneg : 0 ≤ factor :=
    Arithmetic.mul_nonneg_direct rat_zero_le_sixteen_ow
      (add_nonneg (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct rat_zero_le_two_ow hCoeffNonneg)
        hRemNonneg) (Arithmetic.sq_nonneg_direct rem))
  let scale := (4 : Rational) ^ (2 * base) * factor
  have hScaleNonneg : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct rat_zero_le_four_ow (2 * base)) hFactorNonneg
  let sel := Selection.build scale hScaleNonneg 0 target targetPos
  have hGe : base + sel.stage ≤ d := hD
  have hdEq : base + dExtra = d := by omega0
  have hSelLe : sel.stage ≤ dExtra := by omega0
  have hBound := dyadicTriangleBoundaryWedge_normSq_le_any primL primR hC hR box.diagonalSq_nonneg hTri dExtra
  have hWedgeEq : dyadicTriangleBoundaryWedge (fun z => ⟨primL.value.eval z, primR.value.eval z⟩)
      pt0 pt1 pt2 (base + dExtra) =
      dyadicTriangleBoundaryWedge pair pt0 pt1 pt2 d := by
    rw [hdEq]
    unfold dyadicTriangleBoundaryWedge
    rw [dyadicEdgeWedge_congr hPair, dyadicEdgeWedge_congr hPair, dyadicEdgeWedge_congr hPair]
  rw [← hWedgeEq]
  exact hBound.trans
    ((quarterRadius_antitone hScaleNonneg hSelLe).trans (sel.allowance_eq.symm.trans_le sel.accurate.le))

/-- Pure-scalar positive subtarget `target / (16 * M * D)` for ordinary seam defects. -/
private def ordContactSubTarget (M D target : Rational) (hM : 1 ≤ M) (hD : 1 ≤ D)
    (targetPos : 0 < target) : { v : Rational // 0 < v } :=
  have hMPos : (0 : Rational) < M := rat_zero_lt_one_ow.trans_le hM
  have hDPos : (0 : Rational) < D := rat_zero_lt_one_ow.trans_le hD
  have hDenPos : (0 : Rational) < 16 * M * D :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct rat_zero_lt_sixteen_ow hMPos) hDPos
  ⟨target / (16 * M * D), Field.div_pos_direct targetPos hDenPos⟩

/-- Pure-algebra cancellation `16 * M * diag * (target / (16 * M * D)) ≤ target` when `diag ≤ D`. -/
private theorem ordContactSubTarget_cancel {M D diag target : Rational}
    (hM : 1 ≤ M) (hD : 1 ≤ D) (targetPos : 0 < target) (hDiag : diag ≤ D) :
    16 * M * diag * (ordContactSubTarget M D target hM hD targetPos).val ≤ target := by
  have hMPos : (0 : Rational) < M := rat_zero_lt_one_ow.trans_le hM
  have hDPos : (0 : Rational) < D := rat_zero_lt_one_ow.trans_le hD
  have hDenPos : (0 : Rational) < 16 * M * D :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct rat_zero_lt_sixteen_ow hMPos) hDPos
  have hSubPos := (ordContactSubTarget M D target hM hD targetPos).property
  have hScale : 16 * M * diag * (ordContactSubTarget M D target hM hD targetPos).val ≤
      16 * M * D * (ordContactSubTarget M D target hM hD targetPos).val :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hDiag
        (Arithmetic.mul_nonneg_direct rat_zero_le_sixteen_ow hMPos.le))
      hSubPos.le
  refine hScale.trans_eq ?_
  have hCancel := Data.Rat.Fraction.Field.div_mul_cancel_of_ne target (16 * M * D) hDenPos.ne'
  change 16 * M * D * (target / (16 * M * D)) = target
  calc
    16 * M * D * (target / (16 * M * D)) = (target / (16 * M * D)) * (16 * M * D) := by ring1
    _ = target := hCancel

/-- Pure-algebra identity `p.2 = p.1 + (p.2 - p.1)` for a pair of Gaussian endpoints. -/
private theorem ord_pair_snd_eq (p : Canonical × Canonical) : p.2 = p.1 + (p.2 - p.1) := by ring1

/-- Pure-algebra identity `x = x * ((1 : Rational) - 0) ^ 2`. -/
private theorem ord_mul_unit_sq (x : Rational) : x = x * ((1 : Rational) - 0) ^ 2 := by ring1

/-- Pure-algebra swapped sum equality `a + b = c + d` from `a = d` and `b = c`. -/
private theorem ord_add_eq_swap {a b c d : Canonical} (h1 : a = d) (h2 : b = c) : a + b = c + d := by
  rw [h1, h2]
  ring1

/-- Pure-algebra transfer of `normSq x ≤ target` from `x = y`. -/
private theorem ord_normSq_le_of_eq {x y : Canonical} {target : Rational}
    (h : x = y) (hy : normSq y ≤ target) : normSq x ≤ target := by
  cases h
  exact hy

/-- Pure-algebra transfer of `normSq x ≤ target` from `x = 0` and `0 < target`. -/
private theorem ord_normSq_le_of_zero {x : Canonical} {target : Rational}
    (h0 : x = 0) (ht : 0 < target) : normSq x ≤ target := by
  rw [h0, Data.Gaussian.Norm.Basic.normSq_zero]
  exact ht.le

/-- Transport box membership along point equality in a zero-binder context. -/
private theorem box_contains_of_eq {box : Box} {x y : Canonical} (h : x = y) (hx : box.Contains x) :
    box.Contains y := by
  cases h
  exact hx

/-- Zero-binder equality of two face polynomials with matching leaf and sheet indices. -/
private theorem facePoly_eq_of_indices.{u, v} {α : Type u} {β : Type v} {n1 n2 : Nat}
    (g : β → α) (f : Fin n1 → Fin n2 → α)
    {x y ex ey : β} {i1 i2 : Fin n1} {j1 j2 : Fin n2}
    (hx : ex = x) (hy : ey = y)
    (hgx : g ex = f i1 j1) (hgy : g ey = f i2 j2)
    (hi : i1 = i2) (hj : j1 = j2) : g y = g x := by
  cases hx
  cases hy
  cases hi
  cases hj
  exact hgy.trans hgx.symm

/-- Zero-binder same-polynomial reversed-edge defect cancellation. -/
private theorem ord_same_poly_defect_zero
    {pL1 pL2 pR1 pR2 : CoefficientPolynomial} {a1 b1 a2 b2 : Canonical} (d : Nat)
    (hL : pL2 = pL1) (hR : pR2 = pR1) (hEnd1 : a2 = b1) (hEnd2 : b2 = a1) :
    let pair1 (z : Canonical) : PrimitivePoint := ⟨pL1.eval z, pR1.eval z⟩
    let pair2 (z : Canonical) : PrimitivePoint := ⟨pL2.eval z, pR2.eval z⟩
    dyadicEdgeWedge (fun z => (pair1 z).sub (pair1 a1)) a1 b1 d +
      dyadicEdgeWedge (fun z => (pair2 z).sub (pair2 a2)) a2 b2 d = 0 := by
  cases hL
  cases hR
  cases hEnd1
  cases hEnd2
  exact same_poly_reversed_defect_zero (fun z => ⟨pL1.eval z, pR1.eval z⟩) a1 b1 d

/-- Zero-binder shared-segment seam defect bound with endpoint rewrites and denominator cancellation. -/
private theorem ord_shared_segment_seam_le
    {pL1 pR1 pL2 pR2 : CoefficientPolynomial}
    {a b aR bR origin dir : Canonical} {M D target : Rational}
    (hM : 1 ≤ M) (hD : 1 ≤ D) (targetPos : 0 < target)
    (hStart : a = origin) (hFinish : b = origin + dir)
    (hRev1 : aR = b) (hRev2 : bR = a)
    (hDiag : normSq (b - a) ≤ D)
    (hLip1 : ∀ {t1 t2 : Rational}, (0 ≤ t1 ∧ t1 ≤ 1) → (0 ≤ t2 ∧ t2 ≤ 1) →
      normSq (pL1.eval (Affine.line a (b - a) t2) - pL1.eval (Affine.line a (b - a) t1)) ≤
        M * normSq (Affine.line a (b - a) t2 - Affine.line a (b - a) t1) ∧
      normSq (pR1.eval (Affine.line a (b - a) t2) - pR1.eval (Affine.line a (b - a) t1)) ≤
        M * normSq (Affine.line a (b - a) t2 - Affine.line a (b - a) t1))
    (hLip2 : ∀ {t1 t2 : Rational}, (0 ≤ t1 ∧ t1 ≤ 1) → (0 ≤ t2 ∧ t2 ≤ 1) →
      normSq (pL2.eval (Affine.line a (b - a) t2) - pL2.eval (Affine.line a (b - a) t1)) ≤
        M * normSq (Affine.line a (b - a) t2 - Affine.line a (b - a) t1) ∧
      normSq (pR2.eval (Affine.line a (b - a) t2) - pR2.eval (Affine.line a (b - a) t1)) ≤
        M * normSq (Affine.line a (b - a) t2 - Affine.line a (b - a) t1))
    (hGap : ∀ {t1 t2 : Rational}, (0 ≤ t1 ∧ t1 ≤ 1) → (0 ≤ t2 ∧ t2 ≤ 1) →
      normSq ((pL1.eval (Affine.line origin dir t2) - pL1.eval (Affine.line origin dir t1)) -
        (pL2.eval (Affine.line origin dir t2) - pL2.eval (Affine.line origin dir t1))) ≤
        (ordContactSubTarget M D target hM hD targetPos).val * (t2 - t1) ^ 2 ∧
      normSq ((pR1.eval (Affine.line origin dir t2) - pR1.eval (Affine.line origin dir t1)) -
        (pR2.eval (Affine.line origin dir t2) - pR2.eval (Affine.line origin dir t1))) ≤
        (ordContactSubTarget M D target hM hD targetPos).val * (t2 - t1) ^ 2)
    (d : Nat) :
    let pair1 (z : Canonical) : PrimitivePoint := ⟨pL1.eval z, pR1.eval z⟩
    let pair2 (z : Canonical) : PrimitivePoint := ⟨pL2.eval z, pR2.eval z⟩
    normSq (dyadicEdgeWedge (fun z => (pair1 z).sub (pair1 a)) a b d +
      dyadicEdgeWedge (fun z => (pair2 z).sub (pair2 aR)) aR bR d) ≤ target := by
  cases hRev1
  cases hRev2
  have hDir : b - a = dir := by rw [hStart, hFinish]; ring1
  have hAxis (t : Rational) : Affine.line a (b - a) t = Affine.line origin dir t := by
    rw [hDir, hStart]
  have hMPos : (0 : Rational) < M := rat_zero_lt_one_ow.trans_le hM
  have hSubPos := (ordContactSubTarget M D target hM hD targetPos).property
  have hBound := shared_segment_defect_normSq_le pL1.eval pR1.eval pL2.eval pR2.eval
    a b hMPos.le hSubPos.le hLip1 hLip2
    (fun ht1 ht2 => by rw [hAxis, hAxis]; exact hGap ht1 ht2) d
  exact hBound.trans (ordContactSubTarget_cancel hM hD targetPos hDiag)

/-- Zero-binder transfer of a seam increment gap bound across equal polynomial pairs. -/
private theorem ord_gap_of_poly_eq
    {pL1 qL1 pL2 qL2 pR1 qR1 pR2 qR2 : CoefficientPolynomial}
    {origin dir : Canonical} {subTarget : Rational}
    (hL1 : pL1 = qL1) (hL2 : pL2 = qL2) (hR1 : pR1 = qR1) (hR2 : pR2 = qR2)
    (hGap : ∀ {t1 t2 : Rational}, (0 ≤ t1 ∧ t1 ≤ 1) → (0 ≤ t2 ∧ t2 ≤ 1) →
      normSq ((qL1.eval (Affine.line origin dir t2) - qL1.eval (Affine.line origin dir t1)) -
        (qL2.eval (Affine.line origin dir t2) - qL2.eval (Affine.line origin dir t1))) ≤
        subTarget * (t2 - t1) ^ 2 ∧
      normSq ((qR1.eval (Affine.line origin dir t2) - qR1.eval (Affine.line origin dir t1)) -
        (qR2.eval (Affine.line origin dir t2) - qR2.eval (Affine.line origin dir t1))) ≤
        subTarget * (t2 - t1) ^ 2) :
    ∀ {t1 t2 : Rational}, (0 ≤ t1 ∧ t1 ≤ 1) → (0 ≤ t2 ∧ t2 ≤ 1) →
      normSq ((pL1.eval (Affine.line origin dir t2) - pL1.eval (Affine.line origin dir t1)) -
        (pL2.eval (Affine.line origin dir t2) - pL2.eval (Affine.line origin dir t1))) ≤
        subTarget * (t2 - t1) ^ 2 ∧
      normSq ((pR1.eval (Affine.line origin dir t2) - pR1.eval (Affine.line origin dir t1)) -
        (pR2.eval (Affine.line origin dir t2) - pR2.eval (Affine.line origin dir t1))) ≤
        subTarget * (t2 - t1) ^ 2 := by
  cases hL1
  cases hL2
  cases hR1
  cases hR2
  exact hGap

/-- Zero-binder defect-sum invariance under equal or swapped cyclic contacts. -/
private theorem ordContact_sameOrSwap {vCount fCount : Nat}
    {faces : Fin fCount → OrientedTriangle vCount}
    (hInj : ∀ f1 f2 s1 s2, (faces f1).edge s1 = (faces f2).edge s2 → f1 = f2 ∧ s1 = s2)
    (read : Fin fCount → Canonical → PrimitivePoint)
    (pt : Fin fCount → Fin 3 → Canonical) (d : Nat)
    (actual sewn : SourceContact faces)
    (order : actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first ∧
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first)
    (sewnOrder : sewn.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) sewn.left.first ∧
      sewn.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) sewn.right.first)
    (hProj : actual.left.project faces = sewn.left.project faces ∨
      actual.left.project faces = sewn.right.project faces) :
    let defect (se : SourceEdge fCount) : Canonical :=
      dyadicEdgeWedge (fun z => (read se.source z).sub (read se.source (pt se.source se.first)))
        (pt se.source se.first) (pt se.source se.last) d
    defect actual.left + defect actual.right = defect sewn.left + defect sewn.right := by
  intro defect
  exact hProj.elim
    (fun hFwd =>
      have hL : actual.left = sewn.left :=
        SourceEdge.eq_of_native_project actual.left sewn.left order.1 sewnOrder.1
          (fun h => hInj _ _ _ _ h) hFwd
      have hRProj : actual.right.project faces = sewn.right.project faces :=
        actual.opposite.trans ((congrArg OrientedEdge.reverse hFwd).trans sewn.opposite.symm)
      have hR : actual.right = sewn.right :=
        SourceEdge.eq_of_native_project actual.right sewn.right order.2 sewnOrder.2
          (fun h => hInj _ _ _ _ h) hRProj
      congrArg₂ (· + ·) (congrArg defect hL) (congrArg defect hR))
    (fun hBwd =>
      have hL : actual.left = sewn.right :=
        SourceEdge.eq_of_native_project actual.left sewn.right order.1 sewnOrder.2
          (fun h => hInj _ _ _ _ h) hBwd
      have hRProj : actual.right.project faces = sewn.left.project faces :=
        actual.opposite.trans ((congrArg OrientedEdge.reverse hBwd).trans
          ((congrArg OrientedEdge.reverse sewn.opposite).trans (OrientedEdge.reverse_reverse _)))
      have hR : actual.right = sewn.left :=
        SourceEdge.eq_of_native_project actual.right sewn.left order.2 sewnOrder.1
          (fun h => hInj _ _ _ _ h) hRProj
      ord_add_eq_swap (congrArg defect hL) (congrArg defect hR))

section OrdinaryRegion

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth}
  {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined}
  {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat}
  {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}

set_option cleanup.letToHave false in
/-- Stage-independent dyadic depth for one ordinary face `index : Fin assembly.count`. -/
private def ordFaceDepthAt (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes) (target : Rational) (targetPos : 0 < target)
    (index : Fin assembly.count) : Nat :=
  let cell := (assembly.decode index).1
  let pos := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex index)
  let model := (((models.get cell).get pos.1).get pos.2.1).2.val
  let box := model.aligned.domain.2.val
  let bounds := BoundaryPrimitive.prepareDerivativeBounds model
  ordFaceScalarDepth box.diagonalSq box.diagonalSq_nonneg
    (BoundaryPrimitive.valueCeiling firstRows box bounds.inverseUpper)
    (BoundaryPrimitive.valueCeiling lastRows box bounds.inverseUpper)
    (PowerSum.derivativeBound firstRows.val box bounds.inverseUpper bounds.bound)
    (PowerSum.derivativeBound lastRows.val box bounds.inverseUpper bounds.bound)
    target targetPos

set_option cleanup.letToHave false in
/-- Common stage-independent dyadic depth paying every ordinary face's `dyadicTriangleBoundaryWedge` ≤ `target`. -/
public def ordFaceDepth (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes) (target : Rational) (targetPos : 0 < target) : Nat :=
  finMaxNatOrd 0 (ordFaceDepthAt models firstRows lastRows assembly target targetPos)

set_option cleanup.letToHave false in
/-- Stage-independent Lipschitz ceiling across all ordinary faces for a pair of differential rows. -/
public def ordMaxSlope (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes) : Rational :=
  max 1 (maximum fun index : Fin assembly.count =>
    let cell := (assembly.decode index).1
    let pos := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex index)
    let model := (((models.get cell).get pos.1).get pos.2.1).2.val
    let box := model.aligned.domain.2.val
    let bounds := BoundaryPrimitive.prepareDerivativeBounds model
    2 * max (BoundaryPrimitive.valueCeiling firstRows box bounds.inverseUpper)
      (BoundaryPrimitive.valueCeiling lastRows box bounds.inverseUpper))

set_option cleanup.letToHave false in
/-- `ordMaxSlope` is always at least `1`. -/
private theorem ordMaxSlope_ge_one (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes) :
    1 ≤ ordMaxSlope models firstRows lastRows assembly :=
  Basic.le_max_left _ _

set_option cleanup.letToHave false in
/-- Stage-independent maximum squared box diagonal across all ordinary faces. -/
public def ordMaxDiagSq (models : LeafModels coordinates sources current start)
    (assembly : Incidence meshes) : Rational :=
  max 1 (maximum fun index : Fin assembly.count =>
    let cell := (assembly.decode index).1
    let pos := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex index)
    (((models.get cell).get pos.1).get pos.2.1).2.val.aligned.domain.2.val.diagonalSq)

set_option cleanup.letToHave false in
/-- `ordMaxDiagSq` is always at least `1`. -/
private theorem ordMaxDiagSq_ge_one (models : LeafModels coordinates sources current start)
    (assembly : Incidence meshes) :
    1 ≤ ordMaxDiagSq models assembly :=
  Basic.le_max_left _ _

set_option cleanup.letToHave false in
/-- Positive reciprocal tolerance paying every ordinary–ordinary seam's subdivided defect sum ≤ `target`
at EVERY dyadic depth `d`. -/
public def ordContactTolerance {retained : Exteriors.Sewing.Coordinates sewing coordinates}
    (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes)
    (internal : coordinates.InternalContacts) (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (target : Rational) (targetPos : 0 < target) : { value : Rational // 0 < value } :=
  let sub := ordContactSubTarget
    (ordMaxSlope models firstRows lastRows assembly)
    (ordMaxDiagSq models assembly) target
    (ordMaxSlope_ge_one models firstRows lastRows assembly)
    (ordMaxDiagSq_ge_one models assembly) targetPos
  let req1 := prepareOrdinarySeamRequest firstRows models internal exterior sub.val sub.property
  let req2 := prepareOrdinarySeamRequest lastRows models internal exterior sub.val sub.property
  ⟨min req1.val req2.val, Basic.lt_min req1.property.1 req2.property.1⟩

set_option cleanup.letToHave false in
/-- Lipschitz increment bound on one ordinary face controlled by `ordMaxSlope`. -/
private theorem ordFace_lip (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes) {stage : Nat}
    (left : LeafPrimitives firstRows models stage) (right : LeafPrimitives lastRows models stage)
    (f : Fin assembly.count) {u v : Canonical}
    (hu : (((models.get (assembly.decode f).1).get
      (Mesh.Coordinates.decode (refined.mesh (assembly.decode f).1)
        (coordinates.get (assembly.decode f).1) (assembly.localIndex f)).1).get
      (Mesh.Coordinates.decode (refined.mesh (assembly.decode f).1)
        (coordinates.get (assembly.decode f).1) (assembly.localIndex f)).2.1).2.val.aligned.domain.2.val.Contains u)
    (hv : (((models.get (assembly.decode f).1).get
      (Mesh.Coordinates.decode (refined.mesh (assembly.decode f).1)
        (coordinates.get (assembly.decode f).1) (assembly.localIndex f)).1).get
      (Mesh.Coordinates.decode (refined.mesh (assembly.decode f).1)
        (coordinates.get (assembly.decode f).1) (assembly.localIndex f)).2.1).2.val.aligned.domain.2.val.Contains v) :
    normSq ((left.facePolynomial assembly f).eval v - (left.facePolynomial assembly f).eval u) ≤
      ordMaxSlope models firstRows lastRows assembly * normSq (v - u) ∧
    normSq ((right.facePolynomial assembly f).eval v - (right.facePolynomial assembly f).eval u) ≤
      ordMaxSlope models firstRows lastRows assembly * normSq (v - u) := by
  let cell := (assembly.decode f).1
  let pos := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex f)
  let model := (((models.get cell).get pos.1).get pos.2.1).2.val
  let bounds := BoundaryPrimitive.prepareDerivativeBounds model
  let M := ordMaxSlope models firstRows lastRows assembly
  have hML : 2 * BoundaryPrimitive.valueCeiling firstRows model.aligned.domain.2.val bounds.inverseUpper ≤ M :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left _ _) rat_zero_le_two_ow).trans
      ((le_maximum (fun idx : Fin assembly.count =>
        let c := (assembly.decode idx).1
        let p := Mesh.Coordinates.decode (refined.mesh c) (coordinates.get c) (assembly.localIndex idx)
        let m := (((models.get c).get p.1).get p.2.1).2.val
        let b := BoundaryPrimitive.prepareDerivativeBounds m
        2 * max (BoundaryPrimitive.valueCeiling firstRows m.aligned.domain.2.val b.inverseUpper)
          (BoundaryPrimitive.valueCeiling lastRows m.aligned.domain.2.val b.inverseUpper)) f).trans
        (Basic.le_max_right _ _))
  have hMR : 2 * BoundaryPrimitive.valueCeiling lastRows model.aligned.domain.2.val bounds.inverseUpper ≤ M :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right _ _) rat_zero_le_two_ow).trans
      ((le_maximum (fun idx : Fin assembly.count =>
        let c := (assembly.decode idx).1
        let p := Mesh.Coordinates.decode (refined.mesh c) (coordinates.get c) (assembly.localIndex idx)
        let m := (((models.get c).get p.1).get p.2.1).2.val
        let b := BoundaryPrimitive.prepareDerivativeBounds m
        2 * max (BoundaryPrimitive.valueCeiling firstRows m.aligned.domain.2.val b.inverseUpper)
          (BoundaryPrimitive.valueCeiling lastRows m.aligned.domain.2.val b.inverseUpper)) f).trans
        (Basic.le_max_right _ _))
  have h1 := (((left.get cell).get pos.1).get pos.2.1).increment_quadrance_le bounds hu hv
  have h2 := (((right.get cell).get pos.1).get pos.2.1).increment_quadrance_le bounds hu hv
  exact ⟨h1.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hML (normSq_nonneg _)),
    h2.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hMR (normSq_nonneg _))⟩

set_option cleanup.letToHave false in
/-- Shared-segment bound for any canonical ordinary–ordinary contact `sewn`. -/
private theorem ordContact_seamBound (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (target : Rational) (targetPos : 0 < target) {stage : Nat}
    (left : LeafPrimitives firstRows models stage) (right : LeafPrimitives lastRows models stage)
    (sewn : SourceContact assembly.triangulation.faces) (origin dir : Canonical) (d : Nat)
    (hStart : vertices.coordinate (corner (assembly.triangulation.faces sewn.left.source) sewn.left.first) = origin)
    (hFinish :
      vertices.coordinate (corner (assembly.triangulation.faces sewn.left.source) sewn.left.last) = origin + dir)
    (hGap : ∀ {t1 t2 : Rational}, (0 ≤ t1 ∧ t1 ≤ 1) → (0 ≤ t2 ∧ t2 ≤ 1) →
      normSq (((left.facePolynomial assembly sewn.left.source).eval (Affine.line origin dir t2) -
          (left.facePolynomial assembly sewn.left.source).eval (Affine.line origin dir t1)) -
        ((left.facePolynomial assembly sewn.right.source).eval (Affine.line origin dir t2) -
          (left.facePolynomial assembly sewn.right.source).eval (Affine.line origin dir t1))) ≤
        (ordContactSubTarget (ordMaxSlope models firstRows lastRows assembly) (ordMaxDiagSq models assembly) target
          (ordMaxSlope_ge_one models firstRows lastRows assembly) (ordMaxDiagSq_ge_one models assembly)
          targetPos).val * (t2 - t1) ^ 2 ∧
      normSq (((right.facePolynomial assembly sewn.left.source).eval (Affine.line origin dir t2) -
          (right.facePolynomial assembly sewn.left.source).eval (Affine.line origin dir t1)) -
        ((right.facePolynomial assembly sewn.right.source).eval (Affine.line origin dir t2) -
          (right.facePolynomial assembly sewn.right.source).eval (Affine.line origin dir t1))) ≤
        (ordContactSubTarget (ordMaxSlope models firstRows lastRows assembly) (ordMaxDiagSq models assembly) target
          (ordMaxSlope_ge_one models firstRows lastRows assembly) (ordMaxDiagSq_ge_one models assembly)
          targetPos).val * (t2 - t1) ^ 2) :
    let pair (f : Fin assembly.count) (z : Canonical) : PrimitivePoint :=
      ⟨(left.facePolynomial assembly f).eval z, (right.facePolynomial assembly f).eval z⟩
    let pt (f : Fin assembly.count) (slot : Fin 3) :=
      vertices.coordinate (corner (assembly.triangulation.faces f) slot)
    let defect (se : SourceEdge assembly.count) : Canonical :=
      dyadicEdgeWedge (fun z => (pair se.source z).sub (pair se.source (pt se.source se.first)))
        (pt se.source se.first) (pt se.source se.last) d
    normSq (defect sewn.left + defect sewn.right) ≤ target := by
  intro pair pt defect
  have hRev1 : pt sewn.right.source sewn.right.first = pt sewn.left.source sewn.left.last :=
    congrArg vertices.coordinate (congrArg OrientedEdge.start sewn.opposite)
  have hRev2 : pt sewn.right.source sewn.right.last = pt sewn.left.source sewn.left.first :=
    congrArg vertices.coordinate (congrArg OrientedEdge.finish sewn.opposite)
  have hInL (slot : Fin 3) := models.assembled_corner_inside assembly ordered sewn.left.source slot
  have hInR (slot : Fin 3) := models.assembled_corner_inside assembly ordered sewn.right.source slot
  have hInR_a := box_contains_of_eq hRev2 (hInR sewn.right.last)
  have hInR_b := box_contains_of_eq hRev1 (hInR sewn.right.first)
  have hDiag : normSq (pt sewn.left.source sewn.left.last - pt sewn.left.source sewn.left.first) ≤
      ordMaxDiagSq models assembly := by
    let cell := (assembly.decode sewn.left.source).1
    let pos := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell)
      (assembly.localIndex sewn.left.source)
    let box := (((models.get cell).get pos.1).get pos.2.1).2.val.aligned.domain.2.val
    exact (box.normSq_sub_le_diagonalSq (hInL sewn.left.last) (hInL sewn.left.first)).trans
      ((le_maximum (fun idx : Fin assembly.count =>
        let c := (assembly.decode idx).1
        let p := Mesh.Coordinates.decode (refined.mesh c) (coordinates.get c) (assembly.localIndex idx)
        (((models.get c).get p.1).get p.2.1).2.val.aligned.domain.2.val.diagonalSq) sewn.left.source).trans
        (Basic.le_max_right _ _))
  exact ord_shared_segment_seam_le
    (ordMaxSlope_ge_one models firstRows lastRows assembly) (ordMaxDiagSq_ge_one models assembly) targetPos
    hStart hFinish hRev1 hRev2 hDiag
    (fun ht1 ht2 => ordFace_lip models firstRows lastRows assembly left right sewn.left.source
      (Geometry.Rational.Box.contains_line (hInL sewn.left.first) (hInL sewn.left.last) ht1)
      (Geometry.Rational.Box.contains_line (hInL sewn.left.first) (hInL sewn.left.last) ht2))
    (fun ht1 ht2 => ordFace_lip models firstRows lastRows assembly left right sewn.right.source
      (Geometry.Rational.Box.contains_line hInR_a hInR_b ht1)
      (Geometry.Rational.Box.contains_line hInR_a hInR_b ht2))
    hGap d

set_option cleanup.letToHave false in
/-- Transport a face position across an equality of regular cells. -/
private theorem ord_transportPos (assembly : Incidence meshes)
    {c1 c2 : Fin faces.regulars.length} (hCell : c1 = c2)
    (pos : Mesh.Coordinates.FaceIndex (coordinates.get c1)) :
    let moved := Eq.mp (congrArg (fun c => Mesh.Coordinates.FaceIndex (coordinates.get c)) hCell) pos
    assembly.encode c2 (Mesh.Coordinates.encode (refined.mesh c2) (coordinates.get c2) moved) =
      assembly.encode c1 (Mesh.Coordinates.encode (refined.mesh c1) (coordinates.get c1) pos) ∧
      moved.1.val = pos.1.val ∧ moved.2.1 = pos.2.1 := by
  cases hCell
  exact ⟨rfl, rfl, rfl⟩

set_option cleanup.letToHave false in
/-- Same-cell, same-leaf ordinary contact has exact zero dyadic defect sum. -/
private theorem ordContact_sameLeaf (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes) (target : Rational) (targetPos : 0 < target) {stage : Nat}
    (left : LeafPrimitives firstRows models stage) (right : LeafPrimitives lastRows models stage)
    (actual : SourceContact assembly.triangulation.faces)
    (order : actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first ∧
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first)
    (sameCell : (sourcePosition refined coordinates assembly actual.left).1 =
      (sourcePosition refined coordinates assembly actual.right).1)
    (sameLeaf : (sourcePosition refined coordinates assembly actual.left).2.1.val =
      (sourcePosition refined coordinates assembly actual.right).2.1.val)
    (d : Nat) :
    let pair (f : Fin assembly.count) (z : Canonical) : PrimitivePoint :=
      ⟨(left.facePolynomial assembly f).eval z, (right.facePolynomial assembly f).eval z⟩
    let pt (f : Fin assembly.count) (slot : Fin 3) :=
      vertices.coordinate (corner (assembly.triangulation.faces f) slot)
    let defect (se : SourceEdge assembly.count) : Canonical :=
      dyadicEdgeWedge (fun z => (pair se.source z).sub (pair se.source (pt se.source se.first)))
        (pt se.source se.first) (pt se.source se.last) d
    normSq (defect actual.left + defect actual.right) ≤ target := by
  intro pair pt defect
  let first := sourcePosition refined coordinates assembly actual.left
  let last := sourcePosition refined coordinates assembly actual.right
  have diag := assembly.sameLeaf_opposite_diagonal coordinates actual order.1 order.2 sameCell sameLeaf
  let moved := Eq.mp (congrArg (fun c => Mesh.Coordinates.FaceIndex (coordinates.get c)) sameCell.symm) last.2
  have hT := ord_transportPos assembly sameCell.symm last.2
  have hFirstIdx := sourcePosition_index refined coordinates assembly actual.left
  have hLastIdx : assembly.encode first.1 (Mesh.Coordinates.encode (refined.mesh first.1)
      (coordinates.get first.1) moved) = actual.right.source :=
    hT.1.trans (sourcePosition_index refined coordinates assembly actual.right)
  have hLeafEq : first.2.1 = moved.1 := Fin.ext (sameLeaf.trans hT.2.1.symm)
  have hSheetEq : first.2.2.1 = moved.2.1 := diag.1.trans hT.2.2.symm
  have hSamePolyL := facePoly_eq_of_indices (left.facePolynomial assembly)
    (fun leaf sheet => (((left.get first.1).get leaf).get sheet).primitive.value)
    hFirstIdx hLastIdx
    (left.facePolynomial_encode assembly first.1 first.2)
    (left.facePolynomial_encode assembly first.1 moved) hLeafEq hSheetEq
  have hSamePolyR := facePoly_eq_of_indices (right.facePolynomial assembly)
    (fun leaf sheet => (((right.get first.1).get leaf).get sheet).primitive.value)
    hFirstIdx hLastIdx
    (right.facePolynomial_encode assembly first.1 first.2)
    (right.facePolynomial_encode assembly first.1 moved) hLeafEq hSheetEq
  have hRev1 : pt actual.right.source actual.right.first = pt actual.left.source actual.left.last :=
    congrArg vertices.coordinate (congrArg OrientedEdge.start actual.opposite)
  have hRev2 : pt actual.right.source actual.right.last = pt actual.left.source actual.left.first :=
    congrArg vertices.coordinate (congrArg OrientedEdge.finish actual.opposite)
  exact ord_normSq_le_of_zero
    (ord_same_poly_defect_zero d hSamePolyL hSamePolyR hRev1 hRev2) targetPos

set_option cleanup.letToHave false in
/-- Same-cell, distinct-leaf (internal seam) ordinary contact defect bound. -/
private theorem ordContact_internal {retained : Exteriors.Sewing.Coordinates sewing coordinates}
    (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (internal : coordinates.InternalContacts) (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (target : Rational) (targetPos : 0 < target)
    {tol : Rational} (tolPos : 0 < tol)
    (tolLe : tol ≤ (ordContactTolerance models firstRows lastRows assembly internal exterior target targetPos).val)
    (paid : LeafRefinements models tol)
    (left : LeafPrimitives firstRows models paid.stage) (right : LeafPrimitives lastRows models paid.stage)
    (actual : SourceContact assembly.triangulation.faces)
    (order : actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first ∧
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first)
    (sameCell : (sourcePosition refined coordinates assembly actual.left).1 =
      (sourcePosition refined coordinates assembly actual.right).1)
    (diffLeaf : (sourcePosition refined coordinates assembly actual.left).2.1.val ≠
      (sourcePosition refined coordinates assembly actual.right).2.1.val)
    (d : Nat) :
    let pair (f : Fin assembly.count) (z : Canonical) : PrimitivePoint :=
      ⟨(left.facePolynomial assembly f).eval z, (right.facePolynomial assembly f).eval z⟩
    let pt (f : Fin assembly.count) (slot : Fin 3) :=
      vertices.coordinate (corner (assembly.triangulation.faces f) slot)
    let defect (se : SourceEdge assembly.count) : Canonical :=
      dyadicEdgeWedge (fun z => (pair se.source z).sub (pair se.source (pt se.source se.first)))
        (pt se.source se.first) (pt se.source se.last) d
    normSq (defect actual.left + defect actual.right) ≤ target := by
  intro pair pt defect
  let sub := ordContactSubTarget
    (ordMaxSlope models firstRows lastRows assembly) (ordMaxDiagSq models assembly) target
    (ordMaxSlope_ge_one models firstRows lastRows assembly) (ordMaxDiagSq_ge_one models assembly) targetPos
  let req1 := (prepareOrdinarySeamRequest firstRows models internal exterior sub.val sub.property).of_le
    tol tolPos (tolLe.trans (Basic.min_le_left _ _))
  let req2 := (prepareOrdinarySeamRequest lastRows models internal exterior sub.val sub.property).of_le
    tol tolPos (tolLe.trans (Basic.min_le_right _ _))
  let first := sourcePosition refined coordinates assembly actual.left
  let last := sourcePosition refined coordinates assembly actual.right
  let moved := Eq.mp (congrArg (fun cell => Mesh.Coordinates.FaceIndex (coordinates.get cell)) sameCell.symm) last.2
  have hT := ord_transportPos assembly sameCell.symm last.2
  have hRightIdx : assembly.encode first.1
      (Mesh.Coordinates.encode (refined.mesh first.1) (coordinates.get first.1) moved) = actual.right.source :=
    hT.1.trans (sourcePosition_index refined coordinates assembly actual.right)
  have hLeaves : first.2.1 ≠ moved.1 := fun h => diffLeaf ((congrArg Fin.val h).trans hT.2.1)
  have hFirstIdx := sourcePosition_index refined coordinates assembly actual.left
  let encode (position : Mesh.Coordinates.FaceIndex (coordinates.get first.1)) :=
    assembly.encode first.1 (Mesh.Coordinates.encode (refined.mesh first.1) (coordinates.get first.1) position)
  let readE (side : Fin 3) (index : Fin assembly.count) := (assembly.triangulation.faces index).edge side
  have hFirstEdge : actual.left.project assembly.triangulation.faces = readE actual.left.first (encode first.2) :=
    (actual.left.project_eq_edge order.1).trans (congrArg (readE actual.left.first) hFirstIdx).symm
  have hLastEdge : actual.right.project assembly.triangulation.faces = readE actual.right.first (encode moved) :=
    (actual.right.project_eq_edge order.2).trans (congrArg (readE actual.right.first) hRightIdx).symm
  have hRev := hLastEdge.symm.trans (actual.opposite.trans (congrArg OrientedEdge.reverse hFirstEdge))
  exact (assembly.internalLeaf_sourceContact_indexed coordinates internal first.1
      first.2.1 moved.1 hLeaves first.2.2.1 moved.2.1 first.2.2.2 moved.2.2
      actual.left.first actual.right.first hRev).elim fun idx hIdx =>
    hIdx.elim fun sheet hProjected => by
      let ret := ((internal.get first.1).get idx).2
      let sewn := assembly.internalLeafSourceContact coordinates first.1 ret sheet
      have hSewnOrder := assembly.internalLeafSourceContact_cyclic coordinates first.1 ret sheet
      refine ord_normSq_le_of_eq
        (ordContact_sameOrSwap (assembly.face_edge_injective coordinates) pair pt d actual sewn order hSewnOrder
          (hProjected.elim (fun h => Or.inl (hFirstEdge.trans h)) (fun h => Or.inr (hFirstEdge.trans h)))) ?_
      let seam := ret.seam
      let orig := seam.first.1.indexedEdge seam.first.2.val sheet
      let keyFn (e : OrientedEdge vertices.count) := (vertices.coordinate e.start, vertices.coordinate e.finish)
      have hEndsKey : keyFn (sewn.left.project assembly.triangulation.faces) =
          signedKey seam.first.1 seam.first.2.val := by
        have hSel := congrArg (fun s : SourceEdge assembly.count => s.project assembly.triangulation.faces)
          (assembly.internalLeafSourceContact_left coordinates first.1 ret sheet)
        have hNat := hSel.trans (BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates.sourceOfSide_project
          coordinates assembly first.1 ret.firstLocation seam.first.2.val sheet)
        have hMap : keyFn (Purelib.Topology.Surface.Sewing.VertexSewing.OrientedEdge.map
            (identified.cellMap first.1) orig) =
            ((refined.mesh first.1).vertices.coordinate orig.start,
              (refined.mesh first.1).vertices.coordinate orig.finish) :=
          Prod.ext (identified.cellMap_coordinate first.1 orig.start).symm
            (identified.cellMap_coordinate first.1 orig.finish).symm
        exact (congrArg keyFn hNat).trans (hMap.trans (seam.first.1.indexedEdge_coordinates seam.first.2.val sheet))
      have hStart : pt sewn.left.source sewn.left.first = internal.origin first.1 idx :=
        congrArg Prod.fst hEndsKey
      have hFinish : pt sewn.left.source sewn.left.last =
          internal.origin first.1 idx + internal.direction first.1 idx :=
        (congrArg Prod.snd hEndsKey).trans (ord_pair_snd_eq (signedKey seam.first.1 seam.first.2.val))
      have hFirstIdxE := congrArg SourceEdge.source
        (assembly.internalLeafSourceContact_left coordinates first.1 ret sheet)
      have hLastIdxE := congrArg SourceEdge.source
        (assembly.internalLeafSourceContact_right coordinates first.1 ret sheet)
      have hPolyL1 : left.facePolynomial assembly sewn.left.source =
          (internal.firstPrimitive first.1 idx left sheet).primitive.value :=
        (congrArg (left.facePolynomial assembly) hFirstIdxE).trans
          (left.facePolynomial_encode assembly first.1 (ret.firstPosition sheet))
      have hPolyR1 : left.facePolynomial assembly sewn.right.source =
          (internal.lastPrimitive first.1 idx left sheet).primitive.value :=
        (congrArg (left.facePolynomial assembly) hLastIdxE).trans
          (left.facePolynomial_encode assembly first.1 (ret.lastPosition sheet))
      have hPolyL2 : right.facePolynomial assembly sewn.left.source =
          (internal.firstPrimitive first.1 idx right sheet).primitive.value :=
        (congrArg (right.facePolynomial assembly) hFirstIdxE).trans
          (right.facePolynomial_encode assembly first.1 (ret.firstPosition sheet))
      have hPolyR2 : right.facePolynomial assembly sewn.right.source =
          (internal.lastPrimitive first.1 idx right sheet).primitive.value :=
        (congrArg (right.facePolynomial assembly) hLastIdxE).trans
          (right.facePolynomial_encode assembly first.1 (ret.lastPosition sheet))
      let c1 := internal.prepareCoefficientPayment first.1 idx firstRows paid sheet tolPos
      let c2 := internal.prepareCoefficientPayment first.1 idx lastRows paid sheet tolPos
      have hPaid1 : 24 * SeamCoefficientPayment.bound c1 * tol * normSq (internal.direction first.1 idx) ≤ sub.val :=
        (ord_mul_unit_sq _).trans_le (req1.internal_le paid first.1 idx sheet)
      have hPaid2 : 24 * SeamCoefficientPayment.bound c2 * tol * normSq (internal.direction first.1 idx) ≤ sub.val :=
        (ord_mul_unit_sq _).trans_le (req2.internal_le paid first.1 idx sheet)
      exact ordContact_seamBound models firstRows lastRows assembly ordered target targetPos left right
        sewn (internal.origin first.1 idx) (internal.direction first.1 idx) d hStart hFinish
        (ord_gap_of_poly_eq hPolyL1 hPolyR1 hPolyL2 hPolyR2 fun ht1 ht2 =>
          ⟨(internal.increment_gap_le first.1 idx left ordered c1 tolPos ht2 ht1).trans
              (Arithmetic.mul_le_mul_of_nonneg_right_direct hPaid1 (Arithmetic.sq_nonneg_direct _)),
            (internal.increment_gap_le first.1 idx right ordered c2 tolPos ht2 ht1).trans
              (Arithmetic.mul_le_mul_of_nonneg_right_direct hPaid2 (Arithmetic.sq_nonneg_direct _))⟩)

set_option cleanup.letToHave false in
/-- Distinct-cell (exterior seam) ordinary contact defect bound. -/
private theorem ordContact_exterior {retained : Exteriors.Sewing.Coordinates sewing coordinates}
    (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (internal : coordinates.InternalContacts) (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
    (target : Rational) (targetPos : 0 < target)
    {tol : Rational} (tolPos : 0 < tol)
    (tolLe : tol ≤ (ordContactTolerance models firstRows lastRows assembly internal exterior target targetPos).val)
    (paid : LeafRefinements models tol)
    (left : LeafPrimitives firstRows models paid.stage) (right : LeafPrimitives lastRows models paid.stage)
    (actual : SourceContact assembly.triangulation.faces)
    (order : actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first ∧
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first)
    (diffCell : (sourcePosition refined coordinates assembly actual.left).1 ≠
      (sourcePosition refined coordinates assembly actual.right).1)
    (d : Nat) :
    let pair (f : Fin assembly.count) (z : Canonical) : PrimitivePoint :=
      ⟨(left.facePolynomial assembly f).eval z, (right.facePolynomial assembly f).eval z⟩
    let pt (f : Fin assembly.count) (slot : Fin 3) :=
      vertices.coordinate (corner (assembly.triangulation.faces f) slot)
    let defect (se : SourceEdge assembly.count) : Canonical :=
      dyadicEdgeWedge (fun z => (pair se.source z).sub (pair se.source (pt se.source se.first)))
        (pt se.source se.first) (pt se.source se.last) d
    normSq (defect actual.left + defect actual.right) ≤ target := by
  intro pair pt defect
  let sub := ordContactSubTarget
    (ordMaxSlope models firstRows lastRows assembly) (ordMaxDiagSq models assembly) target
    (ordMaxSlope_ge_one models firstRows lastRows assembly) (ordMaxDiagSq_ge_one models assembly) targetPos
  let req1 := (prepareOrdinarySeamRequest firstRows models internal exterior sub.val sub.property).of_le
    tol tolPos (tolLe.trans (Basic.min_le_left _ _))
  let req2 := (prepareOrdinarySeamRequest lastRows models internal exterior sub.val sub.property).of_le
    tol tolPos (tolLe.trans (Basic.min_le_right _ _))
  have hOpposite : (assembly.triangulation.faces actual.right.source).edge actual.right.first =
      ((assembly.triangulation.faces actual.left.source).edge actual.left.first).reverse :=
    (actual.right.project_eq_edge order.2).symm.trans
      (actual.opposite.trans (congrArg OrientedEdge.reverse (actual.left.project_eq_edge order.1)))
  exact (exterior.crossCell_sourceContact assembly actual.left.source actual.right.source
      actual.left.first actual.right.first diffCell hOpposite).elim fun idx hIdx =>
    hIdx.elim fun sheet hProjected => by
      let contact := exterior.get idx
      let sewn := contact.sourceContact assembly sheet
      have hSewnOrder := contact.sourceContact_cyclic assembly sheet
      have hLeftEdge := actual.left.project_eq_edge (faces := assembly.triangulation.faces) order.1
      refine ord_normSq_le_of_eq
        (ordContact_sameOrSwap (assembly.face_edge_injective coordinates) pair pt d actual sewn order hSewnOrder
          (hProjected.elim (fun h => Or.inl (hLeftEdge.trans h)) (fun h => Or.inr (hLeftEdge.trans h)))) ?_
      let candidate := sewing.candidateAt (Fin.cast exterior.count_eq idx)
      have hEndsKey := contact.firstSource_key assembly sheet
      have hStart : pt sewn.left.source sewn.left.first = contact.origin := congrArg Prod.fst hEndsKey
      have hFinish : pt sewn.left.source sewn.left.last = contact.origin + contact.direction :=
        (congrArg Prod.snd hEndsKey).trans (ord_pair_snd_eq (signedKey contact.seam.first.1 contact.seam.first.2.val))
      have hPolyL1 : left.facePolynomial assembly sewn.left.source =
          (contact.firstLeafPrimitive left sheet).primitive.value :=
        left.facePolynomial_encode assembly candidate.first.face (contact.firstModelPosition sheet)
      have hPolyR1 : left.facePolynomial assembly sewn.right.source =
          (contact.lastLeafPrimitive left sheet).primitive.value :=
        left.facePolynomial_encode assembly candidate.last.face (contact.lastModelPosition sheet)
      have hPolyL2 : right.facePolynomial assembly sewn.left.source =
          (contact.firstLeafPrimitive right sheet).primitive.value :=
        right.facePolynomial_encode assembly candidate.first.face (contact.firstModelPosition sheet)
      have hPolyR2 : right.facePolynomial assembly sewn.right.source =
          (contact.lastLeafPrimitive right sheet).primitive.value :=
        right.facePolynomial_encode assembly candidate.last.face (contact.lastModelPosition sheet)
      let c1 := contact.prepareCoefficientPayment firstRows paid sheet tolPos
      let c2 := contact.prepareCoefficientPayment lastRows paid sheet tolPos
      have hPaid1 : 24 * SeamCoefficientPayment.bound c1 * tol * normSq contact.direction ≤ sub.val :=
        (ord_mul_unit_sq _).trans_le (req1.exterior_le paid idx sheet)
      have hPaid2 : 24 * SeamCoefficientPayment.bound c2 * tol * normSq contact.direction ≤ sub.val :=
        (ord_mul_unit_sq _).trans_le (req2.exterior_le paid idx sheet)
      exact ordContact_seamBound models firstRows lastRows assembly ordered target targetPos left right
        sewn contact.origin contact.direction d hStart hFinish
        (ord_gap_of_poly_eq hPolyL1 hPolyR1 hPolyL2 hPolyR2 fun ht1 ht2 =>
          ⟨(contact.increment_gap_le left ordered c1 tolPos ht2 ht1).trans
              (Arithmetic.mul_le_mul_of_nonneg_right_direct hPaid1 (Arithmetic.sq_nonneg_direct _)),
            (contact.increment_gap_le right ordered c2 tolPos ht2 ht1).trans
              (Arithmetic.mul_le_mul_of_nonneg_right_direct hPaid2 (Arithmetic.sq_nonneg_direct _))⟩)

end OrdinaryRegion

set_option cleanup.letToHave false in
/-- Closed statement that every ordinary face satisfies `normSq (dyadicTriangleBoundaryWedge ...) ≤ target`
at any depth `d ≥ ordFaceDepth` and any reciprocal stage. -/
@[expose] public def ordFace_dyadicBoundary_leStatement : Prop :=
  ∀ {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells chosenDepth}
    {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
    {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {coordinates : Coordinates refined}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    {current start : Nat}
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes),
    sources.depth ≤ chosenDepth →
    ∀ (target : Rational) (targetPos : 0 < target) (stage : Nat)
      (left : LeafPrimitives firstRows models stage) (right : LeafPrimitives lastRows models stage)
      (d : Nat),
      ordFaceDepth models firstRows lastRows assembly target targetPos ≤ d →
      ∀ (index : Fin assembly.count),
        let pair (z : Canonical) : PrimitivePoint :=
          ⟨(left.facePolynomial assembly index).eval z, (right.facePolynomial assembly index).eval z⟩
        let pt (slot : Fin 3) := vertices.coordinate (corner (assembly.triangulation.faces index) slot)
        normSq (dyadicTriangleBoundaryWedge pair (pt 0) (pt 1) (pt 2) d) ≤ target

set_option cleanup.letToHave false in
/-- Every ordinary face satisfies `normSq (dyadicTriangleBoundaryWedge ...) ≤ target` at any depth `d ≥ ordFaceDepth`
and ANY reciprocal stage `stage`. -/
public theorem ordFace_dyadicBoundary_le : ordFace_dyadicBoundary_leStatement := by
  intro _chosenDepth _degree _DegreeShape _curve _neighborhoods _higher _bank _faces _frames _edges _cells
    refined _exteriors _sewing _vertices _identified _meshes coordinates _savedPolynomial _constants _ceiling
    _sources _current _start _firstCoeffs _lastCoeffs models firstRows lastRows assembly ordered target
    targetPos _stage left right d hDepth index pair pt
  let cell := (assembly.decode index).1
  let pos := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex index)
  let model := (((models.get cell).get pos.1).get pos.2.1).2.val
  let box := model.aligned.domain.2.val
  let bounds := BoundaryPrimitive.prepareDerivativeBounds model
  let bL := ((left.get cell).get pos.1).get pos.2.1
  let bR := ((right.get cell).get pos.1).get pos.2.1
  let primL := bL.withDerivativeBounds bounds
  let primR := bR.withDerivativeBounds bounds
  have hValL : primL.value = left.facePolynomial assembly index := bL.withDerivativeBounds_value bounds
  have hValR : primR.value = right.facePolynomial assembly index := bR.withDerivativeBounds_value bounds
  have hCoeffOk : ∀ z, box.Contains z →
      max (normSq (bL.polynomial.eval z)) (normSq (bR.polynomial.eval z)) ≤
        max 0 (max (BoundaryPrimitive.valueCeiling firstRows box bounds.inverseUpper)
          (BoundaryPrimitive.valueCeiling lastRows box bounds.inverseUpper)) := fun z hz =>
    Basic.max_le
      (((bL.value_le bounds z hz).trans (Basic.le_max_left _ _)).trans (Basic.le_max_right _ _))
      (((bR.value_le bounds z hz).trans (Basic.le_max_right _ _)).trans (Basic.le_max_right _ _))
  have hRemOk : max primL.remainderBound primR.remainderBound ≤
      max 0 (max (4 * PowerSum.derivativeBound firstRows.val box bounds.inverseUpper bounds.bound)
        (4 * PowerSum.derivativeBound lastRows.val box bounds.inverseUpper bounds.bound)) :=
    Basic.max_le
      (((bL.withDerivativeBounds_remainderBound bounds).trans_le
        (Basic.le_max_left _ _)).trans (Basic.le_max_right _ _))
      (((bR.withDerivativeBounds_remainderBound bounds).trans_le
        (Basic.le_max_right _ _)).trans (Basic.le_max_right _ _))
  have hIn (slot : Fin 3) : box.Contains (pt slot) := models.assembled_corner_inside assembly ordered index slot
  have hTri : BoxTriangleDiameter box (pt 0) (pt 1) (pt 2) box.diagonalSq :=
    ⟨⟨hIn 0, box.normSq_sub_le_diagonalSq (hIn 1) (hIn 0)⟩,
      ⟨hIn 1, box.normSq_sub_le_diagonalSq (hIn 2) (hIn 1)⟩,
      ⟨hIn 2, box.normSq_sub_le_diagonalSq (hIn 0) (hIn 2)⟩⟩
  have hPairEq : ∀ z, (⟨primL.value.eval z, primR.value.eval z⟩ : PrimitivePoint) = pair z := fun z =>
    congrArg₂ PrimitivePoint.mk (congrArg (fun p : CoefficientPolynomial => p.eval z) hValL)
      (congrArg (fun p : CoefficientPolynomial => p.eval z) hValR)
  have hDGe : ordFaceDepthAt models firstRows lastRows assembly target targetPos index ≤ d :=
    (le_finMaxNatOrd 0 (ordFaceDepthAt models firstRows lastRows assembly target targetPos) index).trans hDepth
  exact ordFaceScalarDepth_paid primL primR targetPos hCoeffOk hRemOk hTri hPairEq hDGe

set_option cleanup.letToHave false in
/-- Closed statement that every cyclic ordinary–ordinary contact satisfies
`normSq (defect left + defect right) ≤ target` at any depth `d` whenever `tol ≤ ordContactTolerance`. -/
@[expose] public def ordContact_defect_leStatement : Prop :=
  ∀ {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells chosenDepth}
    {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
    {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {coordinates : Coordinates refined}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    {current start : Nat}
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    {retained : Exteriors.Sewing.Coordinates sewing coordinates}
    (models : LeafModels coordinates sources current start)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (assembly : Incidence meshes),
    sources.depth ≤ chosenDepth →
    ∀ (internal : coordinates.InternalContacts)
      (exterior : Exteriors.Sewing.Contacts sewing coordinates retained)
      (target : Rational) (targetPos : 0 < target)
      {tol : Rational},
      0 < tol →
      tol ≤ (ordContactTolerance models firstRows lastRows assembly internal exterior target targetPos).val →
      ∀ (paid : LeafRefinements models tol)
        (left : LeafPrimitives firstRows models paid.stage) (right : LeafPrimitives lastRows models paid.stage)
        (actual : SourceContact assembly.triangulation.faces),
        (actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first ∧
          actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first) →
        ∀ (d : Nat),
          let pair (f : Fin assembly.count) (z : Canonical) : PrimitivePoint :=
            ⟨(left.facePolynomial assembly f).eval z, (right.facePolynomial assembly f).eval z⟩
          let pt (f : Fin assembly.count) (slot : Fin 3) :=
            vertices.coordinate (corner (assembly.triangulation.faces f) slot)
          let defect (se : SourceEdge assembly.count) : Canonical :=
            dyadicEdgeWedge (fun z => (pair se.source z).sub (pair se.source (pt se.source se.first)))
              (pt se.source se.first) (pt se.source se.last) d
          normSq (defect actual.left + defect actual.right) ≤ target

set_option cleanup.letToHave false in
/-- Every cyclic ordinary–ordinary contact satisfies `normSq (defect left + defect right) ≤ target` at ANY depth `d`
whenever `tol ≤ ordContactTolerance`. -/
public theorem ordContact_defect_le : ordContact_defect_leStatement := by
  intro _chosenDepth _degree _DegreeShape _curve _neighborhoods _higher _bank _faces _frames _edges _cells
    refined _exteriors _sewing _vertices _identified _meshes coordinates _savedPolynomial _constants _ceiling
    _sources _current _start _firstCoeffs _lastCoeffs _retained models firstRows lastRows assembly ordered
    internal exterior target targetPos _tol tolPos tolLe paid left right actual order d
  let first := sourcePosition refined coordinates assembly actual.left
  let last := sourcePosition refined coordinates assembly actual.right
  exact if sameCell : first.1 = last.1 then
    if sameLeaf : first.2.1.val = last.2.1.val then
      ordContact_sameLeaf models firstRows lastRows assembly target targetPos left right actual order
        sameCell sameLeaf d
    else
      ordContact_internal models firstRows lastRows assembly ordered internal exterior target targetPos
        tolPos tolLe paid left right actual order sameCell sameLeaf d
  else
    ordContact_exterior models firstRows lastRows assembly ordered internal exterior target targetPos
      tolPos tolLe paid left right actual order sameCell d

end Purelib.Curves.Superelliptic.Periods.HigherDegree
