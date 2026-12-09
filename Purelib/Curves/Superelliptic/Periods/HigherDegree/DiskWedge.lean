module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.GridHomotopy
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SubdividedStokes
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Subdivided face-interior and disk–disk contact wedge bounds on infinity disks

Provides stage-independent dyadic depths paying every infinity-disk face's
`dyadicTriangleBoundaryWedge`, exact corner-readback shift stripping, and
exact zero cancellation of every radial disk–disk contact defect.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
  (BoxTriangleDiameter dyadicEdgeWedge dyadicEdgeWedge_reverse dyadicTriangleBoundaryWedge)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid.ComponentPoint (ChartParameter)

/-- Maximum of a `Fin`-indexed natural family above an initial floor (constructive, axiom-free). -/
private def finMaxNatDisk : {n : Nat} → Nat → (Fin n → Nat) → Nat
  | 0, init, _ => init
  | _ + 1, init, f => finMaxNatDisk (max init (f 0)) (fun i => f i.succ)

/-- Every entry is at most `finMaxNatDisk`. -/
private theorem le_finMaxNatDisk : ∀ {n : Nat} (init : Nat) (f : Fin n → Nat) (i : Fin n),
    f i ≤ finMaxNatDisk init f
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, init, f, ⟨0, _⟩ => by
    have hInitLe : ∀ {k : Nat} (a : Nat) (g : Fin k → Nat), a ≤ finMaxNatDisk a g := by
      intro k
      induction k with
      | zero => intro a _; exact Nat.le_refl a
      | succ k ih => intro a g; exact (Data.Nat.Order.le_max_left a (g 0)).trans (ih _ _)
    exact (Data.Nat.Order.le_max_right init (f 0)).trans (hInitLe _ _)
  | _ + 1, init, f, ⟨k + 1, hk⟩ =>
    le_finMaxNatDisk (max init (f 0)) (fun j => f j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Translating all three corners of `triangleWedgeArea` by a constant leaves the wedge unchanged. -/
public theorem triangleWedgeArea_shift (a b c shift : PrimitivePoint) :
    triangleWedgeArea (a.sub shift) (b.sub shift) (c.sub shift) = triangleWedgeArea a b c := by
  unfold triangleWedgeArea PrimitivePoint.sub
  ring1

/-- Transport a `DensePrimitive` across a box equality while retaining its polynomial and remainder bound. -/
private def castDensePrimitiveBox {p : CoefficientPolynomial} {b1 b2 : Box}
    (h : b1 = b2) (prim : DensePrimitive p b1) :
    { q : DensePrimitive p b2 // q.value = prim.value ∧ q.remainderBound = prim.remainderBound } := by
  cases h; exact ⟨prim, rfl, rfl⟩

/-- Dyadic edge wedge of a single pair of functions on reversed endpoints cancels identically. -/
private theorem same_pair_reversed_defect_zero (pair : Canonical → PrimitivePoint) (a b : Canonical) (d : Nat) :
    dyadicEdgeWedge (fun z => (pair z).sub (pair a)) a b d +
      dyadicEdgeWedge (fun z => (pair z).sub (pair b)) b a d = 0 := by
  rw [dyadicEdgeWedge_sub_start_eq_sub_finish pair b a d, dyadicEdgeWedge_reverse _ a b d]
  ring1

/-- Standalone dyadic depth paying `dyadicTriangleBoundaryWedge ≤ target` for any triangle in `box`. -/
private def dyadicBoxFaceDepth (box : Box) (pL pR : CoefficientPolynomial) (remL remR target : Rational)
    (targetPos : 0 < target) : Nat :=
  let coeff := max 0 (max (denseEvalNormBound pL box) (denseEvalNormBound pR box))
  let rem := max 0 (max remL remR)
  let base := (Selection.build box.diagonalSq box.diagonalSq_nonneg 0 1 (by decide)).stage
  let factor := 16 * (2 * coeff * rem + rem ^ 2)
  let scale := (4 : Rational) ^ (2 * base) * factor
  have hCoeffNonneg : 0 ≤ coeff := Basic.le_max_left _ _
  have hRemNonneg : 0 ≤ rem := Basic.le_max_left _ _
  have hFactorNonneg : 0 ≤ factor :=
    Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) hCoeffNonneg) hRemNonneg)
        (Arithmetic.sq_nonneg_direct rem))
  have hScaleNonneg : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide) (2 * base)) hFactorNonneg
  base + (Selection.build scale hScaleNonneg 0 target targetPos).stage

/-- Any triangle inside `box` satisfies `normSq (dyadicTriangleBoundaryWedge ...) ≤ target`
at every depth `d ≥ dyadicBoxFaceDepth`. -/
private theorem dyadicBoxFaceDepth_le {box : Box} {pL pR : CoefficientPolynomial}
    (primL : DensePrimitive pL box) (primR : DensePrimitive pR box)
    {remL remR : Rational} (hRemL : primL.remainderBound ≤ remL) (hRemR : primR.remainderBound ≤ remR)
    (target : Rational) (targetPos : 0 < target)
    {a b c : Canonical} (ha : box.Contains a) (hb : box.Contains b) (hc : box.Contains c)
    {d : Nat} (hD : dyadicBoxFaceDepth box pL pR remL remR target targetPos ≤ d) :
    normSq (dyadicTriangleBoundaryWedge (fun z => ⟨primL.value.eval z, primR.value.eval z⟩) a b c d) ≤ target := by
  let coeff := max 0 (max (denseEvalNormBound pL box) (denseEvalNormBound pR box))
  let rem := max 0 (max remL remR)
  have hCoeffOk : ∀ z, box.Contains z → max (normSq (pL.eval z)) (normSq (pR.eval z)) ≤ coeff := fun z hz =>
    Basic.max_le
      (((normSq_eval_le_denseEvalNormBound pL hz).trans (Basic.le_max_left _ _)).trans (Basic.le_max_right _ _))
      (((normSq_eval_le_denseEvalNormBound pR hz).trans (Basic.le_max_right _ _)).trans (Basic.le_max_right _ _))
  have hRemOk : max primL.remainderBound primR.remainderBound ≤ rem :=
    Basic.max_le ((hRemL.trans (Basic.le_max_left _ _)).trans (Basic.le_max_right _ _))
      ((hRemR.trans (Basic.le_max_right _ _)).trans (Basic.le_max_right _ _))
  have hTri : BoxTriangleDiameter box a b c box.diagonalSq :=
    ⟨⟨ha, box.normSq_sub_le_diagonalSq hb ha⟩,
      ⟨hb, box.normSq_sub_le_diagonalSq hc hb⟩,
      ⟨hc, box.normSq_sub_le_diagonalSq ha hc⟩⟩
  let base := (Selection.build box.diagonalSq box.diagonalSq_nonneg 0 1 (by decide)).stage
  let factor := 16 * (2 * coeff * rem + rem ^ 2)
  let scale := (4 : Rational) ^ (2 * base) * factor
  have hCoeffNonneg : 0 ≤ coeff := Basic.le_max_left _ _
  have hRemNonneg : 0 ≤ rem := Basic.le_max_left _ _
  have hFactorNonneg : 0 ≤ factor :=
    Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) hCoeffNonneg) hRemNonneg)
        (Arithmetic.sq_nonneg_direct rem))
  have hScaleNonneg : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide) (2 * base)) hFactorNonneg
  let sel := Selection.build scale hScaleNonneg 0 target targetPos
  have hDUnf : base + sel.stage ≤ d := hD
  let dExtra := d - base
  have hdEq : base + dExtra = d := by omega0
  have hSelLe : sel.stage ≤ dExtra := by omega0
  have hBound := dyadicTriangleBoundaryWedge_normSq_le_any primL primR hCoeffOk hRemOk
    box.diagonalSq_nonneg hTri dExtra
  dsimp only at hBound
  rw [hdEq] at hBound
  exact hBound.trans
    ((quarterRadius_antitone hScaleNonneg hSelLe).trans (sel.allowance_eq.symm.trans_le sel.accurate.le))

section DiskFaces

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  (charts : ComponentCoordinates products)
  {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
  (firstRows : curve.RowPolynomials firstCoeffs)
  (lastRows : curve.RowPolynomials lastCoeffs)

/-- Dyadic depth paying every disk face in component `chart` at fixed `modelStage` up to `target`. -/
public def diskFaceDepthAt (modelStage : Nat) (target : Rational) (targetPos : 0 < target)
    (chart : Fin products.components.components.length) : Nat :=
  let firstRet := prepareReciprocals charts firstRows 3
  let lastRet := prepareReciprocals charts lastRows 3
  let box := (firstRet.seed chart).domain
  let mixedL := firstRet.prepareMixed chart modelStage
  let mixedR := lastRet.prepareMixed chart modelStage
  dyadicBoxFaceDepth box mixedL.polynomial mixedR.polynomial
    mixedL.primitive.remainderBound mixedR.primitive.remainderBound target targetPos

/-- Common observation-stage-independent dyadic depth paying every infinity-disk face across all components. -/
public def diskFaceDepth (modelStage : Nat) (target : Rational) (targetPos : 0 < target) : Nat :=
  finMaxNatDisk 0 (diskFaceDepthAt charts firstRows lastRows modelStage target targetPos)

set_option cleanup.letToHave false in
/-- Every infinity-disk face satisfies `normSq (dyadicTriangleBoundaryWedge ...) ≤ target` at any depth
`d ≥ diskFaceDepth` and any observation stage, with exact shifted corner readback. -/
public theorem diskFace_dyadicBoundary_le (modelStage : Nat) (target : Rational) (targetPos : 0 < target)
    (chart : Fin products.components.components.length)
    {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
    (disk : Disk component word)
    {firstRim : Fin word.length → ChartParameter (prepareReciprocals charts firstRows 3) chart}
    {lastRim : Fin word.length → ChartParameter (prepareReciprocals charts lastRows 3) chart}
    {obsStage : Nat}
    (left : (prepareReciprocals charts firstRows 3).DiskRimPreparation chart disk firstRim obsStage modelStage)
    (right : (prepareReciprocals charts lastRows 3).DiskRimPreparation chart disk lastRim obsStage modelStage)
    (samePrograms : ∀ pos, (lastRim pos).val = (firstRim pos).val)
    (d : Nat) (hDepth : diskFaceDepth charts firstRows lastRows modelStage target targetPos ≤ d)
    (face : Fin disk.1.length) :
    let firstRet := prepareReciprocals charts firstRows 3
    let lastRet := prepareReciprocals charts lastRows 3
    let primL := (firstRet.prepareMixed chart modelStage).primitive
    let primR := (lastRet.prepareMixed chart modelStage).primitive
    let origin := charts.site.val.center
    let pos := Fin.cast disk.word_length face
    let next := Fin.cast disk.word_length.symm (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
    let pt : Fin 3 → Canonical := fun
      | ⟨0, _⟩ => origin
      | ⟨1, _⟩ => (left.2.1.val next).val
      | ⟨2, _⟩ => (left.2.1.val face).val
    let pair (z : Canonical) : PrimitivePoint := ⟨primL.value.eval z, primR.value.eval z⟩
    triangleWedgeArea ⟨left.2.2.2.val face 0, right.2.2.2.val face 0⟩
        ⟨left.2.2.2.val face 1, right.2.2.2.val face 1⟩
        ⟨left.2.2.2.val face 2, right.2.2.2.val face 2⟩ =
      triangleWedgeArea (pair (pt 0)) (pair (pt 1)) (pair (pt 2)) ∧
    normSq (dyadicTriangleBoundaryWedge pair (pt 0) (pt 1) (pt 2) d) ≤ target := by
  intro firstRet lastRet primL primR origin pos next pt pair
  have hDomEq : (firstRet.seed chart).domain = (lastRet.seed chart).domain :=
    (prepareReciprocals_model_geometry_eq firstRows lastRows charts 3 modelStage chart).1
  have hSamePt (idx : Fin disk.1.length) : (right.2.1.val idx).val = (left.2.1.val idx).val :=
    (DiskRimPreparation.point_sample_eq right idx).trans
      ((congrArg (fun prog => prog.sample obsStage) (samePrograms (Fin.cast disk.word_length idx))).trans
        (DiskRimPreparation.point_sample_eq left idx).symm)
  have hLeftRead := left.face_readings face
  have hRightRead := right.face_readings face
  have hModLEq : left.2.2.1.1.val.primitive.value = primL.value :=
    congrArg (fun m => m.primitive.value) left.2.2.1.1.property
  have hModREq : right.2.2.1.1.val.primitive.value = primR.value :=
    congrArg (fun m => m.primitive.value) right.2.2.1.1.property
  have hCorner0 : (⟨left.2.2.2.val face 0, right.2.2.2.val face 0⟩ : PrimitivePoint) =
      (pair (pt 0)).sub (pair origin) := by
    refine congrArg₂ PrimitivePoint.mk ?_ ?_
    · exact hLeftRead.1.trans (by change (0 : Canonical) = primL.value.eval origin - primL.value.eval origin; ring1)
    · exact hRightRead.1.trans (by change (0 : Canonical) = primR.value.eval origin - primR.value.eval origin; ring1)
  have hCorner1 : (⟨left.2.2.2.val face 1, right.2.2.2.val face 1⟩ : PrimitivePoint) =
      (pair (pt 1)).sub (pair origin) := by
    refine congrArg₂ PrimitivePoint.mk ?_ ?_
    · exact hLeftRead.2.1.trans ((left.2.2.1.2.property next).trans
        (congrArg (fun p : CoefficientPolynomial => p.eval (left.2.1.val next).val - p.eval origin) hModLEq))
    · exact hRightRead.2.1.trans ((right.2.2.1.2.property next).trans
        ((congrArg (fun p : CoefficientPolynomial => p.eval (right.2.1.val next).val - p.eval origin) hModREq).trans
          (congrArg (fun z => primR.value.eval z - primR.value.eval origin) (hSamePt next))))
  have hCorner2 : (⟨left.2.2.2.val face 2, right.2.2.2.val face 2⟩ : PrimitivePoint) =
      (pair (pt 2)).sub (pair origin) := by
    refine congrArg₂ PrimitivePoint.mk ?_ ?_
    · exact hLeftRead.2.2.trans ((left.2.2.1.2.property face).trans
        (congrArg (fun p : CoefficientPolynomial => p.eval (left.2.1.val face).val - p.eval origin) hModLEq))
    · exact hRightRead.2.2.trans ((right.2.2.1.2.property face).trans
        ((congrArg (fun p : CoefficientPolynomial => p.eval (right.2.1.val face).val - p.eval origin) hModREq).trans
          (congrArg (fun z => primR.value.eval z - primR.value.eval origin) (hSamePt face))))
  constructor
  · rw [hCorner0, hCorner1, hCorner2]
    exact triangleWedgeArea_shift (pair (pt 0)) (pair (pt 1)) (pair (pt 2)) (pair origin)
  · let primRCast := castDensePrimitiveBox hDomEq.symm primR
    have hDGe : diskFaceDepthAt charts firstRows lastRows modelStage target targetPos chart ≤ d :=
      (le_finMaxNatDisk 0 (diskFaceDepthAt charts firstRows lastRows modelStage target targetPos) chart).trans hDepth
    have hBound := dyadicBoxFaceDepth_le primL primRCast.val (Basic.le_refl _) primRCast.property.2.le target targetPos
      (firstRet.seed chart).center_inside (left.2.1.val next).property (left.2.1.val face).property hDGe
    have hPairEq : ∀ z, (⟨primL.value.eval z, primRCast.val.value.eval z⟩ : PrimitivePoint) = pair z := fun z =>
      congrArg₂ PrimitivePoint.mk rfl (congrArg (fun p : CoefficientPolynomial => p.eval z) primRCast.property.1)
    have hWedgeEq : dyadicTriangleBoundaryWedge (fun z => ⟨primL.value.eval z, primRCast.val.value.eval z⟩)
        (pt 0) (pt 1) (pt 2) d = dyadicTriangleBoundaryWedge pair (pt 0) (pt 1) (pt 2) d := by
      unfold dyadicTriangleBoundaryWedge
      rw [dyadicEdgeWedge_congr hPairEq, dyadicEdgeWedge_congr hPairEq, dyadicEdgeWedge_congr hPairEq]
    exact hWedgeEq ▸ hBound

end DiskFaces

/-- Exact zero cancellation of the dyadic edge defect across any internal radial contact of one infinity disk. -/
public theorem diskContact_defect_zero {original count : Nat} {component : Fin count}
    {word : List (OrientedEdge original)} (disk : Disk component word)
    (ordered : ∀ index : Fin word.length, (word.get index).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (unique : Function.Injective (fun index : Fin word.length => (word.get index).start))
    (origin : Canonical) (rimPt : Fin word.length → Canonical)
    (pair : Canonical → PrimitivePoint)
    (contact : SourceContact disk.2.val.triangulation.faces) (d : Nat) :
    let pt (face : Fin disk.1.length) (slot : Fin 3) : Canonical :=
      let pos := Fin.cast disk.word_length face
      let next := cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos
      match slot with
      | ⟨0, _⟩ => origin
      | ⟨1, _⟩ => rimPt next
      | ⟨2, _⟩ => rimPt pos
    let defect (se : SourceEdge disk.1.length) : Canonical :=
      dyadicEdgeWedge (fun z => (pair z).sub (pair (pt se.source se.first)))
        (pt se.source se.first) (pt se.source se.last) d
    defect contact.left + defect contact.right = 0 := by
  intro pt defect
  let shiftedRim : Data.Vector Canonical word.length := vectorOfFn fun idx => rimPt idx - origin
  have hPtEq (face : Fin disk.1.length) (slot : Fin 3) :
      pt face slot = disk.cornerValues shiftedRim face slot + origin := by
    have hRim := disk.cornerValues_rim shiftedRim face
    match slot with
    | ⟨0, _⟩ =>
      have h0 : disk.cornerValues shiftedRim face 0 = 0 := disk.cornerValues_center shiftedRim face
      change origin = disk.cornerValues shiftedRim face 0 + origin
      rw [h0]; ring1
    | ⟨1, _⟩ =>
      change rimPt _ = disk.cornerValues shiftedRim face 1 + origin
      rw [hRim.1, vectorOfFn_apply]
      ring1
    | ⟨2, _⟩ =>
      change rimPt _ = disk.cornerValues shiftedRim face 2 + origin
      rw [hRim.2, vectorOfFn_apply]
      ring1
  have hStart : pt contact.right.source contact.right.first = pt contact.left.source contact.left.last := by
    rw [hPtEq, hPtEq]
    exact congrArg (· + origin)
      (disk.cornerValues_eq_of_vertex ordered unique shiftedRim (congrArg OrientedEdge.start contact.opposite))
  have hFinish : pt contact.right.source contact.right.last = pt contact.left.source contact.left.first := by
    rw [hPtEq, hPtEq]
    exact congrArg (· + origin)
      (disk.cornerValues_eq_of_vertex ordered unique shiftedRim (congrArg OrientedEdge.finish contact.opposite))
  dsimp only [defect]
  rw [hStart, hFinish]
  exact same_pair_reversed_defect_zero pair
    (pt contact.left.source contact.left.first) (pt contact.left.source contact.left.last) d

end Purelib.Curves.Superelliptic.Periods.HigherDegree
