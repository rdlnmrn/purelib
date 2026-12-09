module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankInner.EnergyReadback
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerSupport
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Energy
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Support
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Energy.AffineTriangle.Boundary
import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Lipschitz
import Purelib.Tactic.Ring

/-! # Inner cap filling signed energy lower bound for any uniform Lipschitz slope -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib Purelib.Algebra.FiniteSum.Fin Purelib.Algebra.FiniteSum.Rational.Order
  Purelib.Data Purelib.Data.Rat.Fraction.Order Purelib.Geometry.Rational Purelib.Integration.Energy
  Purelib.Topology.Polygon Purelib.Topology.Mesh Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.RootIsolation.Power.Grid (FrameBank EdgeBank)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.PuncturedFaces.CellMeshes
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon
open BranchOverlaps.ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)

/-- Scalar helper for diagonal bound `w^2 + h^2 ≤ (w + h)^2`. -/
private theorem sum_sq_le_sq_add {w h : Rational} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    w ^ 2 + h ^ 2 ≤ (w + h) ^ 2 := by
  apply Arithmetic.le_of_sub_nonneg_direct
  have prod := Arithmetic.mul_nonneg_direct (show 0 ≤ (2 : Rational) by decide)
    (Arithmetic.mul_nonneg_direct hw hh)
  exact prod.trans_eq (by ring1)

set_option cleanup.letToHave false in
/-- Closed statement for the inner cap filling signed energy lower bound under a uniform Lipschitz slope. -/
@[expose] public def inner_energy_lower_of_lipschitzStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : BranchGrid.PuncturedFaces domains.val.bank}
    {frames : FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells} {exteriors : Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : Refinement cells (cells.depth + common)}
    {fineExteriors : Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : Refinement.VertexBank fine} {cycle : lifted.Cycle base}
    {start : Nat} {requested : Rational} {square : Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Data.Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : SeparatedBalancedPreparation.PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : FaceQuery.CornerBank G cap)
    {density : CoefficientPolynomial} {box : Box}
    (primitive : DensePrimitive density box),
    overlaps.cap.box.StrictInterior box →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box box →
    ∀ {slope : Rational},
      0 ≤ slope →
      (∀ {a b : Canonical}, box.Contains a → box.Contains b →
        normSq (primitive.value.eval a - primitive.value.eval b) ≤ slope * normSq (a - b)) →
      ∀ (sampleStage : Nat),
        let step := (1 / 2 : Rational) ^ G.retainedPath.sampling.depth
        let count := (cycle.edges.length : Rational)
        let innerFace (face : Fin (G.collar.count - 3 + 1)) :=
          FaceQuery.CornerBank.polynomialCornerEnergy G cap bank primitive.value sampleStage
            (cap.innerFaceIndex face)
        show Prop from -(2 * slope * (count * (G.innerSecantCoefficient ^ 2 * step))) ≤ sumFin innerFace

set_option cleanup.letToHave false in
/-- Inner cap filling signed energy lower bound for any nonnegative Lipschitz slope on the cap support. -/
public theorem inner_energy_lower_of_lipschitz :
    inner_energy_lower_of_lipschitzStatement := by
  intro _sheets _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined _exteriors
    _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank _density box primitive strict supportGap
    slope slopeNonneg lipschitz sampleStage _step _count innerFace
  let poly := primitive.value
  let polygon := G.polygon
  let collar := G.collar
  let data := cap.subdivisionTail.fillingTail.inner
  let filled := data.2
  let mesh := Collar.InnerFilling.inCollar polygon collar filled
  let next := Data.Fin.Cyclic.Successor.cyclicSuccessor polygon.joinedReadings_pos
  let coordinate := Collar.vertex polygon collar
  let point := fun vertex => Polygon.energyPrimitivePoint (poly.eval (coordinate vertex))
  let rimEdges : Fin polygon.joinedReadings.length → Stokes.OrientedEdge (2 * polygon.joinedReadings.length) :=
    fun index => ⟨IndexedQuadrilaterals.innerIndex index, IndexedQuadrilaterals.innerIndex (next index)⟩
  have originalWord : Collar.innerBoundary polygon collar = List.ofFn rimEdges :=
    (Collar.innerBoundary_eq polygon collar).trans (Data.List.OfFn.Basic.ofFn_congr fun index =>
      IndexedQuadrilaterals.cyclic_inner_edge polygon.joinedReadings_pos collar.mesh collar.faces_eq index)
  have meshBoundary : mesh.boundary = (List.ofFn rimEdges).reverse.map Stokes.OrientedEdge.reverse :=
    (Collar.InnerFilling.inCollar_boundary_eq polygon collar data.1.val data.1.property filled).trans
      (congrArg (fun word => word.reverse.map Stokes.OrientedEdge.reverse) originalWord)
  have faceValue (face : Fin (collar.count - 3 + 1)) :
      innerFace face = AffineTriangle.triangleEnergy point (mesh.faces face) := by
    let triangle := filled.val.1.val.faces face
    let pts := fun index => Polygon.energyPrimitivePoint (poly.eval (collar.inner index))
    have reads (index : Fin polygon.joinedReadings.length) :
        pts index = point (IndexedQuadrilaterals.innerIndex index) :=
      (congrArg (fun c => Polygon.energyPrimitivePoint (poly.eval c))
        (Collar.vertex_inner polygon collar index)).symm
    have same := FaceQuery.CornerBank.inner_corner_polynomial_energy_eq_triangle G cap bank face poly sampleStage
    have mapped := AffineTriangle.triangleEnergy_map_eq pts point IndexedQuadrilaterals.innerIndex reads triangle
    have indexed := Collar.InnerFilling.inCollar_faces polygon collar filled face
    exact same.trans (mapped.trans (congrArg (AffineTriangle.triangleEnergy point) indexed.symm))
  have xNonneg : 0 ≤ box.widthX := Arithmetic.sub_nonneg_direct box.x_valid
  have yNonneg : 0 ≤ box.widthY := Arithmetic.sub_nonneg_direct box.y_valid
  let boxSpan := box.widthX + box.widthY
  have boxSpanNonneg : 0 ≤ boxSpan := add_nonneg xNonneg yNonneg
  have boxDiag : box.diagonalSq ≤ boxSpan ^ 2 :=
    (Box.diagonalSq_eq_original box).trans_le (sum_sq_le_sq_add xNonneg yNonneg)
  have refines : box.Refines box := ⟨Basic.le_refl _, Basic.le_refl _, Basic.le_refl _, Basic.le_refl _⟩
  have inside (index : Fin polygon.joinedReadings.length) : box.Contains (collar.inner index) :=
    G.inner_vertex_in_support strict supportGap index
  have indexedInside (index : Fin polygon.joinedReadings.length) :
      box.Contains (coordinate (IndexedQuadrilaterals.innerIndex index)) :=
    (congrArg box.Contains (Collar.vertex_inner polygon collar index)).mpr (inside index)
  have rimInside (index : Fin polygon.joinedReadings.length) :
      box.Contains (coordinate (rimEdges index).start) ∧ box.Contains (coordinate (rimEdges index).finish) :=
    ⟨indexedInside index, indexedInside (next index)⟩
  have triSpan (face : Fin (collar.count - 3 + 1)) :
      let native := mesh.faces face
      AffineTriangle.OrientedTriangleSpan box (coordinate native.first) (coordinate native.second)
        (coordinate native.third) boxSpan :=
    SeparatedBalancedPreparation.innerFilling_oriented_span G cap strict supportGap refines boxSpan boxDiag face
  let charge (index : Fin polygon.joinedReadings.length) :=
    normSq (coordinate (rimEdges index).start - coordinate (rimEdges index).finish)
  have localCharge (index : Fin polygon.joinedReadings.length) : charge index ≤ G.innerSecantScale ^ 2 := by
    have zero : Collar.innerPoint polygon collar index 0 = collar.inner index :=
      (Collar.inner_point_eq polygon collar index 0).trans (Affine.line_zero _ _)
    have one : Collar.innerPoint polygon collar index 1 = collar.inner (next index) :=
      (Collar.inner_point_eq polygon collar index 1).trans (Affine.line_one _ _)
    have short : normSq (Collar.innerPoint polygon collar index 1 - Collar.innerPoint polygon collar index 0) ≤
        G.innerSecantScale ^ 2 := G.innerSecant_normSq index
    rw [zero, one] at short
    have reverse : normSq (collar.inner index - collar.inner (next index)) ≤ G.innerSecantScale ^ 2 :=
      (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le short
    exact (congrArg₂ (fun s f => normSq (s - f)) (Collar.vertex_inner polygon collar index)
      (Collar.vertex_inner polygon collar (next index))).trans_le reverse
  have bound := AffineTriangle.triangleEnergy_sum_lower_of_boundary_quadrance_of_lipschitz
    primitive slopeNonneg lipschitz mesh coordinate rimEdges meshBoundary boxSpanNonneg triSpan rimInside
  have chargePaid := IndexedBudget.sumFin_le localCharge
  have scaleNonneg : 0 ≤ 2 * slope := Arithmetic.mul_nonneg_direct (by decide) slopeNonneg
  have sqSum := SeparatedBalancedPreparation.sum_innerSecantScale_sq G
  exact (congrArg (fun total => -(2 * slope * total)) sqSum).symm.le.trans
    ((Arithmetic.neg_le_neg_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct chargePaid scaleNonneg)).trans
      (bound.trans_eq (sumFin_congr faceValue).symm))

end Purelib.Curves.Superelliptic.Periods.HigherDegree
