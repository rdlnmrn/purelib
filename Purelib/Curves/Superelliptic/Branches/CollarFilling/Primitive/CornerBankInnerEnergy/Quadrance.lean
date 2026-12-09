module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankInner.EnergyReadback
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
public import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
import Purelib.Integration.Energy.AffineTriangle.Boundary
import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Payment
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerSupport
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Support
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts

/-! # Quadratic boundary loss of the actual retained inner filling -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Integration.Energy
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

set_option cleanup.letToHave false in
/-- Closed statement that the native inner filling has the quadratic loss of its original short inner boundary. -/
@[expose] public def inner_primitive_energy_lower_of_boundary_quadranceStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
    {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Fraction.Rational} {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (stage : Nat) (long : Fraction.Rational),
      0 ≤ long →
      support.diagonalSq ≤ long ^ 2 →
      let slope := Bounds.Box.denseLipschitzBound primitive.value envelope
      let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) stage
      let energy (face : Fin (G.collar.count - 3 + 1)) :=
        let ordered := values (cap.innerFaceIndex face)
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
          (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
      show Prop from -(2 * slope * sumFin (fun _ : Fin G.polygon.joinedReadings.length =>
        G.innerSecantScale ^ 2)) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The native inner filling has the quadratic loss of its original short inner boundary.

The original positive faces and their retained incidence supply the
auxiliary dyadic estimate. The original unrefined stationary table
reads the resulting signed lower bound at every observation stage.
-/
public theorem inner_primitive_energy_lower_of_boundary_quadrance :
    inner_primitive_energy_lower_of_boundary_quadranceStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank _coefficients _rows _centerStage model
    primitive _support envelope strict supportGap refines stage long longNonnegative diagonal slope _values energy
  let polygon := G.polygon
  let collar := G.collar
  let data := cap.subdivisionTail.fillingTail.inner
  let filled := data.2
  let mesh := InnerFilling.inCollar polygon collar filled
  let next := Data.Fin.Cyclic.Successor.cyclicSuccessor polygon.joinedReadings_pos
  let coordinate := Collar.vertex polygon collar
  let point := fun vertex => Polygon.energyPrimitivePoint (primitive.value.eval (coordinate vertex))
  let edges : Fin polygon.joinedReadings.length → Stokes.OrientedEdge (2 * polygon.joinedReadings.length) :=
    fun index => ⟨IndexedQuadrilaterals.innerIndex index, IndexedQuadrilaterals.innerIndex (next index)⟩
  have originalWord : Collar.innerBoundary polygon collar = List.ofFn edges :=
    (Collar.innerBoundary_eq polygon collar).trans (Data.List.OfFn.Basic.ofFn_congr fun index =>
      IndexedQuadrilaterals.cyclic_inner_edge polygon.joinedReadings_pos collar.mesh collar.faces_eq index)
  have boundary : mesh.boundary = (List.ofFn edges).reverse.map Stokes.OrientedEdge.reverse :=
    (InnerFilling.inCollar_boundary_eq polygon collar data.1.val data.1.property filled).trans
      (congrArg (fun word => word.reverse.map Stokes.OrientedEdge.reverse) originalWord)
  have faceValue (face : Fin (collar.count - 3 + 1)) :
      energy face = AffineTriangle.triangleEnergy point (mesh.faces face) := by
    let triangle := filled.val.1.val.faces face
    let points := fun index => Polygon.energyPrimitivePoint (primitive.value.eval (collar.inner index))
    have reads (index : Fin polygon.joinedReadings.length) :
        points index = point (IndexedQuadrilaterals.innerIndex index) :=
      (congrArg (fun coordinate => Polygon.energyPrimitivePoint (primitive.value.eval coordinate))
        (Collar.vertex_inner polygon collar index)).symm
    have same : energy face = AffineTriangle.triangleEnergy points triangle :=
      inner_corner_energy_eq_triangle G cap bank face (model := model) primitive stage
    have mapped := AffineTriangle.triangleEnergy_map_eq points point IndexedQuadrilaterals.innerIndex reads triangle
    have indexed : mesh.faces face = VertexSewing.OrientedTriangle.map IndexedQuadrilaterals.innerIndex triangle :=
      InnerFilling.inCollar_faces polygon collar filled face
    exact same.trans (mapped.trans (congrArg (AffineTriangle.triangleEnergy point) indexed.symm))
  have inside (index : Fin polygon.joinedReadings.length) : envelope.Contains (collar.inner index) :=
    refines.contains (G.inner_vertex_in_support strict supportGap index)
  have indexedInside (index : Fin polygon.joinedReadings.length) :
      envelope.Contains (coordinate (IndexedQuadrilaterals.innerIndex index)) :=
    (congrArg envelope.Contains (Collar.vertex_inner polygon collar index)).mpr (inside index)
  have rimInside (index : Fin polygon.joinedReadings.length) :
      envelope.Contains (coordinate (edges index).start) ∧ envelope.Contains (coordinate (edges index).finish) :=
    ⟨indexedInside index, indexedInside (next index)⟩
  have triangle (face : Fin (collar.count - 3 + 1)) :
      let native := mesh.faces face
      AffineTriangle.OrientedTriangleSpan envelope (coordinate native.first) (coordinate native.second)
        (coordinate native.third) long :=
    innerFilling_oriented_span G cap strict supportGap refines long diagonal face
  let charge (index : Fin polygon.joinedReadings.length) :=
    normSq (coordinate (edges index).start - coordinate (edges index).finish)
  have localCharge (index : Fin polygon.joinedReadings.length) : charge index ≤ G.innerSecantScale ^ 2 := by
    have zero : Collar.innerPoint polygon collar index 0 = collar.inner index :=
      (Collar.inner_point_eq polygon collar index 0).trans (Affine.line_zero _ _)
    have one : Collar.innerPoint polygon collar index 1 = collar.inner (next index) :=
      (Collar.inner_point_eq polygon collar index 1).trans (Affine.line_one _ _)
    have short : normSq (Collar.innerPoint polygon collar index 1 - Collar.innerPoint polygon collar index 0) ≤
        G.innerSecantScale ^ 2 := G.innerSecant_normSq index
    rw [zero, one] at short
    have reverse : normSq (collar.inner index - collar.inner (next index)) ≤ G.innerSecantScale ^ 2 :=
      (Purelib.Data.Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le short
    exact (congrArg₂ (fun start finish => normSq (start - finish)) (Collar.vertex_inner polygon collar index)
      (Collar.vertex_inner polygon collar (next index))).trans_le reverse
  have bound := AffineTriangle.triangleEnergy_sum_lower_of_boundary_quadrance (primitive.onBox envelope)
    mesh coordinate edges boundary longNonnegative triangle rimInside
  have observed :
      -(2 * slope * sumFin charge) ≤ sumFin (fun face => AffineTriangle.triangleEnergy point (mesh.faces face)) := by
    let statement := fun (p : Basic.CanonicalCoefficients.CoefficientPolynomial) =>
      -(2 * Bounds.Box.denseLipschitzBound p envelope * sumFin charge) ≤
        sumFin (fun face => AffineTriangle.triangleEnergy
          (fun vertex => Polygon.energyPrimitivePoint (p.eval (coordinate vertex))) (mesh.faces face))
    exact Eq.mp (congrArg statement (primitive.onBox_value envelope)) bound
  have chargePaid := IndexedBudget.sumFin_le localCharge
  have scaleNonnegative : 0 ≤ 2 * slope := Arithmetic.mul_nonneg_direct (by decide)
    (Bounds.Box.denseLipschitzBound_pos primitive.value envelope).le
  exact (Arithmetic.neg_le_neg_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct chargePaid scaleNonnegative)).trans
    (observed.trans_eq (sumFin_congr faceValue).symm)

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
