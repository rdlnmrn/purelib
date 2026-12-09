module

import Purelib.Curves.Superelliptic.Branches.CollarFilling
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankInner.EnergyReadback
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
import Purelib.Integration.Energy.AffineTriangle.Boundary
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Support
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts

/-! # Signed energy of the original inner filling -/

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
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_neg)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

/-- Transport and reverse a squared segment span along endpoint equalities. -/
private theorem normSq_rev_sub_le_of_eqs {p0 p1 a b : Gaussian.Basic.Canonical}
    {bound : Fraction.Rational} (h0 : p0 = a) (h1 : p1 = b)
    (short : normSq (p1 - p0) ≤ bound) :
    normSq (a - b) ≤ bound := by
  rw [h0, h1] at short
  have reverse : a - b = -(b - a) := by ring1
  exact (congrArg normSq reverse).trans_le ((normSq_neg _).trans_le short)

/-- Transport a lower bound on polynomial triangle energy across the first two vertex equalities. -/
private theorem polynomial_energy_le_of_vertex_eqs
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    {bound : Fraction.Rational} {u v a b c : Gaussian.Basic.Canonical}
    (hu : u = a) (hv : v = b)
    (paid : bound ≤ AffineTriangle.primitiveTriangleEnergy
      (Polygon.energyPrimitivePoint (polynomial.eval a))
      (Polygon.energyPrimitivePoint (polynomial.eval b))
      (Polygon.energyPrimitivePoint (polynomial.eval c))) :
    bound ≤ AffineTriangle.primitiveTriangleEnergy
      (Polygon.energyPrimitivePoint (polynomial.eval u))
      (Polygon.energyPrimitivePoint (polynomial.eval v))
      (Polygon.energyPrimitivePoint (polynomial.eval c)) := by
  rw [hu, hv]
  exact paid

/-- Pull a constant negated product inside a finite sum of constant rational terms. -/
private theorem neg_mul_sumFin_const (n : Nat) (slope long scale : Fraction.Rational) :
    -(slope * long * sumFin (fun _ : Fin n => scale)) =
      sumFin (fun _ : Fin n => -(slope * scale * long)) := by
  calc
    _ = ((-slope) * long) * sumFin (fun _ : Fin n => scale) := by ring1
    _ = sumFin (fun _ : Fin n => ((-slope) * long) * scale) := (sumFin_mul_left _ _).symm
    _ = _ := sumFin_congr (fun _ => by ring1)

set_option cleanup.letToHave false in
/-- Closed statement that the signed energy of the inner filling is paid by its boundary short edges. -/
@[expose] public def inner_polynomial_energy_lower_of_edgesStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (stage : Nat) (long : Fraction.Rational),
      0 ≤ long → support.diagonalSq ≤ long ^ 2 →
    let slope := Bounds.Box.denseLipschitzBound polynomial envelope
    let energy (face : Fin (G.collar.count - 3 + 1)) :=
      polynomialCornerEnergy G cap bank polynomial stage (cap.innerFaceIndex face)
    show Prop from -(slope * long * sumFin (fun _ : Fin G.polygon.joinedReadings.length =>
      G.innerSecantScale)) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The signed energy of the original inner filling is paid by its original boundary short edges.

Finite Stokes cancels the original retained internal edges after one
common translation of the primitive values. The reversed inner collar
edges bound the resulting sum, independently of the number of faces.
-/
public theorem inner_polynomial_energy_lower_of_edges :
    inner_polynomial_energy_lower_of_edgesStatement :=
  fun {_sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
      _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
      _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
      _blockSizes _blockTotal _blockTotal_eq _block} G {_blockSize_eq} cap bank polynomial
      {support envelope} strict supportGap refines stage long longNonnegative diagonal =>
    let slope := Bounds.Box.denseLipschitzBound polynomial envelope
    let energy (face : Fin (G.collar.count - 3 + 1)) :=
      polynomialCornerEnergy G cap bank polynomial stage (cap.innerFaceIndex face)
    let polygon := G.polygon
    let collar := G.collar
    let data := cap.subdivisionTail.fillingTail.inner
    let filled := data.2
    let mesh := InnerFilling.inCollar polygon collar filled
    let next := Data.Fin.Cyclic.Successor.cyclicSuccessor polygon.joinedReadings_pos
    let centerVertex : Fin polygon.joinedReadings.length := ⟨0, polygon.joinedReadings_pos⟩
    let point := fun vertex => Polygon.energyPrimitivePoint (polynomial.eval (Collar.vertex polygon collar vertex))
    let center := Polygon.energyPrimitivePoint (polynomial.eval (collar.inner centerVertex))
    let edges : Fin polygon.joinedReadings.length → Stokes.OrientedEdge (2 * polygon.joinedReadings.length) :=
      fun index => ⟨IndexedQuadrilaterals.innerIndex index, IndexedQuadrilaterals.innerIndex (next index)⟩
    have originalWord : Collar.innerBoundary polygon collar = List.ofFn edges :=
      (Collar.innerBoundary_eq polygon collar).trans (Data.List.OfFn.Basic.ofFn_congr fun index =>
        IndexedQuadrilaterals.cyclic_inner_edge polygon.joinedReadings_pos collar.mesh collar.faces_eq index)
    have boundary : mesh.boundary = (List.ofFn edges).reverse.map Stokes.OrientedEdge.reverse :=
      (InnerFilling.inCollar_boundary_eq polygon collar data.1.val data.1.property filled).trans
        (congrArg (fun word => word.reverse.map Stokes.OrientedEdge.reverse) originalWord)
    have faceValue (face : Fin (collar.count - 3 + 1)) :
        energy face = AffineTriangle.triangleEnergy point (mesh.faces face) :=
      let triangle := filled.val.1.val.faces face
      let points := fun index => Polygon.energyPrimitivePoint (polynomial.eval (collar.inner index))
      have reads (index : Fin polygon.joinedReadings.length) :
          points index = point (IndexedQuadrilaterals.innerIndex index) :=
        (congrArg (fun coordinate => Polygon.energyPrimitivePoint (polynomial.eval coordinate))
          (Collar.vertex_inner polygon collar index)).symm
      have same : energy face = AffineTriangle.triangleEnergy points triangle :=
        inner_corner_polynomial_energy_eq_triangle G cap bank face polynomial stage
      have mapped :=
        AffineTriangle.triangleEnergy_map_eq points point IndexedQuadrilaterals.innerIndex reads triangle
      have indexed :
          mesh.faces face = VertexSewing.OrientedTriangle.map IndexedQuadrilaterals.innerIndex triangle :=
        InnerFilling.inCollar_faces polygon collar filled face
      same.trans (mapped.trans (congrArg (AffineTriangle.triangleEnergy point) indexed.symm))
    let signed (index : Fin polygon.joinedReadings.length) :=
      AffineTriangle.primitiveTriangleEnergy (point (edges index).finish) (point (edges index).start) center
    have inside (index : Fin polygon.joinedReadings.length) : support.Contains (collar.inner index) :=
      G.inner_vertex_in_support strict supportGap index
    have lower (index : Fin polygon.joinedReadings.length) :
        -(slope * G.innerSecantScale * long) ≤ signed index :=
      have zero : Collar.innerPoint polygon collar index 0 = collar.inner index :=
        (Collar.inner_point_eq polygon collar index 0).trans (Affine.line_zero _ _)
      have one : Collar.innerPoint polygon collar index 1 = collar.inner (next index) :=
        (Collar.inner_point_eq polygon collar index 1).trans (Affine.line_one _ _)
      have shortReversed : normSq (collar.inner index - collar.inner (next index)) ≤ G.innerSecantScale ^ 2 :=
        normSq_rev_sub_le_of_eqs zero one (G.innerSecant_normSq index)
      have longSpan : normSq (collar.inner centerVertex - collar.inner (next index)) ≤ long ^ 2 :=
        (support.normSq_sub_le_diagonalSq (inside centerVertex) (inside (next index))).trans diagonal
      have paid := AffineTriangle.polynomial_energy_lower_of_squared_spans polynomial envelope
        (refines.contains (inside (next index))) (refines.contains (inside index))
        (refines.contains (inside centerVertex)) G.innerSecantScale_nonnegative longNonnegative
        shortReversed longSpan
      polynomial_energy_le_of_vertex_eqs polynomial
        (Collar.vertex_inner polygon collar (next index))
        (Collar.vertex_inner polygon collar index)
        paid
    have total := neg_mul_sumFin_const polygon.joinedReadings.length slope long G.innerSecantScale
    total.le.trans ((IndexedBudget.sumFin_le lower).trans_eq
      ((sumFin_congr faceValue).trans
        (AffineTriangle.triangleEnergy_sum_eq_reversed_boundary mesh point center edges boundary)).symm)

set_option cleanup.letToHave false in
/-- Closed statement that the signed primitive energy of the inner filling is paid by its boundary edges. -/
@[expose] public def inner_primitive_energy_lower_of_edgesStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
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
      0 ≤ long → support.diagonalSq ≤ long ^ 2 →
    let slope := Bounds.Box.denseLipschitzBound primitive.value envelope
    let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) stage
    let energy (face : Fin (G.collar.count - 3 + 1)) :=
      let ordered := values (cap.innerFaceIndex face)
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
        (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
    show Prop from -(slope * long * sumFin (fun _ : Fin G.polygon.joinedReadings.length =>
      G.innerSecantScale)) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The signed energy of the original inner filling is paid by its original boundary short edges.

Finite Stokes cancels the original retained internal edges after one
common translation of the primitive values. The reversed inner collar
edges bound the resulting sum, independently of the number of faces.
-/
public theorem inner_primitive_energy_lower_of_edges :
    inner_primitive_energy_lower_of_edgesStatement :=
  fun {_sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
      _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
      _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
      _blockSizes _blockTotal _blockTotal_eq _block} G {_blockSize_eq} cap bank
      {_coefficients _rows _centerStage model} primitive {_support _envelope}
      strict supportGap refines stage long longNonnegative diagonal =>
    have paid := inner_polynomial_energy_lower_of_edges G cap bank primitive.value
      strict supportGap refines stage long longNonnegative diagonal
    paid.trans_eq (sumFin_congr (fun face =>
      primitiveCornerEnergy_eq G cap bank (model := model) primitive stage (cap.innerFaceIndex face))).symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
