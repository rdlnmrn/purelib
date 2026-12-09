module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Inner
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Geometry.Triangles.SignedArea
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Rat.Fraction.Order.Field

/-! # The original orientation of the retained inner cap corner queries -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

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
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

/-- Positive affine triangle determinant implies positive oriented coordinate area after vertex readback. -/
private theorem coordinateTriangleArea_pos_of_eqs
    {p0 p1 p2 a b c : Gaussian.Basic.Canonical}
    (h0 : p0 = a) (h1 : p1 = b) (h2 : p2 = c)
    (signed : 0 < Affine.Triangle.determinant a b c) :
    0 < coordinateTriangleArea p0 p1 p2 := by
  rw [h0, h1, h2]
  exact Field.div_pos_direct signed (by decide)

set_option cleanup.letToHave false in
/-- Closed statement that the stationary queries of every original inner face have positive oriented area. -/
@[expose] public def inner_corner_area_positiveStatement : Prop :=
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
    {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap) (face : Fin (G.collar.count - 3 + 1)) (stage : Nat),
    let point := fun corner => chartParameter G cap (queries G cap bank (cap.innerFaceIndex face) corner) stage
    0 < coordinateTriangleArea (point 0) (point 1) (point 2)

set_option cleanup.letToHave false in
/-- The actual stationary queries of every original inner face have positive oriented coordinate area.

All three clock observations read the original retained inner filling
vertices in the same order. No approximation or fresh chart query
enters their exact geometric orientation.
-/
public theorem inner_corner_area_positive : inner_corner_area_positiveStatement :=
  fun {_sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
      _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
      _fineExteriors _fineSewing _fineVertices _cycle _start _requested _overlaps _fineIdentified _blockCount
      _blockSizes _blockTotal _blockTotal_eq _block} G {_blockSize_eq} cap bank face stage =>
    let polygon := G.polygon
    let collar := G.collar
    let filled := cap.subdivisionTail.fillingTail.inner.2
    let triangle := filled.val.1.val.faces face
    let a := collar.inner triangle.first
    let b := collar.inner triangle.second
    let c := collar.inner triangle.third
    have first := (chartParameter_inner G cap bank face (0 : Fin 3) stage).trans
      (InnerFilling.facePoint_eq polygon collar filled face 0 0)
    have second := (chartParameter_inner G cap bank face (1 : Fin 3) stage).trans
      (InnerFilling.facePoint_eq polygon collar filled face 1 0)
    have third := (chartParameter_inner G cap bank face (2 : Fin 3) stage).trans
      (InnerFilling.facePoint_eq polygon collar filled face 1 1)
    coordinateTriangleArea_pos_of_eqs
      (first.trans (Affine.line_zero _ _))
      (second.trans ((Affine.Triangle.point_one a b c 0).trans (Affine.line_zero _ _)))
      (third.trans ((Affine.Triangle.point_one a b c 1).trans (Affine.line_one b c)))
      (filled.val.1.property.2 face)

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
