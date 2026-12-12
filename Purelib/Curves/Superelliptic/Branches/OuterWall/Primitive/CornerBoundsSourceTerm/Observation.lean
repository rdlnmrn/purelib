module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBounds.SourceTerm
import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBoundsSourceTerm.Host
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.OuterEdge.Value
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBoundsSourceTerm.HostValue

open Purelib.Approximation

open Purelib.Roots.Continuation

/-!
# The paid error of the exact original annular outer contact
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Roots
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

set_option cleanup.letToHave false in
/-- Closed statement that the signed cap and host increments agree with their sampled primitive evaluations. -/
@[expose] public def outer_leaf_corner_sum_atStatement : Prop :=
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
    {fineIdentified : fineSewing.Vertices fineVertices} {fineMeshes : fineIdentified.Meshes} {blockCount : Nat}
    {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
    {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} (model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage)
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {coordinates : CellMeshes.Refinement.Coordinates fine}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {current ordinarySeed : Nat}
    {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current ordinarySeed}
    {ordinaryStage : Nat}
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordinaryStage)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineMeshes)
    (queries : FaceQuery.CornerQueries G cap)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (sampleStage : Nat),
    let capDiff := fanOuterPrimitiveIncrementAt G cap index fan model primitive queries zeroUnit oneUnit sampleStage
    let hostDiff := outerLeafHostPrimitiveIncrement G cap index fan primitives
    outerLeafCornerSum G cap index fan primitives assembly
      (FaceQuery.cornerValuesAt G cap primitive queries sampleStage) = capDiff + hostDiff

set_option cleanup.letToHave false in
/-- The signed cap and host increments agree with their original sampled primitive evaluations. -/
public theorem outer_leaf_corner_sum_at : outer_leaf_corner_sum_atStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _overlaps _fineIdentified _fineMeshes
    _blockCount _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap index fan _coefficients _rows
    _centerStage model primitive _coordinates _savedPolynomial _constants _ceiling _sources _current _ordinarySeed
    _models _ordinaryStage primitives assembly queries zeroUnit oneUnit sampleStage _capDiff hostDiff
  let values := FaceQuery.cornerValuesAt G cap primitive queries sampleStage
  exact
    (outer_leaf_corner_sum_eq_host G cap index fan primitives assembly values).trans
      (congrArg (fun increment : Canonical => increment + hostDiff)
        (FaceQuery.fan_outer_increment_at G cap (model := model) primitive queries sampleStage index fan
          zeroUnit oneUnit))

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
