module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBounds.ErrorTerm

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
/-- Closed statement that the original primitive evaluations on the two signed outer sides obey the paid error. -/
@[expose] public def outer_leaf_corner_evaluations_errorStatement : Prop :=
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
    {tolerance : Fraction.Rational}
    {paid : CellMeshes.Refinement.Coordinates.LeafRefinements
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance}
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (queries : FaceQuery.CornerQueries G cap),
    sources.depth ≤ cells.depth + common →
    ∀ (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
      (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
      (sampleStage pointStage : Nat),
      centerStage ≤ pointStage →
      normSq (fanOuterPrimitiveIncrementAt G cap index fan model primitive queries zeroUnit oneUnit sampleStage +
        outerLeafHostPrimitiveIncrement G cap index fan primitives) ≤
        outerLeafCornerPullbackError G cap index fan model primitive primitives queries zeroUnit oneUnit
          sampleStage pointStage

set_option cleanup.letToHave false in
/-- The original primitive evaluations on the two signed outer sides obey the paid error. -/
public theorem outer_leaf_corner_evaluations_error : outer_leaf_corner_evaluations_errorStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _overlaps _fineIdentified _blockCount _blockSizes
    _blockTotal _blockTotal_eq _block G _blockSize_eq cap index fan _coefficients _rows _centerStage model primitive
    _coordinates _savedPolynomial _constants _ceiling _sources _current _ordinarySeed _models _tolerance _paid
    primitives queries ordered zeroUnit oneUnit sampleStage pointStage later
  let corners := FaceQuery.fanOuterCorners G cap queries index fan zeroUnit oneUnit
  exact outer_leaf_primitive_error G cap index fan model primitive primitives ordered zeroUnit oneUnit
    corners.1 corners.2 sampleStage sampleStage pointStage later

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
