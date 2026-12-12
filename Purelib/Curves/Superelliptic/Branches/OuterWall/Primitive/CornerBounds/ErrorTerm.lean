module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Ordinary
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.OuterEdge.Increment
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.OuterEdge.Observations
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBoundsErrorTerm.Host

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
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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

set_option cleanup.letToHave false in
/-- Read the original mixed pullback error at the two actual stationary annular and host corners. -/
@[expose] public def outerLeafCornerPullbackError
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
    (queries : FaceQuery.CornerQueries G cap)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (sampleStage pointStage : Nat) : Fraction.Rational :=
  let corners := FaceQuery.fanOuterCorners G cap queries index fan zeroUnit oneUnit
  let first := pullbackObservations G cap corners.1 model sampleStage pointStage
  let lastPoint := corners.2.2.2.input.sample sampleStage
  outerLeafHostPullbackError G cap index fan primitives primitive first.1 lastPoint first.2.1 first.2.2
    (model.errorBound overlaps.cap.box)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
