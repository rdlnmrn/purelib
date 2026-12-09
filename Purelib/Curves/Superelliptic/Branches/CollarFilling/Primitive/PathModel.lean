module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
public import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Spatial
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate

/-! # Integration cells on the original observed branch-chart sides -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

namespace FaceQuery

open Purelib.Integration.Polynomial.Gaussian.Cell.Spatial (Coordinate Pullback)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)

variable {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}


/-- Integrate the original cap polynomial on the segment between its observed ordered corners.

The two parameter observations come from the retained face's actual
stationary queries at the requested stage. The cell retains the pullback
of the full branch-chart polynomial on this observed segment.
-/
public def sourcePathModel (model : rows.BranchPolynomial overlaps.cap.center.coordinate stage)
    (queries : CornerQueries G cap) (sampleStage : Nat) (edge : SourceEdge cap.triangles.length) : PathModel :=
  let first := chartParameter G cap (queries edge.source edge.first) sampleStage
  let last := chartParameter G cap (queries edge.source edge.last) sampleStage
  let pullback := Pullback.build (Coordinate.build first last) model.polynomial 0
    (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)
  ⟨[pullback.model]⟩

variable {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}

/-- The observed cap cell integrates the exact source increment of its own retained corner table. -/
public theorem sourcePathModel_integral (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (sampleStage : Nat) (edge : SourceEdge cap.triangles.length) :
    (sourcePathModel G cap model queries sampleStage edge).integralSample =
      edge.increment (cornerValuesAt G cap primitive queries sampleStage) := by
  let first := chartParameter G cap (queries edge.source edge.first) sampleStage
  let last := chartParameter G cap (queries edge.source edge.last) sampleStage
  let pullback := Pullback.build (Coordinate.build first last) model.polynomial 0
    (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)
  have startRead := cornerValuesAt_get G cap primitive queries sampleStage edge.source edge.first
  have finishRead := cornerValuesAt_get G cap primitive queries sampleStage edge.source edge.last
  exact (PathModel.singleton_integralSample pullback.model).trans
    ((pullback.integralSample_primitive primitive.value primitive.derivative_eq).trans
      (congrArg₂ (· - ·) finishRead startRead).symm)

/-- The original complete polynomial cell has zero aggregate integration allowance. -/
public theorem sourcePathModel_allowance (model : rows.BranchPolynomial overlaps.cap.center.coordinate stage)
    (queries : CornerQueries G cap) (sampleStage : Nat) (edge : SourceEdge cap.triangles.length) :
    (sourcePathModel G cap model queries sampleStage edge).aggregateAllowance = 0 := by
  let first := chartParameter G cap (queries edge.source edge.first) sampleStage
  let last := chartParameter G cap (queries edge.source edge.last) sampleStage
  let cell := Pullback.build (Coordinate.build first last) model.polynomial 0
    (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)
  exact (PathModel.singleton_aggregateAllowance cell.model).trans
    (cell.weightedAllowance_eq.trans (Fraction.Field.mul_zero_direct _))

/-- The original signed path sample reads its exact primitive at both observed endpoint parameters. -/
public theorem sourcePathModel_eval (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (sampleStage : Nat) (edge : SourceEdge cap.triangles.length) :
    (sourcePathModel G cap model queries sampleStage edge).integralSample =
      primitive.value.eval (chartParameter G cap (queries edge.source edge.last) sampleStage) -
      primitive.value.eval (chartParameter G cap (queries edge.source edge.first) sampleStage) :=
  (sourcePathModel_integral G cap primitive queries sampleStage edge).trans
    (congrArg₂ (· - ·) (cornerValuesAt_get G cap primitive queries sampleStage edge.source edge.last)
      (cornerValuesAt_get G cap primitive queries sampleStage edge.source edge.first))

end FaceQuery
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
