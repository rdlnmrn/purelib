module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Readings
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.CornerValues
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

/-! # The signed primitive increment of an original cap source side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank

variable
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
    {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

variable
  (bank : CornerBank G cap)

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

set_option cleanup.letToHave false in
/-- The native cap side reads the signed increment at its two original directed corner queries.

Both evaluations use the same stored primitive and the same actual
sample stage. The original centered table has a shared zero value.
-/
public theorem ParameterReadings.primitive_increment
    {modelSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    {support : modelSource.FixedSlopeSupport higher}
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {sampleStage capDepth : Nat}
    (readings : ParameterReadings G cap bank sampleStage)
    (table : support.CornerValues rows readings.val capDepth) (side : SourceEdge cap.triangles.length) :
    let first := chartParameter G cap (queries G cap bank side.source side.first) sampleStage
    let last := chartParameter G cap (queries G cap bank side.source side.last) sampleStage
    side.increment table.values.get = table.primitive.value.eval last - table.primitive.value.eval first := by
  intro first last
  let evaluate (point : Canonical) := table.primitive.value.eval point
  have firstRead := congrArg evaluate (readings.property side.source side.first)
  have lastRead := congrArg evaluate (readings.property side.source side.last)
  exact (table.increment_eq side.source side.first side.last).trans (congrArg₂ (· - ·) lastRead firstRead)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
